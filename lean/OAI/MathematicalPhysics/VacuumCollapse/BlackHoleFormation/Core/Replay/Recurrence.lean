module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Segment.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateAPI

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.InteriorNorms

/-!
# Recurrent replay

Suppose given a single camera with a solver and its stability estimates.

1. Find a pair of absolute cycles a < b at whose initial slices the
   background data nearly coincide. Use uniform bounds *one derivative above*
   what's needed for launch, and Ascoli; let a, b be arbitrarily late and
   separated by a multiple of any prescribed blocksize.
2. Thus at b we can loop back to a: carry over data, adding a tiny smooth
   correction equal to the background difference on the working disk.
   The local wave solution at the cut glues *exactly*. Here it matters
   that the prescriptions for the equation around the seam have no
   dependence on which absolute cycles we are joining.
3. Loop forever, using the definite room in the return estimates and
   the stability under restart. Comparing any two such trajectories,
   we pay nothing extra for the correction and have exponential decay
   of data differences. No fixed point or infinite-dimensional
   compact invariant set is required.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Replay

set_option autoImplicit false

noncomputable section

open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Filter _root_.Set SmoothBranching.PDE SmoothBranching.Interior
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

local notation "ord" => Merger.reserve Target.r

open SmoothBranching.Interior.Console SmoothBranching.Interior.Camera
open SmoothBranching.Interior.Plant (Input Path)
open Segment

local notation "X" => V 4
local notation "Y" => V 3
local notation "Z" => V 10

/-! ## Snapshots

Cauchy states of two backgrounds. To switch from one to the other,
we can pay in C^{j+1} *on the seam* for their difference.
-/

private lemma finite (k : ℕ) : (k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

private lemma zeroJ {d : Console} (h : d.Timing) : 0 ∈ d.J := by
  simpa only [Nat.cast_zero, zero_mul, sub_zero] using interior_subset (h.phase h.here_zero)

private lemma zeroI {d : Console} (h : d.Timing) : 0 ∈ d.I := h.sub (zeroJ h)

private lemma region0 {d : Console} (h : d.Timing) {y : Y} (hy : rad y ≤ 0.132) :
    tx 0 y ∈ d.region :=
  ⟨zeroI h, by rwa [sp_tx]⟩

private def both (d : State Z) (y : Y) := (d.1 y, d.2 y)

private lemma snapshot {v : X → Z} {y : Y} (cd : ContDiffAt ℝ ∞ v (tx 0 y)) (k : ℕ) :
    ContDiffAt ℝ ∞ (both (state v 0)) y ∧
    jnorm k (both (state v 0)) y ≤ jnorm (k+1) v (tx 0 y) := by
  have le : (k : ℕ∞ω) + 1 ≤ ∞ := by exact_mod_cast finite (k+1)
  have c := cd.of_le (finite k)
  have d := cd.pd 0 le
  refine ⟨(cd.prodMk (cd.pd 0 (by simp))).comp y (contDiffAt_const.tx contDiffAt_id),
    (jnorm_slice (c.prodMk d)).trans ?_⟩
  rw [jnorm_prodMk c d]
  exact max_le (jnorm_mono (Nat.le_succ k)) (jnorm_pd (cd.of_le le) _)

private def snap (c : Camera) (i : ℕ) := both (state (c.plate i) 0)

private def rewind (c : Camera) (a b : ℕ) := clipped (snap c b - snap c a)

private lemma compact_uniform {ι : Type} {F : Filter ι} {k : ℕ} {K : Set Y}
    {z : ι → Y → Z × Z} {z₀ : Y → Z × Z} (h : TendsCOn k F z z₀ K) (cp : IsCompact K)
    {δ : ℝ} (pos : 0 < δ) : ∀ᶠ i in F, ∀ y ∈ K, jnorm k (z i - z₀) y ≤ δ :=
  ((h.tendsto_jnorm_sub cp le_rfl).eventually (ge_mem_nhds pos)).curry.mono
    fun _ hi _ hy => subset_of_mem_nhdsSet hi hy

private lemma recur {c : Camera} (h : c.Timing) {j : ℕ} {M : ℝ}
    (warm : ∀ i, c.Warm i) (w : ∀ i, c.Window i (j+2) M)
    (B N : ℕ) (hb : 0 < B) (δ : ℝ) (pos : 0 < δ) :
    ∃ a b, N ≤ a ∧ a < b ∧ B ∣ b-a ∧
      GoodState (rewind c a b) ∧ energy j (rewind c a b) ≤ δ := by
  have estimates (i) (y) (hy : rad y ≤ 0.132) :
      ContDiffAt ℝ ∞ (snap c i) y ∧ jnorm (j+1) (snap c i) y ≤ M :=
    let r := region0 h hy
    let e := snapshot ((warm i).plate r) (j+1)
    ⟨e.1, e.2.trans ((w i).plate r)⟩
  let z n := snap c (B*n)
  let F : Filter ℕ := Ultrafilter.of (atTop : Filter ℕ)
  let z₀ y := limUnder F (fun n => z n y)
  have lim : TendsCOn j F z z₀ {y | rad y ≤ 0.1306} := by
    intro y hy
    change rad y ≤ _ at hy
    refine TendsCAt.ascoli (B := M)
      ((tendsto_snd.eventually (continuous_rad.continuousAt.eventually
        (ge_mem_nhds (show rad y < 0.132 from hy.trans_lt (by norm_num))))).mono fun p hp => ?_)
    have e := estimates (B*p.1) p.2 hp
    exact ⟨e.1.of_le (by exact_mod_cast finite (j+1)), e.2⟩
  obtain ⟨C, pc, clip⟩ := clipped_est j
  have ev := compact_uniform lim (isCompact_rad_le _) (half_pos (div_pos pos pc))
  have top (n) : ∀ᶠ m in F, n ≤ m :=
    (eventually_ge_atTop n).filter_mono (Ultrafilter.of_le _)
  obtain ⟨m, lm, em⟩ := ((top N).and ev).exists
  obtain ⟨n, ln, en⟩ := ((top (m+1)).and ev).exists
  refine ⟨_, _, lm.trans (Nat.le_mul_of_pos_left _ hb), Nat.mul_lt_mul_of_pos_left ln hb,
    Nat.dvd_sub (dvd_mul_right ..) (dvd_mul_right ..), ?_⟩
  have hδ (y) (hy : rad y < 0.1306) :
      ContDiffAt ℝ ∞ (z n - z m) y ∧ jnorm j (z n - z m) y ≤ δ / C := by
    have c₀ := (lim y hy.le).contDiffAt
    have cd i : ContDiffAt ℝ ∞ (z i) y := (estimates _ y (hy.le.trans (by norm_num))).1
    refine ⟨(cd n).sub (cd m), ?_⟩
    rw [← sub_sub_sub_cancel_right (z n) (z m) z₀]
    exact (jnorm_sub (((cd n).of_le (finite j)).sub c₀)
      (((cd m).of_le (finite j)).sub c₀)).trans
      ((add_le_add (en y hy.le) (em y hy.le)).trans_eq (add_halves _))
  obtain ⟨good, small⟩ := clip hδ
  exact ⟨good, small.trans_eq (mul_div_cancel₀ _ pc.ne')⟩

/-! ## Seam germ at restart -/

private def common (c : Camera) (l : ℝ) (x : X) : Cassette :=
  (c.env c.δ 0 (x + c.zv 0) + marker (l * Real.exp (2 * (-x 0))), 0)

section
variable {c : Camera} (h : c.Cabinet) {q : Keys} {a b : ℕ} {l : ℝ} {u v : X → Z}
include h

private lemma common_cd : ContDiff ℝ 1 (common c l) :=
  let r : ContDiff ℝ 1 (fun x : X => l * Real.exp (2 * (-x 0))) :=
    contDiff_const.mul (contDiff_const.mul (contDiff_apply ℝ ℝ 0).neg).exp
  ((((h.smooth _ _).of_le (by decide)).comp (contDiff_id.add contDiff_const)).add
    (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk r)))).prodMk contDiff_const

private lemma common_solution (warm : c.Warm a) (sol : (c.rig q).Solves a l u)
    {x : X} (hx : |x 0| ≤ c.o) (hi : x 0 ∈ c.I) (hy : sp x ∈ disk) :
    (common c l x, c.still a u x) ∈ booth.dom ∧
    booth.resid (common c l) (c.still a u) x = 0 := by
  obtain ⟨good, eq⟩ := still_solution warm sol hi hy
  change (EAlg.Reduced.Good (0 + _)) ∧ _
  rw [zero_add, booth_wave, common, zero_add, neg_eq_zero]
  rw [h.static_slots _ _ _ hx, pot, Console.ker, h.rise_zero ((le_abs_self _).trans hx), zero_mul,
    add_zero] at eq
  rw [h.static_slots _ _ _ hx]
  exact ⟨good, eq⟩

private lemma add_page (warm : c.Warm a) (sol : (c.rig q).Solves a l u)
    {y : Y} (hy : y ∈ disk) :
    both (state (c.still a u) 0) y = snap c a y + both (state u 0) y :=
  let r := region0 h.toTiming (radius (disk_sub hy))
  Prod.ext rfl (pd_add ((warm.plate r).differentiableAt (by decide))
    (sol.regular.diff isOpen_Ioo r.1))

/-- The return correction matches Cauchy data for the actual fields in
the two cycles on the working disk. Hence these fields agree to germs. -/
private lemma glue [FinitePropagation]
    (wa : c.Warm a) (wb : c.Warm b)
    (su : (c.rig q).Solves a l u) (sv : (c.rig q).Solves b l v)
    (data : state u 0 = state v 0 + rewind c a b) {y : Y} (hy : y ∈ disk) :
    c.still a u =ᶠ[𝓝 (tx 0 y)] c.still b v := by
  have eq (z) (hz : z ∈ disk) :
      both (state (c.still a u) 0) z = both (state (c.still b v) 0) z := by
    have e : both (rewind c a b) z = snap c b z - snap c a z := clipped_eq _ hz
    rw [add_page h wa su hz, add_page h wb sv hz, data]
    change _ + (both (state v 0) z + both (rewind c a b) z) = _
    rw [add_comm (both (state v 0) z), ← add_assoc, e, add_sub_cancel]
  have r := region0 h.toTiming (radius (disk_sub hy))
  have d : |tx 0 y 0| < c.o := abs_zero.trans_lt h.pos
  have k : sp (tx 0 y) ∈ disk := by rwa [sp_tx]
  refine booth.local_unique (common_cd h (l := l)).contDiffAt
    ((wa.still su.regular r).of_le (by decide)) ((wb.still sv.regular r).of_le (by decide))
    (common_solution h wa su d.le r.1 k).1 (common_solution h wb sv d.le r.1 k).1 ?_ ?_ ?_
  · have t : Continuous (fun x : X => x 0) := continuous_apply _
    filter_upwards [t.abs.continuousAt.eventually (ge_mem_nhds d),
      t.continuousAt (isOpen_Ioo.mem_nhds r.1), continuous_sp.continuousAt (disk_open.mem_nhds k)]
      with z d r k
    rw [(common_solution h wa su d r k).2, (common_solution h wb sv d r k).2]
  · rw [sp_tx]
    filter_upwards [disk_open.mem_nhds hy] with z hz using congrArg Prod.fst (eq z hz)
  · rw [sp_tx]
    filter_upwards [disk_open.mem_nhds hy] with z hz using congrArg Prod.snd (eq z hz)

end

/-! ## Loop contract and transfer -/

/-- A finite run of cycle numbers put on a loop. We retain a forward solver
with the same class of initial deviations, now taking these cycle numbers. -/
public structure Loop where
  length : ℕ
  n : ℕ → ℕ
  play : Input → Plant.Path

section
variable (c : Camera) (f : Format) (h : ℝ)
local notation "ε" => f.ε h
local notation "Allowed" => Segment.Small f.j ε
local notation "rig" => c.rig (f.keys h)
local notation "price" => cost f.k ε

/-- Playback along an itinerary satisfies exact wave solves with
adjusted cosmological term updated, data at the initial seam,
germ matching of total fields, and uniform smallness of the
perturbation wave over all cycles. -/
public structure TakePath (n : ℕ → ℕ) (z : Input) (p : Plant.Path) : Prop where
  seam : c.Seamed n p
  solves (i) : (rig).Solves (n i) (p.lam i) (p.w i)
  update (i) : p.lam (i+1) = p.lam i * c.gain (n i) (p.w i)
  data : state (p.w 0) 0 = z.data
  lam : p.lam 0 = z.lam
  small (i) : ∀ x ∈ slab c.J, jnorm (f.j-3) (p.w i) x ≤ ε ^ 8

/-- Playback with cyclic itinerary, for the same small inputs as
for the solver on absolute segments. Lipschitz for fixed slot; exponential
echo in sup norm comparing up to extra loops. -/
public structure Tracks [Target] (l : Loop) : Prop extends Segment.OnAir c f h 1 where
  length : 0 < l.length
  repeat_n (i m : ℕ) : l.n (i + l.length*m) = l.n i
  path {z} : Allowed z → TakePath c f h l.n z (l.play z)
  lip {y z} : Allowed y → Allowed z → ∀ i, ∀ x ∈ slab c.J,
    jnorm (f.k-3) ((l.play y).w i - (l.play z).w i) x ≤ (ε ^ 4)⁻¹ * price y z
  echo {y z} : Allowed y → Allowed z → ∀ m, ∃ C, ∀ i, ∀ x ∈ slab c.J,
    ‖(l.play y).w i x - (l.play z).w (i + l.length*m) x‖ ≤ C * 2⁻¹ ^ (i / l.length)

private structure Pair [Target] (B a b : ℕ) (r : Input → Plant.Path) : Prop where
  on : Segment.OnAir c f h 1
  lines : Lines (rig) f.k ε B a r
  lt : a < b
  dvd : B ∣ b-a
  good : GoodState (rewind c a b)
  small : energy f.j (rewind c a b) ≤ ε ^ 11 / 8

private lemma price_nonneg (y z : Input) : 0 ≤ price y z :=
  (energy_nonneg ..).trans (le_max_left ..)

section
variable (a b : ℕ) (r : Input → Plant.Path)

private def slot (i : ℕ) := a + i % (b-a)

/-- Return, with correction for the background discrepancy. -/
private def transfer (z : Input) : Input :=
  ⟨(seam (r z) b).data + rewind c a b, (r z).lam b⟩

-- Run on each loop; path indexed by absolute cycles.

private def castAt (z : Input) (i : ℕ) := r ((transfer c a b r)^[i / (b-a)] z)

-- Use only the slots a through b-1 on that loop.

private def play (z : Input) : Plant.Path where
  w i := (castAt c a b r z i).w (slot a b i)
  lam i := (castAt c a b r z i).lam (slot a b i)

end

namespace Pair

variable [Target] {c f h} {B a b : ℕ} {r : Input → Plant.Path} {y z : Input}
variable (p : Pair c f h B a b r)
local notation "n" => slot a b
local notation "L" => b-a
local notation "step" => transfer c a b r
local notation "run" => play c a b r
local notation "cast" => castAt c a b r
include p

private lemma length : 0 < L := Nat.sub_pos_of_lt p.lt

private lemma warm (i) : c.Warm i := (p.on.exposed i).warm

private lemma play_start (az : Allowed z) :
    Boarded (rig) ε B a z (r z) := p.lines.start z az

private lemma returns (az : Allowed z) : Allowed (step z) := by
  have w := p.play_start az
  have gb := (w.solves b p.lt.le).regular.state isOpen_Ioo (zeroI p.on.book.toTiming)
  refine ⟨gb.add p.good, (gb.energy_add p.good f.j).trans
    ((add_le_add (w.returns b p.lt p.dvd) p.small).trans_eq ?_), w.lam_small b p.lt.le⟩
  ring

private lemma contract (ay : Allowed y) (az : Allowed z) :
    price (step y) (step z) ≤ price y z / 2 := by
  calc
    _ = price (seam (r y) b) (seam (r z) b) := by
      simp only [cost, transfer, add_sub_add_right_eq_sub]; rfl
    _ ≤ _ := p.lines.contract _ _ ay az b p.lt p.dvd

private lemma iterate (az : Allowed z) (m : ℕ) : Allowed (step^[m] z) := by
  induction m with
  | zero => exact az
  | succ m ih => rw [Function.iterate_succ_apply']; exact p.returns ih

private lemma fade (ay : Allowed y) (az : Allowed z) (m : ℕ) :
    price (step^[m] y) (step^[m] z) ≤ price y z * 2⁻¹ ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ, ← mul_assoc]
    exact (p.contract (p.iterate ay m) (p.iterate az m)).trans
      ((div_le_div_of_nonneg_right ih (by norm_num)).trans_eq (div_eq_mul_inv ..))

private lemma board (az : Allowed z) (i : ℕ) :
    Boarded (rig) ε B a (step^[i/L] z) (cast z i) := p.play_start (p.iterate az _)

omit p [Target] in
private lemma le (i) : a ≤ n i := Nat.le_add_right ..

private lemma solves (az : Allowed z) (i : ℕ) :
    (rig).Solves (n i) ((run z).lam i) ((run z).w i) :=
  (p.board az i).solves _ (le i)

private lemma succ (i : ℕ) :
    (n (i+1) = n i+1 ∧ (i+1)/L = i/L) ∨
    (n (i+1) = a ∧ n i+1 = b ∧ (i+1)/L = i/L+1) := by
  have u := Nat.mod_add_div i L
  have v := Nat.mod_add_div (i+1) L
  unfold slot
  rw [Nat.succ_div] at v ⊢
  by_cases e : L ∣ i+1
  · rw [ite_eq_left e, Nat.mul_succ] at v
    rw [ite_eq_left e]
    have m := Nat.mod_eq_zero_of_dvd e
    have := p.lt
    right; omega
  · rw [ite_eq_right e, add_zero] at v ⊢
    left; omega

section
variable [FinitePropagation]

-- At phase zero of the next slot we agree with the uninterrupted continuation.

private lemma resume (az : Allowed z) (i : ℕ) :
    (run z).lam (i+1) = (cast z i).lam (n i+1) ∧
    ∀ y ∈ disk, c.still (n (i+1)) ((run z).w (i+1)) =ᶠ[𝓝 (tx 0 y)]
      c.still (n i+1) ((cast z i).w (n i+1)) := by
  simp only [play]
  rcases p.succ i with ⟨slot', div⟩ | ⟨open_, close, div⟩
  · simp only [castAt, slot', div]
    exact ⟨trivial, fun _ _ => .rfl⟩
  · rw [open_, close]
    have ob := p.board az (i+1)
    have cb := p.board az i
    rw [div, Function.iterate_succ_apply'] at ob
    have el : (cast z (i+1)).lam a = (cast z i).lam b := ob.lam
    have sol := ob.solves a le_rfl
    rw [el] at sol
    exact ⟨el, fun _ hy => glue p.on.book.toCabinet (p.warm _) (p.warm _)
      sol (cb.solves b p.lt.le) ob.data hy⟩

private lemma seamed (az : Allowed z) : c.Seamed n (run z) := by
  refine ⟨fun i => (p.solves az i).regular, frame_seam _ fun i y hy =>
    ((p.resume az i).2 y hy).trans ?_⟩
  have one : ∀ᶠ z in 𝓝 y, f.χ z = 1 :=
    (disk_open.eventually_mem hy).mono p.on.cutoff.2.2
  filter_upwards [(p.board az i).glue _ (le i) y one] with x e
  change c.U (x + c.zv (n i+1)) + _ = _
  rw [zv_succ, ← add_assoc, e]
  rfl

private lemma path (az : Allowed z) : TakePath c f h n z (run z) := by
  refine ⟨p.seamed az, p.solves az, fun i =>
    (p.resume az i).1.trans ((p.board az i).update _ (le i)), ?_, ?_,
    fun i => (p.board az i).small _ (le i)⟩
  · simpa [play, slot, castAt] using (p.play_start az).data
  · simpa [play, slot, castAt] using (p.play_start az).lam

end

omit p [Target] in
private lemma repeat_n (i m : ℕ) : n (i + L*m) = n i := by
  rw [slot, Nat.add_mul_mod_self_left]; rfl

private lemma lip (ay : Allowed y) (az : Allowed z) (i : ℕ) :
    ∀ x ∈ slab c.J,
      jnorm (f.k-3) ((run y).w i - (run z).w i) x ≤
        (ε ^ 4)⁻¹ * price y z * 2⁻¹ ^ (i/L) := by
  rw [mul_assoc]
  intro x hx
  exact (p.lines.lip _ _ (p.iterate ay (i/L)) (p.iterate az (i/L)) _ (le i) x hx).trans
    (mul_le_mul_of_nonneg_left (p.fade ay az _) (by positivity))

private lemma result [FinitePropagation] :
    ∃ l, Tracks c f h l := by
  refine ⟨⟨L, n, run⟩, p.on, p.length, repeat_n, p.path, ?_, ?_⟩
  · intro y z ay az i x hx
    exact (p.lip ay az i x hx).trans (mul_le_of_le_one_right
      (mul_nonneg (by positivity) (price_nonneg f h _ _)) (pow_le_one₀ (by norm_num) (by norm_num)))
  · intro y z ay az m
    refine ⟨(ε ^ 4)⁻¹ * price y (step^[m] z), fun i x hx => ?_⟩
    have e : (run z).w (i + L*m) = (run (step^[m] z)).w i := by
      simp only [play, repeat_n, castAt, Nat.add_mul_div_left _ _ p.length,
        Function.iterate_add_apply]
    change ‖(run y).w i x - (run z).w (i + L*m) x‖ ≤ _
    rw [e]
    exact (norm_le_jnorm _ ((run y).w i - _) x).trans (p.lip ay (p.iterate az m) i x hx)

end Pair

variable {c f h} [Target]

public theorem replay [FinitePropagation] (on : Segment.OnAir c f h 1) :
    ∃ l, Tracks c f h l := by
  obtain ⟨B, pb, late⟩ := on.lines
  obtain ⟨N, lines⟩ := eventually_atTop.mp late
  have pos : 0 < ε := pow_pos on.tiny.1 _
  obtain ⟨a, b, la, lt, dvd, good, small⟩ :=
    recur on.book.toTiming (fun i => (on.exposed i).warm) on.main B N pb
      (ε ^ 11 / 8) (by positivity)
  obtain ⟨r, lr⟩ := lines a la
  have pair : Pair c f h B a b r := ⟨on, lr, lt, dvd, good, small⟩
  exact pair.result

/-! ## Continuity in starting data -/

omit [Target] in
private lemma energy_cell {d : State Z} (g : GoodState d) {k : ℕ} {r : ℝ}
    (h : ∀ x ∈ Interior.cell, jnorm k (both d) x ≤ r / 2) :
    energy k d ≤ r := by
  have reg : Interior.Reg (both d) := g.fst.prodMk g.snd
  have bound (y) : max (jnorm k d.1 y) (jnorm k d.2 y) ≤ r / 2 := by
    refine (jnorm_prod (reg.smooth.contDiffAt.of_le (finite k))).symm.trans_le ?_
    rw [← reg.per_jnorm.reduce y]
    exact h _ (norm_reduce_le _)
  exact (add_le_add (spNorm_le_bound fun y => (max_le_iff.mp (bound y)).1)
    (spNorm_le_bound fun y =>
      (jnorm_mono (Nat.sub_le ..)).trans (max_le_iff.mp (bound y)).2)).trans_eq (add_halves r)

namespace Tracks
variable {l : Loop} (t : Tracks c f h l)
include t

public lemma warm (i : ℕ) : c.Warm i := (t.exposed i).warm

private lemma data_bound {z} (a : Allowed z) (y) :
    ContDiffAt ℝ ∞ (both z.data) y ∧ jnorm (f.k+1) (both z.data) y ≤ ε ^ 8 := by
  have p := t.path a
  rw [← p.data]
  have r := snapshot (y := y)
    ((p.seam.reg 0).cdAt isOpen_Ioo (zeroI t.book.toTiming)) (f.k+1)
  exact ⟨r.1, r.2.trans ((jnorm_mono (by have := t.orders; omega)).trans
    (p.small 0 _ (zeroJ t.book.toTiming)))⟩

variable {ι : Type} {F : Filter ι} {z : ι → Input} {y : Input}
    (az : ∀ i, Segment.Small f.j (f.ε h) (z i)) (ay : Segment.Small f.j (f.ε h) y)
    (data : Tendsto (fun i => (z i).data) F (𝓝 y.data))
    (lam : Tendsto (fun i => (z i).lam) F (𝓝 y.lam))
include az ay data lam

private lemma price_tends : Tendsto (fun i => price (z i) y) F (𝓝 0) := by
  rcases F.eq_or_neBot with rfl|ne
  · exact tendsto_bot
  have td : TendsCOn f.k F (fun i => both (z i).data) (both y.data) Interior.cell := by
    intro x _
    refine TendsCAt.ascoli_of_pointwise (B := ε ^ 8) (.of_forall fun ix => ?_)
      (.of_forall fun y => (tendsto_pi_nhds.mp data.fst_nhds y).prodMk_nhds
        (tendsto_pi_nhds.mp data.snd_nhds y))
    have b := t.data_bound (z := z ix.1) (az ix.1) ix.2
    exact ⟨b.1.of_le (by exact_mod_cast finite (f.k+1)), b.2⟩
  have en : Tendsto (fun i => energy f.k ((z i).data - y.data)) F (𝓝 0) := by
    refine tendsto_order.mpr ⟨fun _ h => .of_forall fun _ => h.trans_le (energy_nonneg ..), ?_⟩
    intro r hr
    filter_upwards [compact_uniform td compact_cell (half_pos (half_pos hr))] with i hi
    exact (energy_cell ((az i).good.sub ay.good) hi).trans_lt (half_lt_self hr)
  unfold cost
  simpa only [sub_self, abs_zero, mul_zero, max_self] using
    en.max ((lam.sub_const y.lam).abs.const_mul (ε ^ 8)⁻¹)

/-- Fixed-camera continuity. Pointwise convergence of inputs suffices since
we have high control and measure contraction at a lower order. -/
public lemma play_tends (k : ℕ) : TendsCOn ord F
    (fun i => (l.play (z i)).w k) ((l.play y).w k) (slab (interior c.J)) := by
  intro x hx
  have near : ∀ᶠ ix in F ×ˢ 𝓝 x, ix.2 ∈ slab c.J :=
    (tendsto_snd.eventually ((isOpen_slab isOpen_interior).eventually_mem hx)).mono
      fun _ h => slab_mono interior_subset h
  have cd {u} (a : Allowed u) {x} (hx : x ∈ slab c.J) :=
    (((t.path a).seam.reg k).cdAt isOpen_Ioo (t.book.sub hx)).of_le (finite ord)
  have p := (t.price_tends az ay data lam).const_mul (ε ^ 4)⁻¹
  rw [mul_zero] at p
  refine .of_tendsto_jnorm_sub (cd ay (slab_mono interior_subset hx))
    (near.mono fun ix hi => cd (az ix.1) hi)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (p.comp tendsto_fst)
      (.of_forall fun _ => jnorm_nonneg ..) (near.mono fun ix hi => ?_))
  exact (jnorm_mono (by have := t.orders; omega)).trans (t.lip (az ix.1) ay k _ hi)

end Tracks
end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Replay
