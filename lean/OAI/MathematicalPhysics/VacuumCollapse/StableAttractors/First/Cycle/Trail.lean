module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.CycleTrail
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Stitch
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CycleSecant
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CycleFrameScale
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Pair
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Transport
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Scales
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.Eff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.ParadeAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.GasLocal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic

/-!
# Slow cyclic composition

Proves `Trail.slow`. From trails of stationary solutions,
build continuous families of exact long-period solutions with the
prescribed frozen limits. V C8.

* Splice by log radius, linear smoothing in overlapping shells
  (`Stitch`). `Trail` provided samples changing by o(n⁻¹ᐟ²) over adjacent
  octaves at period n.
* Locality of the enlarged PDE system (`Frame.err`) and secant calculus
  thus make each local residual o(n⁻¹ᐟ²), enough for global ℓ² smallness.
  Verify `Solve.Cyclic`.
* Use `Solve.cycle` and choose a small correction, maintaining
  `Cyclic` at lower regularity. Verify exact brightness matching and
  geometry freezing hypotheses.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Trail

set_option autoImplicit false

open Solve Red Filter Topology
open Gear (Freeze scale)
open scoped Accelerate FastAdditive FastGear

variable {N : ℕ} (p : Trail N) {n : ℋ ℕ} {u : ℋ (X 4)} {j : ℋ ℤ}

/-! ## Splice -/

/-- Regularity requested in `Cyclic` at level N. -/
private def window (N : ℕ) := 10*N + 50000

private theorem window_cast : (window N : ℝ) = 10*N+50000 := by simp [window]

private theorem margin : 4 + (window N : ℝ) < fee N := by
  unfold window fee; push_cast; linarith

private def splice (k : ℕ) (v : X 4) : Frame := sew (p.atom k v)

private theorem period {k : ℕ} (hk : 0 < k) (v : X 4) : Gear.Periodic k (p.splice k v) := by
  rw [Gear.Periodic, splice, ← zpow_natCast, sew_patch]
  exact congrArg sew (funext fun i => by rw [add_comm, atom_period p hk])

private theorem regs {k : ℕ} (hk : 0 < k) (v : X 4) :
    Gear.Has k (10*N+50000) (p.splice k v) ∧ (p.splice k v).Allowed false lip := by
  rw [← window_cast]
  have c := (sew_cv (a := p.atom k v) (u := p.atom k v) margin (fun _ => tendsto_const_nhds)).reg₀
  exact ⟨c.has (p.period hk v), sew_allowed _⟩

section Splice
variable (hn : Large n)
include hn

private theorem splice_cont :
    Ev (Gear.ContinuousOn n (10*N+50000) (p.splice n) cube) := by
  evt [p.atom_cont hn] with c
  intro x hx
  refine tendsto_of_follows fun y hy => ?_
  have h := (tendsto_nhdsWithin_iff.mp hy).1
  exact (sew_cv margin (fun i => (c x hx i).tendsto.comp h)).norm_cv window_cast.ge _

/-- Patch limit whenever the clock label freezes. -/
private theorem patch_cv {z} (hz : z ∈ panel) (c : Cv (label n u j) z) :
    Freeze (window N) (scale (2^j) (p.splice n u)) (p.f z) := by
  simp only [splice, sew_patch, f]
  rw [← sew_const]
  refine sew_cv margin fun i => p.atom_cv hn hz ?_
  simpa using (label_shift (u := u) (j := j) hn i).add c

/-- On each patch, the splice differs from a stationary solution up to o(n⁻¹ᐟ²). -/
private theorem gap (hu : Ev (u ∈ cube)) :
    Freeze (window N) (Real.sqrt n •
      (scale (2^j) (p.splice n u) - (p.atom n u j).frame)) 0 := by
  simp only [splice, sew_patch, sew_sub]
  have e : sew (fun _ => (0 : Canvas (fee N))) = 0 := sew_const _
  rw [← e]
  exact sew_cv margin (p.atom_step hn hu)

/-- Common transport-room check for the splice and its correction. -/
private theorem room_patch (hu : Ev (u ∈ cube))
    {x : ℋ Frame} (hx : Ev (Gear.Has n 21 x ∧ x.Allowed false lip))
    (hf : ∀ j : ℋ ℤ, ∀ z ∈ panel, Cv (label n u j) z →
      Freeze 21 (scale (2^j) x) (p.f z)) :
    Roomy 20 n x.g := by
  refine Roomy.of_strip le_rfl (posN hn) (hx.mono ?_) (hx.mono fun h => h.2.1.1) ?_
  · intro _ h
    exact h.1.fst.fst.lower (by norm_num)
  intro j
  obtain ⟨z, hz, c⟩ := label_limit n hu j
  have a := p.usable _ hz
  exact ⟨_, (a.has 1).fst.fst.lower (by push_cast; linarith), a.temporal,
    gentle_lower a.gentle (by omega),
    (hf j z hz c).metric.stripLim (m := 21) (by norm_num)⟩

omit hn in
private theorem lo : (21 : ℕ∞) ≤ window N := by
  exact_mod_cast (by unfold window; omega : 21 ≤ window N)

private theorem temporal (hu : Ev (u ∈ cube)) :
    Ev (Temp (p.splice n u).g) := by
  have hx : Ev (Gear.Has n 21 (p.splice n u) ∧ (p.splice n u).Allowed false lip) := by
    evt [posN hn] with k
    exact ⟨(p.regs k u).1.lower (by linarith), (p.regs k u).2⟩
  obtain ⟨K, hr⟩ := p.room_patch hn hu hx fun _ _ hz c => (p.patch_cv hn hz c).lower lo
  exact hr.mono fun h => h.temp

/-- Consequently the residual is o(n⁻¹ᐟ²) locally as well. -/
private theorem residual (hu : Ev (u ∈ cube)) (j : ℋ ℤ) :
    Freeze ((N+4000 : ℕ) : ℕ∞) (scale (2^j) (Real.sqrt n • (p.splice n u).err)) 0 := by
  obtain ⟨z, hz, c⟩ := label_limit n hu j
  let a : ℋ Frame := (p.atom n u j).frame
  let w : ℋ Frame := scale (2^j) (p.splice n u)
  let t : ℋ ℝ := (Real.sqrt n)⁻¹
  have le : ((N+4000 : ℕ) : ℕ∞)+2 ≤ window N := by
    exact_mod_cast (by unfold window; omega : N+4000+2 ≤ window N)
  have ha : Freeze (window N) a (p.f z) :=
    Canvas.freeze (p.atom_cv hn hz c) margin
  have hw : Freeze (window N) (t⁻¹ • (w-a)) 0 := by
    simpa only [t, w, a, inv_inv] using p.gap (j := j) hn hu
  have ct : Cv t 0 := (sqrt_up hn).inv_tendsto_atTop
  have nz : Ev (t ≠ 0) := by evt [posN hn] with h; unfold t; positivity
  have ue : Ev (Usable N a) := p.atom_usable hn hz c
  have temp : Ev (Temp w.g) := by
    evt [p.temporal hn hu] with h
    exact fun x hx => h _ (smul_ne_zero (by positivity : ((2:ℝ)^j) ≠ 0) hx)
  -- The secant direction tends to zero; the reference frame `a`
  -- solves the equations. Thus, by scale covariance:
  refine (secant_minor (ha.lower le) (hw.lower le) ct nz (p.usable _ hz).temporal
    (ue.mono fun h => h.temporal) temp).congr ?_
  evt [ue]
  rw [ue.solved, sub_zero]
  unfold w t
  rw [Frame.err_scale (by positivity), inv_inv, Gear.scale_smul]

/-- Periodic square sum of n terms: o(n⁻¹ᐟ²) locally suffices. -/
private theorem square_sum {F : Type} [Gear F] [AddCommGroup F] [Module ℝ F] [Gear.Lawful F]
    {e : ℋ F} {m : ℕ} (per : Ev (Gear.Periodic n e))
    (cv : ∀ j : ℋ ℤ, Freeze m (scale (2^j) (Real.sqrt n • e)) 0) :
    Gear.o n m e 1 := by
  have tiny : Gear.Uo n m (Real.sqrt n • e) 1 := by
    apply Gear.tiny_of_strip
    · evt [(cv 0).reg, per] with r p
      rw [zpow_zero, Gear.scale_one] at r
      exact r.has (p.smul _)
    · intro j
      simpa only [Gear.strip_patch, zero_add, Gear.strip_zero] using
        (cv j).strip_cv le_rfl 0
  refine ((tiny.globalize.smul (Real.sqrt n)⁻¹).congr ?_).rcongr ?_
  · evt [posN hn] with h; rw [inv_smul_smul₀ (by positivity)]
  · evt [posN hn] with h
    rw [abs_of_pos (by positivity), mul_one, inv_mul_cancel₀ (by positivity)]

/-- The splice is now ready for exact correction. -/
private theorem cyclic : Cyclic N n cube (p.splice n) := by
  refine ⟨(posN hn).mono fun k v _ => p.regs k v, p.splice_cont hn, ?_,
    panel, p.f, label n, ?_⟩
  · intro u hu
    rw [← Nat.cast_ofNat (R := ℝ) (n := 4000), ← Nat.cast_add]
    refine square_sum hn ?_ (p.residual hn hu)
    evt [posN hn] with k
    rw [Gear.Periodic, ← Frame.err_scale (by positivity), p.period k]
  have l : 10*(N:ℝ)+50000 ≤ fee N := by unfold fee; push_cast; linarith
  refine ⟨panel_compact, p.usable, p.continuousOn.lower (fun _ _ => Canvas.has _) l,
    (posN hn).mono fun k v hv i => ⟨label_mem _ hv _, label_period k v i⟩,
    Ev.all (fun _ => (continuous_id.prodMk continuous_const).continuousOn),
    fun _ _ _ => label_shift hn 1,
    fun _ _ _ _ hz c => (p.patch_cv hn hz c).stripLim window_cast.ge⟩

end Splice

/-! ## Best correction -/
/-- Select along all sequences of long periods once possible
at any prescribed fixed accuracy. -/
private theorem select {Y : Type} [Nonempty Y] (P : ℕ → ℝ → Y → Prop)
    (mono : ∀ n r s y, r ≤ s → P n r y → P n s y)
    (can : ∀ n : ℋ ℕ, Large n → ∀ ε : ℝ, 0 < ε → Ev (∃ y, P n ε y)) :
    ∃ y : ℕ → Y, ∀ n : ℋ ℕ, Large n → ∀ ε : ℝ, 0 < ε → Ev (P n ε (y n)) := by
  have pick (n : ℕ) (δ : ℝ) (hd : 0 < δ) :
      ∃ y, ∀ r, 0 ≤ r → (∃ z, P n r z) → P n (r+δ) y := by
    let S := {r | 0 ≤ r ∧ ∃ z, P n r z}
    by_cases h : S.Nonempty
    · obtain ⟨s, ⟨_, y, hp⟩, hs⟩ := exists_lt_of_csInf_lt h (lt_add_of_pos_right (sInf S) hd)
      exact ⟨y, fun r hr e => mono _ _ _ _
        (hs.le.trans (by gcongr; exact csInf_le ⟨0, fun _ h => h.1⟩ ⟨hr, e⟩)) hp⟩
    · exact ⟨Classical.ofNonempty, fun r hr e => (h ⟨r, hr, e⟩).elim⟩
  choose y hy using fun n => pick n (1/(n+1)) (by positivity)
  refine ⟨y, fun n hn ε h => ?_⟩
  have c : Cv (1/((n:ℝ)+1)) 0 :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hn
  evt [can n hn (ε/2) (half_pos h), c.eventually (gt_mem_nhds (half_pos h))] with a b
  exact mono _ _ _ _ (by linarith) (hy _ _ (half_pos h).le a)

private structure Follows (p : Trail N) (n : ℋ ℕ) (y : ℋ (X 4 → Frame)) : Prop where
  long : Large n
  closed : Ev (Closed N n cube y)
  small (u : ℋ (X 4)) : Ev (u ∈ cube) →
    Gear.o n (N+100) (y u - p.splice n u) 1

/-- Solve and select near-best corrections in uniform norm over the cube,
getting one cycle family per period (not depending on the limiting process). -/
private theorem correct (hN : 10000 ≤ N) :
    ∃ y : ℕ → X 4 → Frame, ∀ n : ℋ ℕ, Large n → p.Follows n (y n) := by
  let P (n : ℕ) (ε : ℝ) (y : X 4 → Frame) :=
    Closed N n cube y ∧ ∀ u ∈ cube, Gear.Bd n (N+100) (y u - p.splice n u) ε
  have h (n : ℋ ℕ) (hn : Large n) (ε : ℝ) (he : 0 < ε) : Ev (∃ y, P n ε y) := by
    obtain ⟨y, a, b⟩ := Solve.cycle N hN n (fun i => hn.eventually (eventually_gt_atTop i)) cube _
      (p.cyclic hn)
    refine Ev.exists_iff.mpr ⟨y, Ev.and_iff.mpr ⟨a, Ev.forall_imp.mpr fun u hu => ?_⟩⟩
    simpa only [mul_one] using! b u hu ε he
  obtain ⟨y, hy⟩ := select P (fun _ _ _ _ l a => ⟨a.1, fun _ hu => (a.2 _ hu).mono l⟩) h
  refine ⟨y, fun n hn => ⟨hn, (hy n hn 1 zero_lt_one).mono fun a => a.1, ?_⟩⟩
  intro u hu ε he
  evt [hy n hn ε he, hu] with a hu
  rw [mul_one]; exact a.2 _ hu

namespace Follows

variable {p} {y : ℋ (X 4 → Frame)} (q : Follows p n y)
include q

/-- The correction maintains the patch limits. -/
private theorem ice (hu : Ev (u ∈ cube)) {z} (hz : z ∈ panel) (c : Cv (label n u j) z) :
    Freeze 21 (scale (2^j) (y u)) (p.f z) := by
  let r : ℋ Frame := scale (2^j) (y u - p.splice n u)
  have a : Gear.o n (N+100) r 1 := (q.small u hu).patch j
  have b : Gear.Uo n (N+100) (r-0) 1 := by simpa using a.uloc (posN q.long)
  have e := b.stripLim.freeze (m := 21) a.has (Gear.has_zero (k := 1)) (by push_cast; linarith)
  simpa only [r, Gear.scale_sub, sub_add_cancel, zero_add, Nat.cast_ofNat] using
    e.add ((p.patch_cv q.long hz c).lower lo)

/-!
## Exact matching of brightness

Our final macro family will be of cells (frames without brightness),
so check that the brightness in the exact solution is recovered by the
canonical transport recipe. Then we can extract cells and reassemble.
-/
private theorem closed_at (hu : Ev (u ∈ cube)) :
    Ev (Gear.Has n (N+100) (y u) ∧ (y u).Allowed false lip ∧ (y u).err = 0) := by
  evt [q.closed, hu] with a hu
  exact a.1 _ hu

omit q in
private theorem unpacked {x : Frame} {k : ℕ} {K : ℝ} (hk : 0 < k)
    (room : Room 20 k x.g K) (hx : Gear.Has k 6 x) (he : x.err = 0) :
    x.cell.frame = x := by
  have ht : tr x.g x.b = 0 := congrArg (fun e => e.2.2.2.1) he
  have hp : pack (initial x.b - x.β * x.β) = 0 := congrArg (fun e => e.2.2.2.2) he
  have hb := br_gas hk hx.snd
  have hl := (launch_gas hk hx.fst.snd.fst).rep
  rw [pack_launch_sub, sub_eq_zero] at hp
  have hi : initial x.b = fun y p => x.β y p ^ 2 := by
    have := hb.rep.initial.ext (hl.mul hl) hp
    simpa only [sq] using! this
  refine Prod.ext rfl ?_
  have := room.solve_unique le_rfl hb
  rw [hi, ht] at this
  exact this

private theorem frame_cube (hu : Ev (u ∈ cube)) : Ev ((y u).cell.frame = y u) := by
  have h := q.closed_at hu
  obtain ⟨K, m⟩ := p.room_patch q.long hu
    (h.mono fun a => ⟨a.1.lower (by linarith), a.2.1⟩) (fun _ _ => q.ice hu)
  evt [h, m, posN q.long] with a m hk
  exact unpacked hk m (a.1.lower (by linarith)) a.2.2

omit q in
private theorem closed_change {k : ℕ} {x y : X 4 → Frame} (h : Closed N k cube x)
    (e : ∀ u ∈ cube, y u = x u) :
    Closed N k cube y :=
  ⟨fun u hu => by rw [e u hu]; exact h.1 _ hu,
   fun u hu => (h.2 _ hu).congr' (by
     filter_upwards [self_mem_nhdsWithin] with v hv
     rw [e u hu, e v hv])⟩

private theorem reframe : Follows p n (fun u => (y u).cell.frame) where
  long := q.long
  closed := by
    have e : Ev (∀ u ∈ cube, (y u).cell.frame = y u) :=
      Ev.forall_imp.mpr fun _ => q.frame_cube
    evt [q.closed, e] with a e
    exact closed_change a e
  small u hu := (q.small u hu).congr (by evt [q.frame_cube hu] with h; rw [h])

/-! ## From patch limits to geometry -/

open Cyl

omit q

private theorem nearest (t : ℋ ℝ) : ∃ (j : ℋ ℤ) (d : ℝ), Cv (tick j - t) d := by
  obtain ⟨j, hj⟩ := Ev.exists_iff.mp (Ev.all (existsUnique_sub_zsmul_mem_Ico beat_pos (-t) 0).exists)
  have h : Ev (tick j - t ∈ Set.Icc 0 beat) := by
    evt [hj]
    rw [zero_add, zsmul_eq_mul, sub_eq_add_neg, add_comm] at hj
    rw [tick, neg_mul, sub_eq_add_neg]
    exact ⟨hj.1, hj.2.le⟩
  obtain ⟨_, _, c⟩ := exists_cv_mem isCompact_Icc h
  exact ⟨_, _, c⟩

include q

/-- Pass from octave scales to arbitrary centers: pick an octave within bounded
time of the center. The extra dilation disappears by stationarity. -/
private theorem freeze_hand (hu : Ev (u ∈ cube)) {u₀ : X 4} (cu : Cv u u₀)
    (t : ℋ ℝ) :
    (u₀, frozen n t) ∈ panel ∧
      Freeze 21 (scale (Real.exp (-t)) (y u)) (p.f (u₀, frozen n t)) := by
  have hz : (u₀, frozen n t) ∈ panel := ⟨cu.mem_closed cube_compact.isClosed hu, frozen_mem ..⟩
  obtain ⟨j, d, h⟩ := nearest t
  have hv : Cv (label n u j) (u₀, frozen n t) :=
    cu.prodMk_nhds (hand_still (hand_cv n t) (h.div_atTop (duration_up q.long)))
  have fr := (q.ice hu hz hv).rescale h.rexp (Real.exp_pos _)
  rw [(p.usable _ hz).css _ (Real.exp_pos _)] at fr
  refine ⟨hz, fr.congr ?_⟩
  evt []
  have a : (2:ℝ)^j = Real.exp (-tick j) := by
    rw [tick, neg_mul, neg_neg, ← Real.log_zpow, Real.exp_log (by positivity)]
  rw [Gear.scale_scale, a, ← Real.exp_add, sub_eq_add_neg, neg_add_cancel_left]

private theorem aboard (hg : ∀ z ∈ panel, Good 20 (toPair (p.f z).g))
    {d : ℕ} (hd : d ≤ N) (le : 10*d^4 + 50000 ≤ N) :
    Aboard d p.f n (fun u => (y u).cell) where
  cyclic := (p.cyclic q.long).of_close (posN q.long) le q.reframe.closed q.reframe.small
  closed := q.reframe.closed.mono fun h => h.lower (by omega)
  good := by
    refine Ev.forall_imp.mpr fun u hu => ?_
    have h := q.closed_at hu
    apply goodFrost
    · evt [h]
      have l : 4 + (d : ℝ) < N + 100 := by
        exact_mod_cast (by omega : 4+d < N+100)
      exact (h.1.c l).fst.fst.2
    · evt [h]; exact h.2.1.1.1
    · intro t
      obtain ⟨_, _, cu⟩ := exists_cv_mem cube_compact hu
      obtain ⟨hz, f⟩ := q.freeze_hand hu cu t
      exact ⟨_, (f.metric.lower bot_le).frost, (hg _ hz).of_le bot_le⟩
  melt := by
    intro u u₀ hu cu t
    obtain ⟨hz, f⟩ := q.reframe.freeze_hand hu cu t
    have low := (f.metric.lower (by decide : (10 : ℕ∞) ≤ 21)).frost
    refine ⟨⟨hg _ hz, ?_, ?_⟩, ?_⟩
    · intro b b₀ x x₀ ht hx ev
      exact cmpScaled (L := t) low .inner (t := b) (by simpa [Side.sign] using ht) hx ev
    · intro b b₀ x x₀ ht hx ev
      exact cmpScaled (L := t) low .outer (t := b) (by simpa [Side.sign] using ht) hx ev
    · intro x x₀ cx hx r hr
      exact (f.bright.br x₀ r hx (ne_zero_of_mem_shell hr) x r cx tendsto_const_nhds).val

end Follows

/-- A trail yields exact long-period families, freezing to that trail. -/
public theorem slow {d : ℕ} (p : Trail (tickets d))
    (hg : ∀ z ∈ panel, Cyl.Good 20 (toPair (p.f z).g)) :
    ∃ w : ℕ → X 4 → Cell, ∀ n : ℋ ℕ, Large n → Aboard d p.f n (w n) := by
  obtain ⟨y, hy⟩ := p.correct (by unfold tickets fee; omega)
  refine ⟨fun n u => (y n u).cell, fun n hn =>
    (hy n hn).aboard hg ?_ ?_⟩ <;> unfold tickets fee <;> omega

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Trail
