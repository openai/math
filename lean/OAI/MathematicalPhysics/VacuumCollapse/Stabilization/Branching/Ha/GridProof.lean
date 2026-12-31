module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabWorkshopGlueAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabWorkshopStateAPI
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Sensor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.GridProof

open scoped Names

open_stabilization_methods

/-!
# Evolution on a grid

Proof of GridAPI.

Also:
* `stitch`: glue period solutions with matching phase, solving the equation
  on the whole time line.
* `threads`: sum iterates for an inhomogeneous recursion with geometrically
  decaying products.

This style of gluing allows us to use period slab estimates alone, then do
the inversion argument on discrete phase spaces.
-/

set_option autoImplicit false

noncomputable section

section
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Ha

open Set Branching.Micro SmoothBranching.Micro Branching.Ground SmoothBranching.Ground Topology Filter
open scoped Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable {I : Type} [Fintype I] {l : Machine I} {c : Shop}
  {P s α C : ℝ} {i j k : ℤ}

/-! ## Geometry of seams -/

@[expose] public section

def edge (P : ℝ) (i : ℤ) : ℝ := i * P
abbrev slit (P : ℝ) (i : ℤ) := Icc (edge P i) (edge P (i + 1))

theorem edge_next : edge P (i + 1) = edge P i + P := by simp [edge, add_mul]

theorem length : edge P (i + 1) - edge P i = P := by rw [edge_next, add_sub_cancel_left]

theorem edges (hp : 0 < P) : StrictMono (edge P) :=
  fun _ _ h => mul_lt_mul_of_pos_right (by exact_mod_cast h) hp

theorem apart (hp : 0 < P) (i : ℤ) : edge P i < edge P (i + 1) := edges hp (lt_add_one _)

theorem left (hp : 0 < P) (i : ℤ) : edge P i ∈ slit P i :=
  left_mem_Icc.mpr (apart hp i).le

theorem right (hp : 0 < P) (i : ℤ) : edge P (i + 1) ∈ slit P i :=
  right_mem_Icc.mpr (apart hp i).le

theorem inside {t : ℝ} (hp : 0 < P) :
    slabNo P t = i ↔ edge P i ≤ t ∧ t < edge P (i + 1) := by
  rw [slabNo_eq_iff hp, edge_next]; rfl

theorem under (hp : 0 < P) (t : ℝ) : t ∈ slit P (slabNo P t) :=
  let ⟨hl, hr⟩ := (inside hp (t := t)).mp rfl; ⟨hl, hr.le⟩

theorem slab_edge (hp : 0 < P) (i : ℤ) : slabNo P (edge P i) = i :=
  (inside hp).mpr ⟨le_rfl, apart hp i⟩

theorem cover (hp : 0 < P) (hij : i < j) {t : ℝ} (ht : t ∈ Icc (edge P i) (edge P j)) :
    ∃ k ∈ Ico i j, t ∈ slit P k := by
  rcases ht.2.eq_or_lt with he|hr
  · subst t
    exact ⟨j - 1, ⟨by omega, by omega⟩, by simpa using right hp (j - 1)⟩
  · obtain ⟨hl, hg⟩ := (inside hp (t := t)).mp rfl
    have he := (edges hp).lt_iff_lt.mp (ht.1.trans_lt hg)
    exact ⟨_, ⟨by omega, (edges hp).lt_iff_lt.mp (hl.trans_lt hr)⟩, under hp t⟩

theorem double (hp : 0 < P) (t : ℝ) :
    ∃ i : ℤ, t ∈ Ioo (edge P i) (edge P (i + 1 + 1)) := by
  obtain ⟨hl, hr⟩ := (inside hp (t := t)).mp rfl
  exact ⟨slabNo P t - 1, ((edges hp) (sub_one_lt _)).trans_le hl, by simpa⟩

def sew {X : Type*} (P : ℝ) (v : ℤ → ℝ → X) (t : ℝ) : X :=
  v (slabNo P t) t

theorem sew_on {X : Type*} {v : ℤ → ℝ → X} (hp : 0 < P)
    (hm : ∀ i, v i (edge P (i + 1)) = v (i + 1) (edge P (i + 1))) (i : ℤ) :
    EqOn (sew P v) (v i) (slit P i) := by
  intro t ht
  unfold sew
  rcases ht.2.eq_or_lt with rfl|hr
  · rw [slab_edge hp, hm]
  · rw [(inside hp).mpr ⟨ht.1, hr⟩]

/-! ## Stitching -/

section

variable [RunAPI] {r : ℝ} {v : ℤ → Ground (I → ℝ)} {f : Ground (I → ℝ)}

/-- Pieces with matching phase stitch into a genuine global solution (not
necessarily bounded). At each seam solve on the surrounding double period,
ensuring compatibility even for the highest order derivatives. -/
theorem stitch_local (hl : l.Ready c r univ) (hp : 0 < P) (ha : l.Aligned P)
    (hf : ∀ a b, a < b → (c.force 20 (Icc a b)).mem f)
    (hv : ∀ i, l.Sol c 20 (slit P i) f (v i))
    (hm : ∀ i, (v i).pair (edge P (i + 1)) = (v (i + 1)).pair (edge P (i + 1))) :
    let u : Ground (I → ℝ) := sew P v
    u.Class 2 univ ∧ c.FitsOn univ u ∧ l.Eqn c univ f u ∧
      ∀ i, EqOn u.pair (v i).pair (slit P i) := by
  intro u
  have he (i) : EqOn u (v i) (slit P i) :=
    sew_on hp (fun j => congrArg Prod.fst (hm j)) i
  have hu : u.Class 2 univ := by
    intro t _ x
    obtain ⟨i, ht⟩ := double hp t
    obtain ⟨w, hw, hw₁, hw₂⟩ :=
      (hl.can20.mono (subset_univ _)).glue le_rfl (apart hp i) (apart hp _)
        (ha.int_mul _) (ha.int_mul _)
        (hf _ _ ((apart hp i).trans (apart hp _))) (hv _) (hv _) (hm i)
    refine (hw.smooth t (Ioo_subset_Icc_self ht) x).congr_of_eventuallyEq ?_
    have htend : Tendsto (fun z => z 0) (𝓝 (tx t x)) (𝓝 t) :=
      (continuous_apply _).tendsto _
    filter_upwards [htend (Icc_mem_nhds ht.1 ht.2)] with z hz
    apply congrFun _ (sp z)
    rcases le_total (z 0) (edge P (i + 1)) with h|h
    · exact ((he _).trans hw₁.symm) ⟨hz.1, h⟩
    · exact ((he _).trans hw₂.symm) ⟨h, hz.2⟩
  have hg (i) : EqOn u.pair (v i).pair (slit P i) :=
    fun _ => ((hu.mono (subset_univ _)).of_le (by decide)).pair_congr (hv i).class_one
      (Span.Icc (apart hp i)) (he i)
  refine ⟨hu, ?_, ?_, hg⟩
  · intro t _
    change c.Fits t (u.pair t).1 ∧ c.Fits t (u.pair t).2
    rw [hg _ (under hp t)]
    exact (hv _).fits t (under hp t)
  · intro t _
    let i := slabNo P t
    have hc : u.Class 2 (slit P i) := hu.mono (subset_univ _)
    rw [(hl.mono (subset_univ _)).op_congr (Delay.window_Icc (ha.int_mul i)) hc
      (hv i).smooth (hc.j2_congr (hv i).smooth (Span.Icc (apart hp i)) (he i))
      (under hp t)]
    exact (hv i).eqn t (under hp t)

theorem stitch (hl : l.Ready c r univ) (hp : 0 < P) (ha : l.Aligned P)
    (hf : (c.force 20 univ).mem f)
    (hv : ∀ i, l.Sol c 20 (slit P i) f (v i))
    (hm : ∀ i, (v i).pair (edge P (i + 1)) = (v (i + 1)).pair (edge P (i + 1))) :
    ∃ u : Ground (I → ℝ), u.Class 2 univ ∧ c.FitsOn univ u ∧ l.Eqn c univ f u ∧
      ∀ i, EqOn u.pair (v i).pair (slit P i) :=
  ⟨sew P v, stitch_local hl hp ha (fun _ _ _ => Shop.force_mem_mono hf (subset_univ _)) hv hm⟩

theorem stitch_sol (hl : l.Ready c r univ) (hp : 0 < P) (ha : l.Aligned P)
    (hf : (c.force 20 univ).mem f)
    (hv : ∀ i, l.Sol c 20 (slit P i) f (v i))
    (hm : ∀ i, (v i).pair (edge P (i + 1)) = (v (i + 1)).pair (edge P (i + 1)))
    {A : ℝ} (hb : ∀ i, Wave s (slit P i) (v i) A) :
    ∃ u, l.Sol c s univ f u ∧ ∀ i, EqOn u.pair (v i).pair (slit P i) := by
  obtain ⟨u, hu, hfit, heq, hg⟩ := stitch hl hp ha hf hv hm
  refine ⟨_, ⟨⟨A, (hb 0).nonneg, hu.of_le (by decide), ?_⟩, hfit, hu, heq⟩, hg⟩
  intro t _
  rw [hg _ (under hp t)]; exact (hb _).pair _ (under hp t)

end

/-! ## Summing -/

section
variable {E : Type} [AddCommGroup E] [Module ℝ E] {A r : ℝ}

theorem sum_geo {p : Gauge E} (hp : p.Valid) (hc : p.Complete)
    {w : ℕ → E} (hr : 0 ≤ r) (hr' : r < 1)
    (hb : ∀ n, p (w n) (A * r ^ n)) :
    ∃ x, p x (A / (1 - r)) ∧
      p.Tendsto (fun N => ∑ n ∈ Finset.range N, w n) atTop x := by
  let := hp.completeSpace hc
  let f : ℕ → hp.Space := fun n => ⟨w n, _, hb n⟩
  have hf : ∀ n, ‖f n‖ ≤ A * r ^ n := fun n => hp.norm_le (hb n)
  have h := (hasSum_geometric_of_lt_one hr hr').mul_left A
  obtain ⟨y, hy⟩ := h.summable.of_norm_bounded hf
  rw [div_eq_mul_inv]
  refine ⟨y.val, hp.mono y.ball (hy.norm_le_of_bounded h hf), ?_⟩
  have he (N : ℕ) : (∑ n ∈ Finset.range N, f n).val = ∑ n ∈ Finset.range N, w n := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Gauge.Valid.Space.val_add, ih]; rfl
  simpa only [he] using hp.tendsto_iff.mp hy.tendsto_sum_nat

/-- Inhomogeneous recursion along ℤ. The term w i n is the effect
at index i of the forcing n steps ago. -/
theorem threads {p : ℤ → Gauge E} (hp : ∀ i, (p i).Valid)
    (hs : ∀ i, (p i).Separated) (hc : ∀ i, (p i).Complete)
    {w : ℤ → ℕ → E} {M : ℤ → E →ₗ[ℝ] E}
    (hr : 0 ≤ r) (hr' : r < 1) (hC : 0 < C)
    (hm : ∀ i ⦃x a⦄, p i x a → p (i + 1) (M i x) (C * a))
    (hb : ∀ i n, p i (w i n) (A * r ^ n))
    (he : ∀ i n, w (i + 1) (n + 1) = M i (w i n)) :
    ∃ x : ℤ → E, (∀ i, p i (x i) (A / (1 - r))) ∧
      ∀ i, x (i + 1) = M i (x i) + w (i + 1) 0 := by
  choose x hx ht using fun i => sum_geo (hp i) (hc i) hr hr' (hb i)
  refine ⟨x, hx, fun i => sub_eq_zero.mp (hs (i + 1) ((hp _).tendsto_unique
    (f := fun N => ∑ n ∈ Finset.range (N + 1), w (i + 1) n) (l := atTop)
    (fun _ h => (tendsto_add_atTop_nat 1).eventually (ht _ _ h)) ?_))⟩
  intro ε hε
  filter_upwards [ht i _ (div_pos hε hC)] with N hN
  rw [Finset.sum_range_succ', add_sub_add_right_eq_sub]
  simpa [he, mul_div_cancel₀ _ hC.ne'] using hm i hN

end

end

/-! ## Turning between seams -/

def turn (l : Machine I) (c : Shop) (P : ℝ) (i j : ℤ) :
    Phase (I → ℝ) →ₗ[ℝ] Phase (I → ℝ) :=
  if i = j then LinearMap.id else l.cycle c (edge P i) (edge P j)

variable {T : Set ℝ} {A : ℝ} {x : Phase (I → ℝ)}

theorem turn_self : turn l c P i i x = x := by simp [turn]

theorem turn_lt (h : i < j) : turn l c P i j = l.cycle c (edge P i) (edge P j) := by
  rw [turn, ite_eq_right h.ne]

section

variable (h : l.Grid c P s T α C)
include h

theorem aligned (i : ℤ) : l.Aligned (edge P i) := h.aligned.int_mul i

theorem price (hT : slit P i ⊆ T) :
    l.Estimate c.erase s (edge P i) (edge P (i + 1)) C := by
  have he : edge P (i + 1) = (i + 1 : ℝ) * P := by simp [edge]
  unfold slit at hT
  rw [he] at hT ⊢
  exact h.price i hT

theorem turn_power (hC : 1 ≤ C) (hT : Icc (edge P i) (edge P j) ⊆ T) (hij : i ≤ j)
    (hx : (c.state 20 (edge P i)).mem x) (hb : Phase.gauge s x A) :
    Phase.gauge s (turn l c P i j x)
      (C * Real.exp (α * (edge P j - edge P i)) * A) := by
  rcases hij.eq_or_lt with rfl|hlt
  · rw [turn_self, sub_self, mul_zero, Real.exp_zero, mul_one]
    exact Phase.gauge_valid.mono hb (le_mul_of_one_le_left (Phase.gauge_valid.nonneg hb) hC)
  · rw [turn_lt hlt]; exact h.power hlt hT hx hb

variable [RunAPI]

theorem turn_mem (hT : Icc (edge P i) (edge P j) ⊆ T) (hij : i ≤ j)
    (hx : (c.state 20 (edge P i)).mem x) :
    (c.state 20 (edge P j)).mem (turn l c P i j x) := by
  rcases hij.eq_or_lt with rfl|hlt
  · rwa [turn_self]
  · rw [turn_lt hlt]
    exact (h.can.ready.mono hT).cycle_mem (edges h.period hlt) (aligned h i) hx

theorem split (hT : Icc (edge P i) (edge P k) ⊆ T) (hij : i ≤ j) (hjk : j ≤ k)
    (hx : (c.state 20 (edge P i)).mem x) :
    turn l c P i k x = turn l c P j k (turn l c P i j x) := by
  rcases hij.eq_or_lt with rfl|hlt
  · rw [turn_self]
  rcases hjk.eq_or_lt with rfl|hlt'
  · rw [turn_self]
  rw [turn_lt hlt, turn_lt hlt', turn_lt (hlt.trans hlt')]
  exact (h.can.ready.mono hT).cycle_split (edges h.period hlt)
    (edges h.period hlt') (aligned h i) (aligned h j) hx

end

/-! ## Constructing the retarded solver

Individual seams receive bounded source contributions v from one-slab
forced evolution. Carry each forward, and sum all these effects to get
an actual discrete orbit via `threads`. Solving in between, this arranges
exactly that we can stitch.
-/

section

variable [RunAPI] [StateAPI] (h : l.Grid c P s univ α C)
  (hC : 1 ≤ C) (hα : α < 0) (hs : 20 ≤ s)
include h hC hs

omit [StateAPI] in
theorem turn_state (hij : i ≤ j) (hx : c.state s (edge P i) x A) :
    c.state s (edge P j) (turn l c P i j x)
      (C * Real.exp (α * (edge P j - edge P i)) * A) := by
  have hm := Shop.state_mem_of_le ⟨_, hx⟩ hs
  exact ⟨(Shop.state_mem.mp (turn_mem h (subset_univ _) hij hm)).1,
    turn_power h hC (subset_univ _) hij hm hx.2⟩

include hα

theorem seams {v : ℤ → Phase (I → ℝ)} (hv : ∀ i, c.state s (edge P i) (v i) A) :
    ∃ B, ∃ y : ℤ → Phase (I → ℝ), (∀ i, c.state s (edge P i) (y i) B) ∧
      ∀ i, y (i + 1) = turn l c P i (i + 1) (y i) + v (i + 1) := by
  have hc := zero_lt_one.trans_le hC
  let w (i : ℤ) (n : ℕ) := turn l c P (i - n) i (v (i - n))
  have hb (i : ℤ) (n : ℕ) :
      c.state s (edge P i) (w i n) (C * A * Real.exp (α * P) ^ n) := by
    have he : (n : ℝ) * (α * P) = α * (edge P i - edge P (i - n)) := by
      simp only [edge, Int.cast_sub, Int.cast_natCast]; ring
    rw [mul_right_comm, ← Real.exp_nat_mul, he]
    exact turn_state h hC hs (by omega) (hv (i - n))
  have hw (i : ℤ) (n : ℕ) : w (i + 1) (n + 1) = turn l c P i (i + 1) (w i n) := by
    unfold w
    rw [show i + 1 - (n + 1 : ℕ) = i - n by omega]
    exact split h (subset_univ _) (by omega) (by omega) (Shop.state_mem_of_le ⟨_, hv _⟩ hs)
  obtain ⟨y, hy, he⟩ := threads (p := fun i => c.state s (edge P i))
    (M := fun i => turn l c P i (i + 1))
    (fun _ => Shop.state_valid) (fun _ => Shop.state_sep)
    (fun _ => StateAPI.state_complete h.can.shop hs)
    (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos hα h.period))
    (mul_pos hc (Real.exp_pos (α * P))) (fun i _ _ hx => by
      simpa only [length] using turn_state h hC hs (show i ≤ i + 1 by omega) hx)
    hb hw
  exact ⟨_, y, hy, fun i => by simpa [w, turn_self] using he i⟩

theorem exists_retarded {f : Ground (I → ℝ)} (hf : c.force s univ f A) :
    ∃ u, l.Sol c s univ f u := by
  have hp := h.period
  let e (i) := Ground.trace (edge P (i + 1)) (l.solve c (edge P i) (edge P (i + 1)) (0, f))
  have piece (i) {x B} (hx : c.state s (edge P i) x B) :
      ∃ u, l.Sol c 20 (slit P i) f u ∧ u.pair (edge P i) = x ∧
        u.pair (edge P (i + 1)) = turn l c P i (i + 1) x + e i ∧
        Wave s (slit P i) u (C * (B + P * A)) := by
    have hf' := Shop.force_mono hf (subset_univ (slit P i))
    have hr := h.can.mono (subset_univ (slit P i))
    obtain ⟨hu, hi⟩ := hr.solve (apart hp i) (aligned h i) hs ⟨_, hx⟩ ⟨_, hf'⟩
    have hu' := hu.of_le hs
    refine ⟨_, hu', hi, ?_, ?_⟩
    · rw [turn_lt (lt_add_one _)]
      exact hr.ready.endpoint (apart hp i) (aligned h i) hu' hi
    · simpa only [length] using (price h (subset_univ _)).of_erase.force hu' hs
        (A := B) (by rw [hi]; exact hx.2) hf'

  have hv (i) : c.state s (edge P i) (e (i - 1)) (C * (0 + P * A)) := by
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    obtain ⟨u, hu, _, he, hw⟩ := piece j Shop.state_valid.zero
    rw [map_zero, zero_add] at he
    rw [add_sub_cancel_right, ← he]
    exact ⟨hu.fits _ (right hp j), hw.pair _ (right hp j)⟩
  obtain ⟨B, y, hy, hr⟩ := seams h hC hα hs (v := fun i => e (i - 1)) hv
  simp only [add_sub_cancel_right] at hr
  choose v hh hi he hw using fun i => piece i (hy i)
  obtain ⟨u, hu, _⟩ := stitch_sol h.can.ready hp h.aligned
    (Shop.force_mem_of_le ⟨_, hf⟩ hs) hh (fun i => by rw [he, hi, hr i]) hw
  exact ⟨_, hu⟩

end

/-! ## Using the slab price also on prefixes -/

open MeasureTheory intervalIntegral
open Real (exp)

variable {a b z : ℝ} {f u : Ground (I → ℝ)} {d : ℝ → ℝ}

theorem int_add (hab : a ≤ b) (hbz : b ≤ z) (hd : ContinuousOn d (Icc a z)) :
    (∫ t in a..b, d t) + ∫ t in b..z, d t = ∫ t in a..z, d t := by
  apply integral_add_adjacent_intervals <;> apply ContinuousOn.intervalIntegrable
  · rw [uIcc_of_le hab]; exact hd.mono (Icc_subset_Icc_right hbz)
  · rw [uIcc_of_le hbz]; exact hd.mono (Icc_subset_Icc_left hab)

theorem taper_integral (hbz : b ≤ z) {n : ℝ} (hn : 0 < n) (hd : 0 ≤ d b) :
    (∫ t in b..z, exp (min (n * (b - t)) 0) * d (min t b)) ≤ d b / n := by
  rw [integral_congr (g := fun t => exp (n * (b - t)) * d b) (by
    rw [uIcc_of_le hbz]
    intro t ht
    dsimp only
    rw [min_eq_right ht.1, min_eq_left
      (mul_nonpos_of_nonneg_of_nonpos hn.le (sub_nonpos.mpr ht.1))])]
  rw [integral_eq_sub_of_hasDerivAt (f := fun t => -exp (n * (b - t)) * d b / n)]
  · rw [sub_self, mul_zero, Real.exp_zero]
    have : 0 ≤ exp (n * (b - z)) * d b / n := by positivity
    simp only [neg_mul, one_mul, neg_div]
    linarith
  · intro t _
    have he := (((hasDerivAt_id' t).const_sub b).const_mul n).exp.neg
    refine ((he.mul_const (d b)).div_const n).congr_deriv ?_
    field_simp
  · exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem extend (hab : a ≤ b) (hbz : b ≤ z) (hf : (c.erase.force (max s 20) (Icc a b)).mem f)
    (hd : ContinuousOn d (Icc a b))
    (hb : ∀ t ∈ Icc a b, TorBall (sob (s - 1)) (f t) (d t))
    {n : ℝ} (hn : 0 < n) :
    ∃ g, (c.erase.force (max s 20) (Icc a z)).mem g ∧ EqOn g f (Icc a b) ∧
      ∃ e : ℝ → ℝ, ContinuousOn e (Icc a z) ∧
        (∀ t ∈ Icc a z, TorBall (sob (s - 1)) (g t) (e t)) ∧
        (∫ t in a..z, e t) ≤ (∫ t in a..b, d t) + d b / n := by
  let r (t : ℝ) := exp (min (n * (b - t)) 0)
  let e (t : ℝ) := r t * d (min t b)
  have hr : ContinuousOn r (Icc a z) := by unfold r; fun_prop
  have hr' {t} (ht : t ≤ b) : r t = 1 := by
    unfold r; rw [min_eq_right (mul_nonneg hn.le (sub_nonneg.mpr ht)), Real.exp_zero]
  have hrp (t) : |r t| = r t := abs_of_pos (Real.exp_pos _)
  have hm : MapsTo (min · b) (Icc a z) (Icc a b) :=
    fun _ ht => ⟨le_min ht.1 hab, min_le_right ..⟩
  have he : ContinuousOn e (Icc a z) := hr.mul (hd.comp (by fun_prop) hm)
  refine ⟨fun t => r t • f (min t b), ?_, ?_, e, he, ?_, ?_⟩
  · obtain ⟨A, hf⟩ := hf
    obtain ⟨ha, hw⟩ := WS_zero_iff.mp hf.ws
    refine ⟨A, fun _ _ => Shop.safe_erase,
      hr.smul (hf.cont.comp (by fun_prop) hm), WS_zero_iff.mpr ⟨ha, fun t ht => ?_⟩⟩
    refine ((hw _ (hm ht)).smul (r t)).mono ?_
    rw [hrp]
    exact mul_le_of_le_one_left ha (Real.exp_le_one_iff.mpr (min_le_right ..))
  · intro t ht
    dsimp only; rw [hr' ht.2, one_smul, min_eq_left ht.2]
  · intro t ht
    simpa only [hrp] using (hb _ (hm ht)).smul (r t)
  · rw [← int_add hab hbz he, integral_congr (a := a) (b := b) (g := d) (by
      rw [uIcc_of_le hab]
      intro t ht
      unfold e; rw [hr' ht.2, one_mul, min_eq_left ht.2])]
    exact add_le_add le_rfl (taper_integral hbz hn (hb b (right_mem_Icc.mpr hab)).nonneg)

theorem lim_ball {X : Type} [AddCommGroup X] [Module ℝ X] {p : Gauge X} (hp : p.Valid)
    {ι : Type} {F : Filter ι} [F.NeBot] {d : ι → ℝ} (hd : Tendsto d F (𝓝 A))
    {x : X} (hx : ∀ᶠ i in F, p x (d i)) : p x A := by
  refine hp.closed fun B hB => ?_
  obtain ⟨_, h, h'⟩ := (hx.and (hd.eventually (gt_mem_nhds hB))).exists
  exact hp.mono h h'.le

-- Taper both the force and its scalar majorant to the right of b;
-- we use erased geometry to avoid any moving-inner constraint there.
-- Solve, compare by uniqueness, and let the taper width go to zero.

theorem estimate_left [RunAPI] {r : ℝ} (hp : l.Estimate c.erase s a z C)
    (hr : l.Ready c r (Icc a z)) (ha : l.Aligned a) (hab : a < b) (hbz : b ≤ z) :
    l.Estimate c.erase s a b C := by
  intro f u A d hu hx hf hd hb
  have ht : Tendsto (fun n => C * (A + ((∫ t in a..b, d t) + d b / n))) atTop
      (𝓝 (C * (A + ∫ t in a..b, d t))) := by
    nth_rw 2 [← add_zero (∫ t in a..b, d t)]
    exact tendsto_const_nhds.mul (tendsto_const_nhds.add (tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop tendsto_id)))
  apply lim_ball Wave_valid ht
  filter_upwards [eventually_gt_atTop 0] with n hn
  obtain ⟨g, hg, heq, e, he, he', hi⟩ := extend hab.le hbz hf hd hb hn
  obtain ⟨hv, hv₀⟩ := hr.erase.solve (hab.trans_le hbz) ha
    (hu.pair_mem (left_mem_Icc.mpr hab.le)) (Shop.force_mem_of_le hg (le_max_right ..))
  have hT : Icc a b ⊆ Icc a z := Icc_subset_Icc_right hbz
  have hm := ((hr.erase.mono hT).runs hab ha).unique
    ((hv.mono hT).congr_force fun _ h _ _ => congrFun (heq h) _) hu hv₀
  have hw := hp hv (A := A) (by rwa [hv₀]) hg he he'
  exact Wave_valid.mono (Wave_congr (Wave_mono hw hT) (Span.Icc hab) hu.class_one hm)
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hi) hp.nonneg)

/-! ## Duhamel bound

Keep track of the phase delivered to the last seam by each intermediate
phase. Each increment comes from the inhomogeneity accumulated in the
new period and transported by homogeneous evolution to the last seam.
The radius bound is the weighted integral accumulated so far (weight
relative to the target z). The two end effects — from a source time up
to the next seam and from the last seam up to z — cost at most two
periods' weight loss.
-/

def tax (P α C : ℝ) := 4 * C ^ 2 * exp (2 * |α| * P)

theorem tax_compare {L g t : ℝ} (hL : L ≤ C ^ 2)
    (hz : z - g ∈ Icc 0 P) (ht : b - t ∈ Icc 0 P) :
    L * exp (α * (g - b)) ≤ tax P α C * exp (α * (z - t)) := by
  rw [tax, mul_assoc, ← Real.exp_add]
  apply mul_le_mul (hL.trans (le_mul_of_one_le_left (sq_nonneg _) (by norm_num)))
    (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
  rw [← sub_le_iff_le_add]
  calc
    _ = -α * ((z - g) + (b - t)) := by ring
    _ ≤ |α| * (P + P) :=
      mul_le_mul (neg_le_abs _) (add_le_add hz.2 ht.2) (add_nonneg hz.1 ht.1) (abs_nonneg _)
    _ = _ := by ring

theorem int_compare {L g : ℝ} (hL : L ≤ C ^ 2)
    (hz : z - g ∈ Icc 0 P) (hab : a ≤ b) (hP : b - a ≤ P)
    (hd : ContinuousOn d (Icc a b)) (hn : ∀ t ∈ Icc a b, 0 ≤ d t) :
    L * exp (α * (g - b)) * (∫ t in a..b, d t) ≤
      tax P α C * (∫ t in a..b, exp (α * (z - t)) * d t) := by
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine integral_mono_on hab (ContinuousOn.intervalIntegrable ?_)
    (ContinuousOn.intervalIntegrable ?_) ?_
  · rw [uIcc_of_le hab]; fun_prop
  · rw [uIcc_of_le hab]; fun_prop
  · intro t ht
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (tax_compare hL hz ⟨sub_nonneg.mpr ht.2,
      (sub_le_sub_left ht.1 b).trans hP⟩) (hn t ht)

structure Data (l : Machine I) (c : Shop) (s : ℝ) (u f : Ground (I → ℝ)) (d : ℝ → ℝ)
    (T : Set ℝ) : Prop where
  sol : l.Sol c 20 T f u
  force : (c.erase.force (max s 20) T).mem f
  cont : ContinuousOn d T
  bound : ∀ t ∈ T, TorBall (sob (s - 1)) (f t) (d t)

theorem Data.mono (hd : Data l c s u f d T) {T' : Set ℝ} (hT : T' ⊆ T) :
    Data l c s u f d T' :=
  ⟨hd.sol.mono hT, Shop.force_mem_mono hd.force hT, hd.cont.mono hT,
    fun t ht => hd.bound t (hT ht)⟩

theorem Data.nonneg (hd : Data l c s u f d T) (t : ℝ) (ht : t ∈ T) : 0 ≤ d t :=
  (hd.bound t ht).nonneg

section

variable [RunAPI] (h : l.Grid c P s T α C)
include h

theorem increment (hC : 1 ≤ C)
    (hjk : j + 1 ≤ k) (hT : Icc (edge P j) (edge P k) ⊆ T)
    (hd : Data l c s u f d (slit P j)) (hz : z - edge P k ∈ Icc 0 P) :
    Phase.gauge s
      (turn l c P (j + 1) k (u.pair (edge P (j + 1))) - turn l c P j k (u.pair (edge P j)))
      (tax P α C * (∫ t in edge P j..edge P (j + 1), exp (α * (z - t)) * d t)) := by
  have ha := apart h.period j
  have hb := (edges h.period).monotone hjk
  have hm := hd.sol.pair_mem (left h.period j)
  have h₀ := (Icc_subset_Icc_right hb).trans hT
  have h₁ := (Icc_subset_Icc_left ha.le).trans hT
  rw [split h hT (by omega : j ≤ j + 1) hjk hm, ← map_sub]
  have hs := Shop.state_valid.sub_mem (hd.sol.pair_mem (right h.period j))
    (turn_mem h h₀ (by omega) hm)
  refine Phase.gauge_valid.mono (turn_power h hC h₁ hjk hs
    (A := C * (∫ t in edge P j..edge P (j + 1), d t)) ?_) ?_
  · have hr := h.can.ready.mono h₀
    rw [hr.endpoint ha (aligned h j) hd.sol rfl, turn_lt (lt_add_one _), add_sub_cancel_left]
    obtain ⟨hv, hi⟩ := hr.erase.solve ha (aligned h j) Shop.state_valid.zero_mem
      (Shop.force_mem_of_le hd.force (le_max_right ..))
    have hw := price h h₀ hv (A := 0) (by rw [hi]; exact Phase.gauge_valid.zero)
      hd.force hd.cont hd.bound
    rw [zero_add] at hw
    rw [← Machine.solve_erase, hv.class_one.trace_eq (right h.period j)]
    exact hw.pair _ (right h.period j)
  · rw [← mul_assoc, mul_right_comm C, ← sq]
    exact int_compare le_rfl hz ha.le length.le hd.cont hd.nonneg

-- Telescope after carrying each state forward to the last seam k.

theorem carry (hC : 1 ≤ C) (hik : i ≤ k) (hT : Icc (edge P i) (edge P k) ⊆ T)
    (hd : Data l c s u f d (Icc (edge P i) (edge P k)))
    (hx : Phase.gauge s (u.pair (edge P i)) A) (hz : z - edge P k ∈ Icc 0 P)
    (hij : i ≤ j) (hjk : j ≤ k) :
    Phase.gauge s (turn l c P j k (u.pair (edge P j)))
      (tax P α C * (exp (α * (z - edge P i)) * A +
        ∫ t in edge P i..edge P j, exp (α * (z - t)) * d t)) := by
  have hm := (edges h.period).monotone
  induction j, hij using Int.leInduction with
  | base =>
    refine Phase.gauge_valid.mono (turn_power h hC hT hik
      (hd.sol.pair_mem (left_mem_Icc.mpr (hm hik))) hx) ?_
    rw [integral_same, add_zero, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (tax_compare ?_ hz ?_) (Phase.gauge_valid.nonneg hx)
    · rw [sq]; exact le_mul_of_one_le_left (by linarith) hC
    · rw [sub_self]; exact ⟨le_rfl, h.period.le⟩
  | succ j hij ih =>
    have hs := increment h hC hjk ((Icc_subset_Icc_left (hm hij)).trans hT)
      (hd.mono (Icc_subset_Icc (hm hij) (hm hjk))) hz
    have hg := Phase.gauge_valid.add (ih (by omega)) hs
    rwa [add_sub_cancel, ← mul_add, add_assoc, int_add (hm hij) (apart h.period j).le
      (d := fun t => exp (α * (z - t)) * d t)
      (ContinuousOn.mul (by fun_prop) (hd.cont.mono (Icc_subset_Icc_right (hm hjk))))] at hg

theorem weigh_hi (hC : 1 ≤ C) (hT : Icc (edge P i) (edge P j) ⊆ T)
    (hi : edge P i ≤ z) (hj : z ≤ edge P j)
    (hd : Data l c s u f d (Icc (edge P i) z)) (hx : Phase.gauge s (u.pair (edge P i)) A) :
    Phase.gauge s (u.pair z)
      (C * (tax P α C * (exp (α * (z - edge P i)) * A +
        ∫ t in edge P i..z, exp (α * (z - t)) * d t))) := by
  have hm := edges h.period
  obtain ⟨k, hk, hk'⟩ : ∃ k, edge P k ≤ z ∧ z < edge P (k + 1) := ⟨_, (inside h.period).mp rfl⟩
  have hik : i ≤ k := by have := hm.lt_iff_lt.mp (hi.trans_lt hk'); omega
  have hik' := hm.monotone hik
  have hP := (sub_le_sub_right hk'.le (edge P k)).trans length.le
  have hc := carry h hC hik ((Icc_subset_Icc_right (hk.trans hj)).trans hT)
    (hd.mono (Icc_subset_Icc_right hk)) hx ⟨sub_nonneg.mpr hk, hP⟩ hik le_rfl
  rw [turn_self] at hc
  rcases hk.eq_or_lt with he|hlt
  · subst z
    exact Phase.gauge_valid.mono hc (le_mul_of_one_le_left (Phase.gauge_valid.nonneg hc) hC)
  have hkj : k + 1 ≤ j := hm.lt_iff_lt.mp (hlt.trans_le hj)
  have h₀ := (Icc_subset_Icc hik' (hm.monotone hkj)).trans hT
  have he := estimate_left (price h h₀) (h.can.ready.mono h₀) (aligned h k) hlt hk'.le
  have hd' := hd.mono (Icc_subset_Icc_left hik')
  have hw := he hd'.sol.erase hc hd'.force hd'.cont hd'.bound
  refine Phase.gauge_valid.mono (hw.pair z (right_mem_Icc.mpr hk))
    (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hC))
  have hi' := int_compare (α := α) (one_le_pow₀ hC)
    (show z - z ∈ Icc 0 P by rw [sub_self]; exact ⟨le_rfl, h.period.le⟩)
    hk hP hd'.cont hd'.nonneg
  rw [sub_self, mul_zero, Real.exp_zero, one_mul, one_mul] at hi'
  rw [← int_add hik' hk (d := fun t => exp (α * (z - t)) * d t)
    (ContinuousOn.mul (by fun_prop) hd.cont)]
  exact (add_le_add le_rfl hi').trans_eq (by ring)

theorem weigh (hT : Icc (edge P i) (edge P j) ⊆ T)
    (hi : edge P i ≤ z) (hj : z ≤ edge P j)
    (hd : Data l c s u f d (Icc (edge P i) z)) (hx : Phase.gauge s (u.pair (edge P i)) A) :
    Phase.gauge s (u.pair z)
      (Machine.toll P α C * (exp (α * (z - edge P i)) * A +
        ∫ t in edge P i..z, exp (α * (z - t)) * d t)) := by
  rw [show Machine.toll P α C = max C 1 * tax P α (max C 1) by
    unfold Machine.toll tax; ring, mul_assoc]
  exact weigh_hi (h.mono (le_max_left ..)) (le_max_right ..) hT hi hj hd hx

end

/-! ## Exponential versions and the ancient limit -/

open Machine (toll)

variable {B β : ℝ}

theorem int_exp_bound (a z : ℝ) (hβ : α < β) (hB : 0 ≤ B) :
    (∫ t in a..z, exp (α * (z - t)) * (B * exp (β * t))) ≤
      B * exp (β * z) / (β - α) := by
  have hp := sub_pos.mpr hβ
  rw [integral_eq_sub_of_hasDerivAt
    (f := fun t => B * exp (α * (z - t) + β * t) / (β - α))]
  · rw [sub_self, mul_zero, zero_add]
    exact sub_le_self _ (by positivity)
  · intro t _
    have hid := hasDerivAt_id' t
    refine (((((hid.const_sub z).const_mul α).add (hid.const_mul β)).exp.const_mul B).div_const
      (β - α)).congr_deriv ?_
    simp only [Pi.add_apply, Real.exp_add]
    field_simp
    ring
  · exact Continuous.intervalIntegrable (by fun_prop) _ _

variable [RunAPI]

theorem weigh_exp (h : l.Grid c P s T α C)
    (hT : Icc (edge P i) (edge P j) ⊆ T) (hz : edge P i ≤ z) (hj : z ≤ edge P j)
    (hu : l.Sol c 20 (Icc (edge P i) z) f u) (hx : Phase.gauge s (u.pair (edge P i)) A)
    (hf : (c.erase.force (max s 20) (Icc (edge P i) z)).mem f) (hβ : α < β)
    (hb : ∀ t ∈ Icc (edge P i) z, TorBall (sob (s - 1)) (f t) (B * exp (β * t))) :
    Phase.gauge s (u.pair z) (toll P α C *
      (exp (α * (z - edge P i)) * A + B * exp (β * z) / (β - α))) := by
  have hB := (mul_nonneg_iff_of_pos_right (Real.exp_pos _)).mp
    (hb z (right_mem_Icc.mpr hz)).nonneg
  exact Phase.gauge_valid.mono (weigh h hT hz hj
    (d := fun t => B * exp (β * t)) ⟨hu, hf, by fun_prop, hb⟩ hx)
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (int_exp_bound _ _ hβ hB))
      (by unfold toll; positivity))

theorem ancient (h : l.Grid c P s (Iic (edge P j)) α C) (hz : z ≤ edge P j)
    (hu : ∀ a ≤ z, l.Sol c 20 (Icc a z) f u)
    {γ : ℝ} (hγ : α < γ) (hx : ∀ t ≤ z, Phase.gauge s (u.pair t) (A * exp (γ * t)))
    (hf : (c.erase.force (max s 20) (Iic z)).mem f)
    (hβ : α < β) (hb : ∀ t ≤ z, TorBall (sob (s - 1)) (f t) (B * exp (β * t))) :
    Phase.gauge s (u.pair z) (toll P α C * (B * exp (β * z) / (β - α))) := by
  have ht : Tendsto (edge P) atBot atBot := by
    apply tendsto_atBot.2
    intro t
    filter_upwards [eventually_le_atBot (slabNo P t)] with i hi
      using ((edges h.period).monotone hi).trans (under h.period t).1
  have hs : Tendsto (fun i => exp (α * (z - edge P i)) * (A * exp (γ * edge P i)))
      atBot (𝓝 0) := by
    have he := Real.tendsto_exp_atBot.comp (ht.const_mul_atBot (sub_pos.mpr hγ))
    have he' := he.const_mul (A * exp (α * z))
    rw [mul_zero] at he'
    refine he'.congr' (.of_forall fun i => ?_)
    simp only [Function.comp_apply, Real.exp_sub, mul_sub, sub_mul]
    ring
  rw [← zero_add (B * _ / _)]
  apply lim_ball Phase.gauge_valid (tendsto_const_nhds.mul (hs.add tendsto_const_nhds))
  filter_upwards [ht.eventually (eventually_le_atBot z)] with i hi
  exact weigh_exp h Icc_subset_Iic_self hi hz (hu _ hi) (hx _ hi)
    (Shop.force_mem_mono hf Icc_subset_Iic_self) hβ (fun _ ht => hb _ ht.2)

theorem weigh_past (h : l.Grid c P s (Iic (edge P j)) α C) (hα : α < 0)
    (hz : z ≤ edge P j) (hu : l.Sol c (max s 20) (Iic z) f u)
    (hf : (c.erase.force (max s 20) (Iic z)).mem f)
    (hβ : α < β) (hb : ∀ t ≤ z, TorBall (sob (s - 1)) (f t) (B * exp (β * t))) :
    Phase.gauge s (u.pair z) (toll P α C * (B * exp (β * z) / (β - α))) := by
  obtain ⟨A, hw⟩ := (hu.of_le (le_max_left ..)).wave
  exact ancient h hz (fun _ _ => (hu.of_le (le_max_right ..)).mono Icc_subset_Iic_self)
    hα (A := A) (fun t ht => by simpa using hw.pair t ht) hf hβ hb

omit [RunAPI] in
public theorem trail_sol (hu : l.Trail c s α u) (hz : z ≤ 0) :
    l.Sol c s (Icc a z) 0 u := by
  obtain ⟨A, ha⟩ := hu.bound
  obtain ⟨M, hm⟩ := ((isCompact_Icc (a := a) (b := z)).image_of_continuousOn
    (f := fun t => A * exp (α * t)) (by fun_prop)).bddAbove
  have hT : Icc a z ⊆ Iic 0 := Icc_subset_Iic_self.trans (Iic_subset_Iic.mpr hz)
  have hs := hu.smooth.mono hT
  refine ⟨⟨max 0 M, le_max_left .., hs.of_le (by decide), ?_⟩,
    hu.fits.mono hT, hs, hu.eqn.mono hT⟩
  exact fun t ht => Phase.gauge_valid.mono (ha t (hT ht))
    ((hm (mem_image_of_mem _ ht)).trans (le_max_right ..))

variable [StateAPI]

theorem zero_past (h : l.Grid c P s (Iic (edge P j)) α C) (hα : α < 0)
    (hz : z ≤ edge P j) (hu : l.Sol c (max s 20) (Iic z) 0 u) :
    EqOn u 0 (Iic z) := by
  intro t ht
  have hx := weigh_past h hα ((mem_Iic.mp ht).trans hz) (hu.mono (Iic_subset_Iic.mpr ht))
    Shop.force_valid.zero_mem hα (B := 0) (fun _ _ => by rw [zero_mul]; exact TorBall.zero)
  rw [zero_mul, zero_div, mul_zero] at hx
  exact congrArg Prod.fst (StateAPI.phase_separated hx)

theorem noTrail (h : l.Grid c P s (Iic 0) α C) (hβ : α < β)
    {s' : ℝ} (hs : 20 ≤ s') (hs' : s ≤ s') : l.NoTrail c s' β := by
  intro u hu t ht
  obtain ⟨_, hx⟩ := (hu.of_le hs').bound
  have he : edge P 0 = 0 := by simp [edge]
  rw [← he] at h
  have hv := ancient h ((mem_Iic.mp ht).trans he.ge) (fun _ _ => (trail_sol hu ht).of_le hs)
    hβ (fun _ hr => hx _ (hr.trans ht)) Shop.force_valid.zero_mem hβ
    (B := 0) (fun _ _ => by rw [zero_mul]; exact TorBall.zero)
  rw [zero_mul, zero_div, mul_zero] at hv
  exact congrArg Prod.fst (StateAPI.phase_separated hv)

public theorem make : GridAPI where
  estimate_left := estimate_left
  weigh h _ _ _ _ _ _ _ hT hi hj hu hx hf hd hb := weigh h hT hi hj ⟨hu, hf, hd, hb⟩ hx
  weigh_exp h := weigh_exp h
  weigh_past h hα := weigh_past h hα
  zero_past h hα := zero_past h hα
  noTrail h hβ hs := noTrail h hβ hs
  exists_sol h hα hs _ hf :=
    let ⟨_, hf⟩ := hf
    exists_retarded (h.mono (le_max_left ..)) (le_max_right ..) hα hs hf

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Ha.GridProof.make

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.GridProof
