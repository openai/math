module

public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Bounded orbits for a sequence of hyperbolic maps

For `f n : E × F → E × F` approximately `(A, B)` on a ball, where `A` and `B⁻¹`
contract, we construct the unique small orbit with prescribed initial `E` coordinate.
This is the sequence-space contraction step; used both to find a particular emitter
and (with weights and smooth dependence added) to get the Ik1 stable manifold.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Crease.Stable

set_option autoImplicit false

noncomputable section

open Filter Metric Set
open scoped BoundedContinuousFunction Topology

variable (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Uniform smallness hypotheses for the bounded orbit construction. -/
structure Problem where
  A : E →L[ℝ] E
  B : F ≃L[ℝ] F
  R : ℝ
  ε : ℝ
  f : ℕ → E × F → E × F
  R_pos : 0 < R
  ε_pos : 0 < ε
  small : max ‖A‖ ‖B.symm.toContinuousLinearMap‖ + ε + ε < 1
  approx (n : ℕ) {x y} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖f n y - f n x - A.prodMap B.toContinuousLinearMap (y - x)‖ ≤ ε * ‖y - x‖
  norm_f_zero (n : ℕ) : ‖f n 0‖ ≤ ε * R
  tendsto_zero : Tendsto (fun n => f n 0) atTop (𝓝 0)

variable {E F}

namespace Problem

variable (p : Problem E F)

local notation "X" => (ℕ →ᵇ E × F)

/-- Maximum contraction factor for the linear parts. -/
def m := max ‖p.A‖ ‖p.B.symm.toContinuousLinearMap‖

/-- Contraction factor for the sequence-space operator. -/
def q := p.m + p.ε

lemma m_nonneg : 0 ≤ p.m :=
  (norm_nonneg p.A).trans (le_max_left _ _)

lemma q_pos : 0 < p.q :=
  add_pos_of_nonneg_of_pos p.m_nonneg p.ε_pos

lemma q_lt_one : p.q < 1 :=
  (lt_add_of_pos_right _ p.ε_pos).trans p.small

lemma m_lt_one : p.m < 1 :=
  (lt_add_of_pos_right _ p.ε_pos).trans p.q_lt_one

/-! ## Lifting the perturbation to sequence space -/

/-- Nonlinear remainder. -/
def err (n : ℕ) (x : E × F) : E × F :=
  p.f n x - p.A.prodMap p.B.toContinuousLinearMap x

lemma err_zero (n : ℕ) : p.err n 0 = p.f n 0 := by
  rw [err, map_zero, sub_zero]

lemma norm_err_sub (n : ℕ) {x y} (hx : ‖x‖ ≤ p.R) (hy : ‖y‖ ≤ p.R) :
    ‖p.err n x - p.err n y‖ ≤ p.ε * ‖x - y‖ := by
  rw [err, err, sub_sub_sub_comm, ← map_sub]
  exact p.approx n hy hx

lemma norm_err (n : ℕ) {x} (hx : ‖x‖ ≤ p.R) :
    ‖p.err n x‖ ≤ p.ε * ‖x‖ + ‖p.f n 0‖ := by
  have h := p.norm_err_sub n hx (show ‖(0 : E × F)‖ ≤ p.R by rw [norm_zero]; exact p.R_pos.le)
  rw [err_zero, sub_zero] at h
  exact (norm_le_norm_sub_add _ _).trans (add_le_add h le_rfl)

lemma norm_err_seq {y : X} (hy : ‖y‖ ≤ p.R) (n : ℕ) :
    ‖p.err n (y n)‖ ≤ p.ε * p.R + p.ε * p.R := by
  have h := (y.norm_coe_le_norm n).trans hy
  exact (p.norm_err n h).trans
    (add_le_add (mul_le_mul_of_nonneg_left h p.ε_pos.le) (p.norm_f_zero n))

/-- Pointwise lift of `err` to the sequence space (dummy value off the ball). -/
def G (y : X) : X :=
  if hy : ‖y‖ ≤ p.R then
    .ofNormedAddCommGroupDiscrete _ _ (p.norm_err_seq hy)
  else 0

lemma G_apply {y : X} (hy : ‖y‖ ≤ p.R) (n : ℕ) :
    p.G y n = p.err n (y n) := by rw [G, dite_eq_left hy]; rfl

lemma norm_G {y : X} (hy : ‖y‖ ≤ p.R) :
    ‖p.G y‖ ≤ p.ε * p.R + p.ε * p.R := by
  apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
  intro n
  rw [p.G_apply hy]
  exact p.norm_err_seq hy n

lemma norm_G_sub {y z : X} (hy : ‖y‖ ≤ p.R) (hz : ‖z‖ ≤ p.R) :
    ‖p.G y - p.G z‖ ≤ p.ε * ‖y - z‖ := by
  apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
  intro n
  change ‖p.G y n - p.G z n‖ ≤ _
  rw [p.G_apply hy, p.G_apply hz]
  refine (p.norm_err_sub n ((y.norm_coe_le_norm n).trans hy)
    ((z.norm_coe_le_norm n).trans hz)).trans ?_
  exact mul_le_mul_of_nonneg_left ((y - z).norm_coe_le_norm n) p.ε_pos.le

lemma G_tendsto {y : X} (hy : ‖y‖ ≤ p.R) (hy' : Tendsto y atTop (𝓝 0)) :
    Tendsto (p.G y) atTop (𝓝 0) := by
  refine squeeze_zero_norm (a := fun n => p.ε * ‖y n‖ + ‖p.f n 0‖) (fun n => ?_) ?_
  · rw [p.G_apply hy]
    exact p.norm_err n ((y.norm_coe_le_norm n).trans hy)
  · simpa only [norm_zero, mul_zero, add_zero] using
      (hy'.norm.const_mul p.ε).add p.tendsto_zero.norm

/-! ## Linear part of the fixed point operator

`K (u, y, d)` will update `y` with boundary datum `u` and perturbation `d = G y`:
`y(n + 1).1 ← A (y n).1 + (d n).1`, `(y 0).1 ← u`,
`(y n).2 ← B⁻¹ (y(n + 1).2 - (d n).2)`.
-/

/-- Coordinates of `K`. -/
def update (u : E) (y d : X) (n : ℕ) : E × F :=
  (Nat.casesOn n u (fun i => p.A (y i).1 + (d i).1), p.B.symm ((y (n + 1)).2 - (d n).2))

lemma norm_update (u : E) (y d : X) (n : ℕ) :
    ‖p.update u y d n‖ ≤ max ‖u‖ (p.m * ‖y‖ + ‖d‖) := by
  rw [Prod.norm_def]
  apply max_le
  · cases n with
    | zero => exact le_max_left _ _
    | succ n =>
      refine le_max_of_le_right ((norm_add_le _ _).trans (add_le_add ?_
        ((norm_fst_le _).trans (d.norm_coe_le_norm n))))
      refine (p.A.le_of_opNorm_le (show ‖p.A‖ ≤ p.m from le_max_left _ _) _).trans ?_
      exact mul_le_mul_of_nonneg_left
        ((norm_fst_le _).trans (y.norm_coe_le_norm n)) p.m_nonneg
  · apply le_max_of_le_right
    refine (p.B.symm.toContinuousLinearMap.le_of_opNorm_le
      (c := p.m) (le_max_right _ _) _).trans ?_
    calc
      _ ≤ p.m * (‖y‖ + ‖d‖) := mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (add_le_add
          ((norm_snd_le _).trans (y.norm_coe_le_norm _))
          ((norm_snd_le _).trans (d.norm_coe_le_norm _)))) p.m_nonneg
      _ = p.m * ‖y‖ + p.m * ‖d‖ := mul_add ..
      _ ≤ _ := add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg _) p.m_lt_one.le)

/-- Linearity of `K`. -/
def klin : E × X × X →ₗ[ℝ] X where
  toFun v := .ofNormedAddCommGroupDiscrete _ _ (p.norm_update v.1 v.2.1 v.2.2)
  map_add' := by
    rintro ⟨u, y, d⟩ ⟨v, z, e⟩
    apply BoundedContinuousFunction.ext
    intro n
    change p.update (u + v) (y + z) (d + e) n = p.update u y d n + p.update v z e n
    apply Prod.ext
    · cases n with
      | zero => rfl
      | succ n =>
        change p.A ((y n).1 + (z n).1) + ((d n).1 + (e n).1) =
          (p.A (y n).1 + (d n).1) + (p.A (z n).1 + (e n).1)
        rw [map_add, add_add_add_comm]
    · change p.B.symm (((y (n + 1)).2 + (z (n + 1)).2) - ((d n).2 + (e n).2)) = _
      rw [add_sub_add_comm, map_add]
      rfl
  map_smul' := by
    rintro c ⟨u, y, d⟩
    apply BoundedContinuousFunction.ext
    intro n
    change p.update (c • u) (c • y) (c • d) n = c • p.update u y d n
    apply Prod.ext
    · cases n with
      | zero => rfl
      | succ n =>
        change p.A (c • (y n).1) + c • (d n).1 = _
        rw [map_smul, ← smul_add]
        rfl
    · change p.B.symm (c • (y (n + 1)).2 - c • (d n).2) = _
      rw [← smul_sub, map_smul]
      rfl

lemma norm_klin (u : E) (y d : X) :
    ‖p.klin (u, y, d)‖ ≤ max ‖u‖ (p.m * ‖y‖ + ‖d‖) :=
  BoundedContinuousFunction.norm_le_of_nonempty.mpr (p.norm_update u y d)

/-- Linear update; the last argument is the perturbation input. -/
def K : E × X × X →L[ℝ] X := p.klin.mkContinuous 2 fun v => by
  rw [two_mul]
  refine (p.norm_klin v.1 v.2.1 v.2.2).trans (max_le ?_ (add_le_add ?_ ?_))
  · exact (norm_fst_le v).trans (le_add_of_nonneg_right (norm_nonneg _))
  · exact (mul_le_of_le_one_left (norm_nonneg _) p.m_lt_one.le).trans
      ((norm_fst_le _).trans (norm_snd_le v))
  · exact (norm_snd_le _).trans (norm_snd_le v)

lemma norm_K (u : E) (y d : X) :
    ‖p.K (u, y, d)‖ ≤ max ‖u‖ (p.m * ‖y‖ + ‖d‖) := p.norm_klin u y d

lemma K_tendsto (u : E) {y d : X} (hy : Tendsto y atTop (𝓝 0)) (hd : Tendsto d atTop (𝓝 0)) :
    Tendsto (p.K (u, y, d)) atTop (𝓝 0) := by
  rw [Prod.tendsto_iff]
  constructor
  · rw [← tendsto_add_atTop_iff_nat 1]
    change Tendsto (fun n => p.A (y n).1 + (d n).1) atTop (𝓝 0)
    simpa only [Prod.fst_zero, map_zero, add_zero] using!
      ((p.A.continuous.tendsto _).comp hy.fst_nhds).add hd.fst_nhds
  · change Tendsto (fun n => p.B.symm ((y (n + 1)).2 - (d n).2)) atTop (𝓝 0)
    simpa only [sub_self, map_zero] using! (p.B.symm.continuous.tendsto _).comp
      (((tendsto_add_atTop_iff_nat 1).mpr hy.snd_nhds).sub hd.snd_nhds)

/-! ## Fixed point operator -/

/-- Sequence-space update operator. -/
def T (u : E) (y : X) := p.K (u, y, p.G y)

lemma norm_T (u : E) {y : X} (hy : ‖y‖ ≤ p.R) :
    ‖p.T u y‖ ≤ max ‖u‖ ((p.q + p.ε) * p.R) := by
  refine (p.norm_K u y _).trans (max_le_max le_rfl ?_)
  rw [add_mul, q, add_mul, add_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left hy p.m_nonneg) (p.norm_G hy)

lemma dist_T (u v : E) {y z : X} (hy : ‖y‖ ≤ p.R) (hz : ‖z‖ ≤ p.R) :
    dist (p.T u y) (p.T v z) ≤ max (dist u v) (p.q * dist y z) := by
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, T, T, ← map_sub]
  refine (p.norm_K (u - v) (y - z) (p.G y - p.G z)).trans (max_le_max le_rfl ?_)
  rw [q, add_mul]
  exact add_le_add le_rfl (p.norm_G_sub hy hz)

lemma lipschitz_T (u : E) :
    LipschitzOnWith ⟨p.q, p.q_pos.le⟩ (p.T u) (closedBall 0 p.R) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro y hy z hz
  have h := p.dist_T u u (mem_closedBall_zero_iff.mp hy) (mem_closedBall_zero_iff.mp hz)
  rwa [dist_self, max_eq_right (mul_nonneg p.q_pos.le dist_nonneg)] at h

lemma T_fst (u : E) {y : X} (hy : ‖y‖ ≤ p.R) (n : ℕ) :
    (p.T u y (n + 1)).1 = (p.f n (y n)).1 := by
  change p.A (y n).1 + (p.G y n).1 = _
  rw [p.G_apply hy]
  exact add_sub_cancel _ _

lemma T_snd_eq (u : E) {y : X} (hy : ‖y‖ ≤ p.R) (n : ℕ) :
    (p.T u y n).2 = (y n).2 ↔ (y (n + 1)).2 = (p.f n (y n)).2 := by
  change p.B.symm ((y (n + 1)).2 - (p.G y n).2) = _ ↔ _
  rw [p.G_apply hy, ← p.B.injective.eq_iff, ContinuousLinearEquiv.apply_symm_apply,
    sub_eq_iff_eq_add]
  change (y (n + 1)).2 = p.B (y n).2 + ((p.f n (y n)).2 - p.B (y n).2) ↔ _
  rw [add_sub_cancel]

lemma fixed_iff {u : E} {y : X} (hy : ‖y‖ ≤ p.R) :
    p.T u y = y ↔ (y 0).1 = u ∧ ∀ n, y (n + 1) = p.f n (y n) := by
  constructor
  · intro h
    exact ⟨by rw [← h]; rfl, fun n => Prod.ext
      (by rw [← p.T_fst u hy, h]) ((p.T_snd_eq u hy n).mp (by rw [h]))⟩
  · rintro ⟨h0, h⟩
    apply BoundedContinuousFunction.ext
    intro n
    refine Prod.ext ?_ ((p.T_snd_eq u hy n).mpr (congrArg Prod.snd (h n)))
    cases n with
    | zero => exact h0.symm
    | succ n => rw [p.T_fst u hy, h n]

lemma dist_fixed {u v : E} {y z : X} (hy : ‖y‖ ≤ p.R) (hz : ‖z‖ ≤ p.R)
    (fy : p.T u y = y) (fz : p.T v z = z) :
    dist y z ≤ dist u v := by
  have h := p.dist_T u v hy hz
  rw [fy, fz] at h
  by_contra! gt
  exact (not_lt_of_ge h) (max_lt gt
    (mul_lt_of_lt_one_left (lt_of_le_of_lt dist_nonneg gt) p.q_lt_one))

lemma radius_lt : (p.q + p.ε) * p.R < p.R :=
  mul_lt_of_lt_one_left p.R_pos p.small

lemma closed_null {Z : Type*} [NormedAddCommGroup Z] :
    IsClosed {y : ℕ →ᵇ Z | Tendsto y atTop (𝓝 0)} := by
  apply isClosed_of_closure_subset
  intro y hy
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  obtain ⟨z, hz, h⟩ := Metric.mem_closure_iff.mp hy (δ / 2) (half_pos hδ)
  filter_upwards [Metric.tendsto_nhds.mp hz (δ / 2) (half_pos hδ)] with n hn
  refine (dist_triangle _ (z n) _).trans_lt ?_
  exact (add_lt_add ((BoundedContinuousFunction.dist_coe_le_dist n).trans_lt h) hn).trans_eq
    (add_halves δ)

variable [CompleteSpace E] [CompleteSpace F]

lemma exists_fixed {u : E} (hu : ‖u‖ ≤ p.R) :
    ∃ y : X, ‖y‖ ≤ p.R ∧ p.T u y = y ∧ Tendsto y atTop (𝓝 0) := by
  let s := closedBall 0 p.R ∩ {y : X | Tendsto y atTop (𝓝 0)}
  have hs : IsComplete s := (isClosed_closedBall.inter closed_null).isComplete
  have h0 : 0 ∈ s := ⟨mem_closedBall_self p.R_pos.le, tendsto_const_nhds⟩
  have hm : MapsTo (p.T u) s s := by
    intro y hy
    have hb := mem_closedBall_zero_iff.mp hy.1
    exact ⟨mem_closedBall_zero_iff.mpr ((p.norm_T u hb).trans (max_le hu p.radius_lt.le)),
      p.K_tendsto u hy.2 (p.G_tendsto hb hy.2)⟩
  have hc : ContractingWith ⟨p.q, p.q_pos.le⟩ (hm.restrict _ _ _) :=
    ⟨p.q_lt_one, fun y z => p.lipschitz_T u y.property.1 z.property.1⟩
  obtain ⟨y, hy, fy, -⟩ := ContractingWith.exists_fixedPoint' hs hm hc h0 (edist_ne_top _ _)
  exact ⟨y, mem_closedBall_zero_iff.mp hy.1, fy, hy.2⟩

/-- The small orbit with prescribed initial `E` coordinate. -/
def sol (u : E) : X :=
  if hu : ‖u‖ ≤ p.R then (p.exists_fixed hu).choose else 0

lemma sol_spec {u : E} (hu : ‖u‖ ≤ p.R) :
    ‖p.sol u‖ ≤ p.R ∧ p.T u (p.sol u) = p.sol u ∧ Tendsto (p.sol u) atTop (𝓝 0) := by
  rw [sol, dite_eq_left hu]
  exact (p.exists_fixed hu).choose_spec

lemma norm_sol_lt {u : E} (hu : ‖u‖ < p.R) : ‖p.sol u‖ < p.R := by
  obtain ⟨hb, hf, -⟩ := p.sol_spec hu.le
  rw [← hf]
  exact (p.norm_T u hb).trans_lt (max_lt hu p.radius_lt)

lemma continuousOn_sol : ContinuousOn p.sol (closedBall 0 p.R) := by
  apply LipschitzOnWith.continuousOn (K := 1)
  apply LipschitzOnWith.of_dist_le_mul
  intro u hu v hv
  rw [NNReal.coe_one, one_mul]
  obtain ⟨hbu, hfu, -⟩ := p.sol_spec (mem_closedBall_zero_iff.mp hu)
  obtain ⟨hbv, hfv, -⟩ := p.sol_spec (mem_closedBall_zero_iff.mp hv)
  exact p.dist_fixed hbu hbv hfu hfv

lemma sol_eq (v : ℕ → E × F) (hv : ∀ n, ‖v n‖ ≤ p.R)
    (h : ∀ n, v (n + 1) = p.f n (v n)) : (p.sol (v 0).1 : ℕ → E × F) = v := by
  let y : X := .ofNormedAddCommGroupDiscrete v p.R hv
  have hy : ‖y‖ ≤ p.R := BoundedContinuousFunction.norm_le_of_nonempty.mpr hv
  have fy : p.T (v 0).1 y = y := (p.fixed_iff hy).mpr ⟨rfl, h⟩
  obtain ⟨hb, hf, -⟩ := p.sol_spec ((norm_fst_le _).trans (hv 0))
  have hd := p.dist_fixed hb hy hf fy
  rw [dist_self, dist_le_zero] at hd
  rw [hd]
  rfl

end Problem

lemma exists_margin {a b : ℝ} (ha : a < 1) (hb : b < 1) :
    ∃ ε : ℝ, 0 < ε ∧ max a b + ε + ε < 1 := by
  obtain ⟨δ, hδ, h⟩ := exists_between (sub_pos.mpr (max_lt ha hb))
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  rw [add_assoc, add_halves]
  exact lt_sub_iff_add_lt'.mp h

variable [CompleteSpace E] [CompleteSpace F]

/-- Bounded orbits, with continuity in the boundary value at time zero. -/
theorem bounded_orbits (A : E →L[ℝ] E) (B : F ≃L[ℝ] F)
    (hA : ‖A‖ < 1) (hB : ‖B.symm.toContinuousLinearMap‖ < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ R : ℝ, 0 < R →
      ∀ f : ℕ → E × F → E × F,
        (∀ n x, ‖x‖ ≤ R → ∀ y, ‖y‖ ≤ R →
          ‖f n y - f n x - (A.prodMap B.toContinuousLinearMap) (y - x)‖ ≤ ε * ‖y - x‖) →
        (∀ n, ‖f n 0‖ ≤ ε * R) →
        Tendsto (fun n => f n 0) atTop (𝓝 0) →
        ∃ v : E → ℕ → E × F,
          (∀ u, ‖u‖ ≤ R →
            (v u 0).1 = u ∧
            (∀ n, ‖v u n‖ ≤ R) ∧
            (∀ n, v u (n + 1) = f n (v u n)) ∧
            Tendsto (v u) atTop (𝓝 0)) ∧
          ContinuousOn (fun u => v u 0) (Metric.closedBall 0 R) := by
  obtain ⟨ε, hε, hm⟩ := exists_margin hA hB
  refine ⟨ε, hε, ?_⟩
  intro R hR f ha h0 ht
  let p : Problem E F := ⟨A, B, R, ε, f, hR, hε, hm, fun n _ _ hx hy => ha n _ hx _ hy, h0, ht⟩
  refine ⟨fun u => p.sol u, ?_, (continuous_eval_const 0).comp_continuousOn p.continuousOn_sol⟩
  intro u hu
  obtain ⟨hb, hf, ht'⟩ := p.sol_spec hu
  obtain ⟨hu', ho⟩ := (p.fixed_iff hb).mp hf
  exact ⟨hu', BoundedContinuousFunction.norm_le_of_nonempty.mp hb, ho, ht'⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Crease.Stable
