module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Homogeneous estimates by compactness

Suppose `F`, `G`, `H` are continuous real functions of parameters and of a state vector
(finite-dimensional), two-homogeneous in the state vector (no polynomial assumption).
Suppose `G ≥ 0` and
`F < 0` on `{G = 0}` away from the zero section. If the parameter space is compact,
`F + K⁻¹ H ≤ K G` for all large `K`, strictly away from the zero section. Same on a closed
conic subset of state space. This is `ClosedConic.penalty`.

Applied repeatedly in the gate bulk argument: the state is a finite tower of jets with
the algebraic stencil symmetry. Strict damping is verified on degenerate directions.
The penalties then give strict damping everywhere after modulating the multiplier,
and robustness with square error. The simpler lemma `Quad.dominate` suffices to compare
energy with norm squared.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate

set_option autoImplicit false

@[expose] public section

open Filter Set Topology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {V W E D : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- Continuous family of degree-two homogeneous maps. -/
structure Quad (F : X → W → E) : Prop where
  cont : Continuous (fun p : X × W => F p.1 p.2)
  smul : ∀ x (c : ℝ) w, F x (c • w) = c ^ 2 • F x w

namespace Quad

variable {F F' : X → W → E}

theorem at_zero (h : Quad F) (x : X) : F x 0 = 0 := by
  simpa using h.smul x 0 0

theorem pull (h : Quad F) {x : Y → X} (hx : Continuous x) :
    Quad (fun y => F (x y)) where
  cont := h.cont.comp ((hx.comp continuous_fst).prodMk continuous_snd)
  smul y := h.smul (x y)

theorem pre (h : Quad F) (L : V →L[ℝ] W) : Quad (fun x v => F x (L v)) where
  cont := h.cont.comp (continuous_fst.prodMk (L.continuous.comp continuous_snd))
  smul x c v := by rw [map_smul, h.smul]

theorem map (h : Quad F) {L : X → E →L[ℝ] D} (hL : Continuous L) :
    Quad (fun x w => L x (F x w)) where
  cont := (hL.comp continuous_fst).clm_apply h.cont
  smul x c w := by rw [h.smul, map_smul]

theorem coord {ι : Type} [Fintype ι] {F : X → W → (ι → E)}
    (h : Quad F) (i : ι) : Quad (fun x w => F x w i) where
  cont := (continuous_apply i).comp h.cont
  smul x c w := by rw [h.smul, Pi.smul_apply]

theorem scale (h : Quad F) {a : X → ℝ} (ha : Continuous a) :
    Quad (fun x w => a x • F x w) where
  cont := (ha.comp continuous_fst).smul h.cont
  smul x c w := by rw [h.smul, smul_comm]

theorem add (h : Quad F) (h' : Quad F') : Quad (fun x w => F x w + F' x w) where
  cont := h.cont.add h'.cont
  smul x c w := by rw [h.smul, h'.smul, smul_add]

theorem neg (h : Quad F) : Quad (fun x w => -F x w) where
  cont := h.cont.neg
  smul x c w := by rw [h.smul, smul_neg]

theorem zero : Quad (fun (_ : X) (_ : W) => (0 : E)) where
  cont := continuous_const
  smul _ _ _ := (smul_zero _).symm

theorem norm (h : Quad F) : Quad (fun x w => ‖F x w‖) where
  cont := h.cont.norm
  smul x c w := by
    rw [h.smul, norm_smul, Real.norm_of_nonneg (sq_nonneg c), smul_eq_mul]

theorem normSq : Quad (fun (_ : X) (w : W) => ‖w‖ ^ 2) where
  cont := continuous_snd.norm.pow 2
  smul x c w := by rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, smul_eq_mul]

end Quad

/-- A closed set invariant under scalar multiplication. -/
structure ClosedConic (S : Set W) : Prop where
  closed : IsClosed S
  smul : ∀ c : ℝ, ∀ {w}, w ∈ S → c • w ∈ S

namespace ClosedConic

theorem whole : ClosedConic (univ : Set W) := ⟨isClosed_univ, by simp⟩

theorem prod {S : Set W} {T : Set V} (h : ClosedConic S) (h' : ClosedConic T) :
    ClosedConic (S ×ˢ T) where
  closed := h.closed.prod h'.closed
  smul c _ hw := ⟨h.smul c hw.1, h'.smul c hw.2⟩

variable [CompactSpace X]

private theorem penalty_compact {F G H : X → ℝ}
    (hF : Continuous F) (hG : Continuous G) (hH : Continuous H)
    (nn : ∀ x, 0 ≤ G x) (neg : ∀ x, G x = 0 → F x < 0) :
    ∀ᶠ K : ℝ in atTop, ∀ x, F x + K⁻¹ * H x < K * G x := by
  suffices h : ∀ᶠ p : ℝ × X in atTop ×ˢ 𝓝ˢ univ,
      F p.2 + p.1⁻¹ * H p.2 < p.1 * G p.2 from
    h.curry.mono fun _ hp x => hp.self_of_nhdsSet x (mem_univ _)
  rw [isCompact_univ.prod_nhdsSet_eq_biSup, eventually_iSup]
  intro x
  rw [eventually_iSup]
  intro _
  have hK : Tendsto Prod.fst ((atTop : Filter ℝ) ×ˢ 𝓝 x) atTop := tendsto_fst
  have hx : Tendsto Prod.snd ((atTop : Filter ℝ) ×ˢ 𝓝 x) (𝓝 x) := tendsto_snd
  have lhs : Tendsto (fun p : ℝ × X => F p.2 + p.1⁻¹ * H p.2)
      (atTop ×ˢ 𝓝 x) (𝓝 (F x)) := by
    simpa only [Function.comp_apply, zero_mul, add_zero] using
      ((hF.tendsto x).comp hx).add ((tendsto_inv_atTop_zero.comp hK).mul ((hH.tendsto x).comp hx))
  rcases (nn x).eq_or_lt with h | h
  · filter_upwards [lhs.eventually (gt_mem_nhds (neg x h.symm)),
      hK.eventually (eventually_ge_atTop 0)] with p hp hpK
    exact lt_of_lt_of_le hp (mul_nonneg hpK (nn _))
  obtain ⟨b, hb⟩ := exists_gt (F x)
  filter_upwards [lhs.eventually (gt_mem_nhds hb),
    (hK.atTop_mul_pos h ((hG.tendsto x).comp hx)).eventually (eventually_ge_atTop b)]
    with p hp hp'
  exact lt_of_lt_of_le hp hp'

variable [FiniteDimensional ℝ W] {S : Set W} {F G H : X → W → ℝ}

/-- Add a large penalty to gain strict negativity uniformly. -/
theorem penalty (hS : ClosedConic S)
    (hF : Quad F) (hG : Quad G) (hH : Quad H)
    (h : ∀ x, ∀ w ∈ S, w ≠ 0 → 0 ≤ G x w ∧ (G x w = 0 → F x w < 0)) :
    ∀ᶠ K : ℝ in atTop, ∀ x, ∀ w ∈ S, w ≠ 0 →
      F x w + K⁻¹ * H x w < K * G x w := by
  let T := Metric.sphere (0 : W) 1 ∩ S
  have : CompactSpace T :=
    isCompact_iff_compactSpace.mp ((isCompact_sphere _ _).inter_right hS.closed)
  have ht (p : X × T) := h p.1 p.2 p.2.prop.2 (by
    have : ‖p.2.val‖ = 1 := mem_sphere_zero_iff_norm.mp p.2.prop.1
    exact norm_pos_iff.mp (this.symm ▸ one_pos))
  have c : Continuous (fun p : X × T => (p.1, p.2.val)) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  filter_upwards [penalty_compact (hF.cont.comp c) (hG.cont.comp c) (hH.cont.comp c)
    (fun p => (ht p).1) (fun p => (ht p).2)] with K hK
  intro x w hw hw0
  let a := ‖w‖⁻¹
  have ha : 0 < a := inv_pos.mpr (norm_pos_iff.mpr hw0)
  have ht' : a • w ∈ T := by
    refine ⟨mem_sphere_zero_iff_norm.mpr ?_, hS.smul a hw⟩
    rw [norm_smul, Real.norm_of_nonneg ha.le]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)
  have hw' : F x (a • w) + K⁻¹ * H x (a • w) < K * G x (a • w) :=
    hK (x, ⟨a • w, ht'⟩)
  rw [hF.smul, hG.smul, hH.smul] at hw'
  simp only [smul_eq_mul] at hw'
  rw [mul_left_comm K, mul_left_comm K⁻¹, ← mul_add] at hw'
  exact lt_of_mul_lt_mul_left hw' (sq_nonneg _)

theorem penalty_le (hS : ClosedConic S)
    (hF : Quad F) (hG : Quad G) (hH : Quad H)
    (h : ∀ x, ∀ w ∈ S, w ≠ 0 → 0 ≤ G x w ∧ (G x w = 0 → F x w < 0)) :
    ∀ᶠ K : ℝ in atTop, ∀ x, ∀ w ∈ S,
      F x w + K⁻¹ * H x w ≤ K * G x w := by
  filter_upwards [hS.penalty hF hG hH h] with K hK
  intro x w hw
  rcases eq_or_ne w 0 with rfl | h0
  · simp [hF.at_zero, hG.at_zero, hH.at_zero]
  · exact (hK x w hw h0).le

end ClosedConic

/-- Uniform domination by any positive definite function. -/
theorem Quad.dominate [CompactSpace X] [FiniteDimensional ℝ W] {F G : X → W → ℝ}
    (hF : Quad F) (hG : Quad G) (pos : ∀ x w, w ≠ 0 → 0 < G x w) :
    ∀ᶠ K : ℝ in atTop, ∀ x w, F x w ≤ K * G x w := by
  have h := ClosedConic.whole.penalty_le hF hG Quad.zero fun x w _ hw =>
    ⟨(pos x w hw).le, fun hz => ((pos x w hw).ne' hz).elim⟩
  filter_upwards [h] with K hK
  intro x w
  simpa only [mul_zero, add_zero] using hK x w (mem_univ _)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate
