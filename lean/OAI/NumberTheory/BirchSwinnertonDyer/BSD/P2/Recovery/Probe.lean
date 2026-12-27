module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Recovery.Kernel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Formula
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.HS
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.FourierTransform

/-!
# Probes

For a subgroup `H` of the level group: equal weight on its
colors, then translate by time and color. Take H bottom for
the multiplicity experiment. Computation of spectral matrices.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Recovery

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory Filter P1 Common Finset
open scoped ContDiff Topology BigOperators Classical Matrix Matrix.Norms.Frobenius ComplexConjugate

section

variable {G : Type} [Group G] [Fintype G]
variable (H : Subgroup G) (r : Irr G)

def fixedDim : ℕ := Module.finrank ℂ (r.rep.pull H.subtype).invariants

def projector : r.Mat := (Nat.card H : ℂ)⁻¹ • ∑ h : H, r.matrix h

def color (g : G) : ℂ := (projector H r * r.matrix g⁻¹).trace

private lemma adh : (projector H r)ᴴ = projector H r := by
  simp [projector, Matrix.conjTranspose_sum, ← r.matrix_inv]
  exact Equiv.sum_comp (Equiv.inv H) (fun h : H => r.matrix h)

private lemma idm : projector H r * projector H r = projector H r := by
  have h (x : H) : r.matrix x * projector H r = projector H r := by
    rw [projector, Matrix.mul_smul, mul_sum]
    simp_rw [← map_mul]
    congr 1
    exact Equiv.sum_comp (Equiv.mulLeft x) (fun h : H => r.matrix h)
  conv_lhs => lhs; rw [projector]
  rw [Matrix.smul_mul, sum_mul]
  simp_rw [h]
  rw [sum_const, card_univ, ← Nat.card_eq_fintype_card, ← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀]
  exact_mod_cast Nat.card_pos.ne'

lemma fixedDim_char :
    (fixedDim H r : ℂ) = (Nat.card H : ℂ)⁻¹ * ∑ h : H, r.char h := by
  rw [fixedDim, ← Representation.character_invariants_dim, ← r.character_rep]
  rfl

private lemma tr : (projector H r).trace = fixedDim H r := by
  simp [fixedDim_char, projector, Matrix.trace_sum]

lemma color_one : color H r 1 = fixedDim H r := by
  simpa [color] using tr H r

lemma projector_bot : projector ⊥ r = 1 := by
  have h : (default : (⊥ : Subgroup G)) = 1 := Subsingleton.elim ..
  simp [projector,h]

lemma color_bot (g : G) : color ⊥ r g = r.char g⁻¹ := by simp [color,projector_bot]

private lemma color_char (g : G) :
    color H r g = (Nat.card H : ℂ)⁻¹ * ∑ h : H, r.char (h * g⁻¹) := by
  simp [color,projector, sum_mul, Matrix.trace_sum, ← map_mul]

lemma color_star (g : G) : color H (star r) g = conj (color H r g) := by
  simp [color_char]

lemma mode_norm (g : G) :
    ‖projector H r * r.matrix g⁻¹‖ ^ 2 = fixedDim H r := by
  rw [norm_mul_of_unitary, matrix_norm_sq, adh, idm, tr, Complex.natCast_re]
  rw [← r.matrix_inv, ← map_mul, mul_inv_cancel, map_one]

open scoped HilbertSchmidt in
lemma mode_inner (g : G) :
    inner ℂ (projector H r * r.matrix 1⁻¹) (projector H r * r.matrix g⁻¹) = color H r g := by
  rw [inv_one, map_one, mul_one, inner_matrix_complex, adh, Matrix.trace_mul_cycle, idm]
  rfl

open scoped HilbertSchmidt in
lemma color_norm (g : G) : ‖color H r g‖ ≤ fixedDim H r := by
  rw [← mode_inner]
  refine (norm_inner_le_norm ..).trans ?_
  nlinarith [mode_norm H r 1, mode_norm H r g, sq_nonneg (‖projector H r * r.matrix 1⁻¹‖ -
    ‖projector H r * r.matrix g⁻¹‖)]

lemma sum_coset {A : Type*} [AddCommMonoid A] (g : G) (f : G → A)
    (hf : ∀ x, g⁻¹*x ∉ H → f x = 0) :
    ∑ x, f x = ∑ h : H, f (g*h⁻¹) := by
  symm
  refine Fintype.sum_of_injective (fun h : H => g*h⁻¹) ?_ _ f ?_ (fun _ => rfl)
  · intro h h' e
    exact Subtype.ext (inv_injective (mul_left_cancel e))
  · intro x hx
    refine hf x (fun h => hx ⟨⟨_, H.inv_mem h⟩, ?_⟩)
    simp

end

namespace Kernel

variable (k : Kernel)
variable {F : Type} [Field F] [NumberField F] [IsGalois ℚ F]
variable (jF : F →ₐ[ℚ] Qbar) (H : Subgroup Gal(F/ℚ)) (a : ℝ) (g : Gal(F/ℚ))

/-- Formula in thickness units on the level. -/
def raw (z : TimeType Gal(F/ℚ)) : ℝ :=
  if g⁻¹*z.g ∈ H then Real.exp (-z.t/2) * (H.index * k.f (z.t - a)) else 0

omit [IsGalois ℚ F] in
lemma raw_radius (z : TimeType Gal(F/ℚ)) (hz : k.raw H a g z ≠ 0) :
    |z.t - a| ≤ k.radius := by
  apply k.support
  intro h
  simp [raw, h] at hz

/-- Translated probing seam (`p_{a,g}`). -/
def probe : Seam :=
  Seam.ofCompact (fun z ↦ k.raw H a g ⟨z.t, GalAbs.quotient jF z.g⟩)
    (let ⟨L,h⟩ := Level.exists_factors_quotient jF
     ⟨L, fun _ _ he ↦ congrArg (k.raw H a g)
       (TimeType.ext (let t := congrArg TimeType.t he; t) (h (congrArg TimeType.g he)))⟩)
    (by
      intro h
      simp only [raw]
      change ContDiff ℝ ∞ (fun t ↦ if g⁻¹*GalAbs.quotient jF h ∈ H then Real.exp (-t/2) *
        (H.index * k.f (t-a)) else 0)
      have := k.smooth
      split <;> fun_prop)
    ⟨k.radius + |a|,fun z hz ↦
      (show |z.t| ≤ |z.t - a| + |a| by simpa using abs_sub_le z.t a 0).trans
        (add_le_add (k.raw_radius H a g ⟨z.t, GalAbs.quotient jF z.g⟩ hz) le_rfl)⟩

lemma probe_apply (z : TimeAxis) :
    k.probe jF H a g z = k.raw H a g ⟨z.t, GalAbs.quotient jF z.g⟩ := rfl

lemma probe_nonneg : 0 ≤ k.probe jF H a g := by
  rw [Seam.nonneg_def]
  intro z
  rw [probe_apply, raw]
  split
  · exact mul_nonneg (Real.exp_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (k.nonneg _))
  · rfl

lemma probe_support (z : TimeAxis) (hz : k.probe jF H a g z ≠ 0) :
    |z.t - a| ≤ k.radius :=
  k.raw_radius H a g ⟨z.t, GalAbs.quotient jF z.g⟩ hz

lemma probe_compact : (k.probe jF H a g).Compact :=
  Seam.compact_ofCompact ..

omit [IsGalois ℚ F] in
/-- The seam used is the translate in the corollary. -/
lemma probe_translate (t : ℝ) (h : Gal(F/ℚ)) :
    k.raw H a g ⟨t,h⟩ = Real.exp (-a/2) * k.raw H 0 1 ⟨t-a, g⁻¹*h⟩ := by
  rw [raw, raw]
  simp only [inv_one, one_mul, sub_zero]
  split
  · rw [← mul_assoc (Real.exp (-a/2)), ← Real.exp_add]
    ring_nf
  · rw [mul_zero]

def probe_signal (h : Gal(F/ℚ)) (t : ℝ) : ℝ :=
  if g⁻¹*h ∈ H then H.index * k.f (t-a) else 0

lemma modulates : (k.probe jF H a g).Modulates jF (k.probe_signal H a g) := by
  intro z
  rw [Profile.bal, probe_apply, raw, probe_signal]
  dsimp only
  split
  · rw [← mul_assoc, ← Real.exp_add]
    simp [neg_div]
  · rw [mul_zero]

omit [IsGalois ℚ F] in
/-- The matrix of the probe. -/
lemma probe_fourier (r : Irr Gal(F/ℚ)) (y : ℝ) :
    P1.fourier r (k.probe_signal H a g) (center y) =
      (Complex.exp (Complex.I*y*a) * k.theta y) • (projector H r * r.matrix g⁻¹) := by
  rw [fourier, fourierC, Irr.fourier_apply, sum_coset H g]
  · simp only [probe_signal, InvMemClass.coe_inv, inv_mul_cancel_left, Subgroup.inv_mem_iff,
      SetLike.coe_mem, ↓reduceIte,
      mul_inv_rev, inv_inv, map_mul, show center y - 1/2 = Complex.I*y by unfold center; ring]
    push_cast
    simp_rw [laplace_const_mul, laplace_shift (fun t ↦ (k.f t : ℂ)), k.lap]
    rw [← smul_sum, ← sum_mul, projector, Matrix.smul_mul, smul_smul, smul_smul]
    congr 1
    have hn : (H.index : ℂ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := Gal(F/ℚ) ⧸ H)).ne'
    rw [← H.index_mul_card, Nat.cast_mul]
    field_simp
  · intro x hx
    simp [probe_signal,hx,laplace]

end Kernel
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Recovery
