module

public import OAI.NumberTheory.Langlands.ArchGL.Block
public import OAI.NumberTheory.Langlands.ArchGL.Split
import OAI.NumberTheory.Langlands.ArchGL.Two
import OAI.NumberTheory.Langlands.GNS

/-!
# Discrete series symmetries

Positive central scalar acts trivially, sign twist and complex conjugation preserve.
We prove these using the distinguished coefficient.
-/

public section

noncomputable section

open scoped InnerProductSpace ComplexConjugate NNReal

namespace OAI.NumberTheory.Langlands.ArchGL

open Langlands

lemma discreteCoeff_pos_scalar_mul (m : ℕ) (g : MGL 2 ℝ) {z : ℝˣ} (hz : (0:ℝ) < z) :
    discreteCoeff m (MGL.scalar (Fin 2) z * g) = discreteCoeff m g := by
  simp [discreteCoeff, Matrix.GeneralLinearGroup.det_scalar, Matrix.scalar_apply]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hz.le, Complex.ofReal_mul,
    ← mul_assoc (2 : ℂ), mul_comm (2 : ℂ), mul_assoc]
  congr 1
  refine Eq.trans ?_ (mul_div_mul_left (c := ((z:ℝ):ℂ)) _ _ (by simp))
  congr 1
  ring

private lemma discreteCoeff_reflect (m : ℕ) (g : MGL 2 ℝ) :
    discreteCoeff m ((Two.torus (-1))⁻¹ * (g * Two.torus (-1))) = conj (discreteCoeff m g) := by
  have h : (Two.torus (-1 : ℝˣ))⁻¹ = Two.torus (-1) := by
    rw [inv_eq_of_mul_eq_one_left (show Two.torus (-1 : ℝˣ) * Two.torus (-1) = 1 by
      rw [← Two.torus_mul]; simp)]
  rw [h]
  simp [discreteCoeff, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat]
  ring

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
  (h : absDegree K = 1) (k : ℕ)

private lemma positive_sq (z : Kˣ) (hz : 0 < toReal h z) : ∃ x : Kˣ, x ^ 2 = z := by
  obtain ⟨u, hu⟩ := (toReal h).surjective (Real.sqrt (toReal h z))
  have : u ^ 2 = (z : K) := by apply (toReal h).injective; simp [hu, hz.le]
  have hu' : u ≠ 0 := by intro e; apply z.ne_zero; rw [← this, e]; simp
  exact ⟨Units.mk0 u hu', Units.ext this⟩

private lemma twistCoeff (χ : LocalChar K) (ht : ∀ z, χ (z ^ 2) = 1) (g : MGL 2 K) :
    (χ (MGL.det g) : ℂ) * discreteCoeff (k+1) ((toRealC h).mgl g) =
      discreteCoeff (k+1) ((toRealC h).mgl g) := by
  by_cases hp : 0 < toReal h (MGL.det g)
  · obtain ⟨x,hx⟩ := positive_sq h _ hp
    rw [← hx, ht]
    simp
  · have hz : ((MGL.det ((toRealC h).mgl g)) : ℝ) ≤ 0 := by
      rw [ContinuousRingEquiv.det_mgl]
      exact le_of_not_gt hp
    rw [discreteCoeff, Real.sqrt_eq_zero_of_nonpos hz]
    simp

private lemma positive_splitScalar (n : ℕ) (r : ℝ≥0ˣ) :
    0 < toReal h (splitScalar n K r) := by
  rw [splitScalar_apply, ← toReal_symm h, RingEquiv.apply_symm_apply]
  exact Real.rpow_pos_of_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr r.ne_zero)) _

lemma splitScalar_sq (hd : absDegree K = 1) (n : ℕ) (r : ℝ≥0ˣ) :
    ∃ x : Kˣ, x ^ 2 = splitScalar n K r :=
  positive_sq hd _ (positive_splitScalar hd n r)

lemma discreteCoeff_split (r : ℝ≥0ˣ) (g : MGL 2 K) :
    discreteCoeff (k+1) ((toRealC h).mgl (split 2 K r * g)) =
      discreteCoeff (k+1) ((toRealC h).mgl g) := by
  change discreteCoeff _ ((toRealC h).mgl (MGL.scalar _ (splitScalar 2 K r) * g)) = _
  rw [map_mul, ContinuousRingEquiv.mgl_scalar]
  exact discreteCoeff_pos_scalar_mul _ _ (positive_splitScalar h 2 r)

lemma iso_realDiscrete {π : HilbRep (MGL 2 K)} (hu : π.Unitary) (hi : π.Irred)
    (hc : (fun g => discreteCoeff (k+1) ((toRealC h).mgl g)) ∈ π.diagonal) :
    π.IsIso (realDiscrete h (k+1)) := by
  obtain ⟨e,he,hc'⟩ := realDiscrete_coeff h k
  obtain ⟨x,hx⟩ := hc
  refine (HilbRep.isIso_of_coeff (realDiscrete_unitary h k) hu (realDiscrete_irred h k) hi
    (x := e) (y := x) (by apply norm_ne_zero_iff.mp; simp [he]) ?_).symm
  exact fun g => (hc' g).trans (congrFun hx g).symm

lemma realDiscrete_twist (χ : LocalChar K) (hu : χ.IsUnitary) (ht : ∀ z, χ (z ^ 2) = 1) :
    ((realDiscrete h (k+1)).detTwist χ).IsIso (realDiscrete h (k+1)) := by
  apply iso_realDiscrete _ _ ((realDiscrete_unitary h k).detTwist χ hu)
    ((realDiscrete_irred h k).detTwist χ)
  obtain ⟨e,-,hc⟩ := realDiscrete_coeff h k
  refine ⟨e, funext fun g => ?_⟩
  change ⟪e, (χ (MGL.det g) : ℂ) • (realDiscrete h (k+1)).ρ g e⟫_ℂ = _
  rw [inner_smul_right, hc]
  exact twistCoeff h k χ ht g

lemma realDiscrete_conj :
    (realDiscrete h (k+1)).conj.IsIso (realDiscrete h (k+1)) := by
  have hu := realDiscrete_unitary h k
  apply iso_realDiscrete _ _ hu.conj (realDiscrete_irred h k).conj
  obtain ⟨e,-,hc⟩ := realDiscrete_coeff h k
  obtain ⟨r,hr⟩ := (toRealC h).mgl.surjective (Two.torus (-1))
  rw [HilbRep.diagonal_conj]
  refine ⟨_, ⟨(realDiscrete h (k+1)).ρ r e, rfl⟩, funext fun g => ?_⟩
  dsimp only
  rw [hu.inner_left, ← HilbRep.ρ_mul, ← HilbRep.ρ_mul, hc, map_mul, map_mul, map_inv,
    hr, mul_assoc, discreteCoeff_reflect, starRingEnd_self_apply]

lemma rep_plane_zero (k : ℕ+) :
    ((ArchBlock.plane k 0).rep K).IsIso (realDiscrete h (k.val + 1)) := by
  rw [rep_plane k _ h]
  change ((realDiscrete h _).detTwist _).IsIso _
  refine ⟨LinearIsometryEquiv.refl ℂ (realDiscrete h (k.val+1)), fun g x => ?_⟩
  rw [HilbRep.detTwist_ρ]
  simp

end OAI.NumberTheory.Langlands.ArchGL
