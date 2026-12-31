module

import Mathlib.Analysis.InnerProductSpace.Dual
public import OAI.NumberTheory.Langlands.Arch.Spherical.Levi

/-!
# Compact average manipulations
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Arch.Spherical

open MeasureTheory.Langlands

open _root_.MeasureTheory HilbRep
open scoped InnerProductSpace

variable {X K : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
  [CompactSpace K] [SecondCountableTopology K]

public lemma via_shift [Group K] [IsTopologicalGroup K]
    (F G : K → ℝ) (g : Continuous G)
    (k : X → K)
    (D : K → X → ℝ) (c : Continuous (Function.uncurry D))
    (eq : ∀ l x, F (k x * l) = D l x)
    (h : ∀ l, (∫ x, D l x ∂μ) ≤ G l) :
    (∫ l, F l ∂haarProb _) ≤ ∫ l, G l ∂haarProb _ := by
  have m := integral_mono (μ:=haarProb K) (ci (ca (μ:=μ) c)) (ci g) h
  rw [integral_integral_swap (ci c)] at m
  simp_rw [← eq, integral_mul_left_eq_self] at m
  simpa using m

public lemma pair_energy [Group K] [IsTopologicalGroup K]
    {f g : K → ℝ} (cf : Continuous f) (cg : Continuous g) :
    (∫ k : K × K, f k.1 + g k.2 ∂haarProb _) =
    (∫ k, f k ∂haarProb _) + (∫ k, g k ∂haarProb _) := by
  rw [integral_add (ci (cf.comp' continuous_fst)) (ci (cg.comp' continuous_snd)),
    haarProb_prod, integral_fun_fst, integral_fun_snd]
  simp

public lemma shuffle [Group K] [IsTopologicalGroup K]
    (F : K → K × K → ℝ) (c : Continuous (Function.uncurry F)) :
    (∫ k : K × K, ∫ z, F (z * k.1) (z,k.2) ∂haarProb _ ∂haarProb _) =
    ∫ u, ∫ k, F u k ∂haarProb _ ∂haarProb _ := by
  have aux (k : K × K) :
      (∫ z, F (z*k.1) (z,k.2) ∂haarProb _) =
      ∫ u, F u (u*k.1⁻¹,k.2) ∂haarProb _ := by
    conv_rhs => rw [← integral_mul_right_eq_self _ k.1]
    simp
  simp_rw [aux]
  have d : Continuous (fun p : (K × K) × K => F p.2 (p.2*p.1.1⁻¹,p.1.2)) :=
    c.comp (show Continuous (fun p : (K × K) × K => (p.2,(p.2*p.1.1⁻¹,p.1.2))) by fun_prop)
  rw [integral_integral_swap (ci d)]
  congr 1
  ext u
  have f : Continuous (F u) := c.comp (continuous_const.prodMk continuous_id)
  have f' : Continuous (fun k : K × K => F u (u*k.1⁻¹,k.2)) :=
    f.comp (show Continuous (fun k : K × K => (u*k.1⁻¹,k.2)) by fun_prop)
  rw [haarProb_prod, integral_prod _ (ci f'), integral_prod _ (ci f)]
  conv_rhs => rw [← integral_mul_left_eq_self _ u, ← integral_inv_eq_self]

omit [TopologicalSpace X] [BorelSpace X] [CompactSpace X] [IsProbabilityMeasure μ] in
public lemma bilinear {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (ρ : X → V →L[ℂ] V) (C : ℝ)
    (h : ∀ w v, (∫ x, ‖⟪w,ρ x v⟫_ℂ‖ ∂μ) ≤ C * (‖w‖^2 + ‖v‖^2))
    (L : V →L[ℂ] ℂ) (v : V) :
    (∫ x, ‖L (ρ x v)‖ ∂μ) ≤ 2*C * ‖L‖ * ‖v‖ := by
  obtain ⟨w,rfl⟩ := (InnerProductSpace.toDual ℂ V).surjective L
  simp only [InnerProductSpace.toDual_apply_apply, LinearIsometryEquiv.norm_map]
  by_cases w0 : w = 0
  · simp [w0]
  by_cases v0 : v = 0
  · simp [v0]
  have wp := norm_pos_iff.mpr w0
  have vp := norm_pos_iff.mpr v0
  have m := h w ((↑(‖w‖ / ‖v‖) : ℂ) • v)
  simp only [map_smul,inner_smul_right,norm_mul,norm_smul,Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (div_pos wp vp), integral_const_mul] at m
  field_simp at m
  linarith

end OAI.NumberTheory.Langlands.Arch.Spherical
