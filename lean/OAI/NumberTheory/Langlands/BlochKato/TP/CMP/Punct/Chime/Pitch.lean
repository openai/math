module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Carillon
import OAI.ArithmeticGeometry.Langlands.CycloRes
import OAI.NumberTheory.Langlands.CycloFrob
import OAI.NumberTheory.Langlands.MaxUnram
import OAI.NumberTheory.Langlands.PlacesBasic
import OAI.NumberTheory.Langlands.PlacesRational

/-!
# The colors tuning with arithmetic Frobenius
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct

namespace Chime

open ArithmeticGeometry.Langlands

open Function Multiplicative

variable {ℓ : ℕ} [Fact ℓ.Prime]
variable (res : Bell.Residues) (v : FinPlace ℚ) (hv : v.p.val ≠ ℓ)
include res hv

private lemma up (f : ClosureHom ℚ v.Comp) {g : AbsGal v.Comp} (n : ℕ)
    (h : AbsGal.degree _ g = ofAdd (n : ZHat)) :
    (pale ℓ (f.galMap g)).val = v.p.val ^ n := by
  change PadicInt.toZModPow 2 (cyclo ℚ ℓ (f.galMap g)).val = _
  rw [cyclo_galMap,cyclo_of_degree _ n h,res v,v.q_rat,map_natCast,Nat.cast_pow]
  rwa [v.resChar_comp]

private lemma fixed (f : ClosureHom ℚ v.Comp) {g : AbsGal v.Comp}
    (h : AbsGal.degree _ g = 1) :
    pale ℓ (f.galMap g) = 1 :=
  Units.ext ((up res v hv f 0 (by rwa [Nat.cast_zero])).trans (pow_zero _))

private lemma frob (f : ClosureHom ℚ v.Comp) :
    (pale ℓ (f.galMap (AbsGal.aFrob v.Comp))).val = v.p.val :=
  (up res v hv f 1 (by simp)).trans (pow_one _)

private theorem tuned : Tuned ℓ v := by
  let j : ClosureHom ℚ v.Comp := v.toPlace.loc
  constructor
  · let φ := shade ℓ (j.galMap (AbsGal.aFrob v.Comp))
    have e : φ.val.val = v.p.val := frob res v hv j
    refine ⟨φ,e,fun f w => ?_⟩
    have same : φ.val = pale ℓ (f.galMap (AbsGal.aFrob v.Comp)) :=
      Units.ext (e.trans (frob res v hv f).symm)
    rw [same,← map_zpow,← map_zpow,← mul_inv_eq_one,
      ← map_inv,← map_inv,← map_mul,← map_mul]
    apply fixed res v hv
    apply toAdd.injective
    rw [map_mul,map_inv,map_zpow,AbsGal.degree_aFrob,toAdd_mul,toAdd_inv,toAdd_zpow,
      LocalWeil.degree_toGalois]
    simp
  rintro p rfl B
  by_contra! h
  have m : j.bar B.α ∈ maxUnram _ := by
    refine (IntermediateField.mem_fixedField_iff _ _).mpr (fun g hg => ?_)
    rw [← j.bar_galMap,h _ (fixed res v hv j hg)]
  obtain ⟨y,e⟩ := exists_norm_eq_maxUnram m
  apply Bell.unpitched (ℓ := ℓ) v y
  rw [norm_pow,← e,← norm_pow,← map_pow,B.pow,map_natCast]
  simpa using norm_algebraMap'' (L := AlgClosure v.Comp) (v.p.val : v.Comp)

omit hv in
theorem played {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [StabProjection K] : Rings K ℓ :=
  rings res (tuned res)

end Chime
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
