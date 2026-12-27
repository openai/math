module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.MarkChart
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PadicLog
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SelmerKummer
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.LeftExact
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Naturality and kernels

Once logarithmic comparison is known, naturality follows by functoriality
of Kummer and uniqueness of Frobenius-fixed lifts.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Function
open scoped TensorProduct

namespace BSD.Common

open Hodge
namespace GS

variable {p : Nat.Primes} (K : Base p) {Y Z W : GS K}
    [Y.IsSemiAV] [Z.IsSemiAV] [W.IsSemiAV]

lemma exists_nsmul_padicLog (t : Y.Lie) :
    ∃ (n : ℕ) (x : Y.bounded), n ≠ 0 ∧ Y.padicLog x = n • t := by
  have hp : ‖(p.val : K)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap']
    exact Padic.norm_p_lt_one
  obtain ⟨k,x,h⟩ := (Y.eventually_exists_padicLog p hp t).exists
  exact ⟨_, x, pow_ne_zero _ p.prop.ne_zero, h⟩

lemma IsLieChart.eq_chart {e} (h : IsLieChart K Y e) : e = Y.lieChart K := by
  refine LinearEquiv.ext fun t => ?_
  obtain ⟨n,x,hn,hx⟩ := exists_nsmul_padicLog K (e t)
  obtain ⟨c,hc⟩ := Y.exists_isKummer p x.val
  have h' := (Y.hasLog K x c hc).unique (h x c hc) (Y.lieComparison K).noCrisFixed
  apply smul_right_injective _ (show (n : K) ≠ 0 by exact_mod_cast hn)
  rw [hx, map_nsmul, map_nsmul, LinearEquiv.symm_apply_apply] at h'
  simpa only [Nat.cast_smul_eq_nsmul, map_nsmul, LinearEquiv.apply_symm_apply] using
    congrArg (Y.lieChart K) h'

lemma lieChart_map (u : Y ⟶ Z) (t : Tangent K (Y.VpRep p)) :
    Z.lieChart K (Tangent.map K (u.onVpRep p) t) = u.lie (Y.lieChart K t) := by
  obtain ⟨n,x,hn,hx⟩ := exists_nsmul_padicLog K (Y.lieChart K t)
  obtain ⟨c,hc⟩ := Y.exists_isKummer p x.val
  have h := ((Y.hasLog K x c hc).map (u.onVpRep p)).unique
    (Z.hasLog K (u.bounded x) _ (hc.map u)) (Z.lieComparison K).noCrisFixed
  apply smul_right_injective _ (show (n : K) ≠ 0 by exact_mod_cast hn)
  simpa only [u.padicLog_bounded, hx, map_nsmul, Nat.cast_smul_eq_nsmul,
      LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply] using
    congrArg (Z.lieChart K) h

abbrev NatHom.onDR (u : Y ⟶ Z) : DR K (Y.VpRep p) →ₗ[K] DR K (Z.VpRep p) :=
  DR.map K (u.onVpRep p)

lemma lieChart_onDR (u : Y ⟶ Z) (d : DR K (Y.VpRep p)) :
    Z.lieChart K (Tangent.mk K _ (u.onDR K d)) =
      u.lie (Y.lieChart K (Tangent.mk K _ d)) := by
  rw [← lieChart_map, Tangent.map_mk]

private lemma vpLeft (u : Y ⟶ Z) (hu : Injective (u.onPts (AlgebraicClosure K))) :
    Injective (u.onVpRep p).hom :=
  Module.Flat.lTensor_preserves_injective_linearMap _ (Tate.map_injective _ hu)

lemma injective_onDR (u : Y ⟶ Z) (hu : Injective (u.onPts (AlgebraicClosure K))) :
    Injective (u.onDR K) :=
  D.map_injective _ (vpLeft K u hu)

lemma exact_onDR (u : Y ⟶ Z) (v : Z ⟶ W)
    (hu : Injective (u.onPts (AlgebraicClosure K)))
    (h : Exact (u.onPts (AlgebraicClosure K)) (v.onPts (AlgebraicClosure K))) :
    Exact (u.onDR K) (v.onDR K) :=
  D.map_exact _ (vpLeft K u hu) (Module.Flat.lTensor_exact _ (Tate.map_exact _ _ hu h))

lemma onDR_mem_fil_iff (u : Y ⟶ Z) (hu : Injective (u.onPts (AlgebraicClosure K)))
    (i : ℤ) (d : DR K (Y.VpRep p)) :
    u.onDR K d ∈ DR.fil K _ i ↔ d ∈ DR.fil K _ i :=
  DR.map_mem_fil_iff (vpLeft K u hu) _ _

end GS

open P4

variable {Y Z : GS ℚ} [Y.IsSemiAV] [Z.IsSemiAV] (p : Nat.Primes)

namespace GS

lemma vpCofIsoAt_cof (ℓ : Nat.Primes) (u : Y ⟶ Z) :
    u.cof.atPrimeV p ℓ ≫ (Z.vpCofIsoAt p ℓ).hom =
      (Y.vpCofIsoAt p ℓ).hom ≫ (u.bc (algebraMap ℚ ℚ_[p])).onVpRep ℓ := by
  refine CRep.hom_ext fun x => ?_
  rw [CRep.hom_comp, CRep.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
    Coeff.Hom.atPrimeV_apply]
  unfold vpCofIsoAt
  rw [vpCofIsoOver_apply, vpCofIsoOver_apply, u.vpCofIso_cof_apply]
  exact resVp_natural ..

lemma cofLieChart_map (u : Y ⟶ Z) (t : Tangent (base p) (Y.cof.localRep p).V) :
    Z.cofLieChart p (Tangent.map (base p) (u.cof.localV p) t) =
      u.lieOver ℚ_[p] (Y.cofLieChart p t) := by
  change lieChart (base p) _ (Tangent.map _ (Z.vpCofIsoAt p p).hom
    (Tangent.map _ (u.cof.atPrimeV p p) t)) = _
  rw [← LinearMap.comp_apply, ← Tangent.map_comp, vpCofIsoAt_cof,
    Tangent.map_comp, LinearMap.comp_apply, lieChart_map]
  rfl

end GS

namespace OneMotive

variable {a b : Shape} (M : OneMotive Y a) {N : OneMotive Z b}
    {u : Y ⟶ Z} {d : Matrix b a ℤ}

lemma cofLieChart_map (h : M.IsMap N u d) (t : Tangent (base p) (M.cof.localRep p).V) :
    N.cofLieChart p (Tangent.map (base p) ((M.map N u d h).localV p) t) =
      u.lieOver ℚ_[p] (M.cofLieChart p t) := by
  obtain ⟨t,rfl⟩ := (M.tangent_bijective p).surjective t
  rw [← LinearMap.comp_apply, ← Tangent.map_comp, ← Coeff.comp_localV,
    M.ι_map N h, Coeff.comp_localV, Tangent.map_comp, LinearMap.comp_apply,
    cofLieChart_map_ι, cofLieChart_map_ι, GS.cofLieChart_map]

lemma cofLieChart_map_symm (h : M.IsMap N u d) (x : Y.LieOver ℚ_[p]) :
    Tangent.map (base p) ((M.map N u d h).localV p) ((M.cofLieChart p).symm x) =
      (N.cofLieChart p).symm (u.lieOver ℚ_[p] x) := by
  apply (N.cofLieChart p).injective
  rw [cofLieChart_map, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

end OneMotive
end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
