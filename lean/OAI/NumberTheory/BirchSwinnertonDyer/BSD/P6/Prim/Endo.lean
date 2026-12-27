module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Curve
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.NatHom.LieHomOver
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HomDescent
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.ElementaryTorsion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.AnalyticHom
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LatticeComplex

/-!
# Endomorphisms realized by lattice preservation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim

open Common
open Nat (Primes)

open CategoryTheory
variable {E : EC ℚ} {K L : Type} [Field K] [Field L] [Algebra ℚ K] [Algebra ℚ L]

abbrev Ends (E : EC ℚ) (K : Type) [Field K] [Algebra ℚ K] :=
  End (E.toGS.bc (algebraMap ℚ K))

theorem map_lie_scalar (u : Ends E K) (i : K →ₐ[ℚ] L) (c : K) :
    (u.mapOver i).lie = i c • LinearMap.id ↔ u.lie = c • LinearMap.id := by
  constructor
  · intro h
    apply LinearMap.ext; intro x
    apply E.lieMapOver_injective i i.injective
    rw [← u.mapOver_lie, h]
    simp [GS.lieMapOver_smul]
  · intro h
    apply E.lie_ext
    intro x
    rw [← E.lieMapOver_lieExtend i, u.mapOver_lie, h]
    simp [GS.lieMapOver_smul]

theorem ends_ext (i : K →ₐ[ℚ] ℂ) {u v : Ends E K} (h : u.lie = v.lie) : u = v := by
  have hl : (u.mapOver i).lie = (v.mapOver i).lie := by
    apply E.lie_ext
    intro x
    rw [← E.lieMapOver_lieExtend i, u.mapOver_lie, v.mapOver_lie, h]
  apply GS.mapOver_injective i
  apply GS.hom_ext_ac (a := RingHom.id ℂ)
  intro x
  obtain ⟨z, rfl⟩ := E.surjective_expOver_complex x
  refine ((u.mapOver i).app_exp z).trans ?_
  rw [hl]
  exact ((v.mapOver i).app_exp z).symm

theorem endo_of_lattice {F : IntermediateField ℚ Qa} (c : F)
    (h : ∀ x, E.expOver ℂ x = 0 → E.expOver ℂ (qbarComplex c • x) = 0) :
    ∃ u : Ends E F, u.lie = c • LinearMap.id := by
  let X := E.toAV.bc (algebraMap ℚ ℂ)
  obtain ⟨u, hu⟩ := X.hom_of_lattice X (qbarComplex c • LinearMap.id) (fun x hx => h x hx)
  have desc (j : ℚ →+* ℂ) (he : qbarComplex.toRingHom.comp (algebraMap ℚ Qa) = j)
      (w : End (E.toGS.bc j)) : ∃ v : Ends E Qa, v.bcMap _ he = w := by
    subst j
    let Y := E.toAV.bc (algebraMap ℚ Qa)
    exact Y.hom_desc_ac Y qbarComplex.toRingHom w
  obtain ⟨v,hv⟩ := desc _ qbarComplex.comp_algebraMap u
  have hl : v.lie = c.val • LinearMap.id := (map_lie_scalar v qbarComplex c).mp (by
    change (v.mapOver qbarComplex) = u at hv
    rw [hv, hu])
  obtain ⟨w,hw⟩ := GS.hom_descent_extendOver F v (fun σ => by
    apply ends_ext qbarComplex
    have hs := (map_lie_scalar v (σ.restrictScalars ℚ).toAlgHom c).mpr hl
    exact hs.trans (by rw [hl, show (σ.restrictScalars ℚ).toAlgHom c.val = c.val from σ.commutes c]))
  refine ⟨w, (map_lie_scalar w (IsScalarTower.toAlgHom ℚ F Qa) c).mp ?_⟩
  change (w.extendOver Qa).lie = _
  rw [hw]; exact hl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim
