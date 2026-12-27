module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Res
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Reduce

/-!
# Reducing Tate representations
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
namespace BSD.Common

namespace CRep

variable {D : Type} [Group D] [TopologicalSpace D]

lemma tateProj_exact (X : CRep ℤ D) [DiscreteTopology X] (p : Nat.Primes) (n : ℕ) :
    Function.Exact (fun x => p.val ^ n • x) (X.tateProj p n) :=
  fun x => Subtype.ext_iff.trans (Tate.apply_eq_zero_iff x n)

end CRep

namespace GS

variable {K : Type} [Field K] (G : GS K)

lemma galProj_exact [G.LocallyFiniteType] (p : Nat.Primes) (n : ℕ) :
    Function.Exact (fun x => p.val ^ n • x) (G.galProj p n) :=
  G.galPts.tateProj_exact p n

variable [G.FiniteType] [G.IsSmooth] [G.GeomConnected]
  (p : Nat.Primes) [NeZero (p.val : K)]

/-- Reduction of Tate module identified with geometric torsion. -/
def modPowIso (n : ℕ) :
    (G.TpRep p).modPow n ≅ G.galPts.ctorsP p n :=
  discreteTargetIso ((G.TpRep p).modPowLift n (G.galProj p n) (fun _ => ntors.smul _)) (by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x
      obtain ⟨x,rfl⟩ := ModPow.mk_surjective p n x
      rw [CRep.modPowLift_mk, galProj_exact, ModPow.mk_eq_zero]
      exact id
    · intro y
      obtain ⟨x,rfl⟩ := G.galProj_surjective p n y
      exact ⟨ModPow.mk p n x, CRep.modPowLift_mk ..⟩)

lemma modPowIso_mk (n : ℕ) (x : G.Tp p) :
    (G.modPowIso p n).hom (ModPow.mk p n x) = G.galProj p n x :=
  CRep.modPowLift_mk ..

@[reassoc]
lemma toModPow_modPowIso (n : ℕ) :
    (G.TpRep p).toModPow n ≫ (G.modPowIso p n).hom = G.galProj p n :=
  CRep.hom_ext (G.modPowIso_mk p n)

variable {p} {X : CRep ℤ_[p] (GalAbs K)} [IsModuleTopology ℤ_[p] X]

/-- Transported identification. -/
def modPowIsoOf (e : X ≅ G.TpRep p) (n : ℕ) :
    X.modPow n ≅ G.galPts.ctorsP p n :=
  Iso.trans {
    hom := e.hom.modPow n
    inv := e.inv.modPow n
    hom_inv_id := by rw [← CRep.modPow_comp, e.hom_inv_id, CRep.modPow_id]
    inv_hom_id := by rw [← CRep.modPow_comp, e.inv_hom_id, CRep.modPow_id]
  } (G.modPowIso p n)

lemma modPowIsoOf_mk (e : X ≅ G.TpRep p) (n : ℕ) (x : X) :
    (G.modPowIsoOf e n).hom (ModPow.mk p n x) = G.galProj p n (e.hom x) := by
  change (G.modPowIso p n).hom (e.hom.modPow n (ModPow.mk p n x)) = _
  rw [CRep.map_modPow_mk, modPowIso_mk]

@[reassoc]
lemma toModPow_modPowIsoOf (e : X ≅ G.TpRep p) (n : ℕ) :
    X.toModPow n ≫ (G.modPowIsoOf e n).hom = e.hom ≫ G.galProj p n :=
  CRep.hom_ext (G.modPowIsoOf_mk e n)

@[reassoc]
lemma modPowIsoOf_desc (e : X ≅ G.TpRep p) {m n : ℕ} (h : m ≤ n) :
    X.modPowDesc h ≫ (G.modPowIsoOf e m).hom =
      (G.modPowIsoOf e n).hom ≫ G.galPts.ctorsLower p h := by
  refine CRep.hom_ext_modPow X fun x => ?_
  rw [CRep.comp_apply, CRep.comp_apply, CRep.modPowDesc_mk, modPowIsoOf_mk, modPowIsoOf_mk]
  exact (Tate.lower_proj (e.hom x) h).symm

end GS
end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
