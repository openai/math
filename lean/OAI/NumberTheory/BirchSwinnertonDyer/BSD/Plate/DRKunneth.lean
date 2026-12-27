module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DRCup
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Kunneth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.PerBC
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.PtKunneth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.BCTensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.BCoeffs

/-!
# Künneth for algebraic de Rham on diagrams
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open Function

-- As DG.Pair.Kunneth.descend in BCTensor, using the BC square directly.
private lemma DG.Pair.reflect_tensor
    {R S : Type} [CommRing R] [CommRing S] {σ : R →+* S}
    {A B C A' B' C' : DG}
    [Module R A] [Module R B] [Module R C] [Module S A'] [Module S B'] [Module S C']
    [A.Linear R] [B.Linear R] [A'.Linear S] [B'.Linear S]
    {u : A.Hom A'} {v : B.Hom B'} {w : C.Hom C'}
    {p : A.Pair B C} {p' : A'.Pair B' C'}
    (hp : p.Bilinear R) (hp' : p'.Bilinear S)
    (hu : u.BC σ) (hv : v.BC σ) (hw : w.BC σ) (hσ : σ.FaithfullyFlat)
    (e : ∀ x y, w (p x y) = p' (u x) (v y))
    (h : Bijective (p'.liftTensor hp'.balanced)) :
    Bijective (p.liftTensor hp.balanced) := by
  refine ((hu.tensorMap₀ hv).bijective_iff hw hp.linear_liftTensor.map hp'.linear_liftTensor.map
    ?_ hσ).mp h
  exact DG.Pair.liftTensor_map _ _ hu.semilinear hv.semilinear (fun x y => (e x y).symm)

variable {K : Type} [Field K]

namespace Dia

variable (D E : Dia (QP K))

theorem dCup_bijective (r : K →+* ℂ) :
    Bijective ((D.dCup E).liftTensor (D.dCup_bilinear E).balanced) :=
  DG.Pair.reflect_tensor (D.dCup_bilinear E) (D.ptCup_bilinear E r ℂ)
    (D.per_bc r) (E.per_bc r) ((D.tensor E).per_bc r) (field_faithfullyFlat r)
    (D.per_dCup E r) (D.ptCup_bijective E r ℂ)

theorem dCup_kunneth (r : K →+* ℂ) : ((Alg.cup K).eval D E).Kunneth K :=
  ⟨(Alg.cup_bilinear K).eval D E, D.dCup_bijective E r⟩

theorem dR_finite (r : K →+* ℂ) : Module.Finite K D.dR := by
  apply ((D.per_bc r).finite_iff (field_faithfullyFlat r)).mp
  exact (D.finiteType_pt r).finite_self ℂ

end Dia

theorem QP.dR_finite (X : QP K) (r : K →+* ℂ) : Module.Finite K X.dR :=
  (Dia.of X).dR_finite r

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
