module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.VB.Linear
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Elementary

/-!
The tautological line automorphism on Gm.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

open BSD.Plate BSD.Common.Sch

namespace BSD.P6.PathMark.VB

theorem regular_gm (x : (QP.gm ℚ).space.All) :
    AlgAt (fun y => (Additive.toMul y.pt : ℂˣ)) x := by
  obtain ⟨c,hx,_⟩ := AffChart.exists_region (x := x) (.of_forall fun _ => True.intro)
  refine ⟨c,(Additive.toMul c.pt : c.Sˣ),hx,(c.region_mem hx).mono fun y hy => ?_⟩
  rw [c.value_eq hy]
  exact congrArg (fun z => (Additive.toMul z : ℂˣ).val) (c.map_lift hy).symm


/-- The automorphism by the universal unit. -/
def gm : one (QP.gm ℚ) ≅ one (QP.gm ℚ) :=
  let s : (one (QP.gm ℚ)).Sect :=
    sectionOf (fun y => (Additive.toMul y.pt : ℂˣ).val) regular_gm
  letI : IsIso s := isIso_of_bijective fun x =>
    (Additive.toMul x.pt : ℂˣ).mulRight.bijective
  asIso s

theorem gm_atPt (x : (QP.gm ℚ).space.All) (a : ℂ) :
    (gm.hom.atPt x a : ℂ) = a * (Additive.toMul x.pt : ℂˣ).val := rfl

theorem gm_value (x : (QP.gm ℚ).space.All) :
    gm.hom.value x = (Additive.toMul x.pt : ℂˣ).val :=
  one_mul (Additive.toMul x.pt : ℂˣ).val

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.VB
