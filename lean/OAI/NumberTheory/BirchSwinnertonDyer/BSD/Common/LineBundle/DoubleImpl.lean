module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DoubleData
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineBundle.Section.ZeroLocus

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Filter Topology

namespace BSD.Common

namespace LineBundle

theorem double_representable_impl {R : Type} [CommRing R] {X : Sch R}
    (L : LineBundle X) (s : (L*L).Section) : L.DoubleRepresentable s := by
  let t := L.taut.mul L.taut - s.pull L.vectorProj
  let e {A : Type} [CommRing A] (f : R →+* A) : L.doublePt s f ≃ t.zeroLocus.pt f :=
    { toFun := fun z => ⟨⟨z.point,z.root.val⟩, sub_eq_zero.mpr z.root.sq⟩
      invFun := fun z => ⟨z.val.point, ⟨z.val.val, sub_eq_zero.mp z.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact SchemeModel.of_bijective t.zeroLocus (fun f => e f)
    (fun _ _ _ => rfl) (fun f => (e f).bijective)

end LineBundle
end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
