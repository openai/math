module
public import OAI.NumberTheory.BSD.C03.Place.Tensor
import OAI.NumberTheory.BSD.C03.Place.Coprime
import OAI.NumberTheory.BSD.Cat.TensorBasic
import OAI.NumberTheory.BSD.Cat.LinkCut

/-! # Unit test for coprimality -/

noncomputable section
public section
open OAI.NumberTheory.ShaFiniteness Stage Obj
namespace OAI.NumberTheory.BSD.AC.BarePlace

variable {A : AC} [A.Tensor] (v w : A.BarePlace) [v.IsMonoidal] [w.IsMonoidal]

theorem sup_ideal_of_unit {s t : ℝ}
    (h : v.ideal s A.C.unit ⊔ w.ideal t A.C.unit = ⊤) (X : A.C.Obj) :
    v.ideal s X ⊔ w.ideal t X = ⊤ := by
  have p := X.unitLeft.bijective.2
  rw [← v.map_ideal s p, ← w.map_ideal t p, ideal_tens, ideal_tens, ← Hom.map_sup,
    ← AddFun.cut_sup, h, AddFun.cut_top, Hom.map_top, Hom.range_eq_top.mpr p]

theorem coprime_of_unit
    (comm : ∀ (s t) {X} (L : A.Form X),
      v.shift s (w.shift t L) = w.shift t (v.shift s L))
    (test : ∀ s > 0, ∀ t > 0, v.ideal s A.C.unit ⊔ w.ideal t A.C.unit = ⊤) :
    v.coprime w :=
  v.coprime_of_test w comm (fun s hs t ht B => v.sup_ideal_of_unit w (test s hs t ht) B.obj)

end OAI.NumberTheory.BSD.AC.BarePlace
