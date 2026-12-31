module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.String

/-!
# Wires hit phase zero
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG
open DG.Brand Press
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {R : Store.{0}} {V : Stock K R}
variable {D : DGCat.{0}} [Stable D]

variable (V) [Db.Law] [V.Sound]

lemma wire_hit {X} (h : (Db.price V.C).Icc 0 0 X) : ∃ Y w, Fits w X (V.wearing Y) := by
  obtain ⟨Y,⟨i⟩⟩ := Db.lifts_unit (A := V.C)
    ⟨X,h.1 (by norm_num),(Db.price V.C).low_mono h.2 (by norm_num)⟩
  obtain ⟨Z,⟨j⟩⟩ := V.hit_wire Y
  exact ⟨Z,_,fits (j ≪≫ i).symm⟩

omit [V.Sound] in
lemma wire_full {X Y} (f : V.wearing X ⟶ V.wearing Y) :
    ∃ a, printWire V a = f := by
  let g : Mor ((Db.unit V.C) (V.F X)) ((Db.unit V.C) (V.F Y)) := .heart f
  obtain ⟨a,e⟩ := (Db.unit_equiv V.C).full g
  exact ⟨a,congrArg Mor.unheart e⟩

omit [V.Sound] in
lemma wire_across {U U' : (Db V.C).Obj} {X Y p q}
    (x : Fits p U (V.wearing X)) (y : Fits q U' (V.wearing Y))
    (f : U ⟶ U') :
    ∃ a : V.arr X Y, Across p q f (printWire V a) := by
  obtain ⟨g,e⟩ := x.reach y f
  obtain ⟨a,rfl⟩ := wire_full V g
  exact ⟨a,e⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
