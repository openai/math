module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Hub.Peek
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Survey

/-!
Using just common windows on a finite set of axes for the Čech recipe.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Hub
open _root_.CategoryTheory CategoryTheory Limits BSDSpec.Laurent BSDSpec.Laurent.Impact


open Raw Stars BSDSpec

variable {C : P4.Context} {I J : Finset ℝ} {S : Finset Nat.Primes}

abbrev Clutch (S) (I) := {a : Laurent.Shape I // (Mode.glob (W := world S)).Ok a}

abbrev insertTool (a : Clutch S I) : (Node.glob S).Site ↑I :=
  ⟨spokes a.val, (ok_iff (Set.Subset.refl _)).mp a.prop⟩

theorem ontoTool : Function.Surjective (insertTool (I := I) (S := S)) := by
  rintro ⟨b, hb⟩
  obtain ⟨a,rfl⟩ := exists_spokes (m := Mode.glob (W := world S)) hb hb.valid.1
  exact ⟨⟨a,(ok_iff (Set.Subset.refl _)).mpr hb⟩, rfl⟩

variable (D : Sheet C) (live : ↑I ⊆ C.model.axes) {n : Node} (e : .glob S ≤ n)

include live e in
theorem okClutch : (Node.glob S).Ok ↑I ≤ n.Ok C.model.axes :=
  fun _ h => Node.ok_mono e _ ⟨⟨Set.Subset.trans h.1.1 live, h.1.2⟩, h.2⟩

abbrev it (a : Clutch S I) : Wheel C n :=
  ⟨spokes a.val, okClutch live e _ (insertTool a).prop⟩


theorem it_le {a b : Clutch S I} (h : a ≤ b) :
    it live e a ≤ it live e b := spokes_le.mpr h

open SharedCat hiding Faces
variable (X : Station n)

abbrev lens :
    Lens ((restrict (okClutch live e)).obj (X.systemC .f D ⋙ Pro.const))
      (fun a => value D X (it live e a)) where
  e := insertTool
  onto := ontoTool
  le := spokes_le
  res h := Pro.const.map (X.transport.arrow (D.venueC .f n) (it_le live e h))
  pad a := Pro.const.map (X.transport.split (D.venueC .f n) (it live e a)).ι
  trim a := Pro.const.map (X.transport.split (D.venueC .f n) (it live e a)).π
  cut _ := (Pro.const.map_comp ..).symm.trans
    ((congrArg Pro.const.map (IdemSplit.ι_π _)).trans (Pro.const.map_id _))
  formula h :=
    (congrArg Pro.const.map
      (X.transport.sandwich _ (homOfLE (it_le live e h))).symm).trans
      ((Pro.const.map_comp ..).trans (congrArg _ (Pro.const.map_comp ..)))

abbrev rows (h : J ⊆ I) :
    Rows J (fun a : Clutch S I => a.val.face)
      (fun a => value D X (it live e a)) (X.complexC .f D J) :=
  rowsFace ((Node.glob S).domain _) (n.domain _) h
    (okClutch live e) (lens D live e X)
    (X.foldC .f D).limit (X.foldC .f D).subdiv

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Hub
