module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Branch.Ride
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Betti
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Remove
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Twirl

/-!
# Compatibility with branch removal

* `Applies.retract`: wide retraction of activation.
* `Ride.switch`: removal commutes with switches.
* `Ride.reset`: and width changes.
* `Run.paint`: and vertical coefficients.
* `Run.bettiOut`: and Betti (arch band).
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Branch

open P2 P3.Stars _root_.CategoryTheory CategoryTheory Ribbon

variable {C : Context} {b : Branch} {X Y Z W : Ribbon}

lemma Applies.retract (h : b.Applies X Y) (hx : X.Valid C) (hy : Y.Valid C) :
    res C Y X ≫ remove C X Y b = 𝟙 _ := by
  exact h.turn_back hx hy

lemma Ride.switch (h : b.Ride C X Y Z W) (top : Switch X Z) (bot : Switch Y W) :
    remove C X Y b ≫ res C Y W =
      res C X Z ≫ remove C Z W b := by
  exact h.turn_switch top bot

lemma Ride.reset (h : b.Ride C X Y Z W) {v}
    (top : Reset X Z v) (bot : Reset Y W v) :
    remove C X Y b ≫ res C Y W =
      res C X Z ≫ remove C Z W b := by
  exact h.turn_reset top bot

lemma Run.paint (h : b.Run C X Y) {x y f} (u : Wrd.Unary x y f) :
    remove C (X.tag x) (Y.tag x) b ≫ paint C (Y.tag x) (Y.tag y) f =
      paint C (X.tag x) (X.tag y) f ≫ remove C (X.tag y) (Y.tag y) b := by
  exact h.turn_unary u

lemma Run.bettiOut (h : b.Run C X Y) (A c) :
    (remove C (X.prim A c) (Y.prim A c) b).localMap (.infinite ratInf) ≫
        bres C (Y.prim A c) (Y.betti A.obj) =
      bres C (X.prim A c) (X.betti A.obj) ≫
        (remove C (X.betti A.obj) (Y.betti A.obj) b).localMap (.infinite ratInf) := by
  exact h.twirl A c

namespace Run
variable (h : b.Run C X Y)
include h

lemma unary {x y f} (u : Wrd.Unary x y f) (e : x.coeff.IsEquivariant y.coeff f) :
    remove C (X.tag x) (Y.tag x) b ≫ arrow C (Y.tag x) (Y.tag y) f =
      arrow C (X.tag x) (X.tag y) f ≫ remove C (X.tag y) (Y.tag y) b := by
  have eq (Z : Ribbon) : Ribbon.paint C (Z.tag x) (Z.tag y) f = arrow C _ _ f :=
    paint_eq_arrow rfl e
  rw [← eq,← eq]
  exact h.paint u

lemma unary_res {x y} (u : Wrd.Unary x y (align _ _))
    (e : x.coeff.IsEquivariant y.coeff (align _ _)) :
    remove C (X.tag x) (Y.tag x) b ≫ res C (Y.tag x) (Y.tag y) =
      res C (X.tag x) (X.tag y) ≫ remove C (X.tag y) (Y.tag y) b :=
  h.unary u e

lemma hom {A B : Primary} (f : A.obj ⟶ B.obj) (c) :
    remove C (X.prim A c) (Y.prim A c) b ≫ arrow C (Y.prim A c) (Y.prim B c) f.matrix =
      arrow C (X.prim A c) (X.prim B c) f.matrix ≫ remove C (X.prim B c) (Y.prim B c) b :=
  h.unary (.primary f c) f.isEquivariant

lemma ktrivial {A : Primary} (k : A.obj.KTrivial) (a c) :
    remove C (X.prim A a) (Y.prim A a) b ≫ res C (Y.prim A a) (Y.prim A c) =
      res C (X.prim A a) (X.prim A c) ≫ remove C (X.prim A c) (Y.prim A c) b :=
  h.unary_res (.kTrivial k k a c _)
    (by
      change A.obj.IsEquivariant A.obj (align _ _)
      rw [align_self]; exact Coeff.Hom.isEquivariant (𝟙 A.obj))

lemma bettiRow (A i) :
    remove C (X.betti A) (Y.betti A) b ≫ bettiRow C Y A i =
      bettiRow C X A i ≫ remove C (X.tag 1) (Y.tag 1) b :=
  h.paint (.kOut (A := .template A) A.kTrivial_template 0 .one _)

lemma bettiCol (A i) :
    remove C (X.tag 1) (Y.tag 1) b ≫ bettiCol C Y A i =
      bettiCol C X A i ≫ remove C (X.betti A) (Y.betti A) b :=
  h.paint (.kIn (B := .template A) A.kTrivial_template 0 .one _)

lemma bettiIn (A : Primary) (c) :
    (remove C (X.betti A.obj) (Y.betti A.obj) b).localMap (.infinite ratInf) ≫
        bres C (Y.betti A.obj) (Y.prim A c) =
      bres C (X.betti A.obj) (X.prim A c) ≫
        (remove C (X.prim A c) (Y.prim A c) b).localMap (.infinite ratInf) := by
  have := (bettiOut_link h.tgt A c).isIso (bettiIn_link h.tgt A c)
  rw [← cancel_mono (bres C (Y.prim A c) (Y.betti A.obj)),
    Category.assoc, Category.assoc,
    (bettiIn_link h.tgt A c).cancel (bettiOut_link h.tgt A c),
    h.bettiOut, ← Category.assoc,
    (bettiIn_link h.src A c).cancel (bettiOut_link h.src A c),
    Category.comp_id, Category.id_comp]

lemma betaRow (A c i) :
    (remove C (X.prim A c) (Y.prim A c) b).localMap (.infinite ratInf) ≫
        betaRow C Y A c i =
      betaRow C X A c i ≫
        (remove C (X.tag 1) (Y.tag 1) b).localMap (.infinite ratInf) := by
  unfold Ribbon.betaRow
  rw [← Category.assoc,h.bettiOut,Category.assoc,Category.assoc,
    ← Wide.Hom.localMap_comp, ← Wide.Hom.localMap_comp, h.bettiRow]

lemma betaCol (A c i) :
    (remove C (X.tag 1) (Y.tag 1) b).localMap (.infinite ratInf) ≫
        betaCol C Y A c i =
      betaCol C X A c i ≫
        (remove C (X.prim A c) (Y.prim A c) b).localMap (.infinite ratInf) := by
  unfold Ribbon.betaCol
  rw [Category.assoc, ← h.bettiIn, ← Category.assoc, ← Category.assoc,
    ← Wide.Hom.localMap_comp, ← Wide.Hom.localMap_comp, h.bettiCol]

end Run

namespace Ride
variable (h : b.Ride C X Y Z W)
include h

lemma restrict (top : Restrict X Z) (bot : Restrict Y W) :
    remove C X Y b ≫ res C Y W =
      res C X Z ≫ remove C Z W b :=
  h.switch top.switch bot.switch

variable (xz : X.star ≤ Z.star) (yw : Y.star ≤ W.star) (base : Y.base ≤ W.base)
include xz yw base

lemma move {x z} (s : Y.star.Switch W.star x z) :
    remove C (X.tag x) (Y.tag x) b ≫ res C (Y.tag x) (W.tag z) =
      res C (X.tag x) (Z.tag z) ≫ remove C (Z.tag z) (W.tag z) b :=
  (h.tag x z).switch
    (.tag xz (h.base_iff.mpr base) ((h.wordSwitch yw x z).mpr s)) (.tag yw base s)

lemma scalar :
    remove C (X.tag 1) (Y.tag 1) b ≫ res C (Y.tag 1) (W.tag 1) =
      res C (X.tag 1) (Z.tag 1) ≫ remove C (Z.tag 1) (W.tag 1) b :=
  h.move xz yw base Wrd.Match.one

lemma primary {a c} (s : Y.star.CanSwitch W.star a c) (A) :
    remove C (X.prim A a) (Y.prim A a) b ≫ res C (Y.prim A a) (W.prim A c) =
      res C (X.prim A a) (Z.prim A c) ≫ remove C (Z.prim A c) (W.prim A c) b :=
  h.move xz yw base (s.plus A)

lemma ktrivial {A : Primary} (k : A.obj.KTrivial) (a c) :
    remove C (X.prim A a) (Y.prim A a) b ≫ res C (Y.prim A a) (W.prim A c) =
      res C (X.prim A a) (Z.prim A c) ≫ remove C (Z.prim A c) (W.prim A c) b := by
  obtain ⟨d,s⟩ := (h.last.tgt.arithmetic.switch_eventually yw a).exists
  have f := primary_link h.first.tgt h.last.tgt yw base s A
  have g := primary_link h.first.src h.last.src xz (h.base_iff.mpr base)
    ((h.canSwitch yw _ _).mpr s) A
  rw [← f.comp (ktrivial_link h.last.tgt k d c),
    ← Category.assoc, h.primary xz yw base s, Category.assoc,
    h.last.ktrivial k, ← Category.assoc, g.comp (ktrivial_link h.last.src k d c)]

lemma betti (A) :
    remove C (X.betti A) (Y.betti A) b ≫ res C (Y.betti A) (W.betti A) =
      res C (X.betti A) (Z.betti A) ≫ remove C (Z.betti A) (W.betti A) b :=
  h.ktrivial xz yw base A.kTrivial_template 0 0

end Ride
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Branch
