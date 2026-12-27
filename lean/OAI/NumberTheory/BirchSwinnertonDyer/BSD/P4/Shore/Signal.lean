module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore.Breeze
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ShoreCategory
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.OpenPortLit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ModelPush
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slots

/-!
# Realization coordinates and comparison with the arithmetic streams
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore

open _root_.CategoryTheory CategoryTheory P2 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Wide Depth

variable {R : Realization}

open P3.Vol OpenPort Laurent

abbrev playback (X : Shore R) : XTide.Playback X.spindrift where
  atQ q := (X.sea q).coords.push (realA R) (X.toTide.canPush _ q)
  betti := X.basis.coords.push (realA R) (X.basis.canPush _)

lemma Tame.play {I : Type} {u : I → ℝ} {X : I → Shore R} (t : Tame u X) :
    XTide.Playback.Good Place.sizeR u (fun i => (X i).playback) where
  tame := t.spindrift
  betti := t.basis.coords.push R.W.preservesArchA.toPreserves _
  coords _ mr _ mq := ((((t.reindex _).mono mr).frame mq).coords).push
    R.W.preservesArchA.toPreserves _

section
variable (X : Shore R)

lemma play : XTide.Playback.Nice Place.sizeR X.playback :=
  Tame.play X.tame

abbrev screen (q : ℝ) (s : Finset (Place ℚ)) (a) (hs : arch ∈ s) :
    Model (X.playback.atQ q) s a :=
  ((X.sea q).model s a hs).push (realA R) (X.toTide.canPush _ q)

lemma clean (q s a hs) : Model.Clean Place.sizeR (X.screen q s a hs) :=
  ((X.sea q).tame_model ..).push R.W.preservesArchA.toPreserves _


/-!
Definitional agreements at default transparency:
`X.spindrift` LA objects match `litL`, etc. Use `litStep`
to cross LA naturality boundary.
-/

variable {q r : ℝ}

lemma litStep (e : q ≤ r) (v) :
    litLMap v (X.rise e) = X.play.step e v :=
  MatSystem.hom_ext (congrArg DSeq.Hom.mat
    (((X.inc e).localMap v).push_laurent (realA R)
      ((X.toTide.canPush _ q).band v) ((X.toTide.canPush _ r).band v)
      ((X.sea q).coords.band v) ((X.sea r).coords.band v)).symm)

lemma litBeta (q) :
    (lit R.W).map (X.beta q) = (X.play.βP q).arrow :=
  MatSystem.hom_ext (congrArg DSeq.Hom.mat
    ((X.port.beta q).push_laurent (realA R)
      ((X.toTide.canPush _ q).band _) (X.basis.canPush _)
      ((X.sea q).coords.band arch) X.basis.coords).symm)

lemma litSlot (e : q ≤ r) (s a hs) :
    litYMap s a a hs (X.rise e) =
    (X.play.quotientP (X.clean q s a hs) (X.clean r s a hs) e).arrow :=
  MatSystem.hom_ext (congrArg DSeq.Hom.mat
    (Model.push_actY (realA R) (X.toTide.canPush _ q) (X.toTide.canPush _ r)
      ((X.sea q).model s a hs) ((X.sea r).model s a hs) (X.inc e)).symm)


lemma litExpand {a} (ha : (X.X q).High a) :
    (lit R.W).map ((X.sea q).expand arch ha) = (X.play.expandP ha).arrow :=
  MatSystem.hom_ext (congrArg DSeq.Hom.mat
    ((X.sea q).coords.push_expand (realA R) (X.toTide.canPush _ q) arch ha).symm)

lemma litOpen {a} (ha : (X.X q).High a) :
    (lit R.W).map ((X.sea q).expand arch ha ≫ X.beta q) = (X.play.openP ha).arrow := by
  rw [Functor.map_comp,X.litExpand,X.litBeta]
  rfl

lemma litEmbed {b} (hb : (X.X q).High b) {s a} (hs) (g : Covers s a b) :
    (lit R.W).map ((X.sea q).embed s a hs hb g) =
    ((X.clean q s a hs).embedP hb g).arrow :=
  MatSystem.hom_ext (congrArg DSeq.Hom.mat
    (Model.push_embed (realA R) (X.toTide.canPush _ q) ((X.sea q).model s a hs) hb g).symm)

end

lemma Breeze.divisible {I : Type} {u : I → ℝ} {X : I → Shore R} (b : Breeze u X) :
    ∃ c, XTide.Divisible Place.sizeR u c (fun i => (X i).spindrift) :=
  let ⟨c,t⟩ := b.tailwind
  ⟨c,_,b.tame.spindrift,b.crosswind,t⟩

lemma Breezy.full {X : Shore R} (b : Breezy X) :
    ∃ c, XTide.Full Place.sizeR c X.spindrift := b.divisible

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore
