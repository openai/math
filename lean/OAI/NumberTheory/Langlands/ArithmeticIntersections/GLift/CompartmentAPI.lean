module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Good
public import OAI.NumberTheory.Langlands.AR.Room.Prism
public import OAI.NumberTheory.Langlands.EN.Atlas
public import OAI.NumberTheory.Langlands.Arrows.Scene.Indicators.GenState
public import OAI.NumberTheory.Langlands.Search.LocalCompartmentPlus.LocalPlus
public import OAI.NumberTheory.Langlands.LMS.ArithSetup.ArithStrong
public import OAI.Geometry.Langlands.DilationRecognition

/-!
# Arithmetic compartment theorem

For a generic row of a sky emitter system and arbitrary positive
scale Λ we can land a BasicCompartment in a dimension-one neutral
arithmetic bundle. This works with any coprime family of places and
any windows: for each resulting emitter-system room at a place there
is a LocalCompartmentPlus from it to the corresponding local bundle
room.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift

open Geometry.Langlands

open EN Arrows Arith Search

section

variable [EmAtlasTheorem] [AtlasTheorem]
  {K : LabelKit} {R : Arith} [HaveSun] [Full R]
  (N : Sky K R) [N.Good] {P : ALab.Plan K} {hr : RatesOK N.gen P.N}

def Posted (g : (emScene N.gen P hr).Indicators) (X : P.rows) (Λ : ℝ)
    (A : Row R.B) (H : Score (Sb (g.gen X)) → Score A.bdl.Cut) : Prop :=
  ∀ {V : Type} (p : V → R.Place)
    (_hc : Pairwise (fun i j => (p i).Coprime (p j)))
    (_hs : (R.setup p).StrongTheory)
    [GoodWorld (N.world p)] (hp : ∀ v, 0 < (N.world p).wt v),
    let B := (N.world p).atlas P hr hp
    ∀ w : ∀ v, (B.loc v).Windows,
    let U := B.present g w
    BasicCompartment Λ (U.degree X) A.bdl.degree H ∧
      ∀ v (Q : U.Room (B.station g w) v X),
        ∃ T, LocalCompartmentPlus Λ (U.degree X) A.bdl.degree H
          ((N.world p).wt v) Q.prism ((p v).canSpec.prismSystem A) T

end

class CompartmentAPI : Prop where
  postActual [EmAtlasTheorem] [AtlasTheorem] [RecognitionAPI.{0}]
    {K : LabelKit} {R : Arith} [HaveSun] [Full R]
    {N : Sky K R} [N.Good] (G : GLift N) [G.Good]
    {P : ALab.Plan K} {hr : RatesOK N.gen P.N}
    (g : (emScene N.gen P hr).Indicators) (X : P.rows) {Λ : ℝ}
    (hΛ : 0 < Λ) (hX : 0 < len g.D (g.gen X)) :
    ∃ t, let A := G.row t (P.label X).lab;
      ∃ H, Posted N g X Λ A H ∧ ∀ f : Score2 (Sb (g.gen X)),
        H f = (A.toScore (G.gen t (g.genState f))).toScore

alias postActual := CompartmentAPI.postActual

theorem post [CompartmentAPI] [EmAtlasTheorem] [AtlasTheorem] [RecognitionAPI.{0}]
    {K : LabelKit} {R : Arith} [HaveSun] [Full R]
    {N : Sky K R} [N.Good] (G : GLift N) [G.Good]
    {P : ALab.Plan K} {hr : RatesOK N.gen P.N}
    (g : (emScene N.gen P hr).Indicators) (X : P.rows) {Λ : ℝ}
    (hΛ : 0 < Λ) (hX : 0 < len g.D (g.gen X)) :
    ∃ A : Row R.B, A.dim = 1 ∧ A.bdl.Neutral ∧ ∃ H, Posted N g X Λ A H := by
  obtain ⟨t, H, h, -⟩ := G.postActual g X hΛ hX
  exact ⟨_, G.dim _ _, G.neutral _ _, H, h⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift
