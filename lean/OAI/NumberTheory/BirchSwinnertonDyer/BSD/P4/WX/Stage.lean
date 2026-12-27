module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Tray.CastTray
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Station
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Station.Works

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open P2 SharedCat _root_.CategoryTheory CategoryTheory

variable {C : Context} (W : WX C)

abbrev shelf (ps : List (Cut W.T)) (x : W.α → Wrd W.I) : W.Tray :=
  ⟨x,ps⟩

variable (g : Glass C.R) (ps : List (Cut W.T))

abbrev stage (x : W.α → Wrd W.I) := (W.shelf ps x).slotG g

abbrev window (x : W.α → Wrd W.I) := (W.shelf ps x).pushSlot g

variable {x y : W.α → Wrd W.I}

def evalG (d : W.T) (f : ∀ i, WOp (x i) (y i)) :
    Sat (W.stage g ps x) (W.stage g ps y) d :=
  (W.shelf ps x).pushSat (W.shelf ps y) g (W.station.eval ps d f)

lemma rel_evalG (d : W.T) (f : ∀ i, WOp (x i) (y i)) :
    (W.window g ps x).Rel (W.window g ps y)
      (W.station.eval ps d f) (W.evalG g ps d f) :=
  (W.shelf ps x).rel_pushSat (W.shelf ps y) g _

abbrev evalG0 (f : ∀ i, WOp (x i) (y i)) :=
  (W.evalG g ps 0 f).nat

lemma rel_evalG0 (f : ∀ i, WOp (x i) (y i)) :
    (W.window g ps x).NatRel (W.window g ps y)
      (W.station.eval0 ps f) (W.evalG0 g ps f) :=
  (W.rel_evalG g ps _ f).nat

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
