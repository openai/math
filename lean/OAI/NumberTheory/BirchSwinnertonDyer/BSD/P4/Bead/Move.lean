module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gauge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask.Test
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Restriction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Jet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Moving.Spans


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead
open P2 Realization P3 _root_.CategoryTheory CategoryTheory Log

variable {C : Context} {U : C.R.sat.C} {A : Finset ℝ}

abbrev castNom (t : Mask.Test C.R A U) :
    C.R.Cast U (Raw.unit _) (Raw.unit _) :=
  (C.R.gaugeUnit U 0).hom ≫ t.nom ≫ (C.R.gaugeUnit U 0).inv

/-- Naturality with restriction for the scalar leg motion. -/
def FitsNom (t : Mask.Test C.R A U) (B B' : Bead C) (f : C.R.Cast U B.S B'.S) : Prop :=
  (C.R.gauge U 0).map B.restriction ≫ f =
    castNom t ≫ (C.R.gauge U 0).map B'.restriction

def MovesD (V : Primary) (t : Mask.Test C.R A U) (x : C.model.axes) : Prop :=
  ∀ {s s'}, Moving.Fits t.band.slope s s' →
    let B := s.on C x
    let B' := s'.on C x
    ∃ (f : C.R.Cast U B.S B'.S) (g : C.R.Cast U (B.D V) (B'.D V)),
      FitsNom t B B' f ∧
      ∀ p u, Traces p g f ((B.jetD V p).row u) ((B'.jetD V p).row u)

def MovesN (V : Primary) (t : Mask.Test C.R A U) (x : C.model.axes) : Prop :=
  ∀ {s s'}, Moving.Fits t.band.slope s s' →
    let B := s.on C x
    let B' := s'.on C x
    ∃ (f : C.R.Cast U B.S B'.S) (g : C.R.Cast U (B.N V) (B'.N V)),
      FitsNom t B B' f ∧
      ∀ p u, Traces p g f ((B.jetN V p).row u) ((B'.jetN V p).row u)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead
