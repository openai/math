module
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Zonal
public import OAI.NumberTheory.BSD.RADCOM.C04.Eval.Defs

/-! # Absolute value picked by an evaluation

Each evaluation focuses on one absolute value. It sees the projector
to a zone as identity or zero (up to nulls) according as that value
is in the zone or not.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Place.Ev

variable [EvalTheory] {W : Coh} [W.Zonal] {r : RP}

/-- The absolute value picked by this evaluation. -/
def focus (ω : (W.place r).Ev) : Abs r :=
  Classical.epsilon fun v => ∀ S : Zone r,
    v ∈ S ↔ 0 < ω.len (W.project S ((W.place r).tape 1)).im

end OAI.NumberTheory.BSD.RADCOM.Coh.Place.Ev
