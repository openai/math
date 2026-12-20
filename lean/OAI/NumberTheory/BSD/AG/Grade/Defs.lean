module

public import OAI.NumberTheory.BSD.AG.Grade.Pattern
public import OAI.NumberTheory.BSD.AG.Stage.Sub
public import OAI.NumberTheory.BSD.AG.Curve.Theta
public import OAI.NumberTheory.BSD.AG.Grade.Ratio

noncomputable section

namespace OAI.NumberTheory.BSD.AG.stage

open RankCircuits.EC (Geo)

variable {A : Type} [CommRing A]

public section

/-- Matrix line for width `W`. Use with a square root `u` of `-1` in
the base ring, or a real width (then `u` won't matter). -/
def line (E : Geo) (u : A) (t : Bool) (J : Scope) (W : Width) : Line (stage E A t J) :=
  Grade.pattern (fun c x => (Curve.θ (c.geo E)).pull (row E u t J c x)) t J W

/-- Internal implementation. Use the API instead. -/
lemma line_impl (E : Geo) (u : A) (t : Bool) (J : Scope) (W : Width) :
    line E u t J W =
      Grade.pattern (fun c x => (Curve.θ (c.geo E)).pull (row E u t J c x)) t J W := by rfl

end

end OAI.NumberTheory.BSD.AG.stage
