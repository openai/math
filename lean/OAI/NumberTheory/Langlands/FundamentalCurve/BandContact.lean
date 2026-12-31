module

public import OAI.NumberTheory.Langlands.FundamentalCurve.DiagLength

/-!
# Band contact — scalar kernels at the address 1

The part of the manuscript's scalar contact result used for
calibrating a diagonal reading. Here the length is given
directly as a codimension in that reading.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

namespace Tower

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {J : Type} [Finite J]

namespace Atlas

variable (A : T.Atlas) [A.Valid]

/-- Overlap length in a reading. The first box is horizontal. -/
def bandLength (y i : J) {w : ℝ} (hw : 0 ≤ w) (x u : Box (1/50))
    (s : ℝ) : ℝ :=
  let p := T.diagRead y i 1 s
  max s 0 * (T.prod J).mass (A.wire hw) -
    rk (p.sp (A.kernel i hw x.profile) ⊔ p.sp (A.kernel y hw u.profile))

/-- Contact length bounds, on two conditions over a common band.
Short: equality entails containment of specialized kernels.
Upper: uniform even at arbitrarily long duration. -/
structure BandContact (y i : J) {w : ℝ} (hw : 0 ≤ w)
    (x u : Box (1/50)) : Prop where
  short {s : ℝ} (hs : 0 ≤ s)
    (hs' : s ≤ (u.age - x.age) * u.band.lower) :
    A.bandLength y i hw x u s = s * (A.tape.mult * x.mass)
  upper (s : ℝ) :
    A.bandLength y i hw x u s ≤ A.tape.mult * x.age * u.moment
  long {s : ℝ} (hs : (x.age + u.age) * u.band.upper ≤ s) :
    A.bandLength y i hw x u s = A.tape.mult * x.age * u.moment

end Atlas
end Tower

class BandContactAPI : Prop where
  bandContact {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
    [SecondCountableTopology T.K] (A : T.Atlas) [A.Valid] {J : Type} [Finite J]
    {y i : J} (hi : i ≠ y) {w : ℝ} (hw : 0 ≤ w) {x u : Box (1/50)}
    (hband : x.band = u.band) (h : x.mass + u.mass < w) :
    A.BandContact y i hw x u

namespace Tower.Atlas
export BandContactAPI (bandContact)
end Tower.Atlas

end OAI.NumberTheory.Langlands.FundamentalCurve
