module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendLeaf
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthSendFlashKit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCircuitExecution

/-!
# Final price estimates

One Letter per fibre specifies the bias and fast glyphs (coefficients
and attenuations already included here) and a mask. The negative slot
can use a narrow mask rather than unit mask provided it is still unit
near the support of the glyphs.

`letterPayload` is the supplier target on each slot. `letterFeed` uses
the token gains to compute all inputs to the final gate, in circuit prices.
Drive parameter in external units. Thus `letterOut` is the **physical**
receipt at print. To hit Tint price exactly with the K⁻¹ normalization
in Brush, we incorporate that factor here in the payload.

`LetterKit`: leading price estimate for `letterOut`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

namespace Fifth.Send

structure Letter where
  text : Bool → Glyph
  mask : Glyph

def Letter.line (L : Letter) (f : Fibre) (k : Addr) : Glyph :=
  (if f.key false = k then L.text false else 0) +
    if f.key true = k then L.text true else 0

end Fifth.Send

namespace Ep

open Fifth Fifth.Send

section
variable [Epoch]
section
variable [Cur]

/-- Output-label payload assigned to a slot. -/
def letterInk (f : Fibre) (L : Letter) (j : Addr) : Glyph :=
  if isSignal j then K.val⁻¹ • L.line f j.tail
  else if j.head? = some 3 then L.mask
  else 1

/-- Supplier target on a slot. -/
def letterPayload (f : Fibre) (L : Letter) (j : Addr) (w : X 3) : ℂ :=
  letterInk f L j (inkLabel f j w)

def letterFeed (f : Fibre) (L : Letter) (e : LF) (n : ℤ) (d : HTrace) : Feed :=
  fun j =>
    if j = driveLeaf then K.val ^ (-(qbar * s)) • d
    else (senderToken f j).gain e n (letterPayload f L j)

def letterOut (f : Fibre) (L : Letter) (e : LF) (n : ℤ) (d : HTrace) : HTrace :=
  step e (finalGate f) n ((finalGate f).unprice (letterFeed f L e n d)) []

def letterIdeal (f : Fibre) (L : Letter) (e : LF) (n : ℤ) (d : HTrace) : HTrace :=
  K.val ^ (-outputPrice f.sender) • fundamental
    (K.val⁻¹ • ∑ u, flashAux e (if flashUses f u then d 1 else 0) f u n (L.text u))

end

/-- Common floor on text and mask costs. -/
abbrev letterFloor : ℝ := -5000

structure LetterBand (x : ℝ) (L : ℋ Letter) : Prop where
  msg (u : Bool) : Glyph.Good x letterFloor (L.text u)
  mask : Glyph.Good x letterFloor L.mask

class LetterKit : Prop where
  /-- Final price estimate. -/
  approx {b : Bool} {f : ℋ Fibre} (hf : Ev (f ∈ fibres)) (hb : Ev (f.sender = b))
      {L : ℋ Letter} (hL : LetterBand flashTop L)
      (hm : ∀ u : Bool, ∀ y z : ℋ (X 3), K.Bd (-m/2) (z-y) →
        ¬ K.Negl (L.text u y) → K.Negl (L.mask z - 1))
      {e : ℋ LF} (he : LFGood flashTop 1.008 e)
      (n : ℋ ℤ) {d : ℋ HTrace} (hd : TraceOK flashTop 0 d) :
    K.TrPays (outputPrice b + inputPrice b / 2) (letterOut f L e n d - letterIdeal f L e n d)

  payload {f : ℋ Fibre} (hf : Ev (f ∈ fibres))
      {L : ℋ Letter} {x : ℝ} (hx : a ≤ x) (hL : LetterBand x L)
      {j : ℋ Addr} (hj : Ev (j ∈ f.slots)) :
    Token.Target (x - a) letterFloor (letterPayload f L j)

end

end Ep

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
