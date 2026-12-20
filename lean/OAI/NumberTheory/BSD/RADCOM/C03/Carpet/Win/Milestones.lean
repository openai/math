module
public import OAI.NumberTheory.BSD.RADCOM.C03.Carpet.Win.Defs

/-!
# Conditioning proof milestones

Tasks for assembling the proof of `Carpet.Theory`. They include
an ultralimit existence principle for winning scores, the main
conditioning argument yielding product compatibility, and a final
step of exposing intervals in that compatibility.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Carpet

open OAI.NumberTheory.HeckeWeil.AR

variable {S : Studio} (Q : Carpet S)

structure Cylinders : Prop where
  reg_right {A} {x : Q.Cut A} : Q.Reg x → ∀ B, Q.Reg (Q.right x B)
  reg_left {B} {y : Q.Cut B} : Q.Reg y → ∀ A, Q.Reg (Q.left A y)
  right {A} {x : Q.Cut A} : Q.Reg x → ∀ B,
    Q.deg (Q.right x B) = Q.deg x * Q.rk B + len x * Q.total B
  left {B} {y : Q.Cut B} : Q.Reg y → ∀ A,
    Q.deg (Q.left A y) = Q.total A * len y + Q.rk A * Q.deg y

/-- Degree tilted by row and column tilts. -/
def joint {A B} (s : Tint (Q.Cut A)) (t : Tint (Q.Cut B)) :=
  (t.map (Q.left A)).add ((s.map (Q.right · B)).add (Q.D _))

structure Product : Prop extends Q.Cylinders, Q.Pure where
  call {A B} (s : Tint (Q.Cut A)) (t : Tint (Q.Cut B)) :
    (Q.joint s t).slope.CallLE ((s.add (Q.D _)).slope * (t.add (Q.D _)).slope)

namespace Win

class Closedness : Prop where
  realize {S : Studio} {P : Carpet S} (σ : Setup P) (v : Ticket P → ℝ)
      (h : ∀ ε : ℝ, 0 < ε → ∀ s : Finset (Ticket P),
        ∃ B : Ballot σ, B.tol ≤ ε ∧ ∀ i ∈ s, v i ≤ B.score i + ε) :
    ∃ B : Ballot σ, B.tol = 0 ∧ ∀ i, v i ≤ B.score i

class Existence : Prop where
  winner {S : Studio} {P : Carpet S} (σ : Setup P) :
    ∃ W : Ballot σ, W.Winner

class Conditioning : Prop where
  product {S : Studio} {P : Carpet S} {σ : Setup P} (W : Ballot σ) :
    W.Winner → W.Q.Product

class Peeling : Prop where
  peel {S : Studio} (Q : Carpet S) : Q.Product → Q.Grid ∧ Q.Upper

end Win

end OAI.NumberTheory.BSD.RADCOM.Carpet
