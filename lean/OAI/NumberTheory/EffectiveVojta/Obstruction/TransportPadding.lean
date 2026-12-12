module

public import OAI.NumberTheory.ABC.Effective.Fold.Padding
public import OAI.NumberTheory.EffectiveVojta.Obstruction.IdentityCongruences

/-!
# Padding for congruence correction

At a helper the coordinates of a mask can be reduced modulo `ℓ^s`.
Given two small masks `x` and `y` with the same reduction, `Pad.repair`
transports the list of products `g * x` to the list of products `g * y`,
where `g` ranges over the padding list. Its matrix reduces to the
identity at the required simulation precision.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open ABC.Effective.Fold (Tiny reduceHom)
open OAI.NumberTheory.ABC Decoder Transport
open Real (exp log)

/-- Per-repair fee. -/
def delta (P : ProbeParameters) := exp (-P.X / 2)

variable {P : ProbeParameters}

/-- A repeated box list at log scale L serving as buffer. -/
structure Pad (C : Setup P) (L : ℝ) where
  I : Type
  [finite : Fintype I]
  [nonempty : Nonempty I]
  box : I → Box P.s L
  even : EvenFibers box
  card : Fintype.card I ≤ C.q ^ 3
  match_small {x : Mask P} : Tiny (span P 380) x →
    Match (fun i => (box i).val) (fun i => (box i).val * x) (delta P)
  repair (i : Label P) (hi : i ≠ P.star) {x y : Mask P} :
    Tiny (span P 380) x → Tiny (span P 380) y →
    reduceHom P.s (P.prime i) x = reduceHom P.s (P.prime i) y →
    IdentityTransport C i (fun j => (box j).val * x) (fun j => (box j).val * y) (delta P)

attribute [instance] Pad.finite Pad.nonempty

/-- The repeated mask list. -/
abbrev Pad.mask {C : Setup P} {L : ℝ} (b : Pad C L)
    (i : b.I) : Mask P :=
  (b.box i).val

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
