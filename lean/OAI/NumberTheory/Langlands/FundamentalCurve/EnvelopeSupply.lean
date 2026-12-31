module

public import OAI.NumberTheory.Langlands.DisplacementEnvelope
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.LWire
public import OAI.NumberTheory.Langlands.FundamentalCurve.Valid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithBs

/-!
# Envelope isogenies into wires

Gate construction intermediary. Widths supported on finite compact
orbit families, with loss concentrated there. The isogeny has rank
one, target a wire; realization of the source has slopes controlled
by the integrated envelope.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith _root_.MeasureTheory

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} (L : T.Level)

def orbitSum (V : Finset (Option Nat.Primes)) (f : L.CompactPt → ℝ) : ℝ :=
  ∑ v ∈ V, ∫ x, f x ∂(L.compactLaw v)

class EnvelopeSupply : Prop where
  sandwich (V : Finset (Option Nat.Primes)) {f g : L.CompactPt → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (fpos : ∀ x, 0 ≤ f x) (gpos : ∀ x, 0 ≤ g x)
    (off : ∀ x : L.CompactPt, x.label ∉ V → g x = 0)
    {S : Set L.CompactPt} (c : IsCompact S)
    (supp : ∀ x ∉ S, f x = 0) (gap : ∀ x ∈ S, f x < g x) :
    ∃ u : L.H.Isogeny,
      u.rank = 1 ∧ (∃ X, u.tgt = L.wire X) ∧ L.Envelope u f g ∧
      ((L.horiz false).realize.bundle u.src).SlopesIn
        (-L.orbitSum V g) (-L.orbitSum V f)

export EnvelopeSupply (sandwich)

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

namespace OAI.NumberTheory.Langlands.FundamentalCurve

class HaveEnvelopeSupply : Prop where
  supply {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
    [SecondCountableTopology T.K] (L : T.Level) : L.EnvelopeSupply

attribute [instance] HaveEnvelopeSupply.supply
