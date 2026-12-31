module

public import OAI.NumberTheory.Langlands.FundamentalCurve.SlotsSlotsAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.HStage.JetMap
public import OAI.NumberTheory.Langlands.FundamentalCurve.HStage.JetCompat

/-!
# Slot jet functors API

Under `h : SlotSetup l s`, use `h.slotJets` (`h.slotJetsOn` if restricting wires).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} (W : WireClass R)
variable {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] [CompactSpace G]
    (l : t.Label G) (s : Sample P G)

variable [R.NeutralTensor] in
/-- Jets on slots. -/
structure SlotJetTheory : Prop extends SlotTheory W l s where
  port : l.PortJets s
  /-- Jet functor and laws. Source horizontal. Target valid.
  Source closed only if target closed. -/
  jet {S T : HStage R W} {c d} :
    S.Horizontal s c → T.Valid d → c ≤ d → S.JetLaws T l s
  /-- Refinement exactness (all coherent) in case of uncompleted source. -/
  exactJet {S T : HStage R W} {d} :
    S.Horizontal s false → T.Valid d → S.ExactJetLaws T l s
  /-- Compatibility precomposing by an inclusion of stages at source. -/
  pre {S S' T : HStage R W} {c c' d} :
    S.Horizontal s c → S'.Horizontal s c' → T.Valid d → c ≤ d → c' ≤ d →
    ∀ {m : BasedMap S.F S'.F}, S.Over S' m.toBasedTMap →
    ∀ {w a b}, (T.slots l).GOK w a b → S.JetPre T S' l s m.toBasedTMap w a b
  /-- Compatibility postcomposing by a move. -/
  post {S T T' : HStage R W} {c d d'} :
    S.Horizontal s c → T.Valid d → T'.Valid d' → c ≤ d → c ≤ d' →
    ∀ {m : BasedTMap T.F T'.F},
      (∀ X, T'.H.rank (m.g X) = T.H.rank X) → (∃ r, m.Affine r 0) →
    ∀ {w a b a' b'}, (T.slots l).GOK w a b → (T'.slots l).GOK w a' b' →
      T.Moves T' l m a a' → T.Moves T' l m b b' →
      S.JetPost T T' l s m w a b a' b'

class SlotJetAPI : Prop extends SlotsAPI where
  jets {R : Arith} [Ambient R] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    {l : t.Label G} {s : Sample P G}
    (h : SlotSetup l s) {W : WireClass R} (ht : W.HasTape t) :
    SlotJetTheory W l s

variable [T2Space G] [SecondCountableTopology G] [Ambient R] [SlotJetAPI]
variable {W l s}

theorem SlotSetup.slotJetsOn (h : SlotSetup l s) (ht : W.HasTape t) : SlotJetTheory W l s :=
  SlotJetAPI.jets h ht

theorem SlotSetup.slotJets (h : SlotSetup l s) : SlotJetTheory .all l s :=
  h.slotJetsOn h.hasTape

end OAI.NumberTheory.Langlands.FundamentalCurve
