module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Epoch.LiftWire
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MegaStage

/-!
# Mega realization theorem with a refinement property

This is the Mega theory but with an extra clause permitting pullback
of a link to the diagonal in trimmed arithmetic, in situations where
the source category has the diagonal retraction property. Used internally
to obtain the lifting form of amplification from the same construction.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

def Refinable {R S : Arith} (m : Arith.Map R S) : Prop :=
  ∀ [R.IsDense] [R.Trimmed] [R.DiagRet]
    {I : Type} {a b : Epoch.Stack R I}, (a.map m).Link (b.map m) → a.Uplink b

class RefinableTheory : Prop where
  factory {R : Arith} [R.Ambient] {P : PrimePlaces R}
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] {m : PrimeMotion P G}
    (hm : m.Valid) (hh : m.Horizon)
    (Q : ℕ → EpochWire R G) (hq : ∀ n, (Q n).Good m (levelWidth n))
    (W : Wires R) (hw : ∀ k, (W.bundle k).rank = 1)
    (plug : (n : ℕ) → BPort (Q n).bundle (W.bundle (.inl n))) :
    ∃ (M : Mega W) (T : Stage G ℝ M.space),
      Refinable M.m ∧ M.Full T ∧ M.Active T (fun n f => (plug n).cut ((Q n).slot f))

theorem RefinableTheory.megaTheory [RefinableTheory] : MegaTheory := by
  constructor
  intro R _ P G _ _ _ _ _ _ _ _ m hm hh wires hgood W hw plug
  obtain ⟨M,T,-,h⟩ := RefinableTheory.factory hm hh wires hgood W hw plug
  exact ⟨M,T,h⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
