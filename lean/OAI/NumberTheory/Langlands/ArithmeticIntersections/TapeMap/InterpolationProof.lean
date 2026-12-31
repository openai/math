module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.HullProof
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.CoreProof
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.DescentAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.EvalProof
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Restriction

/-!
# Phase persistence and descent
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap

open Arith

theorem accessible {S : Arith} [Ambient S] {Q : PrimePlaces S} {L} {u : Tape Q L}
    (h : u.Valid) : Accessible u := by
  intro p hp B C z a b
  obtain ⟨q,hq,ne⟩ := h.exists_other p
  let y := max (max z 0) (B.age * logPrime p)
  have hy : z ≤ y := le_max_of_le_left (le_max_left _ _)
  exact ⟨q,hq,y,hy,le_max_of_le_left (le_max_right _ _),
    h.evR_epic hp (le_max_right _ _) a b, h.radSR_iso hp hq ne C hy a b⟩

theorem core [EvalMPAPI] : CoreMapAPI :=
  coreProof evalAssumption

theorem phase [EvalMPAPI] [SlotInput] : PhaseAPI :=
  phaseProof evalAssumption

theorem hullInput [HaveCanSpec] [HaveTiltTrick] : HullInput where
  ready v _ cp := by
    let i : ℕ ↪ Nat.Primes := Infinite.natEmbedding _
    exact ⟨HaveTiltTrick.ambient (v ∘ i) (fun _ _ h => cp _ _ (i.injective.ne h)),
      fun p => ⟨_, HaveCanSpec.good (v p)⟩⟩

theorem descent [HullAPI] [EvalMPAPI] [SlotInput] [HaveCanSpec] [HaveTiltTrick] :
    DescentAPI where
  descends ec _tr hm :=
    descends_via evalAssumption ec hm (fun h => accessible h)
      (fun l Z hz => via_hull hullInput ec _ hm l Z hz)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap
