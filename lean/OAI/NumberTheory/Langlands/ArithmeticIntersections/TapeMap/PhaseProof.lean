module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.PhaseAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.MotionProof
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.TapeClosure

/-!
# Forward phase persistence
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap

open Arith


/-- Two inputs, to be supplied from the tape rank theory and density of
regular separators. -/
class SlotInput : Prop where
  slots {R S : Arith} [Ambient R] [Ambient S]
      {P : PrimePlaces R} {Q : PrimePlaces S} {L} {t : Tape P L} {u : Tape Q L}
      {G : Type} [Group G] [MeasurableSpace G] [TopologicalSpace G]
      [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
      [SecondCountableTopology G] [T2Space G]
      {l : t.Label G} {l' : u.Label G} {m : AddMap R S} {r} (x : Change m r t u) :
      x.Cells l l' → t.Valid → u.Valid → l.Valid → l'.Valid → x.Slots l l'
  visible {R : Arith} [Ambient R] {P : PrimePlaces R} {L} {t : Tape P L}
      {G : Type} [Group G] [MeasurableSpace G] [TopologicalSpace G]
      [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
      [SecondCountableTopology G] [T2Space G]
      {l : t.Label G} {d : PrimeMotion P G} :
      l.PrePhase d → Change.CellsVisible l

section
variable {R S : Arith} [Ambient R] [Ambient S]
variable {P : PrimePlaces R} {Q : PrimePlaces S} {L}
variable {t : Tape P L} {u : Tape Q L} {m : AddMap R S} {r} (x : Change m r t u)
variable {G : Type} [Group G] [MeasurableSpace G] [TopologicalSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [SecondCountableTopology G] [T2Space G]
variable {l : t.Label G} {l' : u.Label G}

namespace Change

variable [SlotInput]

theorem preserves (c : x.Cells l l') (ht : t.Valid) (hu : u.Valid) (hl : l.Valid) :
    PreservesLabel l l' x.slot x.src :=
  (SlotInput.slots x c ht hu hl (c.valid_iff.mpr hl)).preserves c hl

theorem prePhase (c : x.Cells l l') (hu : u.Valid)
    {d : PrimeMotion P G} {d' : PrimeMotion Q G}
    (h : l.PrePhase d) (hd : d'.Valid) (hr : d'.retained = d.retained)
    (localMap : ∀ p ∈ d.retained, ∃ g : Q.Eval p → P.Eval p, Function.Surjective g ∧
      (∀ e, Reads m r (g e) e) ∧ d'.h p = d.h p ∘ g) :
    l'.PrePhase d' := by
  have k := x.preserves c h.tape hu h.label
  refine ⟨hu, hd, k.valid, k.separation h.separation, ?_, ?_⟩
  · rw [hr, x.uses]; exact h.subset
  intro p hp
  have := hd.places.spec hp
  rw [hr] at hp
  have := h.motion.places.spec hp
  obtain ⟨g,hg,reads,eq⟩ := localMap p hp
  rw [eq]
  exact (c.localAt_iff (SlotInput.visible h) (h.subset hp) (d.h p) g hg reads).mpr
    (h.localAt hp)

end Change
end

namespace Change

variable {R S : Arith}
variable {P : PrimePlaces R} {Q : PrimePlaces S} {L} {t : Tape P L}
variable {G : Type} [MeasurableSpace G]

theorem cells_map (l : t.Label G) {m : Map R S} (h : m.Matches P Q t.uses) :
    (map h).Cells l (l.map m Q) := by
  intro B y s _
  rw [slot_map]
  rfl

theorem cells_amplify (l : t.Label G) {A : R.Bundle} (hn : A.Neutral) (hp : 0 < A.rank) :
    (amplify t hn hp).Cells l (l.amplify A) := by
  intro B y s _
  rw [slot_amplify]
  rfl

end Change

theorem labelProof [SlotInput] : LabelAPI where
  toTapeAPI := tapeAPI
  map hm ht hl := by
    have hu := tapeAPI.valid_map hm ht
    have k := (Change.map hm).preserves (Change.cells_map _ hm) ht hu hl
    rwa [Change.slot_map, Change.src_map] at k
  amplify hn hp ht hl := by
    have hu := tapeAPI.valid_amplify hn hp ht
    have k := (Change.amplify _ hn hp).preserves (Change.cells_amplify _ hn hp) ht hu hl
    rwa [Change.slot_amplify, Change.src_amplify] at k

theorem phaseProof [SlotInput] (E : EvalAssumption) : PhaseAPI where
  toLabelAPI := labelProof
  toMotionAPI := motionProof E
  pre_map hm h := by
    refine (Change.map hm).prePhase (Change.cells_map _ hm)
      (tapeAPI.valid_map hm h.tape) h ((motionProof E).valid (hm.mono h.subset) h.motion) rfl ?_
    intro p hp
    have e := E _ hm.strong (hm.eq (h.subset hp))
    exact ⟨_, e.surjective, e.reads, rfl⟩
  pre_amplify hn hp h :=
    (Change.amplify _ hn hp).prePhase (Change.cells_amplify _ hn hp)
      (tapeAPI.valid_amplify hn hp h.tape) h h.motion rfl
      (fun _ _ => ⟨id, Function.surjective_id, Reads.tensorLeft _, rfl⟩)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap
