module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Coast
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Excursion.Rig
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Whistle

/-!
# Contact for straight excursions
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Nub
open LatticeModifications Tori FieldSetup Excursion

variable {F : Type} [Field F] [NumberField F]
  {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
  (g : Config F) (s : Stage g.d.N) {I : Type}
  (d : Donor K) (l : g.setup.Scope d.p)

lemma contact_bay (u) (i : I) (side)
    (y : s.Packet) (k : s.Packet → ℤ) (z : Cyc.Pt d.p) :
    ((straight g s I d).rig l u).Contact (g.stageMaple s) i side
      (points y k z) (g.bay y k z) := by
  rintro (a|a)
  · change Associated (g.bay y k z (.inl (.inl a))).α (Coil.beta d.p).α
    rw [g.bay_low]
  · change Associated (g.bay y k z (.inl (.inr a))).α
      (Cyc.B (points y k z (s.pack a)))
    rw [g.bay_high]
    exact (diskTag_assoc _).symm

lemma contact_high (u) (i : I) (side) (k : s.Packet → ℤ) :
    ((straight g s I d).rig l u).Contact (g.stageMaple s) i side
      (fun j => Cyc.base d.p (k j))
      (g.tags d.p (g.d.highFold (k ∘ s.pack)).turn) := by
  simpa only [straight, Pi.zero_apply, sub_zero] using
    (straight g s I d).contact l u i side k

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Nub
