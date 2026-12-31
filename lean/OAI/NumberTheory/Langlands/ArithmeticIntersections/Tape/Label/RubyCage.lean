module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Ruby
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Defect
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Sharp.SharpKoszul
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.KoszulTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithTensor
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Radices and the cage constraint
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

open Arith Filter
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {l : t.Label G}

variable {p q : Nat.Primes} {w u v : ℝ} {f : Profile G} {X : R.C}

theorem Red.pull_cage (h : l.Red p w u f) (S : Sb X) :
    (t.radT p w u ▷ₐ X).pull (l.source.cage u f S) =
      (l.source.slotProj w f ⊗ₐ S.proj).pull (l.ruby p w u f ▷ₐ S.quot).ker := by
  rw [l.source.cage_ker, ← Mor.ker_seq, ← Mor.ker_seq,
    tMap_seq_tMap, tMap_seq_tMap, h.eval]
  simp

theorem Red.push_cage_le (h : l.Red p w u f) (S : Sb X) :
    (t.radT p w u ▷ₐ X).push (l.source.cage w f S) ≤ l.source.cage u f S := by
  rw [Mor.push_le_iff, h.pull_cage, l.source.cage_ker]
  exact Mor.ker_le_pull ..

theorem RubyLaws.pull_cage_pair {F : Filter (Profile G)} {r : ℝ} (hl : l.RubyLaws F r)
    (hp : p ∈ t.uses) (hq : q ∈ t.uses) (hne : p ≠ q)
    (hw : 0 < w) (hu : w ≤ u) (hv : w ≤ v) (S : Sb X) :
    ∀ᶠ f in F, (t.radT p w u ▷ₐ X).pull (l.source.cage u f S) ⊓
      (t.radT q w v ▷ₐ X).pull (l.source.cage v f S) = l.source.cage w f S := by
  let z := u + v - w
  have e : u - w = z - v := by unfold z; ring
  filter_upwards [hl.red hp hw hu, hl.red hq hw hv,
      hl.red hp (hw.trans_le hv) (show v ≤ z by linarith),
      hl.red hq (hw.trans_le hu) (show u ≤ z by linarith)]
      with f a b d c
  have comm : l.ruby p w u f ≫ₐ l.ruby q u z f =
      l.ruby q w v f ≫ₐ l.ruby p v z f := by
    apply (l.source.slotProj_epic w f).cancel.mp
    rw [← Mor.seq_assoc, a.eval, Mor.seq_assoc, c.eval,
      ← Mor.seq_assoc, hl.tape.radT_comm hp hq hw.le hu hv e,
      Mor.seq_assoc, ← d.eval, ← Mor.seq_assoc, ← b.eval, Mor.seq_assoc]
  have m := (koszul_wr (a.sharp.koszul b.sharp c.sharp d.sharp
    (hl.tape.places.coprime hp hq hne) comm) S.quot).monic
  rw [a.pull_cage, b.pull_cage, ← Mor.pull_inf,
    ← bip.ker_lift, m.ker, Mor.pull_bot, l.source.cage_ker]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label
