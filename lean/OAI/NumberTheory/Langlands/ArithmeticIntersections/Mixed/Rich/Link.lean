module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Rich.Fresh
public import OAI.NumberTheory.Langlands.Base.Regular
import OAI.NumberTheory.Langlands.SectorAPI

/-!
# Families with links to other references

Supplement to mixed:richness.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Rich
open Arith
open scoped Ac

variable {R : Arith}

private theorem test_coprime {v w : R.Place}
    (hf : ∀ n : ℕ, Fresh w (v.window (-n) 0)) :
    v.Coprime w := by
  intro a b c d
  let X := v.window a b
  obtain ⟨n, hn⟩ := exists_nat_gt (width a b)
  have h := (v.killed_window a b).mono hn.le
  have step := (v.killed_iff_trans h.1 (neg_add_cancel _)).mp h
  have hi := (v.proj_exact (neg_nonpos.mpr h.1) X).monic_iff.mpr step
  let e : IsoA X (v.reduce (-n) 0 X) :=
    (v.shiftUnit X).symm.trans (hi.isIso (v.proj_epic _ _ _)).iso
  exact ((tLeft X).map_isZero (hf n c d)).of_iso
    (((w.reduce c d).iso e).trans (tAssoc ..))

theorem Spare.countable {B : Base} {v} (h : Spare B v) (w : B.R.Place) :
    {i | ¬ (v i).Coprime w}.Countable :=
  (h.fresh_list fun n : ℕ => w.window (-n) 0).mono fun _ hi hf => hi (test_coprime hf).symm

private theorem relay {x y z : R.Place} (eq : x.weight = y.weight)
    (f : x.Link y) (g : y.Link z) : Nonempty (x.Link z) := by
  have l (a : ℝ) : x.weight * a = y.weight * a := by rw [eq]
  refine ⟨⟨fun {a b} h => (f.iso (l a)).trans (g.iso ((l a).symm.trans h)), ?_, ?_⟩⟩
  · intro h
    rw [IsoA.trans_hom, Mor.seq_assoc, g.zero, f.zero]
  · intro a b c p q r add add' ha hb hc
    simp only [IsoA.trans_hom]
    rw [← Mor.seq_assoc, f.mul add add (l a) (l b), Mor.seq_assoc,
      g.mul add add' ((l a).symm.trans ha) ((l b).symm.trans hb),
      ← Mor.seq_assoc, tMap_seq]

/-- All but countably many spares are coprime to a linked reference.
Link alone holds at every spare (no exceptions). -/
theorem Spare.wider {B : Base} [B.Regular] {v}
    (h : Spare B v) {w : B.R.Place} {a : Place ℚ}
    (e : Nonempty ((B.rat a).Link w)) :
    {i | ¬ (v i).Coprime w}.Countable ∧
    ∀ i, Nonempty ((v i).Link w) :=
  ⟨h.countable w, fun i =>
    relay ((h.weight i).trans (B.weight_rat_place _).symm) (h.link i a).some e.some⟩

end Rich

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
