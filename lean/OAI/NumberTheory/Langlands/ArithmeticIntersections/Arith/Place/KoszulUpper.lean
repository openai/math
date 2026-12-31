module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.SharpDefs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CapacityBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Sharp.SharpKoszul
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Sharp
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CapacityShift
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Transition
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Upper bound on capacity of a Koszul kernel
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith} {p q : R.Place} {X Y Z : R.C}
    [IsBundle X] [IsBundle Y] [IsBundle Z]
    {c : Mor X Z} {d : Mor Y Z} {t : ℝ}

omit [IsBundle X] in
theorem VanishesTo.embedding {f : Mor X Z}
    (h : p.VanishesTo f t) (hm : f.Monic) (ht : 0 ≤ t) :
    ∃ g : Mor (p.shift t X) Z, g.Monic := by
  have e : (p.shift t).map f ≫ₐ p.proj 0 t Z = 0 := by
    rw [p.proj_nat, h ht (by simp)]
    simp
  obtain ⟨g,hg⟩ := (p.trans_monic ht Z).exists_lift ((p.shift t).map f)
    (by rw [(p.proj_exact ht Z).range]; exact Mor.range_le_ker_iff.mpr e)
  have m : g.Monic := .of_seq (by rw [hg]; exact (p.shift_exact t).map_monic hm)
  exact ⟨_, m.seq (p.shiftUnitIso.app Z).hom_monic⟩

theorem Sharp.koszul_upper [R.Coherent] {O : R.C} [IsBundle O]
    {a : Mor O X} {b : Mor O Y}
    (hc : p.Sharp c) (hd : q.Sharp d) (cp : p.Coprime q)
    (ht : 0 ≤ t) (van : q.VanishesTo d t)
    (h : ShortExactA (bip.lift a b) (bip.desc c (-d)))
    (z : ℝ) (A : R.C) :
    R.capacity z (O ⊗ₒ A) ≤ R.capacity (z - q.weight * t) (X ⊗ₒ A) := by
  have e : a ≫ₐ c = b ≫ₐ d := by
    simpa [bip.lift_desc, ← sub_eq_add_neg, sub_eq_zero] using h.exact.seq_eq_zero
  have m : a.Monic := by
    intro x y eq
    apply h.monic
    apply bip.el_ext
    · simpa
    · have s : b.act x = b.act y := by
        apply (seq_isogeny hd.generic).monic
        rw [← Mor.seq_apply, ← Mor.seq_apply, ← e, Mor.seq_apply, Mor.seq_apply, eq]
      simpa
  have v : q.VanishesTo a t := by
    intro i j l r
    apply (hc.away cp i j).monic.cancel.mp
    rw [← AF.map_seq, e, AF.map_seq, van l r]
    simp
  obtain ⟨g,hg⟩ := v.embedding m ht
  have := R.capacity_tensor_monic (z - q.weight * t) hg A
  rwa [q.capacity_shift_tensor, sub_add_cancel] at this

theorem Sharp.exists_koszul (hc : p.Sharp c) (hd : q.Sharp d) (cp : p.Coprime q) :
    ∃ (O : R.C) (_ : IsBundle O) (a : Mor O X) (b : Mor O Y),
      ShortExactA (bip.lift a b) (bip.desc c (-d)) := by
  let f := bip.desc c (-d)
  refine ⟨f.ker.obj, inferInstance, f.ker.incl ≫ₐ bip.fst, f.ker.incl ≫ₐ bip.snd, ?_⟩
  rw [bip.lift_eta]
  exact ⟨f.ker.incl_monic, f.exact_ker, Mor.epic_iff_range.mpr
    (by rw [bip.range_desc, Mor.range_neg, hc.range_sup hd cp])⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
