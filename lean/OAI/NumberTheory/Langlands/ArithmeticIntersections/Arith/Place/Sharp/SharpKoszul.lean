module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.SharpDefs
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Sharp
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithKoszul
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion

/-!
# Koszul sequences from a pair of coprime sharp maps
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith} {v w : R.Place} {X Y Z : R.C}
  [IsBundle X] [IsBundle Y] [IsBundle Z]
  {c : Mor X Z} {d : Mor Y Z}

theorem Sharp.incl (hc : v.Sharp c) {S : Sb Z} (h : c.range ≤ S) : v.Sharp S.incl := by
  obtain ⟨f,e⟩ := S.incl_monic.exists_lift c (by simpa using h)
  have i : (R.η.map S.incl).IsIso :=
    ((R.η_monic_iff _).mpr S.incl_monic).isIso (.of_seq (f := R.η.map f)
      (by rw [← AF.map_seq, e]; exact hc.generic.epic))
  exact (v.tailLE_epi (s := f) hc.generic i (Mor.IsIso.aid _).epic
    (by simpa using e.symm)).sharp hc

theorem Sharp.range_sup (hc : v.Sharp c) (hd : w.Sharp d) (cp : v.Coprime w) :
    c.range ⊔ d.range = ⊤ := by
  simpa using ((hc.incl le_sup_left).isIso (hd.incl le_sup_right) cp).epic.range

theorem Sharp.koszul {O : R.C} [IsBundle O] {a : Mor O X} {b : Mor O Y}
    (ha : v.Sharp a) (hb : w.Sharp b)
    (hc : w.Sharp c) (hd : v.Sharp d)
    (cp : v.Coprime w) (comm : a ≫ₐ c = b ≫ₐ d) :
    ShortExactA (bip.lift a b) (bip.desc c (-d)) := by
  refine R.koszul_of_euler (seq_isogeny ha.generic).monic
    ((sup_comm ..).trans (hd.range_sup hc cp)) comm
    (congrArg₂ (· + ·) (rk_isogeny ha.generic).symm (rk_isogeny hd.generic)) ?_
  linarith only [sharp_loss_eq cp hb hc ha hd comm.symm]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
