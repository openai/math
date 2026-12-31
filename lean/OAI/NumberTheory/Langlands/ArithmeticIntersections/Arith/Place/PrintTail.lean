module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PrintMap
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.TranslateWindow
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.TwistShow
import OAI.NumberTheory.Langlands.BF.BFComplete

/-!
Compatibility of window print with translation and with a formal arrow
close to the same map in the bounded category.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac


variable {R : Arith} {v : R.Place} {A B : R.Bundle} {f : Mor A.gen B.gen}

theorem Printable.translate (p : v.Printable A B f) {a b c d t : ℝ}
    (h : width a b = width c d) (e : b + t = d) :
    (v.shift t).map (v.printMap a b A B f) ≫ₐ (v.translateIso h e B.obj).hom =
      (v.translateIso h e A.obj).hom ≫ₐ v.printMap c d A B f := by
  obtain ⟨C,i,j,_,eqi,w⟩ := p.present
  rw [← (eqi c d).monic.cancel, Mor.seq_assoc, Mor.seq_assoc,
      p.print_square _ _ C w, ← translateIso_nat, ← Mor.seq_assoc, ← AF.map_seq,
      p.print_square _ _ C w, translateIso_nat]

variable [v.Central]

abbrev tailAction (w : ℝ) (u : Mor (v.formalF A.inB) (v.formalF B.inB)) :
    Mor (v.reduce (-w) 0 A.obj) (v.reduce (-w) 0 B.obj) :=
  (win w).map u

open Rendering

theorem Printable.tail (p : v.Printable A B f) (vis : v.Visible A B f)
    {g : Mor (v.atL A.inB) (v.atL B.inB)}
    (u : Mor (v.formalF A.inB) (v.formalF B.inB))
    (hu : (bd _).map u = v.bounded.map g)
    {w : ℝ} (close : v.HasBound (g - v.showing A B f) (-w)) :
    tailAction w u = v.printMap (-w) 0 A B f := by
  obtain ⟨C,i,j,_,eqi,e⟩ := p.present
  rw [← (eqi (-w) 0).monic.cancel, p.print_square _ _ C e]
  have q : v.showing A B f ≫ₐ read v.atL B C i = read v.atL A C j := by
    rw [← showing_map, ← showing_seq v vis (can_integral _ _), e, showing_map]
  have t : v.HasBound (g ≫ₐ read v.atL B C i - read v.atL A C j) (-w) := by
    rw [← q, ← Mor.sub_seq]
    exact (add_zero (-w)) ▸ close.seq (v.hasBound_atL _)
  have k : (win w).map (u ≫ₐ read v.formalF B C i) = (win w).map (read v.formalF A C j) := by
    apply (BF.bound_win_sub ..).mp
    rw [AF.map_seq, hu]
    exact t
  rw [AF.map_seq] at k
  exact k

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
