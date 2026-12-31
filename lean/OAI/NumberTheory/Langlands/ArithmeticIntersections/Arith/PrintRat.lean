module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PrintMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PrintZero
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowRat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Printing on rational cuts

We use rational cuts in lieu of a global specialization.
Application: graph of a sufficiently small arrow specializes horizontally.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith} {A B : R.Bundle}

namespace Place

variable {v : R.Place} {a b : ℝ}

theorem push_spRat_monic {X} (h : A.Rational X) (B : R.Bundle)
    {f : Mor A.obj B.obj} (k : ((v.reduce a b).map f).Monic) :
    ((v.reduce a b).map f).push (v.spRat a b A X) = v.spRat a b B ((A.map B f).push X) := by
  have h' := h.push B f
  apply eq_of_le_of_rk_ge (v.push_spRat_le a b h h' f le_rfl)
  rw [rk_sb,rk_sb,R.deg_push_of_monic k,v.deg_spRat a b h,v.deg_spRat a b h']
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg v.weight_pos.le (le_max_right ..))
  exact (Langlands.len R.G).sb_push_le ..

theorem Printable.spRat_monic {X} (h : A.Rational X)
    {f : Mor A.gen B.gen} (p : v.Printable A B f)
    (k : (v.printMap a b A B f).Monic) :
    (v.printMap a b A B f).push (v.spRat a b A X) = v.spRat a b B (f.push X) := by
  obtain ⟨C,i,j,_,mi,sq⟩ := p.present
  have m := (mi a b).monic
  have e := p.print_square a b C sq
  have n := k.seq m
  rw [e] at n
  apply m.push_injective
  rw [← Mor.seq_push, e, push_spRat_monic h C n, push_spRat_monic (p.rational_push h) C m,
    ← Mor.seq_push, sq]

theorem Printable.spRat_graph (a b : ℝ)
    {f : Mor A.gen B.gen} (p : v.Printable A B f) :
    v.spRat a b (A.bip B) f.graph =
      ((v.reduce a b).map bip.inl + v.printMap a b A B f ≫ₐ (v.reduce a b).map bip.inr).push
        (v.spRat a b A ⊤) := by
  let C := A.bip B
  let ell := A.map C bip.inl
  let ver := B.map C bip.inr
  have l := v.printable_map A C bip.inl
  have r := v.printable_map B C bip.inr
  have lift : ell + f ≫ₐ ver = bip.lift (aid A.gen) f := by
    simp only [ell, ver, C, Bundle.map_inl, Bundle.map_inr, bip.lift, Mor.aid_seq]
  have s := l.add (p.seq r)
  have m : (v.printMap a b A C (ell + f ≫ₐ ver)).Monic := by
    have q := v.printable_map C A bip.fst
    apply Mor.Monic.of_seq (g := (v.reduce a b).map bip.fst)
    rw [← print_map _ _ _ C A, ← print_seq a b s q, Bundle.map_fst, lift, bip.lift_fst, print_aid]
    exact (IsoA.refl _).hom_monic
  have h := s.spRat_monic A.rational_top m
  rw [print_add a b l (p.seq r), print_seq a b p r, print_map, print_map,
    lift, Mor.push_top, bip.range_graph] at h
  exact h.symm

theorem spRat_bot_of_le (v : R.Place) (h : b ≤ a) (A : R.Bundle) (X) :
    v.spRat a b A X = ⊥ := by
  have e : aid (v.reduce a b A.obj) = 0 := v.reduce_isZero h _
  rw [← Mor.aid_push (v.spRat ..), e, Mor.zero_push]

end Place

/-- Calibration on rational graphs (no global specialization required). -/
theorem Bundle.Budget.calibrate {v : R.Place} {a b t : ℝ}
    {f D} (p : A.Budget B f D) (s : D.Split v t) (h : t ≤ a - b) :
    v.spRat a b (A.bip B) f.graph = v.spRat a b (A.bip B) (Mor.graph 0) := by
  rcases le_total b a with k|k
  · rw [v.spRat_bot_of_le k, v.spRat_bot_of_le k]
  have l := p.printable_of_le s (h.trans (sub_nonpos.mpr k))
  have z := v.printable_map A B 0
  have t' : t ≤ -width a b := by rwa [width, max_eq_left (sub_nonneg.mpr k), neg_sub]
  rw [← Bundle.map_zero A B, l.spRat_graph, z.spRat_graph, p.print_eq_zero s t', v.print_map,
    AF.map_zero]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
