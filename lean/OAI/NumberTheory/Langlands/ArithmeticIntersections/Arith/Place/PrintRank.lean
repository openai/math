module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PrintMap
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.PlaceLen
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Coprime
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionPart

/-!
Read off generic image rank from lengths of wide prints.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac


private theorem cutImage {C : Ac} [Abel C] {X Y Z : C} {f : Mor X Y} {g : Mor Y Z}
    (h : ExactA f g) (ep : g.Epic) : ShortExactA f.range.incl g :=
  ⟨f.range.incl_monic, ExactA.iff_range.mpr (by simp [h.range]), ep⟩

private theorem cokExact {C : Ac} [Abel C] {X Y : C} (f : Mor X Y) : ExactA f f.range.proj :=
  ExactA.iff_range.mpr (by simp)

variable {R : Arith} (v : R.Place)

private theorem len_seq {X Y Z : R.C} {g : Mor Y Z} (h : g.Monic) (f : Mor X Y) :
    v.len (f ≫ₐ g).range.obj = v.len f.range.obj := by
  rw [← v.len_iso (f ≫ₐ g).quotKerIsoRange, ← v.len_iso f.quotKerIsoRange, h.ker_seq]

private theorem rank_seq {X Y Z : R.G} {g : Mor Y Z} (h : g.Monic) (f : Mor X Y) :
    R.rank (f ≫ₐ g).range.obj = R.rank f.range.obj := by
  rw [← R.rank_iso (f ≫ₐ g).quotKerIsoRange, ← R.rank_iso f.quotKerIsoRange, h.ker_seq]

private theorem image_bounds {X Y : R.C} [IsTorsion X] [IsTorsion Y] (f : Mor X Y) :
    0 ≤ v.len f.range.obj ∧ v.len f.range.obj ≤ v.len X := by
  have : IsTorsion f.range.obj := IsTorsion.of_monic f.range.incl_monic
  have : IsTorsion f.ker.obj := IsTorsion.of_monic f.ker.incl_monic
  refine ⟨v.len_nonneg _, ?_⟩
  linarith [v.len_exact f.short_factor, v.len_nonneg f.ker.obj]

theorem len_reduce_bounded (X : R.C) :
    ∃ c, ∀ a b, v.len (v.reduce a b X) - width a b * R.rk X ∈ Set.Icc 0 c := by
  let T := R.tors X
  refine ⟨v.len T.obj, fun a b ↦ ?_⟩
  obtain ⟨h,e⟩ := v.reduce_rightExact a b T.short.exact T.short.epic
  rw [v.len_exact (cutImage h e), v.len_reduce]
  have z : R.rk T.obj = 0 := R.rk_eq_zero.mpr inferInstance
  have w : R.rk X = R.rk T.quot := by simpa [z] using R.rk_exact T.short
  rw [w,add_sub_cancel_right]
  obtain ⟨lo,hi⟩ := v.image_bounds ((v.reduce a b).map T.incl)
  refine ⟨lo, hi.trans ?_⟩
  exact div_le_div_of_nonneg_right (v.deg_reduce_le_deg a b T.obj) v.weight_pos.le

private theorem integral_rank (A B : R.Bundle) (j : Mor A.obj B.obj) :
    ∃ c, ∀ a b,
      width a b * R.rank (A.map B j).range.obj - v.len ((v.reduce a b).map j).range.obj
        ∈ Set.Icc 0 c := by
  have gr : R.rk B.obj = R.rank (A.map B j).range.obj + R.rk j.range.quot := by
    obtain ⟨h,e⟩ := R.exact.rightExact (cokExact j) j.range.proj_epic
    unfold Bundle.map
    rw [A.iso.inv_epic.range_seq, rank_seq B.iso.hom_monic]
    exact R.rank_exact (cutImage h e)
  obtain ⟨c,hc⟩ := v.len_reduce_bounded j.range.quot
  refine ⟨c,fun a b ↦ ?_⟩
  obtain ⟨h,e⟩ := v.reduce_rightExact a b (cokExact j) j.range.proj_epic
  have t := v.len_exact (cutImage h e)
  rw [v.len_reduce, gr, mul_add] at t
  rw [show _ - v.len ((v.reduce a b).map j).range.obj =
    v.len (v.reduce a b j.range.quot) - width a b * R.rk j.range.quot from
      sub_eq_sub_iff_add_eq_add.mpr (t.trans (add_comm ..))]
  exact hc _ _

theorem Printable.rank_bound {v : R.Place} {A B : R.Bundle} {f : Mor A.gen B.gen}
    (h : v.Printable A B f) :
    ∃ c, ∀ a b,
      width a b * R.rank f.range.obj - v.len (v.printMap a b A B f).range.obj ∈ Set.Icc 0 c := by
  obtain ⟨C,i,j,gi,vi,w⟩ := h.present
  obtain ⟨c,b⟩ := v.integral_rank A C j
  refine ⟨c,fun l r ↦ ?_⟩
  rw [← rank_seq gi.monic f, ← len_seq v (vi l r).monic, w, h.print_square l r C w]
  exact b _ _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
