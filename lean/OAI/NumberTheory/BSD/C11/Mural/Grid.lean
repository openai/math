module
public import OAI.NumberTheory.BSD.C11.Mural.Degree
public import OAI.NumberTheory.BSD.C11.Mural.Tens
import OAI.NumberTheory.BSD.Cat.Grid.Slice

/-! # Transfer of the grid rule through grading

At each canonical cell we use the sliced grid on intervals.
This matches the tensor grading on boxes by the categorical
tensor construction. Then sum. In particular the cross rule
persists; it does not suffice here to check boxes alone.
 -/

@[expose] public section
noncomputable section
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj

namespace OAI.NumberTheory.BSD

section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {L : ι → Type*} {M : κ → Type*} {P : ι × κ → Type*}
  [∀ i, RankLat (L i)] [∀ j, RankLat (M j)] [∀ ij, RankLat (P ij)]
  {d : ∀ i, Degree (L i)} {e : ∀ j, Degree (M j)} {f : ∀ ij, Degree (P ij)}
  {X Y Z : Type*} [RankLat X] [RankLat Y] [RankLat Z]
  {D : Degree X} {E : Degree Y} {F : Degree Z}

/-- A rectangle whose regular part splits into a product of
grids itself obeys the grid rule. -/
theorem Rect.Grid.of_pi {R : Rect X Y Z}
    {r : ∀ ij : ι × κ, Rect (L ij.1) (M ij.2) (P ij)}
    {x : LatPi L → X} {y : LatPi M → Y} {z : LatPi P → Z}
    (hx : (Degree.pi d).FullEmbedding D x)
    (hy : (Degree.pi e).FullEmbedding E y)
    (hz : (Degree.pi f).FullEmbedding F z)
    (g : ∀ ij, (r ij).Grid (d ij.1) (e ij.2) (f ij))
    (box : ∀ a b, R.box (x a) (y b) =
      z (WProd.mk fun ij => (r ij).box (a ij.1) (b ij.2))) :
    R.Grid D E F := by
  have left (a) : R.left (x a) = z (WProd.mk fun ij => (r ij).left (a ij.1)) := by
    simpa only [hy.embed.top, WProd.top_apply, box_top_right] using box a ⊤
  have right (b) : R.right (y b) = z (WProd.mk fun ij => (r ij).right (b ij.2)) := by
    simpa only [hx.embed.top, WProd.top_apply, box_top_left] using box ⊤ b
  have cross (a b) : R.cross (x a) (y b) =
      z (WProd.mk fun ij => (r ij).cross (a ij.1) (b ij.2)) := by
    rw [cross_eq_sup, left, right, ← hz.embed.sup]
    rfl
  constructor <;> intro u v hu hv <;>
    obtain ⟨a,rfl⟩ := hx.surj hu <;> obtain ⟨b,rfl⟩ := hy.surj hv <;>
    rw [hx.reg] at hu <;> rw [hy.reg] at hv <;> rw [box]
  · rw [hz.reg]
    exact fun ij => (g ij).reg_box (hu _) (hv _)
  · rw [hz.d, hx.d, hy.d, hx.len, hy.len, Degree.d_pi d hu, Degree.d_pi e hv,
        WProd.len_eq, WProd.len_eq, Degree.d_pi]
    · rw [Fintype.sum_prod_type, Finset.sum_mul, Finset.sum_mul]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simpa using (g (i,j)).d_box (hu i) (hv j)
    · exact fun ij => (g ij).reg_box (hu _) (hv _)
  · rw [cross, left, right]
    simp only [hz.d]
    rw [Degree.d_pi, Degree.d_pi, Degree.d_pi, Degree.d_pi,
        ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    · exact Finset.sum_congr rfl fun ij _ => (g ij).d_cross (hu _) (hv _)
    · exact fun ij => (g ij).reg_box (hu _) (hv _)
    · exact fun ij => (g ij).reg_right (hv _)
    · exact fun ij => (g ij).reg_left (hu _)
    · exact fun ij => (g ij).reg_cross (hu _) (hv _)

end

section

variable {L M P : Type*} [RankLat L] [RankLat M] [RankLat P]
  {R : Rect L M P} {D : Degree L} {E : Degree M} {F : Degree P}

open Set in
private theorem slice_aux (g : R.Grid D E F)
    {a x : L} {b y : M} {c z : P} [Fact (a ≤ x)] [Fact (b ≤ y)] [Fact (c ≤ z)]
    {ha : D.reg a} {hx : D.reg x} {hb : E.reg b} {hy : E.reg y}
    {hc : F.reg c} {hz : F.reg z}
    {s t u : ℝ}
    (hl : c = R.corner a x b y) (hh : z = R.box x y) (hs : u = s + t) :
    ∃ r : Rect (Icc a x) (Icc b y) (Icc c z),
      (∀ x' y', (r.box x' y').val = c ⊔ R.box x' y') ∧
      r.Grid ((D.interval ha hx).shift s) ((E.interval hb hy).shift t)
        ((F.interval hc hz).shift u) := by
  subst c z u
  exact ⟨_, fun _ _ => rfl, (g.slice ha hx hb hy).shift s t⟩

end

section
variable {ι κ : Type} [PartialOrder ι] [PartialOrder κ] [Fintype ι] [Fintype κ]
  {C : Stage} [C.Tensor] [C.TensorFlat] [C.TensorVol] [C.Full]
  {X X' Y Y' : C.Obj}
  {D : Degree X.Cut} {E : Degree Y.Cut} {F : Degree (X ⊗ₒ Y).Cut}
  {D' : Degree X'.Cut} {E' : Degree Y'.Cut} {F' : Degree (X' ⊗ₒ Y').Cut}
  {m : Mural ι X X'} {n : Mural κ Y Y'} {q : ι → ℝ} {r : κ → ℝ}

namespace Rect.Grid

theorem grades (g : (X.rect Y).Grid D E F)
    (hm : D.Grades D' m q) (hn : E.Grades E' n r)
    (ht : F.Grades F' (m.tens n) (fun ij => q ij.1 + r ij.2)) :
    (X'.rect Y').Grid D' E' F' := by
  choose R hbox hgrid using fun ij : ι × κ =>
    slice_aux g (ha := hm.flat.reg_lo ij.1) (hx := hm.flat.reg_hi ij.1)
      (hb := hn.flat.reg_lo ij.2) (hy := hn.flat.reg_hi ij.2)
      (hc := ht.flat.reg_lo ij) (hz := ht.flat.reg_hi ij)
      (m.net.tens_lo n.net ij) (m.net.tens_hi n.net ij)
      (show -(q ij.1 + r ij.2) = _ from neg_add _ _)
  refine of_pi (r := R) hm.fullEmbedding_pack hn.fullEmbedding_pack
    ht.fullEmbedding_pack hgrid ?_
  intro a b
  rw [rect_box]
  apply ((m.split_pack a).tens (n.split_pack b)).ext ((m.tens n).split_pack _)
  intro ij
  rw [m.back_tens, m.back_pack, n.back_pack, Mural.back_pack]
  exact (hbox ..).symm

theorem flat_tens_mural (g : (X.rect Y).Grid D E F)
    (hm : m.net.Flat D) (hn : n.net.Flat E) :
    (m.tens n).net.Flat F :=
  g.flat_net hm hn

theorem grade (g : (X.rect Y).Grid D E F)
    (hm : m.net.Flat D) (hn : n.net.Flat E) (q : ι → ℝ) (r : κ → ℝ) :
    (X'.rect Y').Grid (D.grade m hm q) (E.grade n hn r)
      (F.grade (m.tens n) (g.flat_tens_mural hm hn) (fun ij => q ij.1 + r ij.2)) :=
  g.grades (D.grades_grade ..) (E.grades_grade ..) (F.grades_grade ..)

end Rect.Grid
end

namespace Mural

variable {ι κ : Type} [PartialOrder ι] [PartialOrder κ] [Finite ι] [Finite κ]
  {C : Stage} [C.Tensor] [C.TensorFlat] [C.TensorVol] {X X' Y Y' : C.Obj}
  (m : Mural ι X X') (n : Mural κ Y Y')

theorem back_left (ij) (U) :
    (m.tens n).back ij ((X'.rect Y').left U) =
      (X.rect Y).corner (m.back ij.1 U) (m.net.hi ij.1) (n.net.lo ij.2) (n.net.hi ij.2) := by
  rw [rect_left, back_tens, back_top, net_tens, Net.tens_lo, Rect.corner, rect_box, rect_box,
      sup_right_comm, sup_eq_right.mpr (Cut.tens_mono (m.lo_le_back ..) le_rfl)]

theorem back_right (ij) (V) :
    (m.tens n).back ij ((X'.rect Y').right V) =
      (X.rect Y).corner (m.net.lo ij.1) (m.net.hi ij.1) (n.back ij.2 V) (n.net.hi ij.2) := by
  rw [rect_right, back_tens, back_top, net_tens, Net.tens_lo, Rect.corner, rect_box, rect_box,
      sup_assoc, sup_eq_right.mpr (Cut.tens_mono le_rfl (n.lo_le_back ..))]

end Mural
end OAI.NumberTheory.BSD
