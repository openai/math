module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GroupingKit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Grouping
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Slide
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.MapTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lat.LatOperations
import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# Product specialization

Using the decomposition for a group, take product of the specializations on the factors.
For tensor compatibility we produce the joint law for the comparison projections.
Products on upper endpoints descend to windows since maps to killed objects factor
through the windows. By testing on spans as in `Array`, the product into a sector
of a window thus factors through both sector projections and is given by the
corresponding product for that place.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Cast

open CategoryTheory.Langlands

open scoped Ac

variable {R : Arith} {ι : Type} {u v : R.Place}

section Local

variable {X Y X' Y' Z : R.C}

def Desc (Z : R.C) (p : Mor X Y) : Prop :=
  Function.Bijective (fun g : Mor Y Z => p ≫ₐ g)

theorem Desc.seq {p : Mor X Y} {q : Mor Y Y'} (h : Desc Z p) (k : Desc Z q) :
    Desc Z (p ≫ₐ q) := by
  simp only [Desc, Mor.seq_assoc]
  exact h.comp k

theorem desc_iso {f : Mor X Y} (h : f.IsIso) : Desc Z f := by
  refine ⟨fun _ _ => h.cancel_left.mp, fun g => ?_⟩
  exact ⟨_, h.iso.hom_inv_seq g⟩

theorem Desc.of_square {p : Mor X Y} {q : Mor X' Y'} (h : Desc Z p)
    (i : IsoA X X') (j : IsoA Y Y') (e : p ≫ₐ j.hom = i.hom ≫ₐ q) : Desc Z q := by
  rw [← i.inv_hom_seq q, ← e]
  exact (desc_iso i.inv_isIso).seq (h.seq (desc_iso j.hom_isIso))

theorem desc_tensor {p : Mor X X'} {q : Mor Y Y'}
    (hp : ∀ A, Desc Z (A ◁ₐ p)) (hq : ∀ A, Desc Z (A ◁ₐ q)) :
    Desc Z (p ⊗ₐ q) := by
  rw [← wr_seq_wl]
  exact ((hp Y).of_square _ _ (tBraid_nat ..)).seq (hq X')

theorem desc_proj {r} (hz : v.Killed r Z) (b) (X) :
    Desc Z (v.proj (b-r) b X) := by
  refine ⟨fun _ _ => (v.proj_epic _ _ _).cancel.mp, fun f => ?_⟩
  have h := v.proj_exact (sub_le_self b hz.1) X
  have e : b + -r = b - r := (sub_eq_add_neg ..).symm
  have k : v.trans (b-r) b X ≫ₐ f = 0 := by
    apply (v.shiftMul e X).hom_epic.cancel.mp
    rw [← Mor.seq_assoc, ← v.lower_shift e (neg_nonpos.mpr hz.1), ← v.lower_nat,
      (v.lower_eq_zero hz.1).mpr hz, Mor.seq_zero, Mor.seq_zero]
  exact ⟨_, h.seq_desc (v.proj_epic _ _ _) f k⟩

theorem desc_proj_wl {r} (hz : v.Killed r Z) (b) (X A) :
    Desc Z (A ◁ₐ v.proj (b-r) b X) :=
  (desc_proj hz b (A ⊗ₒ X)).of_square _ _ (tAssoc_nat₃ A X (v.windowProj ..))

theorem UnitAt.desc {p : Mor X Y} (h : UnitAt v p) (hz : v.IsLocal Z) (A) :
    Desc Z (A ◁ₐ p) := (h.wl A).bijective hz

end Local

section Product

variable {b d r : ℝ} {A B : R.Bundle}

abbrev Source (v : R.Place) (b d) (A B : R.Bundle) :=
  (A.shift v b).tensor (B.shift v d)

abbrev Target (v : R.Place) (b d) (A B : R.Bundle) :=
  (A.tensor B).shift v (b+d)

def Multiplies (v : R.Place) (b d) (A B : R.Bundle)
    (i : Mor ((v.shift b A.obj) ⊗ₒ (v.shift d B.obj)) (v.shift (b + d) (A.obj ⊗ₒ B.obj))) :=
  (Source v b d A B).map (Target v b d A B) i = aid _

variable {i : Mor ((u.shift b A.obj) ⊗ₒ (u.shift d B.obj)) (u.shift (b + d) (A.obj ⊗ₒ B.obj))}
  {j : Mor ((v.shift b A.obj) ⊗ₒ (v.shift d B.obj)) (v.shift (b + d) (A.obj ⊗ₒ B.obj))}
  (h : Crosses u v) (hi : Multiplies u b d A B i) (hj : Multiplies v b d A B j)

include h hi hj

abbrev cast (u v : R.Place) (r b : ℝ) (X : R.C) :=
  u.proj (b-r) b X ≫ₐ u.partOut v (b-r) b X

theorem joint (hr : 0 ≤ r) :
    ∃ m, (v.proj (b-r) b A.obj ⊗ₐ v.proj (d-r) d B.obj) ≫ₐ m =
        j ≫ₐ v.proj (b+d-r) (b+d) _ ∧
      (cast u v r b A.obj ⊗ₐ cast u v r d B.obj) ≫ₐ m = i ≫ₐ cast u v r (b+d) _ := by
  have hz : v.Killed r (v.reduce (b+d-r) (b+d) (A.obj ⊗ₒ B.obj)) := by
    simpa [width, hr] using v.killed_reduce (b+d-r) (b+d) (A.obj ⊗ₒ B.obj)
  obtain ⟨m,mv⟩ := (desc_tensor (desc_proj_wl hz b A.obj) (desc_proj_wl hz d B.obj)).2
    (j ≫ₐ v.proj (b+d-r) (b+d) _)
  change _ ≫ₐ m = _ at mv
  refine ⟨m,mv,?_⟩
  obtain ⟨l⟩ := h b
  obtain ⟨k⟩ := h d
  let T := (A.tensor l.src).tensor (B.tensor k.src)
  let f := (A.obj ◁ₐ l.a) ⊗ₐ (B.obj ◁ₐ k.a)
  let g := (A.obj ◁ₐ l.b) ⊗ₐ (B.obj ◁ₐ k.b)
  have twin : T.map (Target u b d A B) (f ≫ₐ i) = T.map (Target v b d A B) (g ≫ₐ j) := by
    unfold Multiplies at hi hj
    rw (transparency := .instances) [Bundle.map_seq _ (Source u b d A B),
      Bundle.map_seq _ (Source v b d A B), hi, hj]
    unfold T f g Source
    rw (transparency := .instances) [Bundle.map_tensor, Bundle.map_tensor, l.shift_twin, k.shift_twin]
    rfl
  have localZ := v.isLocal_reduce (b+d-r) (b+d) (A.obj ⊗ₒ B.obj)
  apply (desc_tensor ((l.left.wl A.obj).desc localZ) ((k.left.wl B.obj).desc localZ)).1
  show f ≫ₐ _ = f ≫ₐ _
  have endpt : f ≫ₐ i ≫ₐ cast u v r (b+d) _ = g ≫ₐ j ≫ₐ v.proj (b+d-r) (b+d) _ := by
    rw [← Mor.seq_assoc, ← Mor.seq_assoc g]
    exact h.out_test T (A.tensor B) _ _ twin _
  rw [endpt, ← mv]
  unfold f g cast
  rw (transparency := .instances) [← Mor.seq_assoc, ← tMap_seq,
    h.out_test _ A _ _ (l.shift_twin A), h.out_test _ B _ _ (k.shift_twin B),
    tMap_seq, Mor.seq_assoc]

omit h hi hj

theorem pushStar {v : R.Place} (s : Specialization v) a b A X :
    (v.proj a b _).push (s.star a b A X) = s.sp a b A X :=
  (v.proj_epic a b _).push_pull _

include h hi in
theorem cast_product (hr : 0 ≤ r) {su : Specialization u} {sv : Specialization v}
    [sv.Good] (hs : su.Subsector sv) (X : A.Cut) (Y : B.Cut) :
    (u.partOut v (b+d-r) (b+d) _).push ((u.proj (b+d-r) (b+d) _).push
      (i.push ((su.star (b-r) b A X).tensor (su.star (d-r) d B Y)))) ≤
      sv.sp (b+d-r) (b+d) (A.tensor B) (Sb.tensor X Y) := by
  obtain ⟨j,hj⟩ := Lat.shift_tensor_integral v b d A B
  obtain ⟨m,mv,mu⟩ := joint h hi hj hr
  rw [← Mor.seq_push, ← Mor.seq_push, ← mu, Mor.seq_push, Sb.push_tensor]
  unfold cast
  rw [Mor.seq_push, Mor.seq_push, pushStar, pushStar, hs, hs,
    ← pushStar sv _ _ A, ← pushStar sv _ _ B, ← Sb.push_tensor, ← Mor.seq_push, mv,
    Mor.seq_push, Mor.push_le_iff]
  exact Specialization.Good.star_tensor' b d hr A B X Y j hj

end Product

attribute [local instance] grouping

variable [Fintype ι] {v : ι → R.Place} (g : u.Groups v)

section Boxes

variable {X : R.C} {Y : ι → R.C} {p : ∀ i, Mor X (Y i)} {q : ∀ i, Mor (Y i) X}
  (h : Split v p q)

def box (p : ∀ i, Mor X (Y i)) (s : ∀ i, Sb (Y i)) : Sb X :=
  (bipro.lift p).pull (Sb.prodPi s)

include h

theorem box_deg (s : ∀ i, Sb (Y i)) :
    R.deg (box p s).obj = ∑ i, R.deg (s i).obj := by
  unfold box
  rw [← R.deg_push_of_monic h.jointIso.monic, h.jointIso.epic.push_pull, deg_prodPi]

theorem box_push (s : ∀ i, Sb (Y i)) (i) : (p i).push (box p s) = s i := by
  rw [← bipro.lift_proj p i, Mor.seq_push, box, h.jointIso.epic.push_pull]
  simp

include g

theorem split_le (hx : u.IsLocal X) (U V : Sb X) :
    U ≤ V ↔ ∀ i, (p i).push U ≤ (p i).push V := by
  refine ⟨fun le i => (p i).push_mono le, ?_⟩
  intro le x xu
  rw [← Mor.aid_apply x, ← h.total, Mor.sum_apply]
  refine V.sum_mem (fun i _ => ?_)
  obtain ⟨y,yv,e⟩ := le i (show p i x ∈ (p i).push U from ⟨x,xu,rfl⟩)
  rw [Mor.seq_apply, ← e, ← Mor.seq_apply]
  exact (h.isPart i).proj_mem ((g.sector i).api.part (hx.of_monic V.incl_monic)) yv

end Boxes

variable (sv : ∀ i, Specialization (v i))

def join (u : R.Place) (sv : ∀ i, Specialization (v i)) : Specialization u where
  sp a b A X := box (fun i => u.partOut (v i) a b A.obj) (fun i => (sv i).sp a b A X)

include g

theorem joined : (join u sv).Groups sv :=
  ⟨g, fun i a b A _ => box_push ((aligned g).reduceSplit a b A.obj) _ i⟩

theorem le_iff {a b X} (U V : Sb (u.reduce a b X)) :
    U ≤ V ↔ ∀ i, (u.partOut (v i) a b X).push U ≤ (u.partOut (v i) a b X).push V :=
  split_le g ((aligned g).reduceSplit a b X) (u.isLocal_reduce ..) U V

theorem eq_of {a b X} (U V : Sb (u.reduce a b X))
    (e : ∀ i, (u.partOut (v i) a b X).push U = (u.partOut (v i) a b X).push V) : U = V :=
  le_antisymm ((le_iff g ..).mpr (fun i => (e i).le)) ((le_iff g ..).mpr (fun i => (e i).ge))

omit g in
theorem comm (w : R.Place) (a b) {X Y} (f : Mor X Y) :
    (u.reduce a b).map f ≫ₐ u.partOut w a b Y =
      u.partOut w a b X ≫ₐ (w.reduce a b).map f := by
  unfold partOut
  rw (transparency := .instances) [reduce_map, reduce_map, wr_seq_wl, wl_seq_wr]

variable [∀ i, (sv i).Good]

open Specialization

theorem pull_join {a b c} (h : a ≤ b) (k : b ≤ c) (A : R.Bundle) (X : A.Cut) :
    (u.slide a b a c A.obj).pull ((join u sv).sp a c A X) =
      (join u sv).sp a b A X := by
  apply eq_of_forall_le_iff
  intro T
  rw [← Mor.push_le_iff, le_iff g, le_iff g T]
  apply forall_congr'
  intro i
  rw [← Mor.seq_push, (g.sector i).api.slide_out, Mor.seq_push,
    (joined g sv).2 i, (joined g sv).2 i, Mor.push_le_iff, (sv i).slide_prefix_pull_sp h k]

theorem push_join {a b c} (h : a ≤ b) (k : b ≤ c) (A : R.Bundle) (X : A.Cut) :
    (u.slide a c b c A.obj).push ((join u sv).sp a c A X) =
      (join u sv).sp b c A X := by
  apply eq_of g
  intro i
  rw [← Mor.seq_push, (g.sector i).api.slide_out, Mor.seq_push,
    (joined g sv).2 i, (joined g sv).2 i, (sv i).slide_suffix_push_sp h k]

theorem join_good : (join u sv).Good where
  len_sp' a b A X := by
    unfold len
    rw [div_eq_iff u.weight_pos.ne', ← g.sum_weight, Finset.mul_sum]
    refine (box_deg ((aligned g).reduceSplit a b A.obj) _).trans ?_
    refine Finset.sum_congr rfl (fun i _ => ?_)
    exact (div_eq_iff (v i).weight_pos.ne').mp (Good.len_sp' (s := sv i) a b A X)
  push_sp_le' a b A B _ _ f h := by
    apply (le_iff g ..).mpr
    intro i
    rw [← Mor.seq_push, comm, Mor.seq_push, (joined g sv).2 i, (joined g sv).2 i]
    exact Good.push_sp_le' a b A B f h
  pull_star' {a b c} h k A X := by
    unfold Specialization.star
    rw [← Mor.seq_pull, ← u.proj_slide (le_refl a) k, Mor.seq_pull, pull_join g sv h k]
  star_sup_range' {a b c} h k A X := by
    have eq : (u.proj b c _).push ((join u sv).star a c A X) = (join u sv).sp b c A X := by
      rw [← u.proj_slide_suffix h, Mor.seq_push, pushStar, push_join g sv h k]
    rw [ExactA.iff_range.mp (u.proj_exact k A.obj), ← Mor.pull_push, eq]
    rfl
  star_tensor' b d _ hr A B X Y i hi := by
    conv_rhs => unfold Specialization.star
    apply Mor.push_le_iff.mp
    apply (le_iff g ..).mpr
    intro a
    rw [(joined g sv).2 a]
    exact cast_product ((aligned g).cross a) hi hr ((joined g sv).2 a) X Y

omit g in
public theorem groupingSpec (R) : GroupingSpec R where
  exists_spec {ι} _ _ g sv hv := by
    have := g.finite
    let := Fintype.ofFinite ι
    exact ⟨_, join_good g sv, joined g sv⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Cast
