module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.Squash
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Wavelet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windows.Stack

/-!
# Packing a matrix through cards by static splittings

Split each center's space, preserving pins.
With an entire arrow given as blocks on the center spaces,
grow to the space from these splittings.
Pricing the result reduces to pricing a transformed block.
Also: squashing preserves wavelet estimates.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth P3.Vol CategoryTheory Real Windows
open scoped ENNReal

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]
variable {I : Type}

section

variable [Linear ℝ C] [CostLinear ℝ C] [Linear ℂ C]
variable {u v a b : I → ℝ} {η : ℝ}
variable {X Y : I → DSeq (Formal C)}

theorem Squash.wavelet {j : I → ℤ} (hj : Moderate u (fun i => j i))
    {F : ∀ i, Mat (X i) (Y i)}
    (h : Wavelet u v a b η F)
    (ha : ∀ i, log 2 ≤ a i)
    (hx : ∀ i, (X i).Nonneg) (hy : ∀ i, (Y i).Nonneg) :
    Wavelet u v a b η (fun i => Squash.mat (j i) (F i)) := by
  constructor
  · obtain ⟨l,k,p⟩ := h.ticks
    exact ⟨fun i => Panel.twice (l i),
      ⟨k.a,k.b,(ExpLin.const _ 2).mul k.budget⟩,
      Squash.weight hj (fun i => (ha i).trans_eq (k.a i).symm) hx hy p⟩
  · intro K f w g z s
    obtain ⟨l,k,p⟩ := h.view f s
    exact ⟨fun i => Panel.twice (l i),
      ⟨k.a,k.b,k.one, ((ExpLin.const _ 2).mul k.budget).congr fun _ => (mul_div_assoc ..).symm⟩,
      Squash.weight ((hj.comp f).mono s.size)
        (fun i => (ha _).trans_eq (k.a i).symm)
        (fun _ => hx _) (fun _ => hy _) p⟩

end

/-- Two cards on static space X. -/
structure Cassette (X : PropCat C) where
  card : Bool → PropCat C
  cut (b) : X ⟶ card b
  paste (b) : card b ⟶ X
  cut_still (b) : Still (cut b)
  paste_still (b) : Still (paste b)
  total : ∑ b, cut b ≫ paste b = 𝟙 _

namespace Cassette

variable [Fintype I] {X : I → EntCat C}
  (d : ∀ i, Cassette ((EntCat.head C).obj (X i)))

abbrev cards (p : I × Bool) :=
  (EntCat.static C).obj ((d p.1).card p.2)

def split : (DCat.sum X).obj ⟶ (DCat.sum (cards d)).obj :=
  (DCat.sum (cards d)).lift fun p =>
    (DCat.sum X).π p.1 ≫ (EntCat.static C).map ((d p.1).cut p.2)

def splice : (DCat.sum (cards d)).obj ⟶ (DCat.sum X).obj :=
  (DCat.sum (cards d)).desc fun p =>
    (EntCat.static C).map ((d p.1).paste p.2) ≫ (DCat.sum X).ι p.1

lemma split_plus : PinnedPlus (split d) := by
  rw [← Category.comp_id (split d), ← (DCat.sum (cards d)).total, Preadditive.comp_sum]
  refine .sum fun p _ => ?_
  rw [split, SharedCat.FastSum.lift_π_assoc]
  exact ((PinnedPlus.π ..).comp ((d p.1).cut_still p.2).static).comp (.ι ..)

lemma splice_plus : PinnedPlus (splice d) := by
  rw [← Category.id_comp (splice d), ← (DCat.sum (cards d)).total, Preadditive.sum_comp]
  refine .sum fun p _ => ?_
  rw [splice, Category.assoc, SharedCat.FastSum.ι_desc]
  exact (PinnedPlus.π ..).comp (((d p.1).paste_still p.2).static.comp (.ι ..))

lemma split_splice : split d ≫ splice d = 𝟙 _ := by
  rw [← Category.id_comp (splice d), ← (DCat.sum (cards d)).total,
    Preadditive.sum_comp, Preadditive.comp_sum, Fintype.sum_prod_type,
    ← (DCat.sum X).total]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp -proj only [split, splice, Category.assoc, SharedCat.FastSum.ι_desc,
    SharedCat.FastSum.lift_π_assoc]
  change ∑ b, (DCat.sum X).π i ≫
    (EntCat.static C).map ((d i).cut b) ≫ (EntCat.static C).map ((d i).paste b) ≫
    (DCat.sum X).ι i = _
  rw [← Preadditive.comp_sum]
  simp -proj only [← Functor.map_comp_assoc,
    ← Preadditive.sum_comp, ← Functor.map_sum,
    total, CategoryTheory.Functor.map_id, Category.id_comp]

abbrev grow : Grow (DCat.sum X).obj where
  Y := (DCat.sum (cards d)).obj
  s := split d
  r := splice d
  s_pinned := (split_plus d).toPinned
  r_pinned := (splice_plus d).toPinned
  inv := split_splice d

variable (W : (DCat.sum X).obj ⟶ (DCat.sum X).obj)

/-- Entire entry between two centers. -/
abbrev cell (i j : I) := (DCat.sum X).ι i ≫ W ≫ (DCat.sum X).π j

theorem range (p q : I × Bool) :
    cell ((grow d).enlarge W) p q =
      (EntCat.static C).map ((d p.1).paste p.2) ≫ cell W p.1 q.1 ≫
      (EntCat.static C).map ((d q.1).cut q.2) := by
  change cell (splice d ≫ W ≫ split d) p q = _
  simp -proj only [cell, splice, split, Category.assoc,
    SharedCat.FastSum.lift_π, SharedCat.FastSum.ι_desc_assoc]

variable [Linear ℂ C] [CostLinear ℂ C]

lemma value (p q : I) (z : ℂ) (y x) :
    ((EntCat.eval z).map W).mat ⟨q,y⟩ ⟨p,x⟩ =
      ((EntCat.eval z).map (cell W p q)).mat y x := by
  rw [EntCat.eval_map_mat, Mat.eval_apply, EntCat.eval_map_mat, Mat.eval_apply]
  change _ = Formal.eval (((Mat.inj (fun i => (X i).seq) p).comp
    (W.mat.comp (Mat.proj _ q))) y x) z
  rw [Mat.inj_comp_apply, Mat.comp_proj_apply]

theorem sound (p q : I × Bool) (z : ℂ) (y x) :
    ((EntCat.eval z).map ((grow d).enlarge W)).mat ⟨q,y⟩ ⟨p,x⟩ =
      ((d p.1).paste p.2 ≫ (EntCat.eval z).map (cell W p.1 q.1) ≫
        (d q.1).cut q.2).mat y x := by
  rw [value, range, Functor.map_comp, Functor.map_comp, EntCat.eval_static,
    EntCat.eval_static]

end Cassette

namespace Panel

variable {u : Profile I} {X Y : Panel C u} {j : I → ℤ}
  (hj : Moderate u (fun i => j i))

theorem bury_still (i) : Still ((X.bury hj).atI i) :=
  PinnedPlus.of_step |j i| (by
    intro y x h
    obtain rfl|hxy := eq_or_ne x y
    · exact Squash.dist ..
    · exact (h (Mat.id_ne hxy.symm)).elim)

theorem liftOut_still (i) : Still ((X.liftOut hj).atI i) :=
  PinnedPlus.of_step 0 (by
    intro y x h
    obtain rfl|hxy := eq_or_ne y x
    · rw [add_zero]; exact Squash.le ..
    · exact (h (Mat.id_ne hxy)).elim)

end Panel
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer
