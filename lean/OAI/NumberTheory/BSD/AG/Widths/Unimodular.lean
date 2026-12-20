module

public import OAI.NumberTheory.BSD.AG.Widths.Basic
public import OAI.NumberTheory.BSD.AG.Widths.Shear
import OAI.NumberTheory.BSD.AG.FMat.Order

/-!
# Integral unimodular substitutions

* `IntegralIso I J A B`, integral invertible coordinate change
  (mixed colors: Gaussian integers on M).
* `IntegralUnimod I J A`: inverse exists.
* `shearW J i v`: elementary shift of axis i by row v.

Column coordinate convention as for `pullW`: `A` maps columns
in J to columns in I, so marks and widths pull from I to J.
"Integral" concerns ordinary marks (`false` mode); also useful
with divided marks, particularly when passing between finite and
divided levels.
-/

public section

set_option autoImplicit false
noncomputable section
open scoped ComplexOrder

namespace OAI.NumberTheory.BSD

open FMat

structure IntegralIso (I J : Scope) (A B : Width) : Prop where
  sub : AGSubst false false A
  «on» : A.On I J
  sub_inv : AGSubst false false B
  on_inv : B.On J I
  mul_inv : A * B = projW I
  inv_mul : B * A = projW J

@[expose] def IntegralUnimod (I J : Scope) (A : Width) : Prop :=
  ∃ B, IntegralIso I J A B

variable {I I' J J' : Scope} {A A' B B' W : Width}
variable {i : Axis} {v : MarkRow}

namespace IntegralIso

lemma unimod (h : IntegralIso I J A B) : IntegralUnimod I J A :=
  ⟨B, h⟩

lemma symm (h : IntegralIso I J A B) : IntegralIso J I B A :=
  ⟨h.sub_inv, h.on_inv, h.sub, h.on, h.inv_mul, h.mul_inv⟩

lemma unique (h : IntegralIso I J A B) (g : IntegralIso I J A B') :
    B = B' := by
  calc
    _ = B * projW I := h.on_inv.2.mul_proj.symm
    _ = projW J * B' := by rw [← g.mul_inv, ← FMat.mul_assoc, h.inv_mul]
    _ = _ := g.on_inv.1.proj_mul

lemma proj (I : Scope) : IntegralIso I I (projW I) (projW I) :=
  ⟨.proj, In.proj, .proj, In.proj, proj_mul_self I, proj_mul_self I⟩

lemma neg (h : IntegralIso I J A B) : IntegralIso I J (-A) (-B) where
  sub := h.sub.neg
  «on» := h.on.neg
  sub_inv := h.sub_inv.neg
  on_inv := h.on_inv.neg
  mul_inv := by rw [FMat.neg_mul, FMat.mul_neg, neg_neg, h.mul_inv]
  inv_mul := by rw [FMat.neg_mul, FMat.mul_neg, neg_neg, h.inv_mul]

lemma trans (h : IntegralIso I J A B) (g : IntegralIso J J' A' B') :
    IntegralIso I J' (A * A') (B' * B) where
  sub := h.sub.mul g.sub
  «on» := h.on.mul g.on
  sub_inv := g.sub_inv.mul h.sub_inv
  on_inv := g.on_inv.mul h.on_inv
  mul_inv := by
    rw [FMat.mul_assoc, ← FMat.mul_assoc A', g.mul_inv, h.on_inv.1.proj_mul, h.mul_inv]
  inv_mul := by
    rw [FMat.mul_assoc, ← FMat.mul_assoc B, h.inv_mul, g.on.1.proj_mul, g.inv_mul]

private lemma cross_zero (ha : A.Cols J) (hb : B.Rows J') (d : Disjoint J J') :
    A * B = 0 := by
  ext1 i j
  rw [ha.mul_apply]
  exact Finset.sum_eq_zero fun k hk => by rw [hb (Finset.disjoint_left.mp d hk), mul_zero]

private lemma union_mul_inv (h : IntegralIso I J A B) (g : IntegralIso I' J' A' B')
    (d : Disjoint I I') (d' : Disjoint J J') :
    (A + A') * (B + B') = projW (I ∪ I') := by
  rw [FMat.add_mul, FMat.mul_add, FMat.mul_add, cross_zero h.on.2 g.on_inv.1 d',
      cross_zero g.on.2 h.on_inv.1 d'.symm, h.mul_inv, g.mul_inv, add_zero, zero_add]
  exact (Finset.sum_union d).symm

lemma union (h : IntegralIso I J A B) (g : IntegralIso I' J' A' B')
    (d : Disjoint I I') (d' : Disjoint J J') :
    IntegralIso (I ∪ I') (J ∪ J') (A + A') (B + B') where
  sub := h.sub.add g.sub
  «on» := (h.on.mono Finset.subset_union_left Finset.subset_union_left).add
    (g.on.mono Finset.subset_union_right Finset.subset_union_right)
  sub_inv := h.sub_inv.add g.sub_inv
  on_inv := (h.on_inv.mono Finset.subset_union_left Finset.subset_union_left).add
    (g.on_inv.mono Finset.subset_union_right Finset.subset_union_right)
  mul_inv := union_mul_inv h g d d'
  inv_mul := union_mul_inv h.symm g.symm d' d

lemma inv_pullW (h : IntegralIso I J A B) (hw : W.In I) :
    pullW B (pullW A W) = W := by
  rw [pullW_pullW, h.mul_inv, hw.pullW_proj]

lemma inv_vecMul (h : IntegralIso I J A B) (hv : v.support ⊆ I) :
    B.vecMul (A.vecMul v) = v := by
  rw [vecMul_vecMul, h.mul_inv, vecMul_proj hv]

end IntegralIso

namespace IntegralUnimod

lemma sub (h : IntegralUnimod I J A) : AGSubst false false A :=
  h.elim fun _ h => h.sub

lemma «on» (h : IntegralUnimod I J A) : A.On I J :=
  h.elim fun _ h => h.on

lemma rows (h : IntegralUnimod I J A) : A.Rows I := h.on.1

lemma cols (h : IntegralUnimod I J A) : A.Cols J := h.on.2

lemma proj (I : Scope) : IntegralUnimod I I (projW I) :=
  (IntegralIso.proj I).unimod

lemma neg (h : IntegralUnimod I J A) : IntegralUnimod I J (-A) :=
  h.elim fun _ h => h.neg.unimod

lemma trans (h : IntegralUnimod I J A) (g : IntegralUnimod J J' A') :
    IntegralUnimod I J' (A * A') :=
  h.elim fun _ h => g.elim fun _ g => (h.trans g).unimod

lemma union (h : IntegralUnimod I J A) (g : IntegralUnimod I' J' A')
    (d : Disjoint I I') (d' : Disjoint J J') :
    IntegralUnimod (I ∪ I') (J ∪ J') (A + A') :=
  h.elim fun _ h => g.elim fun _ g => (h.union g d d').unimod

lemma goodSubst (h : IntegralUnimod I J A) (hj : AllDiv J) : GoodSubst A :=
  hj.goodSubst h.sub.toRatBlock h.cols

lemma pd (h : IntegralUnimod I J A) (hw : W.PD I) : (pullW A W).PD J :=
  h.elim fun _ h => hw.conj_of_left_inverse h.on h.inv_mul

lemma pullW (h : IntegralUnimod I J A) (hj : AllDiv J) (hw : GoodWidthIn I W) :
    GoodWidthIn J (BSD.pullW A W) :=
  hw.pullW (h.goodSubst hj) h.cols

lemma vecMul_ne_zero (h : IntegralUnimod I J A) (hv : v.support ⊆ I) (hne : v ≠ 0) :
    A.vecMul v ≠ 0 := by
  obtain ⟨B, h⟩ := h
  intro e
  apply hne
  rw [← h.inv_vecMul hv, e, zero_vecMul]

end IntegralUnimod

section Rename

variable {f g : Axis → Axis}

private lemma graph_mul_inv (hf : ∀ i ∈ I, f i ∈ J) (hi : ∀ i ∈ I, g (f i) = i) :
    graphW I f * graphW J g = projW I := by
  unfold graphW projW
  rw [graph_mul_graph hf, ← graph_id]
  ext1 i j
  by_cases h : i ∈ I
  · simp only [graph_apply, h, Function.comp_apply, hi i h, id_eq]
  · simp only [graph_apply, h, false_and, ↓reduceIte]

lemma Renames.integralIso (hf : Renames I f) (hi : ∀ i ∈ I, g (f i) = i) :
    IntegralIso I (I.image f) (graphW I f) (graphW (I.image f) g) := by
  have h : ∀ i ∈ I, f i ∈ I.image f := fun _ hi => Finset.mem_image_of_mem _ hi
  have h' : ∀ j ∈ I.image f, g j ∈ I := by
    intro j hj
    obtain ⟨i, hi', rfl⟩ := Finset.mem_image.mp hj
    rwa [hi i hi']
  refine ⟨hf.agSubst, .graph h, (hf.of_left_inverse hi).agSubst,
    .graph h', graph_mul_inv h hi, graph_mul_inv h' ?_⟩
  intro j hj
  obtain ⟨i, hi', rfl⟩ := Finset.mem_image.mp hj
  rw [hi i hi']

lemma Renames.unimod (hf : Renames I f) :
    IntegralUnimod I (I.image f) (graphW I f) :=
  (hf.integralIso (fun _ hi => hf.inj.leftInvOn_invFunOn hi)).unimod

end Rename

section Shear

lemma vecMul_shearW {x : MarkRow} (hx : x.support ⊆ J) (i : Axis) (v : MarkRow) :
    (shearW J i v).vecMul x = x + (x i) • v := by
  rw [shearW, vecMul_add, vecMul_proj hx, vecMul_rowAt]

lemma Axis.row_vecMul_shearW (i : Axis) (hi : i ∈ J) (v : MarkRow) :
    (shearW J i v).vecMul i.row = i.row + v := by
  rw [vecMul_shearW, row_apply, ite_eq_left rfl, one_smul]
  simpa [row] using hi

lemma pullW_shearW_sq (hi : i ∈ J) (v : MarkRow) :
    pullW (shearW J i v) (outer i.row) = outer (i.row + v) := by
  rw [pullW_outer, i.row_vecMul_shearW hi]

lemma pullW_shearW_of_notMem (hw : W.In I) (hs : I ⊆ J) (hi : i ∉ I) (v : MarkRow) :
    pullW (shearW J i v) W = W := by
  have h : pullW (shearW J i v) W = pullW (projW J) W :=
    hw.pullW_congr fun k hk j => by
      have : k ≠ i := ne_of_mem_of_not_mem hk hi
      simp [shearW, rowAt_apply, this]
  rw [h, (hw.mono hs).pullW_proj]

lemma AGSubst.shearW (J : Scope) (hv : AGRow false i.color v) :
    AGSubst false false (BSD.shearW J i v) :=
  .add .proj (hv.rowAt rfl rfl)

lemma IntegralIso.shearW (hi : i ∈ J) (hv : AGRow false i.color v)
    (hs : v.support ⊆ J) (he : v i = 0) :
    IntegralIso J J (BSD.shearW J i v) (BSD.shearW J i (-v)) where
  sub := .shearW _ hv
  «on» := In.shearW hi hs
  sub_inv := .shearW _ hv.neg
  on_inv := In.shearW hi (by simpa)
  mul_inv := shearW_mul_neg hi hs he
  inv_mul := shearW_neg_mul hi hs he

lemma IntegralUnimod.shearW (hi : i ∈ J) (hv : AGRow false i.color v)
    (hs : v.support ⊆ J) (he : v i = 0) :
    IntegralUnimod J J (BSD.shearW J i v) :=
  (IntegralIso.shearW hi hv hs he).unimod

end Shear

end OAI.NumberTheory.BSD
