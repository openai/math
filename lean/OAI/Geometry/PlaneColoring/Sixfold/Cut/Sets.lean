module

public import OAI.Geometry.PlaneColoring.Sixfold.Cut.Base

/-!
# Set algebra in the cut proof

`One` recognizes singletons via packed words; `Split` means disjoint union.
All proofs that sets stand in relations are themselves Datalog deductions.
For example, the generator's sets are Patricia tries (higher differing bits
first); `splitGrid` lets it check a prescribed split by splitting both
children. But tries and sortedness are not assumptions. Even range
bounds (for showing disjointness efficiently) are proved below.
-/

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Sixfold.Cut.Db
open Set

variable (d : Db)

def Bounds (s : S) (lo hi : Raw) : Prop :=
  ∀ w ∈ d.words s, lo.toNat ≤ (raw w).toNat ∧ (raw w).toNat ≤ hi.toNat

def Apart (x y : S) : Prop := Disjoint (d.words x) (d.words y)
def Meet (x y z : S) : Prop := d.words z = d.words x ∩ d.words y

/-! ### Structural rules -/

private theorem tip_inj {x y : Raw} (e : tip x = tip y) : x = y := by
  have h := congrArg (fun b : Node => b.2.setWidth 36) e
  change (x.setWidth 38).setWidth 36 = (y.setWidth 38).setWidth 36 at h
  rw [BitVec.setWidth_setWidth (by decide), BitVec.setWidth_setWidth (by decide)] at h
  exact h

private theorem fork_inj {x y x' y' : S} (e : fork x y = fork x' y') :
    x = x' ∧ y = y' := by
  have e' : y ++ x = y' ++ x' := congrArg Prod.snd e
  have h := congrArg (BitVec.extractLsb' 0 19) e'
  have i := congrArg (BitVec.extractLsb' 19 19) e'
  rw [BitVec.extractLsb'_append_eq_right, BitVec.extractLsb'_append_eq_right] at h
  rw [BitVec.extractLsb'_append_eq_left, BitVec.extractLsb'_append_eq_left] at i
  exact ⟨h,i⟩

private theorem tags {a x y} (e : tip a = fork x y) : False :=
  Bool.noConfusion (show true = false from congrArg Prod.fst e)

theorem oneTip (s : S) (a : Raw) (nz : s ≠ 0)
    (r : d.node s = tip a) : d.One s a := by
  unfold One
  ext w
  change d.Reads w s ↔ w = _
  rw [← Equiv.apply_eq_iff_eq raw, Equiv.apply_symm_apply]
  constructor
  · intro h
    cases h with
    | leaf _ e => exact tip_inj (e.symm.trans r)
    | left _ e | right _ e => exact (tags (r.symm.trans e)).elim
  · rintro rfl
    exact .leaf nz r

theorem splitFork (s x y : S) (nz : s ≠ 0)
    (r : d.node s = fork x y) (a : d.Apart x y) : d.Split s x y := by
  refine ⟨?_,a⟩
  ext w
  change d.Reads w s ↔ d.Reads w x ∨ d.Reads w y
  constructor
  · intro h
    cases h with
    | leaf _ e => exact (tags (e.symm.trans r)).elim
    | left _ e l =>
      obtain ⟨rfl,rfl⟩ := fork_inj (r.symm.trans e)
      exact .inl l
    | right _ e l =>
      obtain ⟨rfl,rfl⟩ := fork_inj (r.symm.trans e)
      exact .inr l
  · exact Or.rec (.left nz r) (.right nz r)

theorem boundTip (s a) (h : d.One s a) : d.Bounds s a a := by
  unfold One at h
  simp [Bounds, h]

theorem boundUnion (s x y a b c e) (sxy : d.Split s x y)
    (bx : d.Bounds x a b) (by' : d.Bounds y c e) (ac : a.toNat ≤ c.toNat) (be : b.toNat ≤ e.toNat) :
    d.Bounds s a e := by
  intro w hw
  rw [sxy.1] at hw
  rcases hw with hx | hy
  · exact ⟨(bx w hx).1, le_trans (bx w hx).2 be⟩
  · exact ⟨le_trans ac (by' w hy).1, (by' w hy).2⟩

theorem apartBounds (x y a b c e) (bx : d.Bounds x a b)
    (by' : d.Bounds y c e) (lt : b.toNat < c.toNat) : d.Apart x y :=
  Set.disjoint_left.mpr fun w wx wy => (not_le_of_gt lt) (le_trans (by' w wy).1 (bx w wx).2)

/-! ### Arbitrary splits, subsets, intersections -/

theorem splitSwap (s a b) (h : d.Split s a b) : d.Split s b a :=
  ⟨h.1.trans (union_comm ..), h.2.symm⟩

theorem splitNilLeft (s) : d.Split s 0 s := by rw [Split, d.words_zero]; simp

theorem splitNilRight (s) : d.Split s s 0 := by rw [Split, d.words_zero]; simp

theorem splitGrid (s x y a b ax bx ay by')
    (whole : d.Split s x y)
    (sx : d.Split x ax bx) (sy : d.Split y ay by')
    (sa : d.Split a ax ay) (sb : d.Split b bx by') :
    d.Split s a b := by
  unfold Split
  rw [whole.1, sa.1, sb.1]
  constructor
  · rw [sx.1, sy.1, union_union_union_comm]
  · have h := whole.2
    rw [sx.1, sy.1, Set.disjoint_union_left, Set.disjoint_union_right,
        Set.disjoint_union_right] at h
    rw [Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
    exact ⟨⟨sx.2,h.1.2⟩,⟨h.2.1.symm,sy.2⟩⟩

theorem subRefl (x) : d.Included x x := subset_rfl
theorem subEmpty (x) : d.Included 0 x := by rw [Included, d.words_zero]; simp
theorem subTrans (x y z) (a : d.Included x y) (b : d.Included y z) : d.Included x z :=
  Set.Subset.trans a b

theorem subDownL (x l r y) (h : d.Split x l r) (i : d.Included x y) :
    d.Included l y :=
  fun _ w => i (h.1.symm ▸ Or.inl w)

theorem subDownR (x l r y) (h : d.Split x l r) (i : d.Included x y) :
    d.Included r y :=
  fun _ w => i (h.1.symm ▸ Or.inr w)

theorem subGrid (x xl xr y yl yr) (a : d.Split x xl xr) (b : d.Split y yl yr)
    (l : d.Included xl yl) (r : d.Included xr yr) : d.Included x y := by
  rw [Included,a.1,b.1]
  exact union_subset_union l r

theorem apartSwap (x y) (h : d.Apart x y) : d.Apart y x := Disjoint.symm h

theorem apartEmpty (x) : d.Apart 0 x := by rw [Apart, d.words_zero]; simp

theorem apartSplit (x l r y) (s : d.Split x l r) (a : d.Apart l y) (b : d.Apart r y) :
    d.Apart x y := by
  rw [Apart,s.1,Set.disjoint_union_left]
  exact ⟨a,b⟩

theorem meetIntro (x y i j) (s : d.Split x i j)
    (a : d.Included i y) (b : d.Apart j y) : d.Meet x y i := by
  rw [Meet,s.1,union_inter_distrib_right]
  have e : d.words j ∩ d.words y = ∅ := Disjoint.inter_eq b
  rw [e, union_empty, inter_eq_self_of_subset_left a]

theorem meetSwap (x y i) (h : d.Meet x y i) : d.Meet y x i :=
  Eq.trans h (inter_comm ..)
