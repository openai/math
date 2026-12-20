module
public import OAI.NumberTheory.BSD.RADCOM.C05.Post.WorldGood
public import OAI.NumberTheory.BSD.RADCOM.Cat.Weave.Defs
import OAI.NumberTheory.BSD.RADCOM.C05.Post.WorldBasic
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Wt

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.MRP.Initial

open C05 Sheet
open scoped Classical

@[ext] structure Cell where
  axes : Finset ℕ
  face : Face
  width : HMat ℕ

namespace Cell

open Finset

instance : Zero Cell := ⟨⟨∅, ∅, 0⟩⟩

instance : Add Cell := ⟨fun x y =>
  ⟨x.axes ∪ y.axes, x.face ∪ y.face, x.width + y.width⟩⟩

@[simp] theorem zero_axes : (0 : Cell).axes = ∅ := rfl
@[simp] theorem zero_face : (0 : Cell).face = ∅ := rfl
@[simp] theorem zero_width : (0 : Cell).width = 0 := rfl

@[simp] theorem add_axes (x y : Cell) : (x + y).axes = x.axes ∪ y.axes := rfl
@[simp] theorem add_face (x y : Cell) : (x + y).face = x.face ∪ y.face := rfl
@[simp] theorem add_width (x y : Cell) : (x + y).width = x.width + y.width := rfl

instance : AddCommMonoid Cell where
  zero_add _ := by apply Cell.ext <;> simp
  add_zero _ := by apply Cell.ext <;> simp
  add_assoc _ _ _ := by apply Cell.ext <;> simp [add_assoc, union_assoc]
  add_comm _ _ := by apply Cell.ext <;> simp [add_comm, union_comm]
  nsmul := nsmulRec

variable {ι : Type*}

theorem sum_axes (s : Finset ι) (f : ι → Cell) :
    (∑ i ∈ s, f i).axes = s.biUnion (fun i => (f i).axes) := by
  induction s using Finset.induction_on <;> simp [*]

theorem sum_face (s : Finset ι) (f : ι → Cell) :
    (∑ i ∈ s, f i).face = s.biUnion (fun i => (f i).face) := by
  induction s using Finset.induction_on <;> simp [*]

theorem sum_width (s : Finset ι) (f : ι → Cell) :
    (∑ i ∈ s, f i).width = ∑ i ∈ s, (f i).width := by
  induction s using Finset.induction_on <;> simp [*]

variable {T : Tower} {C : Sheet} (W : World T C)

abbrev OK (x : Cell) : Prop :=
  W.At x.axes x.face x.width

abbrev Apart (x y : Cell) : Prop := Disjoint x.axes y.axes

abbrev obj (x : Cell) : C.Ob := W.X x.axes x.face x.width

abbrev mul (x y : Cell) : C.Arr :=
  W.mul x.axes y.axes x.face y.face x.width y.width

abbrev wall (x : Cell) (p : Wall ℤ) : C.Arr :=
  (W.grid x.axes).d x.face p x.width

abbrev res (x y : Cell) : C.Arr :=
  (W.grid x.axes).res x.face y.face x.width

structure Frame (f : ι → Cell) : Prop where
  ok (i) : OK W (f i)
  apart : Pairwise (fun i j => Apart (f i) (f j))

def gate [C.Tensor] (x y z : Cell) : C.Arr :=
  if Apart x y ∧ z = x + y then mul W x y
  else (obj W x * obj W y).zero (obj W z)

def weave [C.Tensor] (f : ι → Cell) : C.Weave ι where
  obj s := obj W (∑ i ∈ s, f i)
  unit := 1
  mul s t := gate W (∑ i ∈ s, f i) (∑ i ∈ t, f i) (∑ i ∈ s ∪ t, f i)

theorem weave_group [C.Tensor] {κ : Type*} (f : ι → Cell) (g : κ → Finset ι)
    (hd : Pairwise (fun i j => Disjoint (g i) (g j))) :
    (weave W f).group g = weave W (fun j => ∑ i ∈ g j, f i) := by
  have eq (s : Finset κ) : ∑ i ∈ s.biUnion g, f i = ∑ j ∈ s, ∑ i ∈ g j, f i :=
    sum_biUnion (hd.set_pairwise _)
  unfold Weave.group weave
  simp only [← union_biUnion, eq]

theorem weave_obj [C.Tensor] (f : ι → Cell) (s : Finset ι) :
    (weave W f).obj s = obj W (∑ i ∈ s, f i) := rfl

theorem ok_zero : OK W 0 := World.On.zero World.has_empty

variable {W} {f : ι → Cell} {x y : Cell}

theorem ok_add (hx : OK W x) (hy : OK W y) (hd : Apart x y) : OK W (x + y) :=
  hx.union hy hd

theorem Frame.sep (h : Frame W f) {s t : Finset ι} (hd : Disjoint s t) :
    Apart (∑ i ∈ s, f i) (∑ i ∈ t, f i) := by
  simp_rw [Apart, sum_axes, disjoint_biUnion_left, disjoint_biUnion_right]
  exact fun i hi j hj => h.apart (ne_of_mem_of_not_mem hi (disjoint_right.mp hd hj))

theorem Frame.sum (h : Frame W f) (s : Finset ι) : OK W (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact ok_zero W
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact ok_add (h.ok i) ih (by simpa using h.sep (disjoint_singleton_left.mpr hi))

variable [C.Tensor]

theorem Frame.weave_mul (h : Frame W f) {s t : Finset ι} (hd : Disjoint s t) :
    (weave W f).mul s t = mul W (∑ i ∈ s, f i) (∑ i ∈ t, f i) :=
  ite_eq_left ⟨h.sep hd, sum_union hd⟩

variable [C.Length] [C.Linear KB] [W.Good]

theorem obj_zero : obj W 0 = 1 := W.unit

theorem mul_on (hx : OK W x) (hy : OK W y) (hd : Apart x y) :
    mul W x y :ₒ obj W x * obj W y ⟶ obj W (x + y) :=
  W.action.on hx hy hd

theorem gate_on (hx : OK W x) (hy : OK W y) (z) :
    gate W x y z :ₒ obj W x * obj W y ⟶ obj W z := by
  unfold gate
  split
  · next h => rw [h.2]; exact mul_on hx hy h.1
  · wt

theorem world_comm (hx : OK W x) (hy : OK W y) (hd : Apart x y) :
    mul W y x ⊚ (obj W x).swap (obj W y) = mul W x y :=
  W.comm hx hy hd

theorem world_unit (hx : OK W x) : mul W x 0 = (obj W x).id :=
  W.action.mul_unit hx

theorem world_unit_left (hx : OK W x) : mul W 0 x = (obj W x).id := by
  rw [← world_comm (ok_zero W) hx (by simp [Apart]), obj_zero, Ob.swap_one_left,
    world_unit hx, Arr.comp_id (by wt)]

theorem Frame.good (h : Frame W f) : (weave W f).Good where
  unit_on := by rw [weave_obj, sum_empty, obj_zero]; change (1 : C.Arr) :ₒ _ ⟶ _; wt
  mul_on s t := by
    rename_i inst
    have ei : inst = fun _ _ => Classical.propDecidable _ := Subsingleton.elim ..
    subst inst
    exact gate_on (h.sum s) (h.sum t) _
  unit_iso := by change (1 : C.Arr).Iso; rw [← Ob.id_one]; exact Ob.iso_id 1
  mul_iso hd := by
    rw [h.weave_mul hd]
    exact W.action.iso (h.sum _) (h.sum _) (h.sep hd)
  comm hd := by
    rw [h.weave_mul hd.symm, h.weave_mul hd]
    exact world_comm (h.sum _) (h.sum _) (h.sep hd)
  unit_mul s := by
    rw [h.weave_mul (show Disjoint ∅ s by simp), sum_empty, world_unit_left (h.sum s)]
    rw [show (weave W f).unit = 1 from rfl, one_mul, weave_obj, Arr.comp_id (by wt)]
  assoc hst hsu htu := by
    rw [h.weave_mul (disjoint_union_left.mpr ⟨hsu, htu⟩), h.weave_mul hst,
      h.weave_mul (disjoint_union_right.mpr ⟨hst, hsu⟩), h.weave_mul htu,
      sum_union hst, sum_union htu]
    exact W.action.assoc (h.sum _) (h.sum _) (h.sum _) (h.sep hst) (h.sep hsu) (h.sep htu)

/-! ## Restrictions -/

/-- Enlarge face, same axes and width. -/
structure Up (x y : Cell) : Prop where
  axes : x.axes = y.axes
  face : x.face ⊆ y.face
  width : x.width = y.width

theorem Up.refl (x : Cell) : Up x x := ⟨rfl, le_rfl, rfl⟩

variable {x' y' z : Cell} {g : ι → Cell}

theorem Up.add (h : Up x x') (k : Up y y') : Up (x + y) (x' + y') where
  axes := by simp [h.axes, k.axes]
  face := union_subset_union h.face k.face
  width := by simp [h.width, k.width]

theorem Up.sum (h : ∀ i, Up (f i) (g i)) (s : Finset ι) :
    Up (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact Up.refl _
  | insert i s hi ih => simpa only [sum_insert hi] using (h i).add ih

omit [C.Tensor] [C.Length] [C.Linear KB] [W.Good] in
private theorem Up.face' (h : Up x y) (hy : OK W y) : W.IsFace x.axes y.face :=
  h.axes.symm ▸ hy.face

theorem res_self (hx : OK W x) : res W x x = (obj W x).id :=
  (W.regular hx.axes).res_self hx.face hx.valid

theorem res_on (hx : OK W x) (hy : OK W y) (h : Up x y) :
    res W x y :ₒ obj W x ⟶ obj W y := by
  unfold obj
  rw [← h.axes, ← h.width]
  exact (W.regular hx.axes).res_on hx.face (h.face' hy) (.of_subset h.face) hx.valid

theorem res_trans (hx : OK W x) (hy : OK W y) (hz : OK W z)
    (h : Up x y) (k : Up y z) :
    res W y z ⊚ res W x y = res W x z := by
  unfold res
  rw [← h.axes, ← h.width]
  exact (W.regular hx.axes).res_trans hx.face (h.face' hy)
    (show W.IsFace x.axes z.face from h.axes.symm ▸ k.face' hz)
    (.of_subset h.face) (.of_subset k.face) hx.valid

theorem res_mul_right (hx : OK W x) (hy : OK W y) (hy' : OK W y')
    (hd : Apart x y) (h : Up y y') :
    res W (x + y) (x + y') ⊚ mul W x y =
      mul W x y' ⊚ (obj W x).id * res W y y' := by
  unfold mul
  rw [← h.axes, ← h.width]
  exact ((W.action.left hx hy.axes hd).comm
    (.res hy.face (h.face' hy') (.of_subset h.face) hy.valid)).symm

theorem res_mul_left (hx : OK W x) (hy : OK W y) (hx' : OK W x')
    (hd : Apart x y) (h : Up x x') :
    res W (x + y) (x' + y) ⊚ mul W x y =
      mul W x' y ⊚ res W x x' * (obj W y).id := by
  unfold res mul
  rw [add_axes, add_face, add_face, add_width, union_comm x.face, union_comm x'.face,
    add_comm x.width, ← h.axes, ← h.width]
  exact ((W.action.right hx.axes hy hd).comm
    (.res hx.face (h.face' hx') (.of_subset h.face) hx.valid)).symm

theorem res_mul (hx : OK W x) (hy : OK W y) (hx' : OK W x') (hy' : OK W y')
    (hd : Apart x y) (h : Up x x') (k : Up y y') :
    res W (x + y) (x' + y') ⊚ mul W x y =
      mul W x' y' ⊚ res W x x' * res W y y' := by
  have hd' : Apart x' y := by simpa only [Apart, ← h.axes]
  have hd'' : Apart x' y' := by simpa only [Apart, ← h.axes, ← k.axes]
  have fx := res_on hx hx' h
  have fy := res_on hy hy' k
  rw [← res_trans (ok_add hx hy hd) (ok_add hx' hy hd') (ok_add hx' hy' hd'')
      (h.add (.refl _)) ((Up.refl _).add k),
    Arr.comp_assoc, res_mul_left hx hy hx' hd h,
    ← Arr.comp_assoc, res_mul_right hx' hy hy' hd' k, Arr.comp_assoc]
  rwₒ [← Arr.comp_mul_comp, Arr.id_comp, Arr.comp_id]

/-- The global restriction evaluates a compatible product of local ones. -/
theorem res_hom (hf : Frame W f) (hg : Frame W g) (h : ∀ i, Up (f i) (g i)) :
    (weave W f).Hom (weave W g)
      (fun s => res W (∑ i ∈ s, f i) (∑ i ∈ s, g i)) where
  typed s := res_on (hf.sum s) (hg.sum s) (Up.sum h s)
  unit := by
    change res W _ _ ⊚ 1 = 1
    rw [sum_empty, sum_empty, res_self (ok_zero W), obj_zero, Arr.id_comp (by wt)]
  mul hd := by
    rw [hf.weave_mul hd, hg.weave_mul hd, sum_union hd, sum_union hd]
    exact res_mul (hf.sum _) (hf.sum _) (hg.sum _) (hg.sum _) (hf.sep hd)
      (Up.sum h _) (Up.sum h _)

/-! ## Wall arrows -/

def advance (x : Cell) (p : Wall ℤ) : Cell :=
  { x with width := x.width + p.wt }

theorem advance_add (x y : Cell) (p) :
    advance (x + y) p = advance x p + y :=
  Cell.ext rfl rfl (add_right_comm ..)

theorem advance_add' (x y : Cell) (p) :
    advance (x + y) p = x + advance y p :=
  Cell.ext rfl rfl (add_assoc ..)

variable {p : Wall ℤ}

theorem wall_on (hx : OK W x) (hp : W.Step x.axes p) :
    wall W x p :ₒ obj W x ⟶ obj W (advance x p) :=
  ((W.regular hx.axes).wall hx.face).on hx.valid hp

theorem wall_mul_right (hx : OK W x) (hy : OK W y) (hd : Apart x y)
    (hp : W.Step y.axes p) :
    wall W (x + y) p ⊚ mul W x y =
      mul W x (advance y p) ⊚ (obj W x).id * wall W y p :=
  ((W.action.left hx hy.axes hd).comm (.wall hy.face hy.valid hp)).symm

theorem wall_mul_left (hx : OK W x) (hy : OK W y) (hd : Apart x y)
    (hp : W.Step x.axes p) :
    wall W (x + y) p ⊚ mul W x y =
      mul W (advance x p) y ⊚ wall W x p * (obj W y).id := by
  unfold wall
  rw [add_axes, add_face, add_width, union_comm x.face, add_comm x.width]
  exact ((W.action.right hx.axes hy hd).comm (.wall hx.face hx.valid hp)).symm

def wallFamily (W : World T C) [DecidableEq ι] (f : ι → Cell)
    (i : ι) (p : Wall ℤ) (s : Finset ι) : C.Arr :=
  if i ∈ s then wall W (∑ j ∈ s, f j) p else (obj W (∑ j ∈ s, f j)).id

/-- A single-slot wall acts via a compatible product. -/
theorem wall_hom [DecidableEq ι] (hf : Frame W f) (hg : Frame W g)
    (i : ι) (hp : W.Step (f i).axes p)
    (hi : g i = advance (f i) p) (hoff : ∀ j, j ≠ i → g j = f j) :
    (weave W f).Hom (weave W g) (wallFamily W f i p) := by
  have sp {s : Finset ι} (h : i ∈ s) : W.Step (∑ j ∈ s, f j).axes p :=
    hp.kmono (by rw [sum_axes]; exact fun _ hj => mem_biUnion.mpr ⟨i, h, hj⟩)
  have off {s : Finset ι} (h : i ∉ s) : ∑ j ∈ s, g j = ∑ j ∈ s, f j :=
    sum_congr rfl fun j hj => hoff j (ne_of_mem_of_not_mem hj h)
  have adv {s : Finset ι} (h : i ∈ s) : ∑ j ∈ s, g j = advance (∑ j ∈ s, f j) p := by
    rw [← add_sum_erase _ _ h, ← add_sum_erase _ f h,
      hi, off (notMem_erase _ _), advance_add]
  refine ⟨?_, ?_, ?_⟩
  · intro s
    rw [weave_obj, weave_obj, wallFamily]
    split
    · next h => rw [adv h]; exact wall_on (hf.sum s) (sp h)
    · next h => rw [off h]; wt
  · change wallFamily W f i p ∅ ⊚ 1 = 1
    rw [wallFamily, ite_eq_right (notMem_empty _), sum_empty, obj_zero, Arr.id_comp (by wt)]
  · rename_i dec
    intro dec'
    cases Subsingleton.elim dec dec'
    intro s t hd
    rw [hf.weave_mul hd, hg.weave_mul hd]
    simp only [wallFamily, mem_union, sum_union hd]
    by_cases hs : i ∈ s
    · have ht : i ∉ t := disjoint_left.mp hd hs
      rw [ite_eq_left (.inl hs), ite_eq_left hs, ite_eq_right ht, adv hs, off ht]
      exact wall_mul_left (hf.sum s) (hf.sum t) (hf.sep hd) (sp hs)
    by_cases ht : i ∈ t
    · rw [ite_eq_left (.inr ht), ite_eq_right hs, ite_eq_left ht, off hs, adv ht]
      exact wall_mul_right (hf.sum s) (hf.sum t) (hf.sep hd) (sp ht)
    · have h := mul_on (hf.sum s) (hf.sum t) (hf.sep hd)
      rw [ite_eq_right (not_or.mpr ⟨hs, ht⟩), ite_eq_right hs, ite_eq_right ht, off hs, off ht,
        Arr.id_comp h.tgt, ← Ob.id_mul, Arr.comp_id h.src]

end Cell
end OAI.NumberTheory.BSD.RADCOM.MRP.Initial
