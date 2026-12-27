module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Reorient
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Prod
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.CubeFr

/-!
# Slicing a cell along an arrow direction

In particular, cubes can be sliced along any coordinate. This file
defines index data for comparison to the fiber of the directional
transition between complexes.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

universe w w' v u

namespace BSD.SharedCat

namespace Cell

/-- The cellular arrow in degrees 0 and 1. -/
def arrow : Cell Bool where
  deg b := if b then 1 else 0
  inc a b := if !a && b then 1 else 0
  le := by decide
  step := by decide
  finite _ := Set.toFinite _
  sq a b := by
    rw [finsum_eq_sum_of_fintype]
    cases a <;> cases b <;> decide

@[simp] lemma arrow_deg_false : arrow.deg false = 0 := rfl
@[simp] lemma arrow_deg_true : arrow.deg true = 1 := rfl
@[simp] lemma arrow_inc : arrow.inc false true = 1 := rfl
@[simp] lemma arrow_inc' : arrow.inc true false = 0 := rfl

variable {I J : Type*} [Preorder I] [Preorder J]

/-- Decomposition of c as an arrow in d-shapes. -/
structure Direction (c : Cell I) (d : Cell J) extends Change (arrow.prod d) c 0

namespace Direction

variable {c : Cell I} {d : Cell J} (u : c.Direction d)

def bottom : J →o I where
  toFun j := u.e ⟨false,j⟩
  monotone' _ _ h := u.e.monotone ⟨le_rfl,h⟩

def top : J →o I where
  toFun j := u.e ⟨true,j⟩
  monotone' _ _ h := u.e.monotone ⟨le_rfl,h⟩

lemma le (j) : u.bottom j ≤ u.top j := u.e.monotone ⟨show false ≤ true from by decide,le_rfl⟩

variable {C : Type*} [Category* C]

abbrev lo (X : I ⥤ C) := u.bottom.monotone.functor ⋙ X
abbrev hi (X : I ⥤ C) := u.top.monotone.functor ⋙ X

set_option backward.isDefEq.respectTransparency false in
/-- The direction map. -/
def transition (X : I ⥤ C) : u.lo X ⟶ u.hi X where
  app j := X.map (homOfLE (u.le j))
  naturality _ _ _ := by
    simp only [lo, hi, Functor.comp_map, ← X.map_comp]
    congr 1

abbrev loMap {X Y : I ⥤ C} (f : X ⟶ Y) : u.lo X ⟶ u.lo Y := Functor.whiskerLeft _ f
abbrev hiMap {X Y : I ⥤ C} (f : X ⟶ Y) : u.hi X ⟶ u.hi Y := Functor.whiskerLeft _ f

lemma naturality {X Y : I ⥤ C} (f : X ⟶ Y) :
    u.transition X ≫ u.hiMap f = u.loMap f ≫ u.transition Y := by
  ext j
  exact f.naturality _

end Direction
end Cell

namespace CubeFr

variable {I : Type*} [LinearOrder I]

/-- Split s along i with remainder t. -/
structure Slice (s t : Finset I) (i : I) : Prop where
  notMem : i ∉ t
  insert_eq : insert i t = s

namespace Slice

variable {s t : Finset I} {i : I} (h : Slice s t i)

lemma erase (hi : i ∈ s) : Slice s (s.erase i) i :=
  ⟨Finset.notMem_erase _ _, Finset.insert_erase hi⟩

lemma of_insert (hi : i ∉ t) : Slice (insert i t) t i :=
  ⟨hi, rfl⟩

include h

lemma erase_eq : s.erase i = t := by rw [← h.insert_eq, Finset.erase_insert h.notMem]

lemma mem : i ∈ s := by rw [← h.insert_eq]; simp

lemma subset : t ⊆ s := by rw [← h.insert_eq]; exact Finset.subset_insert _ _

lemma absent (x : Subsets t) : i ∉ x.val := fun hx => h.notMem (x.2 hx)

def bottom : Subsets t →o Subsets s where
  toFun x := ⟨x, Finset.Subset.trans x.2 h.subset⟩
  monotone' _ _ r := r

def top : Subsets t →o Subsets s where
  toFun x := ⟨insert i x.val, Finset.insert_subset h.mem (Finset.Subset.trans x.2 h.subset)⟩
  monotone' _ _ r := Finset.insert_subset_insert i r

lemma le (x) : h.bottom x ≤ h.top x := Finset.subset_insert _ _

def pair (p : CellProd Bool (Subsets t)) : Subsets s :=
  match p.fst with
  | false => h.bottom p.snd
  | true => h.top p.snd

def unpair (x : Subsets s) : CellProd Bool (Subsets t) :=
  ⟨decide (i ∈ x.val), ⟨x.val.erase i, h.erase_eq ▸ Finset.erase_subset_erase _ x.2⟩⟩

@[simp] lemma bottom_val (x) : (h.bottom x).val = x.val := rfl
@[simp] lemma top_val (x) : (h.top x).val = insert i x.val := rfl

lemma pair_unpair (x : Subsets s) : h.pair (h.unpair x) = x := by
  apply Subtype.ext
  by_cases e : i ∈ x.val
  · simp [pair, unpair, e, Finset.insert_erase e]
  · simp [pair, unpair, e]

lemma unpair_pair (p) : h.unpair (h.pair p) = p := by
  rcases p with ⟨_|_,x⟩ <;>
    simp [pair, unpair, h.absent,
      Finset.erase_insert (h.absent x)]

lemma pair_mono : Monotone h.pair := by
  rintro ⟨_|_,x⟩ ⟨_|_,y⟩ ⟨b,r⟩
  · exact h.bottom.monotone r
  · exact le_trans (h.bottom.monotone r) (h.le _)
  · exact (show ¬true ≤ false from by decide) b |>.elim
  · exact h.top.monotone r

lemma unpair_mono : Monotone h.unpair := by
  intro x y r
  rw [CellProd.le_iff]
  refine ⟨?_, Finset.erase_subset_erase i r⟩
  simp [unpair, Bool.le_iff_imp]
  exact fun hx => r hx

def equiv : CellProd Bool (Subsets t) ≃o Subsets s where
  toFun := h.pair
  invFun := h.unpair
  left_inv := h.unpair_pair
  right_inv := h.pair_unpair
  map_rel_iff' := by
    intro x y
    change h.pair x ≤ h.pair y ↔ x ≤ y
    exact ⟨fun e => by simpa only [h.unpair_pair] using h.unpair_mono e, fun e => h.pair_mono e⟩

end Slice
end CubeFr

namespace Cube

variable {I : Type*} [LinearOrder I] {x y : Finset I} {i : I}

lemma inc_down (hy : i ∉ y) : inc (insert i x) y = 0 := by
  by_contra h
  exact hy (inc_le h (Finset.mem_insert_self ..))

lemma inc_up (hx : i ∉ x) (hy : i ∉ y) :
    inc x (insert i y) = if x = y then sign i x else 0 := by
  split
  · subst y; exact inc_insert _ _ hx
  rename_i ne
  by_contra h
  obtain ⟨j,hj,e⟩ := inc_ne_zero.mp h
  have : i ∈ insert j x := e.symm ▸ Finset.mem_insert_self ..
  obtain rfl := (Finset.mem_insert.mp this).resolve_right hx
  exact ne (by simpa [Finset.erase_insert hx, Finset.erase_insert hy]
    using congrArg (·.erase i) e)

lemma inc_insert_insert (hx : i ∉ x) (hy : i ∉ y) :
    -inc x y * sign i y = sign i x * inc (insert i x) (insert i y) := by
  by_cases h : inc x y ≠ 0
  · obtain ⟨j,hj,rfl⟩ := inc_ne_zero.mp h
    have ne : i ≠ j := fun e => hy (Finset.mem_insert.mpr (.inl e))
    rw [Finset.insert_comm i j, inc_insert _ _ hj,
      inc_insert _ _ (show j ∉ insert i x by simp [ne.symm,hj]),
      sign_anticomm x i j hx hj ne, neg_mul]
  have : inc (insert i x) (insert i y) = 0 := by
    by_contra he
    obtain ⟨j,hj,e⟩ := inc_ne_zero.mp he
    simp at hj
    apply h
    refine inc_ne_zero.mpr ⟨j,hj.2,?_⟩
    rw [Finset.insert_comm] at e
    have hn : i ∉ insert j x := by simp [Ne.symm hj.1,hx]
    simpa [Finset.erase_insert hn, Finset.erase_insert hy] using congrArg (·.erase i) e
  simp [this, not_ne_iff.mp h]

def signUnit (i : I) (x : Finset I) : ℤˣ := (-1) ^ (x.filter (i < ·)).card

@[simp] lemma signUnit_val (i : I) (x : Finset I) :
    (signUnit i x : ℤ) = sign i x := by
  exact Units.val_pow_eq_pow_val (-1 : ℤˣ) _

end Cube

namespace CubeFr.Slice

variable {I : Type*} [LinearOrder I] {s t : Finset I} {i : I} (h : Slice s t i)

@[simp] lemma equiv_false (x) : h.equiv ⟨false,x⟩ = h.bottom x := rfl
@[simp] lemma equiv_true (x) : h.equiv ⟨true,x⟩ = h.top x := rfl

/-- Direction of a cube corresponding to a vertex. -/
def direction : Cell.Direction (cubeFr s) (cubeFr t) where
  e := h.equiv
  sign p := if p.fst then Cube.signUnit i p.snd.val else 1
  deg := by
    rintro ⟨_|_,x⟩ <;> simp [Finset.card_insert_of_notMem (h.absent x), add_comm]
  inc := by
    rintro ⟨_|_,x⟩ ⟨_|_,y⟩
    · simp [cubeFr_inc]
    · simp [Cell.prod_inc, cubeFr_inc, cube_inc, Cube.inc_up (h.absent x) (h.absent y),
        Subtype.val_inj]
      split <;> simp [*]
    · simp [Cell.prod_inc, cubeFr_inc, cube_inc, Cube.inc_down (h.absent y)]
    · simpa [cubeFr_inc, cube_inc] using Cube.inc_insert_insert (h.absent x) (h.absent y)

lemma direction_bottom : h.direction.bottom = h.bottom := rfl
lemma direction_top : h.direction.top = h.top := rfl

lemma direction_sign_false (x) : h.direction.sign ⟨false,x⟩ = 1 := rfl
lemma direction_sign_true (x) : h.direction.sign ⟨true,x⟩ = Cube.signUnit i x.val := rfl

end CubeFr.Slice
end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
