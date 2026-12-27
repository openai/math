module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Shape

/-!
Block algebra and slice action. In particular disjoint extensions commute under a
coefficient commutation hypothesis.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
open Function
open scoped Classical

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat FM
universe v u

variable {I J K : Type} {A B : Type*} [Ring A] [Ring B]

namespace LM

variable {e : I ↪ J}

@[simp] lemma block_zero (e : I ↪ J) (i j) :
    (0 : LM J A).block e i j = 0 := map_zero (blockAdd e i j)

@[simp] lemma block_add (x y : LM J A) (e : I ↪ J) (i j) :
    (x+y).block e i j = x.block e i j + y.block e i j := map_add (blockAdd e i j) x y

@[simp] lemma block_neg (x : LM J A) (e : I ↪ J) (i j) :
    (-x).block e i j = -x.block e i j := map_neg (blockAdd e i j) x

@[simp] lemma block_sub (x y : LM J A) (e : I ↪ J) (i j) :
    (x-y).block e i j = x.block e i j - y.block e i j := map_sub (blockAdd e i j) x y

@[simp] lemma block_sum {ι : Type*} (s : Finset ι) (x : ι → LM J A) (e : I ↪ J) (i j) :
    (∑ k ∈ s, x k).block e i j = ∑ k ∈ s, (x k).block e i j := map_sum (blockAdd e i j) x s

lemma block_ext (e : I ↪ J) {x y : LM J A} (h : ∀ i j, x.block e i j = y.block e i j) : x = y :=
  ext (fun i j => by
    simpa using congrArg (fun z => z.entry (i ∘ e) (j ∘ e)) (h i j))

lemma block_congr (x : LM J A) {i j i' j'} (hi : Off e i i') (hj : Off e j j') :
    x.block e i j = x.block e i' j' :=
  ext (fun _ _ => by rw [entry_block, entry_block, hi.plug_eq, hj.plug_eq])

lemma block_diagonal (f : Cell J → A) (e : I ↪ J) (i j) :
    (diagonal f).block e i j =
      if Off e i j then diagonal (fun k => f (plug e i k)) else 0 := by
  ext a b
  by_cases h : Off e i j
  · rw [entry_block, entry_diagonal, ← h.plug_eq b, _root_.ite_eq_left h, entry_diagonal]
    simp only [(plug_injective e i).eq_iff]
  · rw [entry_block, entry_diagonal, _root_.ite_eq_right h, entry_zero, _root_.ite_eq_right]
    intro he
    exact h ((off_plug _ _ a).symm.trans (he.symm ▸ off_plug _ j b))

@[simp] lemma block_diagonal_same (f : Cell J → A) (e : I ↪ J) (i) :
    (diagonal f).block e i i = diagonal (fun k => f (plug e i k)) := by simp [block_diagonal]

@[simp] lemma block_onAxes_same (e : I ↪ J) (x : LM I A) (i) :
    (onAxes e x).block e i i = x := by simp [block_onAxes]

lemma block_one (e : I ↪ J) (i j) :
    (1 : LM J A).block e i j = if Off e i j then 1 else 0 := by
  rw [← map_one (onAxes e (A := A)), block_onAxes]

@[simp] lemma block_one_same (e : I ↪ J) (i) : (1 : LM J A).block e i i = 1 := by simp [block_one]

lemma block_mul (x y : LM J A) (e : I ↪ J) (i m j)
    (h : ∀ s t r, Off e i s → Off e j r → x.entry s t * y.entry t r ≠ 0 → Off e m t) :
    (x * y).block e i j = x.block e i m * y.block e m j := by
  ext a b
  rw [entry_block, entry_mul, finsum_plug e m, entry_mul]
  · rfl
  · intro t ht
    exact h _ t _ (off_plug _ _ _).symm (off_plug _ _ _).symm ht

lemma block_mul_left {x : LM J A} (hx : x.Shape (Off e)) (y : LM J A) (i j) :
    (x * y).block e i j = x.block e i i * y.block e i j :=
  block_mul _ _ _ _ _ _ (fun _ _ _ hs _ h => hs.trans (hx _ _ (left_ne_zero_of_mul h)))

lemma block_mul_right (x : LM J A) {y : LM J A} (hy : y.Shape (Off e)) (i j) :
    (x * y).block e i j = x.block e i j * y.block e j j :=
  block_mul _ _ _ _ _ _ (fun _ _ _ _ hr h => hr.trans (hy _ _ (right_ne_zero_of_mul h)).symm)

lemma block_onAxes_mul (e : I ↪ J) (x : LM I A) (y : LM J A) (i j) :
    (onAxes e x * y).block e i j = x * y.block e i j := by
  rw [block_mul_left (shape_onAxes _ _), block_onAxes_same]

lemma block_mul_onAxes (x : LM J A) (e : I ↪ J) (y : LM I A) (i j) :
    (x * onAxes e y).block e i j = x.block e i j * y := by
  rw [block_mul_right _ (shape_onAxes _ _), block_onAxes_same]

variable {f : K ↪ J}

lemma block_disjoint (h : Disjoint (Set.range e) (Set.range f))
    (y : LM K A) (i j : Cell J) :
    (onAxes f y).block e i j = diagonal (fun _ =>
      if (∀ k ∉ Set.range e ∪ Set.range f, i k = j k)
      then y.entry (i ∘ f) (j ∘ f) else 0) := by
  have comp (v : Cell J) (a : Cell I) : plug e v a ∘ f = v ∘ f :=
    funext (fun k => off_plug _ _ _ _ (Set.disjoint_left.mp h.symm ⟨k, rfl⟩))
  ext a b
  rw [entry_block, entry_onAxes, comp, comp, entry_diagonal]
  have test : Off f (plug e i a) (plug e j b) ↔
      a = b ∧ ∀ k ∉ Set.range e ∪ Set.range f, i k = j k := by
    constructor
    · intro off
      constructor
      · funext k
        simpa using off (e k) (Set.disjoint_left.mp h ⟨k, rfl⟩)
      · intro k hk
        obtain ⟨he, hf⟩ := not_or.mp hk
        rw [← off_plug e i a _ he, ← off_plug e j b _ he]
        exact off _ hf
    · rintro ⟨rfl, hij⟩ k hf
      by_cases he : k ∈ Set.range e
      · obtain ⟨k, rfl⟩ := he
        simp
      · rw [off_plug _ _ _ _ he, off_plug _ _ _ _ he]
        exact hij _ (not_or.mpr ⟨he, hf⟩)
  simp only [test, ← ite_and]

lemma commute_disjoint (h : Disjoint (Set.range e) (Set.range f))
    {x : LM I A} {y : LM K A}
    (hc : ∀ i j k l, Commute (x.entry i j) (y.entry k l)) :
    Commute (onAxes e x) (onAxes f y) := by
  apply block_ext e
  intro i j
  rw [block_onAxes_mul, block_mul_onAxes, block_disjoint h]
  ext k l
  rw [entry_mul_diagonal, entry_diagonal_mul]
  split
  · exact hc _ _ _ _
  · simp

end LM

variable {C : Type u} [Category.{v} C] [Abelian C] {X : C}

namespace Series

/-- Restriction at fixed spectator cells. -/
def slice (e : I ↪ J) (i : Cell J) : Series J X →ₗ[R C] Series I X where
  toFun u := ⟨fun a => u (plug e i a), by
    obtain ⟨b, hb⟩ := u.exists_above
    exact ⟨b ∘ e, fun a ha k => by simpa using hb _ ha (e k)⟩⟩
  map_add' _ _ := ext (fun _ => rfl)
  map_smul' _ _ := ext (fun _ => rfl)

@[simp] lemma slice_apply (e : I ↪ J) (i) (u : Series J X) (a) :
    slice e i u a = u (plug e i a) := rfl

lemma slice_ext (e : I ↪ J) {u v : Series J X} (h : ∀ i, slice e i u = slice e i v) : u = v :=
  ext (fun i => by simpa using congrArg (fun z => z (i ∘ e)) (h i))

/-- Insertion at fixed spectator cells. -/
def insert (e : I ↪ J) (i : Cell J) : Series I X →ₗ[R C] Series J X where
  toFun u := ⟨fun j => if Off e i j then u (j ∘ e) else 0, by
    obtain ⟨b, hb⟩ := u.exists_above
    refine ⟨plug e i b, fun j hj => ?_⟩
    split at hj
    · rename_i h
      simpa only [h.plug_comp] using plug_mono e (le_refl i) (hb _ hj)
    · exact False.elim (hj rfl)⟩
  map_add' _ _ := ext (fun j => by by_cases h : Off e i j <;> simp [h])
  map_smul' _ _ := ext (fun j => by by_cases h : Off e i j <;> simp [h])

lemma insert_apply (e : I ↪ J) (i) (u : Series I X) (j) :
    insert e i u j = if Off e i j then u (j ∘ e) else 0 := rfl

lemma slice_insert (e : I ↪ J) (i j) (u : Series I X) :
    slice e j (insert e i u) = if Off e i j then u else 0 :=
  ext (fun a => by by_cases h : Off e i j <;> simp [insert_apply, h])

@[simp] lemma slice_insert_same (e : I ↪ J) (i) (u : Series I X) :
    slice e i (insert e i u) = u := by simp [slice_insert]

lemma insert_slice (e : I ↪ J) (i) (u : Series J X) :
    insert e i (slice e i u) = (LM.crop {j | Off e i j}).act u := by
  ext j
  by_cases h : Off e i j
  · simp [insert_apply, h, h.plug_comp]
  · simp [insert_apply, h]

end Series

namespace LM

lemma act_block (x : LM J (End X)) (e : I ↪ J) (i j) (u : Series I X) :
    (x.block e i j).act u = Series.slice e i (x.act (Series.insert e j u)) := by
  ext a
  symm
  rw [Series.slice_apply, act_apply, finsum_plug e j, act_apply]
  · simp [Series.insert_apply]
  · intro k hk
    by_contra h
    exact hk (by simp [Series.insert_apply, h])

lemma slice_act {x : LM J (End X)} {e : I ↪ J} (hx : x.Shape (Off e)) (i) (u : Series J X) :
    Series.slice e i (x.act u) = (x.block e i i).act (Series.slice e i u) := by
  ext a
  rw [Series.slice_apply, act_apply, finsum_plug e i, act_apply]
  · rfl
  · intro k hk
    by_contra h
    have : ¬ Off e (plug e i a) k := by simpa using h
    exact hk (by simp [hx.eq_zero this])

lemma slice_act_onAxes (e : I ↪ J) (x : LM I (End X)) (i) (u : Series J X) :
    Series.slice e i ((onAxes e x).act u) = x.act (Series.slice e i u) := by
  rw [slice_act (shape_onAxes _ _), block_onAxes_same]

lemma act_onAxes_insert (e : I ↪ J) (x : LM I (End X)) (i) (u : Series I X) :
    (onAxes e x).act (Series.insert e i u) = Series.insert e i (x.act u) :=
  Series.slice_ext e (fun j => by
    rw [slice_act_onAxes, Series.slice_insert, Series.slice_insert]
    split <;> simp)

end LM

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
