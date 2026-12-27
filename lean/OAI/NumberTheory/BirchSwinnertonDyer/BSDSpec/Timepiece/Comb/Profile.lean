module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Matrix
public import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Set.Finite.Lattice

/-!
Orthant and row bounds, infinite matrix multiplication.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
open Function
open scoped Classical

/-- Cells, indexed by integer tuples. -/
abbrev Cell (I : Type) := I → ℤ

variable {I J K : Type} {A B : Type*} [Ring A] [Ring B]

/-- Admissibility of a matrix support relation. First argument = row (target).
Orthant-bounded, row-finite on orthants.
-/
structure Proper (p : Cell I → Cell I → Prop) : Prop where
  row (i b : Cell I) : Set.Finite {j | b ≤ j ∧ p i j}
  orthant (b : Cell I) : ∃ c, ∀ i j, b ≤ j → p i j → c ≤ i

lemma LM.proper (x : LM I A) : Proper (fun i j => x.entry i j ≠ 0) :=
  ⟨x.row, x.orthant⟩

def Proper.matrix {f : Cell I → Cell I → A} (h : Proper (fun i j => f i j ≠ 0)) : LM I A :=
  ⟨f, h.row, h.orthant⟩

@[simp] lemma Proper.entry_matrix {f : Cell I → Cell I → A} (h : Proper (fun i j => f i j ≠ 0)) :
    h.matrix.entry = f := rfl

@[ext]
lemma LM.ext {x y : LM I A} (h : ∀ i j, x.entry i j = y.entry i j) : x = y := by
  cases x
  cases y
  congr
  exact funext₂ h

namespace Proper

variable {p q : Cell I → Cell I → Prop}

lemma mono (hp : Proper p) (h : ∀ i j, q i j → p i j) : Proper q where
  row i b := (hp.row i b).subset fun _ hk => ⟨hk.1, h _ _ hk.2⟩
  orthant b :=
    let ⟨c, hc⟩ := hp.orthant b
    ⟨c, fun _ _ hj hq => hc _ _ hj (h _ _ hq)⟩

lemma diagonal : Proper (fun i j : Cell I => i = j) where
  row i _ := (Set.finite_singleton i).subset fun _ hk => hk.2.symm
  orthant b := ⟨b, fun _ _ hj h => h.symm ▸ hj⟩

lemma or (hp : Proper p) (hq : Proper q) : Proper (fun i j => p i j ∨ q i j) where
  row i b := ((hp.row i b).union (hq.row i b)).subset fun _ hk => and_or_left.mp hk
  orthant b :=
    let ⟨c, hc⟩ := hp.orthant b
    let ⟨d, hd⟩ := hq.orthant b
    ⟨c ⊓ d, fun _ _ hj h => h.elim (fun h => inf_le_left.trans (hc _ _ hj h))
      (fun h => inf_le_right.trans (hd _ _ hj h))⟩

lemma comp (hp : Proper p) (hq : Proper q) : Proper (fun i j => ∃ k, p i k ∧ q k j) where
  row i b := by
    obtain ⟨c, hc⟩ := hq.orthant b
    apply ((hp.row i c).biUnion (fun k _ => hq.row k b)).subset
    rintro j ⟨hj, k, hp, hq⟩
    exact Set.mem_iUnion₂.mpr ⟨k, ⟨hc _ _ hj hq, hp⟩, hj, hq⟩
  orthant b := by
    obtain ⟨c, hc⟩ := hq.orthant b
    obtain ⟨d, hd⟩ := hp.orthant c
    use d
    rintro i j hj ⟨k, hp, hq⟩
    exact hd _ _ (hc _ _ hj hq) hp

/-- Finite summation across admissible supports. -/
lemma swap {X : Type*} [AddCommMonoid X] (hp : Proper p) (hq : Proper q)
    (i b : Cell I) (f : Cell I → Cell I → X)
    (h : ∀ j k, f j k ≠ 0 → p i j ∧ q j k ∧ b ≤ k) :
    ∑ᶠ j, ∑ᶠ k, f j k = ∑ᶠ k, ∑ᶠ j, f j k := by
  obtain ⟨c, hc⟩ := hq.orthant b
  let s := (hp.row i c).toFinset
  have hs (j k) (h' : f j k ≠ 0) : j ∈ s :=
    let ⟨hh, hq, hk⟩ := h _ _ h'
    (hp.row i c).mem_toFinset.mpr ⟨hc _ _ hk hq, hh⟩
  rw [finsum_eq_sum_of_support_subset _ (s := s), sum_finsum_comm]
  · refine finsum_congr (fun k => (finsum_eq_sum_of_support_subset _ ?_).symm)
    exact fun j hj => hs _ _ hj
  · exact fun j _ => (hq.row j b).subset (fun k hk =>
      ⟨(h _ _ hk).2.2, (h _ _ hk).2.1⟩)
  · intro j hj
    by_contra hj'
    apply hj
    exact finsum_eq_zero_of_forall_eq_zero (fun k => not_ne_iff.mp fun h => hj' (hs _ _ h))

end Proper

section
variable {α : Type*}

/-- Agreement off `e`. -/
def Off (e : I ↪ J) (x y : J → α) : Prop := ∀ j ∉ Set.range e, x j = y j

/-- Replace on `e` by `i`. -/
def plug (e : I ↪ J) (x : J → α) (i : I → α) : J → α := extend e i x

variable {e : I ↪ J} {x y z : J → α}

@[refl] lemma Off.refl (e : I ↪ J) (x : J → α) : Off e x x := fun _ _ => rfl
@[symm] lemma Off.symm (h : Off e x y) : Off e y x := fun j hj => (h j hj).symm
lemma Off.trans (h : Off e x y) (k : Off e y z) : Off e x z :=
  fun j hj => (h j hj).trans (k j hj)

@[simp] lemma Off.rfl : Off e x x := Off.refl _ _

lemma Off.ext (h : Off e x y) (k : x ∘ e = y ∘ e) : x = y := by
  funext j
  by_cases hj : j ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hj
    exact congrFun k i
  · exact h j hj

@[simp] lemma plug_apply (e : I ↪ J) (x : J → α) (i a) : plug e x i (e a) = i a :=
  e.injective.extend_apply ..

lemma off_plug (e : I ↪ J) (x : J → α) (i) : Off e (plug e x i) x := by
  intro k hk
  exact extend_apply' i x k hk

@[simp] lemma plug_comp (e : I ↪ J) (x : J → α) (i) : plug e x i ∘ e = i := by
  funext a
  exact plug_apply ..

lemma plug_injective (e : I ↪ J) (x : J → α) : Injective (plug e x) :=
  LeftInverse.injective (g := fun y => y ∘ e) (plug_comp e x)

@[simp] lemma off_plug_left (e : I ↪ J) (x : J → α) (i y) :
    Off e (plug e x i) y ↔ Off e x y :=
  ⟨(off_plug _ _ _).symm.trans, (off_plug _ _ _).trans⟩

@[simp] lemma off_plug_right (e : I ↪ J) (x y : J → α) (i) :
    Off e x (plug e y i) ↔ Off e x y :=
  ⟨fun h => h.trans (off_plug _ _ _), fun h => h.trans (off_plug _ _ _).symm⟩

lemma Off.plug_eq (h : Off e x y) (i) : plug e x i = plug e y i :=
  ((off_plug _ _ _).trans (h.trans (off_plug _ _ _).symm)).ext (by simp)

lemma Off.plug_comp (h : Off e x y) : plug e x (y ∘ e) = y :=
  ((off_plug _ _ _).trans h).ext (by simp)

@[simp] lemma plug_self (e : I ↪ J) (x : J → α) : plug e x (x ∘ e) = x := Off.rfl.plug_comp

@[simp] lemma plug_plug (e : I ↪ J) (x : J → α) (i j) : plug e (plug e x i) j = plug e x j :=
  (off_plug _ _ _).plug_eq _

lemma plug_mono [Preorder α] (e : I ↪ J) {i j : I → α} (ho : x ≤ y) (hi : i ≤ j) :
    plug e x i ≤ plug e y j := by
  intro k
  by_cases hk : k ∈ Set.range e
  · obtain ⟨a, rfl⟩ := hk
    simpa using hi a
  · rw [off_plug _ _ _ _ hk, off_plug _ _ _ _ hk]
    apply ho

lemma finsum_plug {M : Type*} [AddCommMonoid M] (e : I ↪ J) (x : J → α)
    (f : (J → α) → M) (h : ∀ y, f y ≠ 0 → Off e x y) :
    ∑ᶠ y, f y = ∑ᶠ i, f (plug e x i) := by
  rw [← finsum_mem_range (plug_injective ..), finsum_mem_def]
  apply finsum_congr
  intro y
  by_cases hy : y ∈ Set.range (plug e x)
  · rw [Set.indicator_of_mem hy]
  · rw [Set.indicator_of_notMem hy]
    exact not_ne_iff.mp (fun h' => hy ⟨_, (h _ h').plug_comp⟩)

end

lemma Proper.onAxes {p : Cell I → Cell I → Prop} (hp : Proper p) (e : I ↪ J) :
    Proper (fun x y => Off e x y ∧ p (x ∘ e) (y ∘ e)) where
  row x b := by
    apply ((hp.row (x ∘ e) (b ∘ e)).image (plug e x)).subset
    rintro y ⟨hy, hxy, h⟩
    exact ⟨_, ⟨fun i => hy (e i), h⟩, hxy.plug_comp⟩
  orthant b := by
    obtain ⟨c, hc⟩ := hp.orthant (b ∘ e)
    refine ⟨plug e b c, ?_⟩
    rintro x y hy ⟨hxy, h⟩
    simpa only [hxy.symm.plug_comp] using plug_mono e hy (hc _ _ (fun i => hy (e i)) h)

lemma Proper.block {p : Cell J → Cell J → Prop} (hp : Proper p) (e : I ↪ J)
    (x y : Cell J) : Proper (fun i j => p (plug e x i) (plug e y j)) where
  row i b := by
    apply ((hp.row (plug e x i) (plug e y b)).image (fun z => z ∘ e)).subset
    rintro j ⟨hj, h⟩
    exact ⟨_, ⟨plug_mono e le_rfl hj, h⟩, plug_comp _ _ _⟩
  orthant b := by
    obtain ⟨c, hc⟩ := hp.orthant (plug e y b)
    exact ⟨c ∘ e, fun i j hj h a => by simpa using hc _ _ (plug_mono e le_rfl hj) h (e a)⟩

lemma finsum_witness {α X : Type*} [AddCommMonoid X] {f : α → X} (h : ∑ᶠ i, f i ≠ 0) :
    ∃ i, f i ≠ 0 := by
  by_contra! k
  exact h (finsum_eq_zero_of_forall_eq_zero k)

lemma LM.col (M : LM I A) (j : Cell I) : ∃ b : Cell I, ∀ i, M.entry i j ≠ 0 → b ≤ i :=
  let ⟨_, hb⟩ := M.orthant j
  ⟨_, fun _ => hb _ _ le_rfl⟩

lemma LM.pairs (M : LM I A) (N : LM I B) (i j : Cell I) :
    Set.Finite {k | M.entry i k ≠ 0 ∧ N.entry k j ≠ 0} := by
  obtain ⟨b, hb⟩ := N.col j
  exact (M.row i b).subset fun _ h => ⟨hb _ h.2, h.1⟩

lemma LM.mul_finite (M N : LM I A) (i j : Cell I) :
    HasFiniteSupport (fun k => M.entry i k * N.entry k j) :=
  (M.pairs N i j).subset (fun _ h => ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
