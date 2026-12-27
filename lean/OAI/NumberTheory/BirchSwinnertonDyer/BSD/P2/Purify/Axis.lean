module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify.PP
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Topology.Algebra.Ring.Real


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify

universe u
inductive Lab (U B : Type u) (K : ℕ → Type u) (A : Type) where
  | one (i : A) (l : U)
  | two (i j : A) (l : B)
  | many {n : ℕ} (i : Fin n → A) (l : K n)

variable {A A' A'' : Type} {U B : Type u} {K : ℕ → Type u}

namespace Lab

def rename (f : A → A') : Lab U B K A → Lab U B K A'
  | .one i l => .one (f i) l
  | .two i j l => .two (f i) (f j) l
  | .many i l => .many (f ∘ i) l

def axes : Lab U B K A → Set A
  | .one i _ => {i}
  | .two i j _ => {i, j}
  | .many i _ => Set.range i

@[simp] theorem rename_one (f : A → A') (i : A) (l : U) :
    (one (B := B) (K := K) i l).rename f = .one (f i) l := rfl
@[simp] theorem rename_two (f : A → A') (i j : A) (l : B) :
    (two (U := U) (K := K) i j l).rename f = .two (f i) (f j) l := rfl
@[simp] theorem axes_one (i : A) (l : U) : (one (B := B) (K := K) i l).axes = {i} := rfl
@[simp] theorem axes_two (i j : A) (l : B) : (two (U := U) (K := K) i j l).axes = {i,j} := rfl

@[simp] theorem rename_id : rename (U := U) (B := B) (K := K) (id : A → A) = id := by
  funext l; cases l <;> rfl

@[simp] theorem rename_rename (f : A → A') (g : A' → A'') (l : Lab U B K A) :
    (l.rename f).rename g = l.rename (g ∘ f) := by cases l <;> rfl

@[simp] theorem axes_rename (f : A → A') (l : Lab U B K A) :
    (l.rename f).axes = f '' l.axes := by cases l <;> simp [rename, axes, Set.image_insert_eq, Set.range_comp]

theorem axes_finite (l : Lab U B K A) : l.axes.Finite := by
  cases l <;> simp [axes, Set.finite_range]

theorem rename_congr {f g : A → A'} (l : Lab U B K A) (h : l.axes.EqOn f g) :
    l.rename f = l.rename g := by
  cases l with
  | one i l => simp [h (show i ∈ _ from rfl)]
  | two i j l => simp [h (show i ∈ _ from .inl rfl), h (show j ∈ _ from .inr rfl)]
  | many i l =>
    exact congrArg (many · l) (funext fun k => h (Set.mem_range_self k))

end Lab

namespace Fml

variable {I : Type} [Finite I]

@[simp] def axes {I : Type} [Finite I] : Fml (Lab U B K A) I → Set A
  | top | add .. => ∅
  | label _ l => l.axes
  | inf a b | sup a b => a.axes ∪ b.axes
  | pull _ a | push _ a => a.axes

theorem axes_finite (a : Fml (Lab U B K A) I) : a.axes.Finite := by
  induction a with
  | top | add => exact Set.finite_empty
  | label _ l => exact l.axes_finite
  | inf _ _ ih jh | sup _ _ ih jh => exact ih.union jh
  | pull _ _ ih | push _ _ ih => exact ih

theorem uses_axes (a : Fml (Lab U B K A) I) (s : Set A) :
    a.Uses (fun l => l.axes ⊆ s) ↔ a.axes ⊆ s := by
  induction a <;> simp [*]

@[simp] theorem axes_map (f : A → A') (a : Fml (Lab U B K A) I) :
    (a.map (Lab.rename f)).axes = f '' a.axes := by
  induction a <;> simp [Set.image_union, *]

theorem map_axes_congr {f g : A → A'} (a : Fml (Lab U B K A) I) (h : a.axes.EqOn f g) :
    a.map (Lab.rename f) = a.map (Lab.rename g) :=
  ((a.uses_axes _).mpr (Set.Subset.refl _)).map_congr fun l hl => l.rename_congr (h.mono hl)

end Fml

/-! ### Changing axes -/

theorem agree_perm {s : Set A} (hs : s.Finite) (f g : A → A')
    (hf : s.InjOn f) (hg : s.InjOn g) :
    ∃ e : Equiv.Perm A', s.EqOn (e ∘ f) g := by
  have := hs.fintype
  obtain ⟨e, he⟩ := Equiv.Perm.exists_extending_pair (s.domRestrict f) (s.domRestrict g)
    hf.injective hg.injective
  exact ⟨e, fun i hi => he ⟨i, hi⟩⟩

/-- Move axes away from reserved `s`, preserving an observation on `t`. -/
theorem reserve {s t : Set ℕ} (hs : s.Finite) (ht : t.Finite) (hst : Disjoint s t) :
    ∃ e : ℕ ↪ ℕ, Disjoint s (Set.range e) ∧ t.EqOn e id := by
  classical
  let f := Set.Infinite.natEmbedding _ (hs.union ht).infinite_compl
  let e (i : ℕ) : ℕ := if i ∈ t then i else f i
  have he : Function.Injective e := by
    intro i j
    by_cases hi : i ∈ t <;> by_cases hj : j ∈ t <;> simp only [e, hi, hj, ↓reduceIte]
    · exact id
    · intro h; exact ((f j).property (.inr (h ▸ hi))).elim
    · intro h; exact ((f i).property (.inr (h.symm ▸ hj))).elim
    · exact fun h => f.injective (Subtype.ext h)
  refine ⟨⟨e, he⟩, Set.disjoint_left.mpr ?_, fun i hi => _root_.ite_eq_left hi⟩
  rintro _ h ⟨i, rfl⟩
  change (if i ∈ t then i else (f i : ℕ)) ∈ s at h
  split_ifs at h with hi
  · exact Set.disjoint_left.mp hst h hi
  · exact (f i).property (.inl h)

theorem perm_outside_reserved (e : A ↪ A') (σ : Equiv.Perm A)
    {s : Set A'} (hs : Disjoint s (Set.range e)) :
    ∃ τ : Equiv.Perm A', s.EqOn τ id ∧ τ ∘ e = e ∘ σ := by
  classical
  let f := Equiv.ofInjective e e.injective
  exact ⟨σ.extendDomain f, fun _ hi => σ.extendDomain_apply_not_subtype f
    (Set.disjoint_left.mp hs hi), funext (σ.extendDomain_apply_image f)⟩

/-! ### Blueprints -/

/-- What has to be preserved, apart from entropy: lengths of labels
(as a fraction of the whole object), certain lattice squares, and realization
of certain sequences of labels as flag levels. -/
structure Blueprint where
  U : Type u
  B : Type u
  K : ℕ → Type u
  F : Type u
  rational : Prop
  one : U → ℝ
  two : B → ℝ
  many {n} : K n → ℝ
  sq {D : Type} : Lab U B K D → Lab U B K D → Lab U B K D → Lab U B K D → Prop
  level : F → ℝ → U
  /-- Regularity stipulated for the level lengths. -/
  level_left (a : F) (t : ℝ) : ContinuousWithinAt (one ∘ level a) (Set.Iio t) t
  level_full (a : F) : ∃ t, one (level a t) = 1
  level_empty (a : F) : ∃ t, one (level a t) = 0

namespace Blueprint

abbrev Label (P : Blueprint) (A : Type) := Lab P.U P.B P.K A

open Classical in
def fraction (P : Blueprint) : P.Label A → ℝ
  | .one _ l => P.one l
  | .two i j l => if i = j then 0 else P.two l
  | .many i l => if Function.Injective i then P.many l else 0

variable (P : Blueprint)

@[simp] theorem fraction_one (i : A) (l : P.U) :
    P.fraction (.one i l) = P.one l := rfl

theorem fraction_two {i j : A} (h : i ≠ j) (l : P.B) :
    P.fraction (.two i j l) = P.two l := by simp [fraction, h]

@[simp] theorem fraction_diag (i : A) (l : P.B) :
    P.fraction (.two i i l) = 0 := by simp [fraction]

theorem fraction_rename_of_injOn (f : A → A') (l : P.Label A)
    (h : l.axes.InjOn f) : P.fraction (l.rename f) = P.fraction l := by
  cases l with
  | one => rfl
  | two i j l =>
    by_cases hij : i = j
    · subst j; simp
    · simp only [Lab.rename_two, P.fraction_two hij, P.fraction_two
        (show f i ≠ f j from fun e => hij (h (.inl rfl) (.inr rfl) e))]
  | many i l =>
    have e : Function.Injective (f ∘ i) ↔ Function.Injective i :=
      ⟨Function.Injective.of_comp, fun g _ _ E =>
        g (h (Set.mem_range_self _) (Set.mem_range_self _) E)⟩
    classical
    exact if_congr e rfl rfl

theorem fraction_rename {f : A → A'} (hf : Function.Injective f) (l : P.Label A) :
    P.fraction (l.rename f) = P.fraction l := P.fraction_rename_of_injOn _ _ hf.injOn

end Blueprint

def Square {L : Type*} [Lattice L] (x y m j : L) : Prop :=
  x ⊓ y = m ∧ x ⊔ y = j

theorem square_le {L : Type*} [Lattice L] {x y : L} : Square x y x y ↔ x ≤ y := by simp [Square]

theorem Square.map {L K : Type*} [Lattice L] [Lattice K] {x y m j : L} (h : Square x y m j)
    (f : L → K) (hi : ∀ x y, f (x ⊓ y) = f x ⊓ f y)
    (hs : ∀ x y, f (x ⊔ y) = f x ⊔ f y) :
    Square (f x) (f y) (f m) (f j) := by rw [← h.1, ← h.2, hi, hs]; exact ⟨rfl, rfl⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify
