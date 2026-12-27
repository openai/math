module

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Data.Fintype.Defs

/-!
Positive primitive formulas.

Syntax with variables of one sort (element of a module), labels for
distinguished subgroups of that module. Each formula operates on a finite
*tuple* of elements. Besides addition equations, label tests, conjunction,
renaming variables and existential quantification, we include the pp
operation of taking a sum of two solution groups.

Semantics here in abelian groups. See `Cut` for the semantics directly
in abelian categories.
-/

@[expose] public section

noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify

inductive Fml (L : Type u) : (I : Type) → [Finite I] → Type (max 1 u) where
  | top {I : Type} [Finite I] : Fml L I
  | label {I : Type} [Finite I] (i : I) (l : L) : Fml L I
  | add {I : Type} [Finite I] (i j k : I) : Fml L I
  | inf {I : Type} [Finite I] (a b : Fml L I) : Fml L I
  | sup {I : Type} [Finite I] (a b : Fml L I) : Fml L I
  | pull {I J : Type} [Finite I] [Finite J] (f : I → J) (a : Fml L I) : Fml L J
  | push {I J : Type} [Finite I] [Finite J] (f : I → J) (a : Fml L J) : Fml L I

variable {L K : Type*}

namespace Fml

variable {I : Type} [Finite I]

@[simp] def map (f : L → K) {I : Type} [Finite I] : Fml L I → Fml K I
  | top => top
  | label i l => label i (f l)
  | add i j k => add i j k
  | inf a b => inf (a.map f) (b.map f)
  | sup a b => sup (a.map f) (b.map f)
  | pull g a => pull g (a.map f)
  | push g a => push g (a.map f)

@[simp] theorem map_id (a : Fml L I) : a.map id = a := by
  induction a <;> simp [*]

@[simp] theorem map_map {N : Type*} (f : L → K) (g : K → N) (a : Fml L I) :
    (a.map f).map g = a.map (g ∘ f) := by
  induction a <;> simp [*]

/-- Uses only labels satisfying the predicate. -/
@[simp] def Uses (p : L → Prop) {I : Type} [Finite I] : Fml L I → Prop
  | top | add .. => True
  | label _ l => p l
  | inf a b | sup a b => a.Uses p ∧ b.Uses p
  | pull _ a | push _ a => a.Uses p

theorem Uses.mono {p q : L → Prop} {a : Fml L I} (h : a.Uses p)
    (hpq : ∀ l, p l → q l) : a.Uses q := by
  induction a with
  | top | add => trivial
  | label => exact hpq _ h
  | inf a b ih jh | sup a b ih jh => exact ⟨ih h.1, jh h.2⟩
  | pull _ _ ih | push _ _ ih => exact ih h

@[simp] theorem uses_map (q : K → Prop) (f : L → K) (a : Fml L I) :
    (a.map f).Uses q ↔ a.Uses (q ∘ f) := by
  induction a <;> simp [*]

theorem uses_of_all (p : L → Prop) (hp : ∀ l, p l) (a : Fml L I) : a.Uses p := by
  induction a <;> simp [*]

theorem Uses.map_congr {p : L → Prop} {a : Fml L I} (h : a.Uses p)
    {f g : L → K} (he : ∀ l, p l → f l = g l) : a.map f = a.map g := by
  induction a with
  | top | add => rfl
  | label i l => simp [he l h]
  | inf a b ih jh | sup a b ih jh => simp [ih h.1, jh h.2]
  | pull _ _ ih | push _ _ ih => simp [ih h]

end Fml

/-- Concrete interpretation operations on additive subgroups of powers of the model. -/
abbrev Rows (M : Type*) [AddCommGroup M] (I : Type*) := AddSubgroup (I → M)

variable {M N : Type*} [AddCommGroup M] [AddCommGroup N]

namespace Rows

variable {I J : Type*}

def label (i : I) (H : AddSubgroup M) : Rows M I :=
  H.comap (Pi.evalAddMonoidHom _ i)

def add (i j k : I) : Rows M I :=
  let π := Pi.evalAddMonoidHom (fun _ : I => M)
  (π i + π j - π k).ker

def select (f : I → J) : (J → M) →+ (I → M) where
  toFun x := fun i => x (f i)
  map_zero' := rfl
  map_add' _ _ := rfl

def pull (f : I → J) (A : Rows M I) : Rows M J := A.comap (select f)
def push (f : I → J) (A : Rows M J) : Rows M I := A.map (select f)

@[simp] theorem mem_label {x : I → M} {i : I} {H : AddSubgroup M} :
    x ∈ label i H ↔ x i ∈ H := Iff.rfl

@[simp] theorem mem_add {x : I → M} {i j k : I} :
    x ∈ add i j k ↔ x i + x j = x k := sub_eq_zero

@[simp] theorem mem_pull {f : I → J} {A : Rows M I} {x : J → M} :
    x ∈ A.pull f ↔ (fun i => x (f i)) ∈ A := Iff.rfl

@[simp] theorem mem_push {f : I → J} {A : Rows M J} {x : I → M} :
    x ∈ A.push f ↔ ∃ y ∈ A, (fun i => y (f i)) = x := AddSubgroup.mem_map

end Rows

namespace Fml

@[simp] def rows (s : L → AddSubgroup M) {I : Type} [Finite I] : Fml L I → Rows M I
  | top => ⊤
  | label i l => Rows.label i (s l)
  | add i j k => Rows.add i j k
  | inf a b => a.rows s ⊓ b.rows s
  | sup a b => a.rows s ⊔ b.rows s
  | pull f a => (a.rows s).pull f
  | push f a => (a.rows s).push f

variable {I : Type} [Finite I]

@[simp] theorem rows_map (f : L → K) (s : K → AddSubgroup M) (a : Fml L I) :
    (a.map f).rows s = a.rows (s ∘ f) := by
  induction a <;> simp [*]

/-- Positive formulas are natural for homomorphisms (it suffices to preserve
the labels used by the formula). -/
theorem Uses.map_mem {p : L → Prop} {s : L → AddSubgroup M} {t : L → AddSubgroup N}
    {a : Fml L I} (h : a.Uses p)
    {F : Type*} [FunLike F M N] [AddMonoidHomClass F M N] (f : F)
    (hf : ∀ l, p l → ∀ x ∈ s l, f x ∈ t l)
    {x : I → M} (hx : x ∈ a.rows s) : (fun i => f (x i)) ∈ a.rows t := by
  induction a with
  | top => exact AddSubgroup.mem_top _
  | label i l => exact hf _ h _ hx
  | add i j k =>
    rw [rows, Rows.mem_add] at hx ⊢
    rw [← hx, map_add]
  | inf a b ih jh => exact ⟨ih h.1 hx.1, jh h.2 hx.2⟩
  | sup a b ih jh =>
    rw [rows, AddSubgroup.mem_sup] at hx ⊢
    rcases hx with ⟨y, hy, z, hz, rfl⟩
    exact ⟨_, ih h.1 hy, _, jh h.2 hz, funext fun i => (map_add f _ _).symm⟩
  | pull g a ih =>
    rw [rows, Rows.mem_pull] at hx ⊢
    exact ih h hx
  | push g a ih =>
    rw [rows, Rows.mem_push] at hx ⊢
    rcases hx with ⟨y, hy, rfl⟩
    exact ⟨_, ih h hy, rfl⟩

theorem map_mem {s : L → AddSubgroup M} {t : L → AddSubgroup N} (a : Fml L I)
    {F : Type*} [FunLike F M N] [AddMonoidHomClass F M N] (f : F)
    (hf : ∀ l, ∀ x ∈ s l, f x ∈ t l)
    {x : I → M} (hx : x ∈ a.rows s) : (fun i => f (x i)) ∈ a.rows t :=
  (uses_of_all (fun _ => True) (fun _ => trivial) a).map_mem f (fun l _ => hf l) hx

/-- PP formulas commute with products. This phrasing handles both direct sums
in the model category via FM, and (possibly infinite) products of FM realizations
representing exchangeable coordinates later in the proof. -/
theorem Uses.rows_pi_iff {p : L → Prop} {a : Fml L I} (h : a.Uses p)
    {κ : Type*} {X : κ → Type*} [∀ k, AddCommGroup (X k)]
    {s : L → AddSubgroup M} {t : (k : κ) → L → AddSubgroup (X k)}
    (e : M ≃+ ((k : κ) → X k))
    (he : ∀ l, p l → ∀ x, x ∈ s l ↔ ∀ k, e x k ∈ t k l) {x : I → M} :
    x ∈ a.rows s ↔ ∀ k, (fun i => e (x i) k) ∈ a.rows (t k) := by
  constructor
  · intro hx k
    exact h.map_mem ((Pi.evalAddMonoidHom X k).comp e.toAddMonoidHom)
      (fun l hl y hy => (he l hl y).mp hy k) hx
  intro hx
  induction a with
  | top => exact AddSubgroup.mem_top _
  | label i l => exact (he l h _).mpr hx
  | add i j k =>
    simp only [rows, Rows.mem_add] at hx ⊢
    apply e.injective
    rw [map_add]
    exact funext hx
  | inf a b ih jh =>
    exact ⟨ih h.1 (fun k => (hx k).1), jh h.2 (fun k => (hx k).2)⟩
  | sup a b ih jh =>
    simp only [rows, AddSubgroup.mem_sup] at hx ⊢
    choose y hy z hz w using hx
    refine ⟨fun i => e.symm (fun k => y k i), ih h.1 ?_,
      fun i => e.symm (fun k => z k i), jh h.2 ?_, ?_⟩
    · simpa using hy
    · simpa using hz
    · funext i
      apply e.injective
      rw [Pi.add_apply, map_add, e.apply_symm_apply, e.apply_symm_apply]
      exact funext fun k => congrFun (w k) i
  | pull f a ih =>
    simp only [rows, Rows.mem_pull] at hx ⊢
    exact ih h hx
  | push f a ih =>
    simp only [rows, Rows.mem_push] at hx ⊢
    choose y hy w using hx
    refine ⟨fun j => e.symm (fun k => y k j), ih h ?_, ?_⟩
    · simpa using hy
    · funext i
      apply e.injective
      rw [e.apply_symm_apply]
      exact funext fun k => congrFun (w k) i

theorem rows_pi_iff (a : Fml L I)
    {κ : Type*} {X : κ → Type*} [∀ k, AddCommGroup (X k)]
    {s : L → AddSubgroup M} {t : (k : κ) → L → AddSubgroup (X k)}
    (e : M ≃+ ((k : κ) → X k))
    (he : ∀ l x, x ∈ s l ↔ ∀ k, e x k ∈ t k l) {x : I → M} :
    x ∈ a.rows s ↔ ∀ k, (fun i => e (x i) k) ∈ a.rows (t k) :=
  (uses_of_all (fun _ => True) (fun _ => trivial) a).rows_pi_iff e (fun l _ => he l)

end Fml

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify
