module

public import Mathlib.Order.BooleanSubalgebra
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Algebra.Ring.Pi

/-!
# Raster step functions

Abstract calculus of piecewise operations for TP pin windows.
A raster is a directed family of finite tests.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

universe u v w

/-- A space with a directed family of finite quotient partitions. -/
class Raster (X : Type) where
  Level : Type
  ord : Preorder Level
  compact : ∀ S : Set Level, S.Finite → ∃ b, ∀ a ∈ S, letI := ord; a ≤ b
  grid : Level → Setoid X
  mono : ∀ {a b : Level}, (letI := ord; a ≤ b) →
    ∀ {x y}, (grid b).r x y → (grid a).r x y
  finite : ∀ i, Finite (Quotient (grid i))

attribute [instance_reducible] Raster.ord
attribute [instance] Raster.ord Raster.finite

namespace Raster
variable {X : Type} [Raster X]

def At {Y : Type u} (i : Level X) (f : X → Y) : Prop :=
  ∀ ⦃x y : X⦄, (grid i).r x y → f x = f y

/-- Depends on a finite level. -/
def Step {Y : Type u} (f : X → Y) : Prop :=
  ∃ i, At i f

variable {Y : Type u} {Z : Type v} {T : Type w}

lemma step_const (y : Y) : Step (fun _ : X => y) := by
  obtain ⟨i,-⟩ := compact (∅ : Set (Level X)) Set.finite_empty
  exact ⟨i, fun _ _ _ => rfl⟩

lemma At.mono {i j : Level X} {f : X → Y} (h : At i f) (hij : i ≤ j) : At j f :=
  fun _ _ hx => h (Raster.mono hij hx)

lemma At.step {i : Level X} {f : X → Y} (h : At i f) : Step f := ⟨i,h⟩

lemma Step.map {f : X → Y} (h : Step f) (g : Y → Z) : Step (fun x => g (f x)) := by
  obtain ⟨i,h⟩ := h
  exact ⟨i, fun _ _ hrs => congrArg g (h hrs)⟩

lemma Step.map₂ {f : X → Y} {g : X → Z} (hf : Step f) (hg : Step g) (h : Y → Z → T) :
    Step (fun x => h (f x) (g x)) := by
  obtain ⟨i,hf⟩ := hf
  obtain ⟨j,hg⟩ := hg
  obtain ⟨k,hk⟩ := compact {i,j} (by simp)
  exact ⟨k, fun _ _ e =>
    congrArg₂ h (hf.mono (hk _ (by simp)) e) (hg.mono (hk _ (by simp)) e)⟩

lemma Step.finite_range {f : X → Y} (hf : Step f) : (Set.range f).Finite := by
  obtain ⟨i,hf⟩ := hf
  let g : Quotient (grid i) → Y := Quotient.lift f (@hf)
  exact (Set.finite_range g).subset (by rintro _ ⟨x,rfl⟩; exact ⟨⟦x⟧,rfl⟩)

lemma step_pi {ι : Type u} [Finite ι] {A : ι → Type v} {f : X → ∀ i, A i}
    (hf : ∀ i, Step (fun x => f x i)) : Step f := by
  choose j hj using hf
  obtain ⟨k,hk⟩ := compact _ (Set.finite_range j)
  exact ⟨k, fun _ _ h => funext fun i => (hj i).mono (hk _ ⟨i,rfl⟩) h⟩

end Raster

open Raster

/-- Chip of a raster, i.e., finite-level subset. -/
structure Chip (X : Type) [Raster X] where
  carrier : Set X
  step : Step (· ∈ carrier)

namespace Chip

variable {X : Type} [Raster X]

instance : SetLike (Chip X) X where
  coe := carrier
  coe_injective := by rintro ⟨_,_⟩ ⟨_,_⟩ rfl; rfl

@[ext] lemma ext {a b : Chip X} (h : ∀ x, x ∈ a ↔ x ∈ b) : a = b :=
  SetLike.ext h

instance : PartialOrder (Chip X) := .ofSetLike (Chip X) X

instance : Min (Chip X) := ⟨fun a b => ⟨(a : Set X) ⊓ b, a.step.map₂ b.step And⟩⟩

instance : Max (Chip X) := ⟨fun a b => ⟨(a : Set X) ⊔ b, a.step.map₂ b.step Or⟩⟩

instance : Top (Chip X) := ⟨⟨Set.univ, step_const True⟩⟩

instance : Bot (Chip X) := ⟨⟨∅, step_const False⟩⟩

instance : Compl (Chip X) := ⟨fun a => ⟨(a : Set X)ᶜ, a.step.map Not⟩⟩

instance : SDiff (Chip X) := ⟨fun a b => a ⊓ bᶜ⟩

instance : HImp (Chip X) := ⟨fun a b =>
  ⟨{x | x ∈ a → x ∈ b}, a.step.map₂ b.step (fun p q => p → q)⟩⟩

instance : BooleanAlgebra (Chip X) :=
  Function.Injective.booleanAlgebra (fun a => (a : Set X)) SetLike.coe_injective
    .rfl .rfl (fun _ _ => rfl) (fun _ _ => rfl) rfl rfl (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl)

variable {x : X} {a b : Chip X}

lemma le_def : a ≤ b ↔ ∀ ⦃x⦄, x ∈ a → x ∈ b := .rfl
@[simp] lemma mem_inf : x ∈ a ⊓ b ↔ x ∈ a ∧ x ∈ b := .rfl
@[simp] lemma mem_sup : x ∈ a ⊔ b ↔ x ∈ a ∨ x ∈ b := .rfl
@[simp] lemma mem_compl : x ∈ aᶜ ↔ x ∉ a := .rfl
@[simp] lemma mem_sdiff : x ∈ a \ b ↔ x ∈ a ∧ x ∉ b := .rfl
@[simp] lemma mem_top (x : X) : x ∈ (⊤ : Chip X) := trivial
@[simp] lemma notMem_bot (x : X) : x ∉ (⊥ : Chip X) := not_false

lemma disjoint_def : Disjoint a b ↔ ∀ ⦃x⦄, x ∈ a → x ∈ b → False := by
  rw [disjoint_iff_inf_le, le_def]
  simp

lemma exists_mem (ha : a ≠ ⊥) : ∃ x, x ∈ a := by
  by_contra! h
  exact ha <| ext fun x => by simp [h]

/-- Fiber chip at one level. -/
def atom (i : Level X) (x : X) : Chip X where
  carrier := {y | (grid i).r x y}
  step := by
    refine ⟨i, fun _ _ h => propext ?_⟩
    exact ⟨fun hx => (grid i).iseqv.trans hx h,
      fun hx => (grid i).iseqv.trans hx ((grid i).iseqv.symm h)⟩

lemma mem_atom {i : Level X} {y : X} : y ∈ atom i x ↔ (grid i).r x y := .rfl

end Chip

/-- Bundled step functions on a raster. -/
def Steps (X : Type) [Raster X] (Y : Type u) : Type u :=
  {f : X → Y // Step f}

namespace Steps

variable {X : Type} [Raster X] {Y : Type u} {Z : Type v} {T : Type w}

instance : FunLike (Steps X Y) X Y where
  coe := Subtype.val
  coe_injective := Subtype.val_injective

@[ext] lemma ext {f g : Steps X Y} (h : ∀ x, f x = g x) : f = g := DFunLike.ext _ _ h

lemma step (f : Steps X Y) : Step f := f.property

def const (y : Y) : Steps X Y := ⟨fun _ => y, step_const y⟩

@[simp] lemma const_apply (y : Y) (x : X) : const y x = y := rfl

def map (f : Steps X Y) (g : Y → Z) : Steps X Z :=
  ⟨fun x => g (f x), f.step.map g⟩

@[simp] lemma map_apply (f : Steps X Y) (g : Y → Z) (x : X) :
    f.map g x = g (f x) := rfl

def map₂ (f : Steps X Y) (g : Steps X Z) (h : Y → Z → T) : Steps X T :=
  ⟨fun x => h (f x) (g x), f.step.map₂ g.step h⟩

@[simp] lemma map₂_apply (f : Steps X Y) (g : Steps X Z) (h : Y → Z → T) (x : X) :
    f.map₂ g h x = h (f x) (g x) := rfl

def pre (f : Steps X Y) (s : Set Y) : Chip X :=
  ⟨_, f.step.map (· ∈ s)⟩

@[simp] lemma mem_pre (f : Steps X Y) (s : Set Y) (x : X) :
    x ∈ f.pre s ↔ f x ∈ s := .rfl

def fiber (f : Steps X Y) (y : Y) : Chip X := f.pre {y}

@[simp] lemma mem_fiber (f : Steps X Y) (x : X) (y : Y) :
    x ∈ f.fiber y ↔ f x = y := .rfl

def subring (X : Type) [Raster X] (Y : Type u) [Ring Y] : Subring (X → Y) where
  carrier := {f | Step f}
  mul_mem' := fun hf hg => Step.map₂ hf hg (· * ·)
  add_mem' := fun hf hg => Step.map₂ hf hg (· + ·)
  neg_mem' := fun hf => Step.map hf (-·)
  one_mem' := step_const 1
  zero_mem' := step_const 0

instance [Ring Y] : Ring (Steps X Y) := inferInstanceAs (Ring (subring X Y))

instance [CommRing Y] : CommRing (Steps X Y) := inferInstanceAs (CommRing (subring X Y))

variable [Ring Y]

def constant : Y →+* Steps X Y where
  toFun := const
  map_one' := rfl
  map_zero' := rfl
  map_mul' := fun _ _ => rfl
  map_add' := fun _ _ => rfl

@[simp] lemma constant_apply (y : Y) (x : X) : constant y x = y := rfl

def eval (x : X) : Steps X Y →+* Y where
  toFun f := f x
  map_one' := rfl
  map_zero' := rfl
  map_mul' := fun _ _ => rfl
  map_add' := fun _ _ => rfl

@[simp] lemma eval_apply (f : Steps X Y) (x : X) : eval x f = f x := rfl

def mapRing [Ring Z] (φ : Y →+* Z) : Steps X Y →+* Steps X Z where
  toFun f := f.map φ
  map_one' := ext fun _ => φ.map_one
  map_zero' := ext fun _ => φ.map_zero
  map_mul' := fun _ _ => ext fun _ => φ.map_mul _ _
  map_add' := fun _ _ => ext fun _ => φ.map_add _ _

@[simp] lemma mapRing_apply [Ring Z] (φ : Y →+* Z) (f : Steps X Y) (x : X) :
    mapRing φ f x = φ (f x) := rfl

variable (f g : Steps X Y) (x : X)

@[simp] lemma zero_apply : (0 : Steps X Y) x = 0 := rfl
@[simp] lemma one_apply : (1 : Steps X Y) x = 1 := rfl
@[simp] lemma add_apply : (f + g) x = f x + g x := rfl
@[simp] lemma mul_apply : (f * g) x = f x * g x := rfl
@[simp] lemma neg_apply : (-f) x = -f x := rfl
@[simp] lemma sub_apply : (f - g) x = f x - g x := rfl
@[simp] lemma pow_apply (n : ℕ) : (f ^ n) x = f x ^ n := rfl

@[simp] lemma sum_apply {ι : Type v} (s : Finset ι) (f : ι → Steps X Y) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x :=
  map_sum (eval x) f s

end Steps

namespace Chip
variable {X : Type} [Raster X] (a : Chip X)
variable (Y : Type u) [Ring Y]

open Classical in
def idemp : Steps X Y :=
  ⟨fun x => if x ∈ a then 1 else 0, a.step.map (fun b => if b then 1 else 0)⟩

@[simp] lemma idemp_apply (x : X) [Decidable (x ∈ a)] :
    a.idemp Y x = if x ∈ a then 1 else 0 := by
  simp only [idemp]
  split <;> rename_i h
  · exact ite_eq_left h
  · exact ite_eq_right h

variable (b : Chip X)

@[simp] lemma idemp_bot : idemp (⊥ : Chip X) Y = 0 := by
  classical
  ext; simp

@[simp] lemma idemp_top : idemp (⊤ : Chip X) Y = 1 := by
  classical
  ext; simp

lemma idemp_inf : (a ⊓ b).idemp Y = a.idemp Y * b.idemp Y := by
  classical
  ext x
  by_cases h : x ∈ a <;> simp [h]

@[simp] lemma idemp_mul_self : a.idemp Y * a.idemp Y = a.idemp Y := by
  rw [← idemp_inf, inf_idem]

lemma idemp_compl : aᶜ.idemp Y = 1 - a.idemp Y := by
  classical
  ext x
  by_cases h : x ∈ a <;> simp [h]

lemma idemp_sup {a b : Chip X} (h : Disjoint a b) :
    (a ⊔ b).idemp Y = a.idemp Y + b.idemp Y := by
  classical
  ext x
  by_cases h' : x ∈ a
  · simp [h', show x ∉ b from disjoint_def.mp h h']
  · simp [h']

variable {Y}

lemma idemp_mul_eq_iff (f g : Steps X Y) :
    a.idemp Y * f = a.idemp Y * g ↔ ∀ x ∈ a, f x = g x := by
  classical
  constructor
  · intro h x hx
    simpa [hx] using DFunLike.congr_fun h x
  · intro h
    ext x
    by_cases hx : x ∈ a
    · simp [hx, h x hx]
    · simp [hx]

lemma commute_idemp (f : Steps X Y) : Commute f (a.idemp Y) := by
  classical
  apply Steps.ext
  intro x
  by_cases hx : x ∈ a <;> simp [hx]

variable (Y)

/-- Sum-of-idempotents identity for any finite disjoint partition. -/
lemma idemp_sum {ι : Type v} [Fintype ι] (c : ι → Chip X)
    (hc : ∀ i, c i ≤ a) (h : ∀ x ∈ a, ∃! i, x ∈ c i) :
    ∑ i, (c i).idemp Y = a.idemp Y := by
  classical
  ext x
  rw [Steps.sum_apply]
  by_cases hx : x ∈ a
  · obtain ⟨i, hi, h'⟩ := h x hx
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · simp [hx, show x ∈ c i from hi]
    · intro j _ hji
      simp [show x ∉ c j from fun hj => hji (h' j hj)]
  · rw [Finset.sum_eq_zero]
    · simp [hx]
    intro i _
    simp [show x ∉ c i from fun hi => hx (hc i hi)]

end Chip

namespace Steps
variable {X : Type} [Raster X] {Y : Type u} [Ring Y]

lemma expansion (f : Steps X Y) (s : Finset Y) (hs : ∀ x, f x ∈ s) :
    ∑ y ∈ s, (f.fiber y).idemp Y * const y = f := by
  classical
  ext x
  rw [sum_apply, Finset.sum_eq_single_of_mem (f x) (hs x)]
  · simp
  · intro y _ hy
    simp [Ne.symm hy]

@[elab_as_elim]
lemma piece_induction {P : Steps X Y → Prop}
    (add : ∀ f g, P f → P g → P (f + g))
    (piece : ∀ (a : Chip X) y, P (a.idemp Y * const y)) (f : Steps X Y) : P f := by
  classical
  rw [← expansion f f.step.finite_range.toFinset (by simp)]
  apply Finset.sum_induction
  · exact add
  · simpa using piece ⊥ 0
  · exact fun _ _ => piece _ _

lemma ringHom_ext {R : Type v} [Ring R] {φ ψ : Steps X Y →+* R}
    (const : ∀ y, φ (const y) = ψ (const y))
    (chip : ∀ a : Chip X, φ (a.idemp Y) = ψ (a.idemp Y)) :
    φ = ψ := by
  apply RingHom.ext
  intro f
  induction f using piece_induction with
  | add _ _ hf hg => rw [map_add, map_add, hf, hg]
  | piece => rw [map_mul, map_mul, const, chip]

end Steps

namespace Raster
variable {X X' : Type} [Raster X] [Raster X']

def Refining (f : X → X') : Prop :=
  ∀ i : Level X', ∃ j : Level X, ∀ ⦃x y⦄, (grid j).r x y → (grid i).r (f x) (f y)

lemma Step.comp {f : X → X'} (hf : Refining f) {Y : Type u} {g : X' → Y}
    (hg : Step g) : Step (fun x => g (f x)) := by
  obtain ⟨i, hg⟩ := hg
  obtain ⟨j, hf⟩ := hf i
  exact ⟨j, fun _ _ h => hg (hf h)⟩

/-- Helper for finite raster quotients. -/
lemma finite_quotient {A : Type u} (s : Setoid A) {Y : Type v} (f : A → Y)
    (h : (Set.range f).Finite) (hs : ∀ ⦃x y⦄, f x = f y → s.r x y) :
    Finite (Quotient s) := by
  let := h.fintype
  refine Finite.of_injective (fun x => (⟨f x.out, ⟨_,rfl⟩⟩ : Set.range f)) ?_
  intro x y he
  exact (Quotient.out_eq x).symm.trans
    ((Quotient.sound (hs (congrArg Subtype.val he))).trans (Quotient.out_eq y))

end Raster
