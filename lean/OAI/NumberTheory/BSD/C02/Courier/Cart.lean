module

public import OAI.NumberTheory.RankCircuits.Scene
public import OAI.NumberTheory.RankCircuits.WBase

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C02

open RankCircuits
open scoped NumberField Classical

/-- Dual and physical plane used for courier tests. -/
abbrev Plane := FloorSpace ℝ

/-- Individual request; only positive parts of profiles `u` matter.

Profile-totalization convention: non-integrable positive part means
make just the holding. -/
inductive Cart.Action (p : Nat.Primes) (α : Type) : Type 1
  | hold (x : Plane) {X : Type} (f : α → X)
  | digit (x : Plane) (f : α → Ainf p) (k : ℕ) (u : Plane → ℝ)
  | branch (x : Plane) {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
      (v : FinEmb K p) (j : ℤ) (f : α → 𝓞 K) (m : ℕ) (u : Plane → ℝ)

/-- A finite list of requests, ignoring order and multiplicities. -/
structure Cart (p : Nat.Primes) (α : Type) where
  actions : Finset (Cart.Action p α)

variable {p : Nat.Primes} {α β γ X : Type}

namespace Cart

theorem ext {C D : Cart p α} (h : C.actions = D.actions) : C = D := by
  cases C; cases D; cases h; rfl

instance : Zero (Cart p α) where zero := ⟨∅⟩
instance : Add (Cart p α) where add C D := ⟨C.actions ∪ D.actions⟩
instance : LE (Cart p α) where le C D := C.actions ⊆ D.actions

@[simp] theorem actions_zero : (0 : Cart p α).actions = ∅ := rfl

@[simp] theorem actions_add (C D : Cart p α) :
    (C + D).actions = C.actions ∪ D.actions := rfl

theorem le_def {C D : Cart p α} : C ≤ D ↔ C.actions ⊆ D.actions := .rfl

instance : Inhabited (Cart p α) := ⟨0⟩

instance : SemilatticeSup (Cart p α) where
  sup := (·+·)
  le_refl _ := Finset.Subset.refl _
  le_trans _ _ _ := Finset.Subset.trans
  le_antisymm _ _ h g := ext (Finset.Subset.antisymm h g)
  le_sup_left _ _ := Finset.subset_union_left
  le_sup_right _ _ := Finset.subset_union_right
  sup_le _ _ _ := Finset.union_subset

instance : OrderBot (Cart p α) where
  bot := 0
  bot_le _ := Finset.empty_subset _

@[simp] theorem sup_eq (C D : Cart p α) : C ⊔ D = C + D := rfl

@[simp] theorem bot_eq : (⊥ : Cart p α) = 0 := rfl

instance : AddCommMonoid (Cart p α) where
  add_zero C := sup_bot_eq C
  zero_add C := bot_sup_eq C
  add_assoc C D E := sup_assoc C D E
  add_comm C D := sup_comm C D
  nsmul := nsmulRec

instance : IsOrderedAddMonoid (Cart p α) where
  add_le_add_left _ _ h _ := sup_le_sup h le_rfl

instance : CanonicallyOrderedAdd (Cart p α) where
  le_add_self _ _ := le_sup_right
  le_self_add _ _ := le_sup_left
  exists_add_of_le {_a b} h := ⟨b, (sup_eq_right.mpr h).symm⟩

@[simp] theorem add_self (C : Cart p α) : C + C = C := sup_idem C

instance : Std.IdempotentOp ((·+·) : Cart p α → _ → _) := ⟨add_self⟩

@[simp] theorem add_le_iff {C D E : Cart p α} : C + D ≤ E ↔ C ≤ E ∧ D ≤ E :=
  sup_le_iff

@[simp] theorem add_eq_left {C D : Cart p α} : C + D = C ↔ D ≤ C :=
  sup_eq_left

@[simp] theorem add_eq_right {C D : Cart p α} : C + D = D ↔ C ≤ D :=
  sup_eq_right

@[simp] theorem sum_le_iff {ι : Type*} {f : ι → Cart p α} {s : Finset ι} {C : Cart p α} :
    (∑ i ∈ s, f i) ≤ C ↔ ∀ i ∈ s, f i ≤ C := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, ih]

/-- Cart of one action. -/
def single (a : Action p α) : Cart p α := ⟨{a}⟩

@[simp] theorem actions_single (a : Action p α) : (single a).actions = {a} := rfl

/-- Evaluate syntactically in a commutative monoid. -/
def eval {M : Type*} [CommMonoid M] (f : Action p α → M) (C : Cart p α) : M :=
  ∏ a ∈ C.actions, f a

variable {M : Type*} [CommMonoid M]

@[simp] theorem eval_zero (f : Action p α → M) : eval f 0 = 1 := by
  simp [eval]

@[simp] theorem eval_single (f : Action p α → M) (a : Action p α) :
    eval f (single a) = f a := by simp [eval]

theorem eval_add {f : Action p α → M} (hf : ∀ a, f a * f a = f a) (C D : Cart p α) :
    eval f (C + D) = eval f C * eval f D := by
  have abs (s t : Finset (Action p α)) (hst : t ⊆ s) :
      (∏ a ∈ s, f a) * ∏ a ∈ t, f a = ∏ a ∈ s, f a := by
    rw [← Finset.prod_sdiff hst, mul_assoc, ← Finset.prod_mul_distrib]
    simp [hf]
  unfold eval
  rw [actions_add, ← Finset.prod_union_inter]
  exact (abs _ _ (Finset.inter_subset_left.trans Finset.subset_union_left)).symm

end Cart

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]

/-- Request a full record. -/
def hold (p : Nat.Primes) (x : Plane) (f : α → X) : Cart p α :=
  .single (.hold x f)

/-- Record `f` and request through `k` digits. -/
def digit (x : Plane) (f : α → Ainf p) (k : ℕ) (u : Plane → ℝ) : Cart p α :=
  .single (.digit x f k u)

/-- Record `f` and request branch order `m` at embedding `v`, shift `j`. -/
def branch (x : Plane) (v : FinEmb K p) (j : ℤ) (f : α → 𝓞 K) (m : ℕ) (u : Plane → ℝ) :
    Cart p α :=
  .single (.branch x v j f m u)

namespace Cart

@[elab_as_elim]
theorem induction {P : Cart p α → Prop} (C : Cart p α)
    (zero : P 0)
    (hold : ∀ x {X} (f : α → X), P (C02.hold p x f))
    (digit : ∀ x f k u, P (C02.digit x f k u))
    (branch : ∀ x {K} [Field K] [NumberField K] [IsGalois ℚ K] (v : FinEmb K p)
      j f m u, P (C02.branch x v j f m u))
    (add : ∀ C D, P C → P D → P (C + D)) :
    P C := by
  have one (a : Action p α) : P (single a) := by
    cases a with
    | hold x f => exact hold x f
    | digit x f k u => exact digit x f k u
    | branch x v j f m u => exact branch x v j f m u
  obtain ⟨s⟩ := C
  induction s using Finset.induction_on with
  | empty => exact zero
  | insert a s _ ih =>
    rw [show mk (insert a s) = single a + mk s by
      apply ext
      simp]
    exact add _ _ (one a) ih

def map (ψ : Action p α → Action p β) : Cart p α →+ Cart p β where
  toFun C := ⟨C.actions.image ψ⟩
  map_zero' := ext (Finset.image_empty _)
  map_add' _ _ := ext (Finset.image_union _ _)

theorem map_single (ψ : Action p α → Action p β) (a : Action p α) :
    map ψ (single a) = single (ψ a) :=
  ext (Finset.image_singleton ψ a)

def Action.ofPull (g : β → α) : Action p α → Action p β
  | .hold x f => .hold x (f ∘ g)
  | .digit x f k u => .digit x (f ∘ g) k u
  | @Action.branch _ _ x _ _ _ _ v j f m u => .branch x v j (f ∘ g) m u

/-- Pull across a map of alphabets. -/
def pull (g : β → α) (C : Cart p α) : Cart p β :=
  map (Action.ofPull g) C

@[simp] theorem pull_zero (g : β → α) : pull g (0 : Cart p α) = 0 :=
  map_zero _

@[simp] theorem pull_hold (g : β → α) (x : Plane) (f : α → X) :
    pull g (hold p x f) = hold p x (f ∘ g) :=
  map_single _ _

@[simp] theorem pull_digit (g : β → α) (x : Plane) (f : α → Ainf p) (k : ℕ) (u : Plane → ℝ) :
    pull g (digit x f k u) = digit x (f ∘ g) k u :=
  map_single _ _

@[simp] theorem pull_branch (g : β → α) (x : Plane) (v : FinEmb K p)
    (j : ℤ) (f : α → 𝓞 K) (m : ℕ) (u : Plane → ℝ) :
    pull g (branch x v j f m u) = branch x v j (f ∘ g) m u :=
  map_single _ _

@[simp] theorem pull_add (g : β → α) (C D : Cart p α) :
    pull g (C+D) = pull g C + pull g D :=
  map_add _ _ _

@[simp] theorem pull_sum {ι : Type*} (g : β → α) (s : Finset ι) (f : ι → Cart p α) :
    pull g (∑ i ∈ s, f i) = ∑ i ∈ s, pull g (f i) :=
  map_sum _ _ _

@[simp] theorem pull_id (C : Cart p α) : pull id C = C := by
  induction C using Cart.induction <;> simp [*]

theorem pull_comp (g : β → α) (h : γ → β) (C : Cart p α) :
    pull (g ∘ h) C = pull h (pull g C) := by
  induction C using Cart.induction <;> simp [*, Function.comp_assoc]

theorem pull_mono (g : β → α) : Monotone (pull (p := p) g) := by
  intro _ _ h
  rw [← add_eq_right, ← pull_add, add_eq_right.mpr h]

def Action.ofShift (z : Plane) : Action p α → Action p α
  | .hold x f => .hold (x + z) f
  | .digit x f k u => .digit (x + z) f k u
  | @Action.branch _ _ x _ _ _ _ v j f m u => .branch (x + z) v j f m u

/-- Translate all observation sites. -/
def shift (z : Plane) (C : Cart p α) : Cart p α :=
  map (Action.ofShift z) C

@[simp] theorem shift_zero (z : Plane) : shift z (0 : Cart p α) = 0 :=
  map_zero _

@[simp] theorem shift_hold (z x : Plane) (f : α → X) :
    shift z (hold p x f) = hold p (x + z) f :=
  map_single _ _

@[simp] theorem shift_digit (z x : Plane) (f : α → Ainf p) (k : ℕ) (u : Plane → ℝ) :
    shift z (digit x f k u) = digit (x + z) f k u :=
  map_single _ _

@[simp] theorem shift_branch (z x : Plane) (v : FinEmb K p)
    (j : ℤ) (f : α → 𝓞 K) (m : ℕ) (u : Plane → ℝ) :
    shift z (branch x v j f m u) = branch (x + z) v j f m u :=
  map_single _ _

@[simp] theorem shift_add (z : Plane) (C D : Cart p α) :
    shift z (C+D) = shift z C + shift z D :=
  map_add _ _ _

@[simp] theorem shift_sum {ι : Type*} (z : Plane) (s : Finset ι) (f : ι → Cart p α) :
    shift z (∑ i ∈ s, f i) = ∑ i ∈ s, shift z (f i) :=
  map_sum _ _ _

@[simp] theorem zero_shift (C : Cart p α) : shift 0 C = C := by
  induction C using Cart.induction <;> simp [*]

theorem add_shift (z w : Plane) (C : Cart p α) : shift (z+w) C = shift w (shift z C) := by
  induction C using Cart.induction <;> simp [*, add_assoc]

theorem pull_shift (g : β → α) (z : Plane) (C : Cart p α) :
    pull g (shift z C) = shift z (pull g C) := by
  induction C using Cart.induction <;> simp [*]

theorem shift_mono (z : Plane) : Monotone (shift (p := p) (α := α) z) := by
  intro _ _ h
  rw [← add_eq_right, ← shift_add, add_eq_right.mpr h]

end Cart
end OAI.NumberTheory.BSD.C02
