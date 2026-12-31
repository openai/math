module

public import Mathlib.Order.Filter.FilterProduct
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Ultrapowers

Infrastructure for uniform/asymptotic estimates by nonstandard arguments.
`Ul α` is the ultrapower of `α` over an ambient countably incomplete
ultrafilter; thus `Ul ℝ` is a field of hyperreals.

We use (only) ultrapowers of standard types, in particular
`Ul (α → β)` for internal functions.
`std f x y` denotes application of the natural extension of a
standard function. `Internal f` says an external function is also internal.
`pack f` forms internal functions (fallback value if needed).

For automated transfer see Transfer.lean.
-/

noncomputable section
open Filter

@[expose] public section

namespace OAI.MathematicalPhysics.NewtonianGravity

universe u v

/-- The one ambient ultrafilter in a nonstandard argument. Since this typeclass
is not a subsingleton, only use one instance at a time. -/
class World where
  ι : Type
  uf : Ultrafilter ι
  countIncomp : ∃ s : ι → ℕ, Tendsto s uf.toFilter atTop

abbrev World.filt [World] := World.uf.toFilter

abbrev World.standard : World where
  ι := ℕ
  uf := hyperfilter ℕ
  countIncomp := ⟨id, tendsto_id.mono_left Nat.hyperfilter_le_atTop⟩

variable [World] {α : Type u} {β : Type v}

/-- Ultrapower. -/
def Ul (α : Type u) := Germ World.uf.toFilter α

namespace Ul

/-! ### Instances -/

local notation "G" => Germ World.uf.toFilter

-- Shared so that self scalar multiplication coincides with multiplication
-- even at instances transparency.
def mulLift (f : α → β → β) : Ul α → Ul β → Ul β := Germ.map₂ f

instance [Inhabited α] : Inhabited (Ul α) := inferInstanceAs (Inhabited (G α))
instance [Nontrivial α] : Nontrivial (Ul α) := inferInstanceAs (Nontrivial (G α))
instance [LE α] : LE (Ul α) := inferInstanceAs (LE (G α))
instance [Max α] : Max (Ul α) := inferInstanceAs (Max (G α))
instance [Min α] : Min (Ul α) := inferInstanceAs (Min (G α))
instance [Preorder α] : Preorder (Ul α) := inferInstanceAs (Preorder (G α))
instance [PartialOrder α] : PartialOrder (Ul α) := inferInstanceAs (PartialOrder (G α))
-- Reuse max/min to align with the lattice instance coming from LinearOrder.
instance [Lattice α] : Lattice (Ul α) := fast_instance%
  { (inferInstance : Lattice (G α)) with
    toPartialOrder := inferInstance, sup := max, inf := min }
instance [LinearOrder α] : LinearOrder (Ul α) := inferInstanceAs (LinearOrder (G α))
instance [Zero α] : Zero (Ul α) := inferInstanceAs (Zero (G α))
instance [One α] : One (Ul α) := inferInstanceAs (One (G α))
instance [Add α] : Add (Ul α) := inferInstanceAs (Add (G α))
instance [Neg α] : Neg (Ul α) := inferInstanceAs (Neg (G α))
instance [Sub α] : Sub (Ul α) := inferInstanceAs (Sub (G α))
instance [Mul α] : Mul (Ul α) := ⟨mulLift (· * ·)⟩
instance [Inv α] : Inv (Ul α) := inferInstanceAs (Inv (G α))
instance [Div α] : Div (Ul α) := inferInstanceAs (Div (G α))
instance [NatCast α] : NatCast (Ul α) := inferInstanceAs (NatCast (G α))
instance [IntCast α] : IntCast (Ul α) := inferInstanceAs (IntCast (G α))
instance [AddMonoid α] : AddMonoid (Ul α) := inferInstanceAs (AddMonoid (G α))
instance [AddCommMonoid α] : AddCommMonoid (Ul α) := inferInstanceAs (AddCommMonoid (G α))
instance [AddGroup α] : AddGroup (Ul α) := inferInstanceAs (AddGroup (G α))
instance [AddCommGroup α] : AddCommGroup (Ul α) := inferInstanceAs (AddCommGroup (G α))
instance [Monoid α] : Monoid (Ul α) := inferInstanceAs (Monoid (G α))
instance [CommMonoid α] : CommMonoid (Ul α) := inferInstanceAs (CommMonoid (G α))
instance [Semiring α] : Semiring (Ul α) := inferInstanceAs (Semiring (G α))
instance [CommSemiring α] : CommSemiring (Ul α) := inferInstanceAs (CommSemiring (G α))
instance [Ring α] : Ring (Ul α) := inferInstanceAs (Ring (G α))
instance [CommRing α] : CommRing (Ul α) := inferInstanceAs (CommRing (G α))
instance [Field α] : Field (Ul α) := inferInstanceAs (Field (G α))

instance [Semiring α] [PartialOrder α] [IsStrictOrderedRing α] :
    IsStrictOrderedRing (Ul α) :=
  inferInstanceAs (IsStrictOrderedRing (G α))

instance [SMul α β] : SMul (Ul α) (Ul β) := ⟨mulLift (· • ·)⟩

instance [Semiring α] [AddCommMonoid β] [Module α β] : Module (Ul α) (Ul β) :=
  inferInstanceAs (Module (G α) (G β))

/-! ### Sequences -/

/-- Map a representative to its class. -/
def seq (f : World.ι → α) : Ul α := Germ.ofFun f

/-- Any representative. -/
def rep (x : Ul α) : World.ι → α := Quotient.out x

theorem seq_eq_seq {x y : World.ι → α} :
    seq x = seq y ↔ ∀ᶠ i in World.filt, x i = y i :=
  Germ.coe_eq

@[simp] theorem seq_rep (x : Ul α) : seq x.rep = x := Quotient.out_eq _

theorem seq_surjective : Function.Surjective (seq (α := α)) :=
  fun x => ⟨_, x.seq_rep⟩

@[elab_as_elim]
theorem inductionOn (x : Ul α) {motive : Ul α → Prop}
    (h : ∀ f, motive (seq f)) : motive x :=
  x.seq_rep ▸ h x.rep

/-! ### Standard images and application -/

/-- Standard image of an object. -/
def std (x : α) : Ul α := seq (fun _ => x)

/-- Application of internal functions. -/
def app : Ul (α → β) → Ul α → Ul β := Germ.map₂ (fun f x => f x)

instance : CoeFun (Ul (α → β)) (fun _ => Ul α → Ul β) := ⟨app⟩

theorem app_seq (f : World.ι → α → β) (x : World.ι → α) :
    seq f (seq x) = seq (fun i => f i (x i)) :=
  rfl

@[simp] theorem std_inj {x y : α} : std x = std y ↔ x = y :=
  seq_eq_seq.trans eventually_const

theorem std_injective : Function.Injective (std (α := α)) := fun _ _ => std_inj.mp

/-- Interpret an internal proposition. -/
def holds (p : Ul Prop) : Prop := p = std True

instance : CoeSort (Ul Prop) (Sort 0) := ⟨holds⟩

@[simp] theorem holds_seq (p : World.ι → Prop) :
    (seq p : Prop) ↔ ∀ᶠ i in World.filt, p i :=
  seq_eq_seq.trans (eventually_congr (Eventually.of_forall fun _ => by simp))

@[simp] theorem holds_std (p : Prop) : (std p : Prop) ↔ p :=
  (holds_seq _).trans eventually_const

@[simp] theorem std_holds (p : Ul Prop) : std (p : Prop) = p := by
  obtain ⟨p, rfl⟩ := seq_surjective p
  rw [holds_seq]
  apply seq_eq_seq.mpr
  by_cases h : ∀ᶠ i in World.filt, p i
  · exact h.mono fun i hi => propext (iff_of_true h hi)
  · have h' : ∀ᶠ i in World.filt, ¬p i := Ultrafilter.eventually_not.mpr h
    exact h'.mono fun i hi => propext (iff_of_false h hi)

/-! ### Internal functions -/

/-- A function on an ultrapower is internal if induced by a sequence
of functions. -/
def Internal (f : Ul α → Ul β) : Prop := ∃ F, app F = f

open Classical in
/-- Reinterpret a function as internal, if possible. -/
def pack (f : Ul α → Ul β) : Ul (α → β) :=
  if h : Internal f then h.choose
  else seq fun i x => rep (f (std x)) i

theorem Internal.app_pack {f : Ul α → Ul β} (h : Internal f) :
    app (pack f) = f := by
  rw [pack, dite_eq_left h]
  exact h.choose_spec

theorem Internal.pack_apply {f : Ul α → Ul β} (h : Internal f) (x) :
    pack f x = f x :=
  congrFun h.app_pack x

theorem internal_app (f : Ul (α → β)) : Internal f := ⟨f, rfl⟩

/-- Quantifier exchange over a constant type. -/
theorem eventually_all_iff (p : World.ι → α → Prop) :
    (∀ᶠ i in World.filt, ∀ x, p i x) ↔
      ∀ x : World.ι → α, ∀ᶠ i in World.filt, p i (x i) := by
  refine ⟨fun h x => h.mono fun i hi => hi (x i), fun h => ?_⟩
  cases isEmpty_or_nonempty α with
  | inl _ => exact Eventually.of_forall fun _ x => isEmptyElim x
  | inr _ =>
    let x i := Classical.epsilon fun y => ¬p i y
    refine (h x).mono fun i hi y => ?_
    by_contra hy
    exact Classical.epsilon_spec (p := fun z => ¬p i z) ⟨y, hy⟩ hi

theorem app_injective : Function.Injective (app (α := α) (β := β)) := by
  intro f g h
  obtain ⟨f, rfl⟩ := seq_surjective f
  obtain ⟨g, rfl⟩ := seq_surjective g
  apply seq_eq_seq.mpr
  have : ∀ᶠ i in World.filt, ∀ x, f i x = g i x := by
    refine (eventually_all_iff _).mpr fun x => seq_eq_seq.mp ?_
    exact congrFun h (seq x)
  exact this.mono fun _ => funext

theorem fun_ext {f g : Ul (α → β)} (h : ∀ x, f x = g x) : f = g :=
  app_injective (funext h)

@[simp] theorem pack_app (f : Ul (α → β)) : pack f = f :=
  app_injective (internal_app f).app_pack

def pred (p : Ul α → Prop) : Ul (α → Prop) :=
  pack fun x => std (p x)

def set (p : Ul α → Prop) : Ul (Set α) := pred p

/-! ### Some lifted operations -/

instance [Membership α β] : Membership (Ul α) (Ul β) :=
  ⟨fun s x => std (fun (s : β) (x : α) => x ∈ s) s x⟩

def pair : Ul α → Ul β → Ul (α × β) :=
  fun x y => std Prod.mk x y

def fst : Ul (α × β) → Ul α := std Prod.fst
def snd : Ul (α × β) → Ul β := std Prod.snd

@[simp] theorem fst_pair (x : Ul α) (y : Ul β) : (pair x y).fst = x := by
  induction x using inductionOn; induction y using inductionOn; rfl

@[simp] theorem snd_pair (x : Ul α) (y : Ul β) : (pair x y).snd = y := by
  induction x using inductionOn; induction y using inductionOn; rfl

@[simp] theorem pair_fst_snd (x : Ul (α × β)) : pair x.fst x.snd = x := by
  induction x using inductionOn; rfl

def un [Norm α] : Ul α → Ul ℝ := std (‖·‖)

def sqrt : Ul ℝ → Ul ℝ := std Real.sqrt
def log : Ul ℝ → Ul ℝ := std Real.log
def exp : Ul ℝ → Ul ℝ := std Real.exp

instance : Pow (Ul ℝ) ℝ := ⟨fun x y => std Real.rpow x (std y)⟩
instance [Pow α β] : Pow (Ul α) (Ul β) :=
  ⟨fun x y => std (fun (x : α) (y : β) => x ^ y) x y⟩

end Ul
end OAI.MathematicalPhysics.NewtonianGravity
