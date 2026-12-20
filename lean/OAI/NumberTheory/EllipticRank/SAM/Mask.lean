module
public import OAI.NumberTheory.EllipticRank.SAM.Rig

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}
variable {A I : NSA.Obj.{0}}
open IPred

namespace Mask
@[internal] def cap (s t : IPred A) : IPred A := ★(fun a => s a ∧ t a)
@[internal] def cup (s t : IPred A) : IPred A := ★(fun a => s a ∨ t a)
@[internal] def inv (s : IPred A) : IPred A := ★(fun a => ¬s a)
@[internal] def fiber (f : A ⟶ᵢ I) (i : I) : IPred A := ★(fun a => f a = i)

scoped infixl:70 " ∩ₚ " => cap
scoped infixl:65 " ∪ₚ " => cup
scoped prefix:75 "¬ₚ" => inv

variable {s t : IPred A} {a : A}
@[simp] theorem mem_cap : a ∈ s ∩ₚ t ↔ a ∈ s ∧ a ∈ t := by standardize; rfl
@[simp] theorem mem_cup : a ∈ s ∪ₚ t ↔ a ∈ s ∨ a ∈ t := by standardize; rfl
@[simp] theorem mem_inv : a ∈ ¬ₚs ↔ a ∉ s := by standardize; rfl
@[simp] theorem mem_fiber {f : A ⟶ᵢ I} {i : I} : a ∈ fiber f i ↔ f a = i := by standardize; rfl

@[internal]
def someOf (f : I ⟶ᵢ IPred A) (s : IPred I) : IPred A :=
  ★(fun a => ∃ i, s i ∧ f i a)
@[simp] theorem mem_someOf {f : I ⟶ᵢ IPred A} {s : IPred I} :
    a ∈ someOf f s ↔ ∃ i, i ∈ s ∧ a ∈ f i := by standardize; rfl

end Mask
open Mask

namespace Screen
attribute [legal] legal_atSet

variable (s : Screen A V)
variable {p q : IPred A}

theorem mono (h : ∀ a, a ∈ p → a ∈ q) : s.atSet p ≤ s.atSet q :=
  inf_eq_left.mp (s.cap (t:=p) (fun a => (and_iff_left_of_imp (h a)).symm)).symm

theorem all (h : ∀ a, a ∈ p) : s.atSet p = ⊤ :=
  top_unique ((le_of_eq s.full.symm).trans (s.mono fun a _ => h a))

theorem none (h : ∀ a, a ∉ p) : s.atSet p = ⊥ :=
  bot_unique ((s.mono fun a hp => (h a hp).elim).trans (le_of_eq s.empty))

/-- Small covers suffice for subobject inequalities. -/
theorem cover [G.Small I] (f : I ⟶ᵢ IPred A) (cov : ∀ a, a ∈ p → ∃ i, a ∈ f i)
    {U : V.Sub} (h : ∀ i, s.atSet (f i) ≤ U) : s.atSet p ≤ U := by
  have e := ipred_telescope (fun t => (U ⊔ s.atSet (someOf f t)).dim)
    (fun t i _ => by
      rw [s.cup (u:=f i) (v:=someOf f t) (t:=someOf f (plus i t)) (by simp)]
      rw [←sup_assoc,sup_eq_left.mpr (h i)])
  rw [s.none (p:=someOf f emptyP) (by simp),sup_bot_eq] at e
  have a := Sub.eq_of_le_of_dim_ge le_sup_left e
  apply (s.mono (q:=someOf f fullP) (fun a ha => by simpa using cov a ha)).trans
  rw [a]; exact le_sup_right

end Screen
end OAI.NumberTheory.EllipticRank.SAM
