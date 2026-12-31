module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Weave.Ladder
public import Mathlib.Algebra.Lie.OfAssociative

/-!
# Pinning data
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Weave

open Function
open scoped RealInnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {s : Set H} {c : H → H} {g : Type} [LieRing g] [LieAlgebra ℂ g]
variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- Pinned Lie generators with triangular relations. -/
structure Pin (s : Set H) (c : H → H) (g : Type) [LieRing g] [LieAlgebra ℂ g] where
  h : H → g
  e : s → g
  f : s → g
  he (x a) : ⁅h x,e a⁆ = (⟪(a:H),x⟫ : ℂ) • e a
  hf (x a) : ⁅h x,f a⁆ = - (⟪(a:H),x⟫ : ℂ) • f a
  diag (a) : ⁅e a,f a⁆ = h (c a)
  off {a b} : a ≠ b → ⁅e a,f b⁆ = 0

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

abbrev Action (g : Type) [LieRing g] [LieAlgebra ℂ g]
    (V : Type) [AddCommGroup V] [Module ℂ V] :=
  g →ₗ⁅ℂ⁆ Module.End ℂ V

variable (D : Action g V)

theorem act_bracket (x y v) :
    D ⁅x,y⁆ v = D x (D y v) - D y (D x v) := by
  rw [D.map_lie]
  rfl

def Invariant (W : Submodule ℂ V) : Prop := ∀ x, ∀ {v}, v ∈ W → D x v ∈ W

def keeper (W : Submodule ℂ V) : LieSubalgebra ℂ g where
  carrier := {x | ∀ v ∈ W, D x v ∈ W}
  zero_mem' := fun v _ => by simp
  add_mem' hx hy v hv := by
    rw [map_add,LinearMap.add_apply]
    exact add_mem (hx v hv) (hy v hv)
  smul_mem' r _ hx v hv := by
    rw [map_smul,LinearMap.smul_apply]
    exact W.smul_mem _ (hx v hv)
  lie_mem' hx hy v hv := by
    rw [act_bracket]
    exact sub_mem (hx _ (hy v hv)) (hy _ (hx v hv))

namespace Pin
variable (p : Pin s c g)

def Generates : Prop :=
  ∀ S : LieSubalgebra ℂ g,
    (∀ x, p.h x ∈ S) → (∀ a, p.e a ∈ S) → (∀ a, p.f a ∈ S) → S = ⊤

def ladder (D : Action g V) : Ladder s c V where
  ht x := D (p.h x)
  up a := D (p.e a)
  dn a := D (p.f a)
  ht_up x a v := by
    rw [add_comm,←sub_eq_iff_eq_add,←act_bracket,p.he,map_smul]
    rfl
  ht_dn x a v := by
    rw [sub_eq_add_neg,add_comm,←sub_eq_iff_eq_add,←act_bracket,p.hf,
      neg_smul,map_neg,map_smul]
    rfl
  diag a v := by
    rw [add_comm,←sub_eq_iff_eq_add,←act_bracket,p.diag]
  off ne v := by
    rw [← sub_eq_zero,←act_bracket,p.off ne,map_zero]
    rfl

variable {p D}

theorem Generates.invariant (gen : p.Generates) {S} (st : (p.ladder D).Stable S) :
    Invariant D S := by
  have eq := gen (keeper D S) (fun x _ => st.ht x) (fun a _ => st.up a) (fun a _ => st.dn a)
  intro x v hv
  have : x ∈ keeper D S := by rw [eq]; trivial
  exact this v hv

end Pin
end OAI.NumberTheory.Langlands.BlochKato.GCC.Weave
