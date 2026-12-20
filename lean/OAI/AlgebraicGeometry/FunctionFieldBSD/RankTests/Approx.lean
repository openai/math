module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Basic.Real.Basic

/-!
# Approximation of tuples, interface

We use one inductive notion of tuple approximation, incorporating direct sums, low-rank
errors, amplification, and degeneration to associated graded.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Coding

/-- Finite k-vector space with a tuple of endomorphisms. -/
structure Tuple (k : Type) [Field k] (Λ : Type) where
  V : Type
  [add : AddCommGroup V]
  [mod : Module k V]
  [finite : Module.Finite k V]
  op : Λ → Module.End k V

attribute [instance] Tuple.add Tuple.mod Tuple.finite

variable {k : Type} [Field k] {Λ : Type}

/-- Tuple associated to a tuple of matrices. -/
def ofMatrices {M : Type} [Fintype M] (L : Λ → Matrix M M k) : Tuple k Λ where
  V := M → k
  op i := (L i).mulVecLin

/-- Templates used to generate the approximation class. Our complexity parameter is
their total dimension (`size`). -/
structure Catalog (k : Type) [Field k] (Λ : Type) where
  Idx : Type
  [finite : Fintype Idx]
  item : Idx → Tuple k Λ

attribute [instance] Catalog.finite

def Catalog.size (C : Catalog k Λ) : ℕ :=
  ∑ i, Module.finrank k (C.item i).V

namespace Tuple

variable {I : Type} [Finite I]

def pi (t : I → Tuple k Λ) : Tuple k Λ where
  V := ∀ i, (t i).V
  op a := LinearMap.pi fun i => ((t i).op a) ∘ₗ LinearMap.proj i

def prod (t u : Tuple k Λ) : Tuple k Λ where
  V := t.V × u.V
  op a := (t.op a).prodMap (u.op a)


def copies (t : Tuple k Λ) (I : Type) [Finite I] : Tuple k Λ := pi (fun _ : I => t)

def Iso (t u : Tuple k Λ) : Prop :=
  ∃ f : t.V ≃ₗ[k] u.V, ∀ a v, f (t.op a v) = u.op a (f v)

def Near (t u : Tuple k Λ) (δ : ℝ) : Prop :=
  ∃ (f : t.V ≃ₗ[k] u.V) (S : Submodule k t.V),
    (∀ a v, v ∈ S → f (t.op a v) = u.op a (f v)) ∧
    (Module.finrank k t.V : ℝ) ≤ Module.finrank k S + δ * Module.finrank k t.V

def SES (t u v : Tuple k Λ) : Prop :=
  ∃ (f : t.V →ₗ[k] u.V) (g : u.V →ₗ[k] v.V),
    (∀ a w, f (t.op a w) = u.op a (f w)) ∧
    (∀ a w, g (u.op a w) = v.op a (g w)) ∧
    Function.Injective f ∧ Function.Surjective g ∧
    LinearMap.ker g = LinearMap.range f

end Tuple

/-- Stably approximable with error fraction `e`.

Consequence (later): after taking a suitable positive number of copies, the tuple is
in the Zariski closure of the locus of direct sums of templates up to errors of
normalized rank at most `e` (even: agreements on one common subspace).
-/
inductive App (C : Catalog k Λ) : ℝ → Tuple k Λ → Prop where
  | item (i : C.Idx) : App C 0 (C.item i)
  | pi {e} {I : Type} [Finite I] {t : I → Tuple k Λ}
      (h : ∀ i, App C e (t i)) : App C e (Tuple.pi t)
  | of_copies {e} {I : Type} [Finite I] [Nonempty I] {t : Tuple k Λ}
      (h : App C e (t.copies I)) : App C e t
  | near {e e' δ} {t u : Tuple k Λ}
      (h : App C e t) (hu : t.Near u δ) (le : e + δ ≤ e') : App C e' u
  | split {e} {t u v : Tuple k Λ}
      (h : App C e u) (ex : t.SES u v) : App C e (t.prod v)

variable {t u : Tuple k Λ} {C : Catalog k Λ} {e e' : ℝ}

theorem Tuple.Near.of_iso (h : t.Iso u) : t.Near u 0 :=
  let ⟨f, hf⟩ := h
  ⟨f, ⊤, fun a v _ => hf a v, by simp⟩

theorem App.iso (h : App C e t) (hu : t.Iso u) : App C e u :=
  h.near (.of_iso hu) (by simp)

theorem App.mono (h : App C e t) (le : e ≤ e') : App C e' t :=
  h.near (.of_iso ⟨.refl .., fun _ _ => rfl⟩) (by rw [add_zero]; exact le)

theorem App.copies (h : App C e t) (I : Type) [Finite I] : App C e (t.copies I) :=
  App.pi fun _ => h

end OAI.AlgebraicGeometry.FunctionFieldBSD.Coding
