module

public import OAI.NumberTheory.Langlands.ED.K0
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Puncturing a finite-dimensional function space
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Script.Generic

open NumberTheory.Langlands.ED

variable {X : Type} {V : Submodule K0 (X → K0)}

def restrict (V : Submodule K0 (X → K0)) (s : Finset X) :
    V →ₗ[K0] (s → K0) where
  toFun f x := f.val x.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A finite information set. -/
structure Puncture (V : Submodule K0 (X → K0)) where
  s : Finset X
  full : Function.Bijective (restrict V s)

namespace Puncture

variable {s : Finset X}

private theorem grow [DecidableEq X] (hs : Function.Surjective (restrict V s))
    (x : X) (f : V) (hf : restrict V s f = 0) (hx : f.val x ≠ 0) :
    Function.Surjective (restrict V (insert x s)) := by
  intro g
  obtain ⟨h,hh⟩ := hs (fun i => g ⟨i, Finset.mem_insert_of_mem i.2⟩)
  let c := (g ⟨x, Finset.mem_insert_self ..⟩ - h.val x) / f.val x
  refine ⟨h + c • f, funext ?_⟩
  rintro ⟨i,hi⟩
  change h.val i + c * f.val i = _
  rcases Finset.mem_insert.mp hi with e|hi
  · subst i
    rw [show c * f.val x = _ from div_mul_cancel₀ _ hx]
    exact add_sub_cancel ..
  · rw [show f.val i = 0 from congrFun hf ⟨i,hi⟩, mul_zero, add_zero]
    exact congrFun hh ⟨i,hi⟩

private theorem bound [Module.Finite K0 V] (hs : Function.Surjective (restrict V s)) :
    s.card ≤ Module.finrank K0 V := by
  simpa using LinearMap.finrank_le_finrank_of_surjective hs

theorem extend [Module.Finite K0 V] (S : X → Prop)
    (det : ∀ f ∈ V, (∀ x, S x → f x = 0) → f = 0)
    (hs : Function.Surjective (restrict V s)) :
    ∃ p : Puncture V, s ⊆ p.s ∧ ∀ x ∈ p.s, x ∉ s → S x := by
  classical
  induction h : Module.finrank K0 V - s.card using Nat.strong_induction_on generalizing s with
  | h n ih =>
    by_cases hi : Function.Injective (restrict V s)
    · exact ⟨⟨s,hi,hs⟩, le_rfl, fun _ h₁ h₂ => (h₂ h₁).elim⟩
    rw [injective_iff_map_eq_zero] at hi
    push Not at hi
    obtain ⟨f,hf,hf'⟩ := hi
    have nz : ¬ ∀ x, S x → f.val x = 0 := fun he =>
      hf' (Subtype.ext (det f.val f.2 he))
    push Not at nz
    obtain ⟨x,hx,fx⟩ := nz
    have notin : x ∉ s := fun he => fx (congrFun hf ⟨x,he⟩)
    have ht := grow hs x f hf fx
    have := bound ht
    obtain ⟨p,hp,hp'⟩ := ih _ (by have := Finset.card_insert_of_notMem notin; omega) ht rfl
    refine ⟨p, (Finset.subset_insert ..).trans hp, fun y hy hy' => ?_⟩
    by_cases e : y = x
    · exact e ▸ hx
    exact hp' y hy (by simp [e,hy'])

theorem select [Module.Finite K0 V] (S : X → Prop)
    (det : ∀ f ∈ V, (∀ x, S x → f x = 0) → f = 0) :
    ∃ p : Puncture V, ∀ x ∈ p.s, S x := by
  obtain ⟨p,_,hp⟩ := extend S det (s := ∅)
    (fun _ => ⟨0, Subsingleton.elim ..⟩)
  exact ⟨p, fun x hx => hp x hx (Finset.notMem_empty _)⟩

theorem extend_plain [Module.Finite K0 V] (hs : Function.Surjective (restrict V s)) :
    ∃ p : Puncture V, s ⊆ p.s := by
  obtain ⟨p,hp,_⟩ := extend (fun _ => True) (fun _ _ h => funext fun x => h x trivial) hs
  exact ⟨p,hp⟩

variable (p : Puncture V)

def equiv : V ≃ₗ[K0] (p.s → K0) :=
  LinearEquiv.ofBijective _ p.full

theorem card : p.s.card = Module.finrank K0 V := by
  simpa using p.equiv.finrank_eq.symm

open Classical in
def L (i : p.s) : V :=
  p.equiv.symm (Pi.single i 1)

theorem L_self (i : p.s) : (p.L i).val i = 1 := by
  classical
  change p.equiv (p.equiv.symm _) i = _
  simp

theorem L_of_ne {i j : p.s} (h : i ≠ j) : (p.L i).val j = 0 := by
  classical
  change p.equiv (p.equiv.symm _) j = _
  simp [h.symm]

theorem interpolate {f} (hf : f ∈ V) (x : X) :
    ∑ i, (p.L i).val x * f i.val = f x := by
  have h : ∑ i, f i.val • p.L i = (⟨f,hf⟩ : V) := by
    apply p.full.injective
    funext i
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    change ∑ j, f j.val * (p.L j).val i = f i
    rw [Fintype.sum_eq_single i (fun j h => by rw [p.L_of_ne h, mul_zero]), p.L_self, mul_one]
  simpa [mul_comm] using congrFun (congrArg Subtype.val h) x

theorem onto_mul {W : Submodule K0 (X → K0)} (g : X → K0)
    (nz : ∀ i ∈ p.s, g i ≠ 0) (mul : ∀ f ∈ V, f * g ∈ W) :
    Function.Surjective (restrict W p.s) := by
  intro z
  obtain ⟨f,hf⟩ := p.full.surjective (fun i => z i / g i)
  refine ⟨⟨_, mul f.val f.2⟩, funext fun i => ?_⟩
  exact (eq_div_iff (nz i i.2)).mp (congrFun hf i)

end Puncture

end OAI.ArithmeticGeometry.Langlands.Script.Generic
