module

public import OAI.NumberTheory.Langlands.HilbRep.Vector
import Mathlib.Topology.Algebra.OpenSubgroup
import OAI.NumberTheory.Langlands.LieAlg.LieExp
import OAI.NumberTheory.Langlands.HilbRep.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Weak intertwining on cores

Testing against a space of smooth vectors in a unitary representation, dense in Hilbert and
with invariant closure in smooth topology, suffices for passing from Lie intertwining to
intertwining on the open component.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AEB.Hilb
open LieAlg Topology Filter
open scoped InnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G] [IsMatrixLie G]
    {π σ : HilbRep G}

/-- Smooth vectors to test Lie intertwining on. -/
structure Core (π : HilbRep G) (S : Set π.Smooth) : Prop where
  dense : Dense (π.sVal '' S)
  mem (g : G) {x : π.Smooth} : x ∈ S → π.sρ g x ∈ closure S


theorem skew (hu : π.Unitary) (X : LieAlg G) (v w : π.Smooth) :
    ⟪π.sVal (π.dρ X v), π.sVal w⟫_ℂ = -⟪π.sVal v, π.sVal (π.dρ X w)⟫_ℂ := by
  have h := HasDerivAt.inner ℂ (π.hasDerivAt_dρ X v) (π.hasDerivAt_dρ X w)
  simp only [hu.inner, zero_smul, exp_zero, π.ρ_one] at h
  exact eq_neg_of_add_eq_zero_right (h.unique (hasDerivAt_const _ _))

private lemma deriv_exp (X : LieAlg G) (x : π.Smooth) (t : ℝ) :
    HasDerivAt (fun r : ℝ => π.ρ (exp (r • X)) (π.sVal x))
      (π.sVal (π.dρ X (π.sρ (exp (t • X)) x))) t := by
  have h := π.hasDerivAt_dρ X (π.sρ (exp (t • X)) x)
  rw [hasDerivAt_iff_tendsto_slope_zero] at h ⊢
  simpa only [π.val_sρ, ← π.ρ_mul, ← exp_add_smul, zero_add, add_comm t, π.sVal_apply] using h

private lemma induction_closure {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    {s : Set A} {t : Set B} {p : A → B → Prop} (hc : IsClosed {z : A × B | p z.1 z.2})
    (h : ∀ a ∈ s, ∀ b ∈ t, p a b) :
    ∀ a ∈ closure s, ∀ b ∈ closure t, p a b := by
  intro a ha b hb
  have hz : (a, b) ∈ closure (s ×ˢ t) := by rw [closure_prod_eq]; exact ⟨ha, hb⟩
  exact closure_minimal (fun _ h' => h _ h'.1 _ h'.2) hc hz

variable {s : Set π.Smooth} {t : Set σ.Smooth}

theorem intertwine_exp (hs : Core π s) (ht : Core σ t)
    (hu : σ.Unitary) (T : π →L[ℂ] σ) (X : LieAlg G)
    (h : ∀ v ∈ s, ∀ w ∈ t,
      ⟪T (π.sVal (π.dρ X v)), σ.sVal w⟫_ℂ = -⟪T (π.sVal v), σ.sVal (σ.dρ X w)⟫_ℂ)
    (x : π) : T (π.ρ (exp X) x) = σ.ρ (exp X) (T x) := by
  have h' : ∀ v ∈ closure s, ∀ w ∈ closure t,
      ⟪T (π.sVal (π.dρ X v)), σ.sVal w⟫_ℂ = -⟪T (π.sVal v), σ.sVal (σ.dρ X w)⟫_ℂ :=
    induction_closure (isClosed_eq (by fun_prop) (by fun_prop)) h

  apply ext_inner_right ℂ
  intro y
  obtain ⟨y, rfl⟩ := σ.ρ_surjective (exp X) y
  rw [hu.inner]
  suffices ∀ x ∈ closure (π.sVal '' s), ∀ y ∈ closure (σ.sVal '' t),
      ⟪T (π.ρ (exp X) x), σ.ρ (exp X) y⟫_ℂ = ⟪T x, y⟫_ℂ from
    this x (hs.dense x) y (ht.dense y)
  refine induction_closure (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩
  let f (r : ℝ) := ⟪T (π.ρ (exp (r • X)) v), σ.ρ (exp (r • X)) w⟫_ℂ
  have hd (r : ℝ) : HasDerivAt f 0 r := by
    have dv := (T.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt r (deriv_exp X v r)
    have hr := h' _ (hs.mem (exp (r • X)) hv) _ (ht.mem (exp (r • X)) hw)
    rw [← add_eq_zero_iff_neg_eq.mpr hr.symm]
    exact HasDerivAt.inner ℂ dv (deriv_exp X w r)
  have he := is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt)
    (fun r => (hd r).deriv) 1 0
  simpa only [f, one_smul, zero_smul, exp_zero, π.ρ_one, σ.ρ_one, π.sVal_apply, σ.sVal_apply] using he


/-- Core Lie intertwining suffices to have an open subgroup of intertwining. -/
theorem intertwine_open (hs : Core π s) (ht : Core σ t)
    (hu : σ.Unitary) (T : π →L[ℂ] σ)
    (h : ∀ (X : LieAlg G), ∀ v ∈ s, ∀ w ∈ t,
      ⟪T (π.sVal (π.dρ X v)), σ.sVal w⟫_ℂ = -⟪T (π.sVal v), σ.sVal (σ.dρ X w)⟫_ℂ) :
    ∃ H : Subgroup G, IsOpen (H : Set G) ∧
      ∀ g, g ∈ H ↔ ∀ x, T (π.ρ g x) = σ.ρ g (T x) := by
  let H : Subgroup G :=
    { carrier := {g | ∀ x, T (π.ρ g x) = σ.ρ g (T x)}
      one_mem' := fun x => by rw [π.ρ_one, σ.ρ_one]
      mul_mem' := fun ha hb x => by rw [π.ρ_mul, σ.ρ_mul, ha _, hb _]
      inv_mem' := fun {g} ha x => σ.ρ_injective g (by rw [σ.ρ_ρ_inv, ← ha _, π.ρ_ρ_inv]) }
  refine ⟨H, H.isOpen_of_mem_nhds (g := 1) ?_, fun _ => Iff.rfl⟩
  rw [← map_nhds_exp, mem_map]
  exact Eventually.of_forall (fun X => intertwine_exp hs ht hu T X (h X))


end OAI.NumberTheory.Langlands.AEB.Hilb
