module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CyclicInertia
public import OAI.NumberTheory.BirchSwinnertonDyer.RepBasic
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-!
# Inertia invariants and elementary operations

We record how the characteristic polynomial of a normalizer element
on inertia invariants behaves under isomorphisms and direct sums.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open scoped RepNotation

variable {k G V W : Type*} [Field k] [Group G]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
variable {ρ : Representation k G V} {σ : Representation k G W}
variable {ι : Type*} {X : ι → Type*} [∀ i, AddCommGroup (X i)] [∀ i, Module k (X i)]

/-- Characteristic polynomials agree along an intertwining equivalence. -/
theorem charpoly_eq_intertwine
    [FiniteDimensional k V] [FiniteDimensional k W]
    (e : V ≃ₗ[k] W) {f : Module.End k V} {g : Module.End k W}
    (h : ∀ x, e (f x) = g (e x)) :
    f.charpoly = g.charpoly := by
  rw [← e.charpoly_conj f]
  congr 1
  ext x
  change e (f (e.symm x)) = _
  rw [h, e.apply_symm_apply]

theorem charpoly_piMap
    [Fintype ι] [∀ i, FiniteDimensional k (X i)] (f : ∀ i, Module.End k (X i)) :
    (LinearMap.piMap f).charpoly = ∏ i, (f i).charpoly := by
  classical
  induction hn : Fintype.card ι using Nat.strong_induction_on generalizing ι with
  | h n ih =>
    cases isEmpty_or_nonempty ι with
    | inl h =>
      rw [Fintype.prod_empty]
      refine (LinearMap.charpoly_monic _).natDegree_eq_zero.mp ?_
      rw [LinearMap.charpoly_natDegree, Module.finrank_zero_of_subsingleton]
    | inr h =>
      let i := h.some
      have lt : Fintype.card {j // j ≠ i} < n := by
        rw [← hn]
        exact Fintype.card_subtype_lt (x := i) (by simp)
      rw [Fintype.prod_eq_mul_prod_subtype_ne _ i,
        ← ih _ lt (X := fun j : {j // j ≠ i} => X j.1) (fun j => f j.1) rfl,
        ← LinearMap.charpoly_prodMap]
      exact charpoly_eq_intertwine
        { Equiv.piSplitAt i X with map_add' := by intros; rfl
                                   map_smul' := by intros; rfl } fun _ => rfl

theorem charpoly_rep_equiv [FiniteDimensional k V] [FiniteDimensional k W]
    (e : ρ ≃ᵣ σ) (g : G) : (ρ g).charpoly = (σ g).charpoly :=
  charpoly_eq_intertwine e.toLinearEquiv (e.comm g)

theorem inertia_mem (e : ρ ≃ᵣ σ) (I : Subgroup G) {x : V}
    (h : x ∈ inertiaSpace ρ I) : e x ∈ inertiaSpace σ I := by
  rw [mem_inertiaSpace] at *
  intro i hi
  rw [← e.comm i x, h i hi]

/-- Taking inertia invariants respects isomorphisms. -/
def inertiaEquiv (e : ρ ≃ᵣ σ) (I : Subgroup G) :
    inertiaRep ρ I ≃ᵣ inertiaRep σ I :=
  .ofLinearEquiv
    { toFun x := ⟨e x, inertia_mem e I x.property⟩
      invFun y := ⟨e.symm y, inertia_mem e.symm I y.property⟩
      left_inv _ := Subtype.ext (e.symm_apply_apply _)
      right_inv _ := Subtype.ext (e.apply_symm_apply _)
      map_add' _ _ := Subtype.ext (map_add e _ _)
      map_smul' _ _ := Subtype.ext (map_smul e _ _) }
    (fun g x => Subtype.ext (e.comm g x))

@[simp] theorem inertiaEquiv_apply (e : ρ ≃ᵣ σ) (I : Subgroup G)
    (x : inertiaSpace ρ I) : (inertiaEquiv e I x : W) = e x := rfl

theorem charpoly_inertiaRep_equiv [FiniteDimensional k V] [FiniteDimensional k W]
    (e : ρ ≃ᵣ σ) (I : Subgroup G) (g) :
    (inertiaRep ρ I g).charpoly = (inertiaRep σ I g).charpoly :=
  charpoly_rep_equiv (inertiaEquiv e I) g

variable (ρ σ)

theorem inertia_mem_prod (I : Subgroup G) (x : V × W) :
    x ∈ inertiaSpace (ρ.prod σ) I ↔
      x.1 ∈ inertiaSpace ρ I ∧ x.2 ∈ inertiaSpace σ I := by
  simp only [mem_inertiaSpace]
  constructor
  · intro h
    exact ⟨fun i hi => congrArg Prod.fst (h i hi), fun i hi => congrArg Prod.snd (h i hi)⟩
  · rintro ⟨h₁, h₂⟩ i hi
    exact Prod.ext (h₁ i hi) (h₂ i hi)

/-- Taking inertia invariants respects binary products. -/
def inertiaProd (I : Subgroup G) :
    inertiaRep (ρ.prod σ) I ≃ᵣ (inertiaRep ρ I).prod (inertiaRep σ I) :=
  .ofLinearEquiv
    { toFun x :=
        let h := (inertia_mem_prod ρ σ I _).mp x.property
        (⟨x.val.1, h.1⟩, ⟨x.val.2, h.2⟩)
      invFun y :=
        ⟨(y.1.val, y.2.val), (inertia_mem_prod ρ σ I _).mpr ⟨y.1.property, y.2.property⟩⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    (fun _ _ => rfl)

theorem charpoly_inertiaRep_prod [FiniteDimensional k V] [FiniteDimensional k W]
    (I : Subgroup G) (g) :
    (inertiaRep (ρ.prod σ) I g).charpoly =
      (inertiaRep ρ I g).charpoly * (inertiaRep σ I g).charpoly :=
  (charpoly_rep_equiv (inertiaProd ρ σ I) g).trans (LinearMap.charpoly_prodMap _ _)

variable (τ : ∀ i, Representation k G (X i))

theorem inertia_mem_pi (I : Subgroup G) (x : ∀ i, X i) :
    x ∈ inertiaSpace (Representation.pi τ) I ↔ ∀ i, x i ∈ inertiaSpace (τ i) I := by
  simp only [mem_inertiaSpace]
  exact ⟨fun h i g hg => congrFun (h g hg) i, fun h g hg => funext fun i => h i g hg⟩

/-- Taking inertia invariants respects products. -/
def inertiaPi (I : Subgroup G) :
    inertiaRep (Representation.pi τ) I ≃ᵣ Representation.pi (fun i => inertiaRep (τ i) I) :=
  .ofLinearEquiv
    { toFun x i := ⟨x.val i, (inertia_mem_pi τ I _).mp x.property i⟩
      invFun y := ⟨fun i => (y i).val, (inertia_mem_pi τ I _).mpr (fun i => (y i).property)⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    (fun _ _ => rfl)

theorem charpoly_inertiaRep_pi [Fintype ι] [∀ i, FiniteDimensional k (X i)]
    (I : Subgroup G) (g) :
    (inertiaRep (Representation.pi τ) I g).charpoly = ∏ i, (inertiaRep (τ i) I g).charpoly :=
  (charpoly_rep_equiv (inertiaPi τ I) g).trans
    (charpoly_piMap (fun i => inertiaRep (τ i) I g))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
