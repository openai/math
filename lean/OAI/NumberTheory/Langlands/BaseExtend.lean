module

import Mathlib.RingTheory.Flat.Basic

public import OAI.NumberTheory.Langlands.ArtinSmooth
import Mathlib.RingTheory.TensorProduct.IsBaseChangeHom

/-!
# Extending scalars of smooth representations

Invariants and Hom-assignment (finite source) commute with scalar
extension, so smooth admissible remains smooth admissible and
multiplicities agree on extending both arguments.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Representation
open _root_.Representation

open Langlands
open scoped _root_.TensorProduct

variable {k : Type*} [Field k] (l : Type*) [Field l] [Algebra k l]
  {G V W : Type*} [Group G] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]
  (ρ : Representation k G V) (σ : Representation k G W)

/-- Extension of scalars of a representation. -/
def extendScalars : Representation l G (l ⊗[k] V) :=
  (Module.End.baseChangeHom k l V).toMonoidHom.comp ρ

lemma extendScalars_apply (g : G) :
    ρ.extendScalars l g = (ρ g).baseChange l := rfl

lemma extendScalars_tmul (g : G) (a : l) (x : V) :
    ρ.extendScalars l g (a ⊗ₜ[k] x) = a ⊗ₜ[k] ρ g x := rfl

lemma Smooth.extendScalars [TopologicalSpace G] {ρ : Representation k G V}
    (h : ρ.Smooth) : (ρ.extendScalars l).Smooth := by
  intro z
  induction z using _root_.TensorProduct.inductionOn with
  | tmul a x => exact (h x).mono fun g hg => by rw [extendScalars_tmul, hg]
  | add _ _ ih jh => exact (ih.and jh).mono fun g ⟨hi,hj⟩ => by rw [map_add, hi, hj]

universe u

private theorem expand {l : Type u} [Field l] [Algebra k l] (z : l ⊗[k] V) :
    ∃ (ι : Type u) (p : ι → l →ₗ[k] k) (b : ι → l) (s : Finset ι),
      z = ∑ i ∈ s, b i ⊗ₜ[k] (_root_.TensorProduct.lid k V ((p i).rTensor V z)) := by
  classical
  let b := Module.Free.chooseBasis k l
  suffices ∃ s, ∀ t : Finset _, s ⊆ t →
      z = ∑ i ∈ t, b i ⊗ₜ[k] (_root_.TensorProduct.lid k V ((b.coord i).rTensor V z)) by
    obtain ⟨s,hs⟩ := this
    exact ⟨_, b.coord, b, s, hs s (by rfl)⟩
  induction z using TensorProduct.inductionOn with
  | add _ _ ih jh =>
    obtain ⟨s,hs⟩ := ih
    obtain ⟨t,ht⟩ := jh
    exact ⟨s ∪ t, fun u hu => by
      obtain ⟨hi,hj⟩ := Finset.union_subset_iff.mp hu
      simp_rw [map_add,TensorProduct.tmul_add,Finset.sum_add_distrib]
      rw [← hs _ hi, ← ht _ hj]⟩
  | tmul a x =>
    refine ⟨(b.repr a).support, fun t ht => ?_⟩
    simp_rw [LinearMap.rTensor_tmul, _root_.TensorProduct.lid_tmul, ← TensorProduct.smul_tmul,
      ← TensorProduct.sum_tmul]
    congr 1
    calc
      a = ∑ i ∈ (b.repr a).support, b.coord i a • b i := (b.linearCombination_repr a).symm
      _ = _ := Finset.sum_subset ht (fun i _ hi => by
        have : b.coord i a = 0 := Finsupp.notMem_support_iff.mp hi
        rw [this,zero_smul])

def extendInvariants :
    l ⊗[k] ρ.invariants ≃ₗ[l] (ρ.extendScalars l).invariants :=
  let f := ρ.invariants.subtype.baseChange l
  LinearEquiv.ofBijective
    (f.codRestrict _ fun z => by
      intro g
      induction z using TensorProduct.inductionOn with
      | add _ _ ih jh => rw [map_add,map_add,ih,jh]
      | tmul a x =>
        change ρ.extendScalars l g (a ⊗ₜ[k] x.val) = a ⊗ₜ[k] x.val
        rw [extendScalars_tmul,x.property g]) (by
      constructor
      · intro x y hxy
        exact Module.Flat.lTensor_preserves_injective_linearMap
          ρ.invariants.subtype ρ.invariants.subtype_injective (congrArg Subtype.val hxy)
      · rintro ⟨z,hz⟩
        obtain ⟨ι,p,b,s,e⟩ := expand z
        let c (i) := (_root_.TensorProduct.lid k V).toLinearMap ∘ₗ (p i).rTensor V
        have hi (i) : c i z ∈ ρ.invariants := by
          intro g
          have he (w) : ρ g (c i w) = c i (ρ.extendScalars l g w) := by
            induction w using TensorProduct.inductionOn with
            | add _ _ ih jh => simp [ih,jh]
            | tmul a x => simp [c,extendScalars_tmul]
          rw [he,hz g]
        refine ⟨∑ i ∈ s, b i ⊗ₜ[k] ⟨c i z, hi i⟩, Subtype.ext ?_⟩
        change f (∑ _ ∈ _, _) = z
        rw [map_sum]
        exact e.symm)

lemma extendInvariants_tmul (a) (x) :
    (ρ.extendInvariants l (a ⊗ₜ[k] x)).val = a ⊗ₜ[k] x.val := rfl

def extendFixed (S) :
    l ⊗[k] ρ.fixed S ≃ₗ[l] (ρ.extendScalars l).fixed S :=
  (ρ.along S.subtype).extendInvariants l

lemma extendFixed_tmul (S) (a) (x) :
    (ρ.extendFixed l S (a ⊗ₜ[k] x)).val = a ⊗ₜ[k] x.val := rfl

lemma Admissible.extendScalars [TopologicalSpace G] {ρ : Representation k G V}
    (h : ρ.Admissible) : (ρ.extendScalars l).Admissible := by
  intro S hS
  have := h S hS
  exact (ρ.extendFixed l S).finiteDimensional

def Equiv.restrictToInvariants {ρ : Representation k G V} {σ : Representation k G W}
    (e : ρ.Equiv σ) : ρ.invariants ≃ₗ[k] σ.invariants :=
  e.toLinearEquiv.ofSubmodules _ _ (by
    have he (g) (y) : e (ρ g y) = σ g (e y) :=
      DFunLike.congr_fun (e.isIntertwining' g) y
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩ g
      change σ g (e y) = _
      rw [← he,hy g]; rfl
    · obtain ⟨y,rfl⟩ := e.toLinearEquiv.surjective x
      intro hx
      exact ⟨y,fun g => e.toLinearEquiv.injective ((he g y).trans (hx g)),rfl⟩)

variable [FiniteDimensional k V]

theorem extendHom_valid (V W : Type*) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] :
    IsBaseChange l (LinearMap.baseChangeHom k l V W) := by
  have hv := TensorProduct.isBaseChange k V l
  have hw := TensorProduct.isBaseChange k W l
  convert hv.linearMapLeftRight hw using 1
  apply LinearMap.ext
  intro f
  apply hv.algHom_ext'
  rw [IsBaseChange.linearMapLeftRightHom_comp]
  exact LinearMap.ext fun _ => rfl

def extendHom :
    ((ρ.linHom σ).extendScalars l).Equiv ((ρ.extendScalars l).linHom (σ.extendScalars l)) :=
  let e := (extendHom_valid (k := k) l V W).equiv
  Representation.Equiv.mk e (by
    intro g
    apply LinearMap.ext
    intro z
    change e ((ρ.linHom σ).extendScalars l g z) =
      (ρ.extendScalars l).linHom (σ.extendScalars l) g (e z)
    induction z using TensorProduct.inductionOn with
    | add _ _ ih jh => simp only [map_add,ih,jh]
    | tmul a f =>
      rw [extendScalars_tmul]
      unfold e
      rw [IsBaseChange.equiv_tmul,IsBaseChange.equiv_tmul,map_smul]
      congr 1
      ext v
      rfl)

lemma extendHom_tmul (a : l) (f : V →ₗ[k] W) :
    ρ.extendHom l σ (a ⊗ₜ[k] f) = a • f.baseChange l :=
  (extendHom_valid (k := k) l V W).equiv_tmul a f

def extendIntertwining :
    l ⊗[k] ρ.IntertwiningMap σ ≃ₗ[l] (ρ.extendScalars l).IntertwiningMap (σ.extendScalars l) :=
  ((invariantsEquivIntertwiningMap ρ σ).symm.baseChange k l _ _) ≪≫ₗ
    (ρ.linHom σ).extendInvariants l ≪≫ₗ
    (ρ.extendHom l σ).restrictToInvariants ≪≫ₗ
    invariantsEquivIntertwiningMap _ _

lemma extendIntertwining_tmul (a : l) (f : ρ.IntertwiningMap σ) :
    (ρ.extendIntertwining l σ (a ⊗ₜ[k] f)).toLinearMap = a • f.toLinearMap.baseChange l :=
  ρ.extendHom_tmul l σ a f.toLinearMap

end OAI.NumberTheory.Langlands.Representation

namespace OAI.NumberTheory.Langlands.FRep

open Langlands

variable {k : Type} [Field k] (l : Type) [Field l] [Algebra k l]
  {G V : Type*} [Group G] [AddCommGroup V] [Module k V]
  (τ : FRep k G) (ρ : Representation k G V)

lemma multIn_extendScalars :
    (τ.baseChange l).multIn (ρ.extendScalars l) = τ.multIn ρ :=
  (τ.ρ.extendIntertwining l ρ).symm.finrank_eq.trans (by
    rw [Module.finrank_baseChange]; rfl)

end OAI.NumberTheory.Langlands.FRep
