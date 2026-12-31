module

public import Mathlib.RingTheory.Unramified.Locus
public import Mathlib.RingTheory.RingHom.Unramified
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.RingTheory.LocalRing.Module

/-!
# Secants and unramified points via tangent detection
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Sight

open TensorProduct KaehlerDifferential

set_option autoImplicit false

variable {K A R ι : Type} [Field K] [CommRing A] [CommRing R]

abbrev κ (p : PrimeSpectrum A) := p.asIdeal.ResidueField
abbrev Tangent (R : Type) [CommRing R] [Algebra R A] (p : PrimeSpectrum A) :=
  Derivation R A (κ p)

lemma unram_at [Algebra R A] [Algebra.EssFiniteType R A]
    {p : PrimeSpectrum A} (h : Subsingleton (Tangent R p)) :
    Algebra.IsUnramifiedAt R p.asIdeal := by
  have t := (LinearMap.liftBaseChangeEquiv (κ p)).subsingleton_congr.mp
    ((linearMapEquivDerivation R A).subsingleton_congr.mpr h)
  change p ∈ Algebra.unramifiedLocus R A
  rw [Algebra.unramifiedLocus_eq_compl_support,Set.mem_compl_iff,
    Module.mem_support_iff_nontrivial_residueField_tensorProduct]
  intro hh
  exact (not_nontrivial_iff_subsingleton.mpr t) inferInstance

variable [Algebra K A]

def Detect (K : Type) [Field K] [Algebra K A]
    (p : PrimeSpectrum A) (s : ι → A) : Prop :=
  ∀ δ : Tangent K p, (∀ i, δ (s i) = 0) → δ = 0

open MvPolynomial

section

variable [Algebra R A]

lemma Detect.rigid [Algebra K R] [IsScalarTower K R A]
    {p : PrimeSpectrum A} (t : ι → R)
    (h : Detect K p (fun i => algebraMap R A (t i))) :
    Subsingleton (Tangent R p) := by
  rw [subsingleton_iff_forall_eq 0]
  intro δ
  have e := h (δ.restrictScalars K) (fun _ => δ.map_algebraMap _)
  have u := DFunLike.congr_fun e
  exact Derivation.ext u

lemma rigid [Algebra.FormallyUnramified R A]
    {p : PrimeSpectrum A} (δ : Tangent K p)
    (h : ∀ r : R, δ (algebraMap R A r) = 0) : δ = 0 := by
  let d : Tangent R p := {
    toFun := δ
    map_add' := map_add δ
    map_smul' := fun r x => by
      change _ = r • δ x
      rw [Algebra.smul_def, δ.leibniz, h, smul_zero, add_zero, algebraMap_smul]
    map_one_eq_zero' := δ.map_one_eq_zero
    leibniz' := δ.leibniz
  }
  have : Subsingleton (Tangent R p) :=
    (linearMapEquivDerivation R A).subsingleton_congr.mp inferInstance
  have u := DFunLike.congr_fun (Subsingleton.elim d 0)
  exact Derivation.ext u

end

lemma Detect.away [Algebra K R] [Algebra.FiniteType K A]
    {p : PrimeSpectrum A} (t : ι → R) (φ : R →ₐ[K] A)
    (h : Detect K p (fun i => φ (t i))) :
    ∃ a ∉ p.asIdeal,
      ((algebraMap A (Localization.Away a)).comp φ.toRingHom).FormallyUnramified := by
  let := φ.toRingHom.toAlgebra
  have : IsScalarTower K R A := .of_algebraMap_eq fun r => (φ.commutes r).symm
  have := Algebra.FiniteType.of_restrictScalars_finiteType K R A
  have := unram_at (Detect.rigid t h)
  obtain ⟨a,h₁,h₂⟩ := Algebra.exists_formallyUnramified_of_isUnramifiedAt (R := R) p.asIdeal
  refine ⟨a,h₁,?_⟩
  have s := RingHom.formallyUnramified_algebraMap.mpr h₂
  rw [IsScalarTower.algebraMap_eq R A] at s
  exact s

lemma detects_X (p : PrimeSpectrum A) (φ : MvPolynomial ι K →ₐ[K] A)
    (h : φ.toRingHom.FormallyUnramified) :
    Detect K p (fun i => φ (X i)) := by
  let := φ.toRingHom.toAlgebra
  have : Algebra.FormallyUnramified (MvPolynomial ι K) A := h
  intro δ hδ
  apply rigid (R := MvPolynomial ι K)
  intro r
  change δ (φ r) = 0
  induction r using MvPolynomial.induction_on with
  | C x =>
    rw [show C x = algebraMap _ _ x from rfl, φ.commutes, δ.map_algebraMap]
  | add _ _ u v => rw [map_add,map_add,u,v,zero_add]
  | mul_X _ _ u => rw [map_mul,δ.leibniz,u,hδ,smul_zero,smul_zero,zero_add]

lemma detects_of_mono (p : PrimeSpectrum A) (s : ι → A)
    (h : ∀ ⦃B : Type⦄ [CommRing B] (f g : A →+* B),
      f.comp (algebraMap K A) = g.comp (algebraMap K A) →
      (∀ i, f (s i) = g (s i)) → f = g) :
    Detect K p s := by
  let φ : MvPolynomial ι K →ₐ[K] A := aeval s
  let := φ.toRingHom.toAlgebra
  have e (i) : φ (X i) = s i := aeval_X _ _
  rw [← show (fun i => φ (X i)) = s from funext e]
  apply detects_X
  change Algebra.FormallyUnramified (MvPolynomial ι K) A
  rw [Algebra.FormallyUnramified.iff_comp_injective]
  intro B _ _ _ _ f g _
  have r (a) : f (φ a) = g (φ a) := (f.commutes a).trans (g.commutes a).symm
  suffices f.toRingHom = g.toRingHom by
    have := DFunLike.congr_fun this
    exact AlgHom.ext this
  exact h _ _ (RingHom.ext fun x => by
    change f _ = g _
    rw [← φ.commutes]
    exact r _)
    (fun i => by rw [← e]; exact r _)

/-! ## Pick sections, avoiding finitely many proper subspaces at each step. -/

open Filter

variable {V : Type} [AddCommGroup V] [Module K V]

variable (K V) in
def pick : Filter V :=
  generate {s | ∃ M : Submodule K V, M ≠ ⊤ ∧ s = (M : Set V)ᶜ}

instance [Infinite K] : (pick K V).NeBot := by
  refine generate_neBot_iff.mpr fun t h fin => ?_
  choose M hM e using fun i : t => h i.property
  have := fin.to_subtype
  obtain ⟨x,hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top M hM
  exact ⟨x, Set.mem_sInter.mpr (fun s hs => (e ⟨s,hs⟩).symm.subset (hx _))⟩

lemma pick_nonzero {W : Type} [AddCommGroup W] [Module K W]
    (f : V →ₗ[K] W) (h : ∃ v, f v ≠ 0) :
    ∀ᶠ v in pick K V, f v ≠ 0 := by
  refine GenerateSets.basic ⟨LinearMap.ker f,fun e => ?_,rfl⟩
  obtain ⟨v,hv⟩ := h
  exact hv (show v ∈ LinearMap.ker f from e.symm.le trivial)

variable (K V) in
def run : ∀ n : ℕ, Filter (Fin n → V)
  | 0 => ⊤
  | n+1 => (pick K V).bind fun v => (run n).map (Fin.cons v)

lemma run_succ {n : ℕ} {P : (Fin (n+1) → V) → Prop} :
    (∀ᶠ s in run K V (n+1), P s) ↔
      ∀ᶠ v in pick K V, ∀ᶠ t in run K V n, P (Fin.cons v t) := by
  rw [run]; rfl

instance [Infinite K] (n : ℕ) : (run K V n).NeBot := by
  induction n with
  | zero => rw [run]; infer_instance
  | succ n ih =>
    apply Filter.neBot_iff.mpr
    intro e
    have h : ∀ᶠ _ in run K V (n+1), False := by rw [e]; simp
    obtain ⟨v,hv⟩ := (run_succ.mp h).exists
    exact hv.exists.choose_spec


variable {p : PrimeSpectrum A} (f : V →ₗ[K] A) (hf : Detect K p f)
include hf

def Pass (K : Type) [Field K] [Algebra K A]
    (p : PrimeSpectrum A) (z : Set A) : Prop :=
  ∀ δ : Tangent K p, (∀ x ∈ z, δ x = 0) → δ = 0

lemma exchange (z : Set A) (a : A) (h : Pass K p (insert a z)) :
    ∀ᶠ v in pick K V, Pass K p (insert (f v) z) := by
  by_cases hz : Pass K p z
  · exact Eventually.of_forall (fun _ δ g => hz _ (fun _ t => g _ (.inr t)))
  unfold Pass at hz
  push Not at hz
  obtain ⟨δ,g,u⟩ := hz
  apply (pick_nonzero (δ.toLinearMap.comp f)
    (not_forall.mp (fun b => u (hf δ b)))).mono
  intro v hv d gd
  apply h
  refine Set.forall_mem_insert.mpr ⟨?_,fun _ t => gd _ (.inr t)⟩
  have e : (d a) • δ - (δ a) • d = 0 := by
    apply h
    intro x hx
    change d a * δ x - δ a * d x = 0
    rcases hx with eq|t
    · rw [eq,mul_comm,sub_self]
    rw [g x t,gd x (.inr t)]; simp
  have r := DFunLike.congr_fun (sub_eq_zero.mp e) (f v)
  change d a * δ (f v) = δ a * d (f v) at r
  rw [gd _ (.inl rfl), mul_zero] at r
  exact (mul_eq_zero.mp r).resolve_right hv

omit hf [CommRing A] [Algebra K A] in
lemma head {n : ℕ} (t : Fin (n+1) → A) :
    Set.range t = insert (t 0) (Set.range fun i => t (Fin.succ i)) := by
  ext x
  simp [Fin.exists_fin_succ,eq_comm]

lemma pass_run {n : ℕ} (z : Set A) (t : Fin n → A)
    (h : Pass K p (Set.range t ∪ z)) :
    ∀ᶠ s in run K V n, Pass K p (Set.range (fun i => f (s i)) ∪ z) := by
  induction n generalizing z with
  | zero =>
    exact Eventually.of_forall fun _ => by simpa using h
  | succ n ih =>
    rw [head,Set.insert_union] at h
    refine run_succ.mpr ((exchange f hf _ _ h).mono ?_)
    intro v hv
    rw [← Set.union_insert] at hv
    refine (ih _ _ hv).mono (fun s hs => ?_)
    rw [head,Set.insert_union,← Set.union_insert]
    simpa using hs

lemma detect_run {n : ℕ} (t : Fin n → A) (h : Detect K p t) :
    ∀ᶠ s in run K V n, Detect K p (fun i => f (s i)) := by
  have hz : Pass K p (Set.range t ∪ ∅) := by simpa [Pass,Detect] using h
  simpa [Pass,Detect] using pass_run f hf ∅ t hz

end OAI.NumberTheory.Langlands.BlochKato.Sight
