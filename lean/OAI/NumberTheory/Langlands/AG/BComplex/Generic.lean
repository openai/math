module

public import OAI.NumberTheory.Langlands.AG.BComplex.Split
public import Mathlib.RingTheory.Localization.Free
import OAI.NumberTheory.Langlands.AG.BComplex.Cone
import OAI.NumberTheory.Langlands.FiniteProjective.AlgebraBasic
import OAI.NumberTheory.Langlands.IsBCExact
import OAI.NumberTheory.Langlands.IsBCBasis

/-! # Generic splitting -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.AG.BComplex

variable {R S : Type} [CommRing R] [CommRing S] {σ : R →+* S}
variable {P : BComplex R} {Q : BComplex S}
open scoped TensorProduct nonZeroDivisors

def FreeAt (M : Type) [AddCommGroup M] [Module R M] (r : R) :=
  ∀ {S : Type} [CommRing S] {σ : R →+* S} {N : Type} [AddCommGroup N] [Module S N]
    {i : M →ₛₗ[σ] N}, IsUnit (σ r) → IsBC i → Module.Free S N

lemma free_at [IsDomain R] (M : Type) [AddCommGroup M] [Module R M]
    [Module.FinitePresentation R M] :
    ∃ r : R, r ≠ 0 ∧ FreeAt M r := by
  obtain ⟨r,h,b,_⟩ := Module.FinitePresentation.exists_free_localizedModule_powers R⁰
    (LocalizedModule.mkLinearMap R⁰ M) (FractionRing R)
  refine ⟨r,nonZeroDivisors.ne_zero h,?_⟩
  intro S _ σ N _ _ i u a
  let B := Localization (Submonoid.powers r)
  let j := toSL B (LocalizedModule.mkLinearMap (Submonoid.powers r) M)
  have e : IsBC j := isBC_toSL_iff.mpr (IsLocalizedModule.isBaseChange (.powers r) _ _)
  let τ : B →+* S := IsLocalization.Away.lift r u
  have : RingHomCompTriple (algebraMap R B) τ σ :=
    ⟨RingHom.ext (IsLocalization.Away.lift_eq r u)⟩
  obtain ⟨g,c⟩ := e.exists_liftₛₗ τ i
  have v : IsBC g := e.of_comp (ρ := σ) ((show g.comp j = i from LinearMap.ext c).symm ▸ a)
  exact .of_basis (v.basis (Module.Free.chooseBasis B _))

abbrev cokd (P : BComplex R) := P.M ⧸ LinearMap.range P.d

def projd (P : BComplex R) : P.M →ₗ[R] P.cokd := Submodule.mkQ _

lemma exact_projd (P : BComplex R) : Function.Exact P.d P.projd :=
  fun _ => Submodule.Quotient.mk_eq_zero _

lemma fp_cokd (p : P.IsPerf) : Module.FinitePresentation R P.cokd := by
  have := p.projective
  have := p.finite
  have : Module.FinitePresentation R P.M := Module.finitePresentation_of_projective _ _
  apply Module.finitePresentation_of_surjective _ (Submodule.mkQ_surjective _)
  rw [Submodule.ker_mkQ]
  simp

lemma bc_cokd {i : Map σ P Q} (h : IsBC i.m) :
    ∃ j : P.cokd →ₛₗ[σ] Q.cokd, IsBC j := by
  let j := (LinearMap.range P.d).liftQ (Q.projd.comp i.m) (by
    rintro _ ⟨x,rfl⟩
    exact (Q.exact_projd _).mpr ⟨_,i.d_m x⟩)
  exact ⟨j,h.of_right_exact h P.exact_projd (Submodule.mkQ_surjective _)
    Q.exact_projd (Submodule.mkQ_surjective _) (fun x => (i.d_m x).symm) fun _ => rfl⟩

lemma split_of_cokd (p : P.IsPerf) [Module.Projective R P.cokd] : P.Split := by
  obtain ⟨g,e⟩ := Module.projective_lifting_property P.projd LinearMap.id
    (Submodule.mkQ_surjective _)
  obtain ⟨s,c⟩ := lift_semilinear p.projective P.d (LinearMap.id - g.comp P.projd) (by
    intro x
    apply (P.exact_projd _).mp
    change P.projd (x - _) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr (LinearMap.congr_fun e _).symm)
  exact ⟨s,fun x => by simp [c,(P.exact_projd _).mpr (Set.mem_range_self x)]⟩

lemma generic_split [IsDomain R] (p : P.IsPerf) :
    ∃ r : R, r ≠ 0 ∧
      ∀ {S : Type} [CommRing S] {σ : R →+* S} {Q : BComplex S} {f : Map σ P Q},
        IsUnit (σ r) → f.IsCart → Q.Split := by
  have := fp_cokd p
  obtain ⟨r,h,u⟩ := free_at (R := R) P.cokd
  refine ⟨r,h,?_⟩
  rintro S _ σ Q f a ⟨_,_,_,b,e,_⟩
  obtain ⟨_,v⟩ := bc_cokd b
  have := u a v
  exact (split_of_cokd (p.baseChange b)).transport e

lemma generic_free [IsDomain R] (p : P.IsPerf) (h : P.Split) :
    ∃ r : R, r ≠ 0 ∧ ∀ n, FreeAt (P.H n) r := by
  have H (n) : ∃ r : R, r ≠ 0 ∧ FreeAt (P.H n) r := by
    obtain ⟨_,_⟩ := h.finite_projective p n
    have := Module.finitePresentation_of_projective R (P.H n)
    exact free_at _
  choose r b e using H
  refine ⟨_, Finset.prod_ne_zero_iff.mpr (fun n (_ : n ∈ P.grades) => b n),?_⟩
  intro n S _ σ N _ _ i a v
  by_cases m : n ∈ P.grades
  · exact e n (isUnit_of_dvd_unit (map_dvd σ (Finset.dvd_prod_of_mem _ m)) a) v
  have z := vanishes (p_of_notMem m)
  have : Subsingleton (P.H n) := ⟨fun x y => (z x).trans (z y).symm⟩
  exact .of_basis (v.basis (Module.Free.chooseBasis R _))

end OAI.NumberTheory.Langlands.AG.BComplex
