module

public import Mathlib.RepresentationTheory.Equiv
public import Mathlib.RepresentationTheory.Semisimple
public import Mathlib.LinearAlgebra.Trace

/-!
# Character criterion for semisimple modules (characteristic zero)

The algebra need not be finite-dimensional. We include the version
for representations of arbitrary monoids.

Recall the short density argument for finite-dimensional semisimple
modules. Suppose M and N have the same action trace on each element
of A, but there is no nonzero map from M to N (thus also none in the
other direction, by semisimplicity). Then the first projector on
M × N commutes with all endomorphisms. By Jacobson density it's given
by some element of A; by trace equality M has dimension zero.

Thus if M or N is nonzero there is a nonzero map. Peel its image off
of both modules and apply induction. Compare [Character](Representation/Character.lean),
which peels for finite groups.
-/

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace IsSemisimpleModule
open _root_.IsSemisimpleModule

open Module

variable {A M N : Type*} [Ring A]
  [AddCommGroup M] [Module A M]
  [AddCommGroup N] [Module A N]

private theorem orthogonal_symm [IsSemisimpleModule A M] [IsSemisimpleModule A N]
    (h : ∀ f : M →ₗ[A] N, f = 0) (g : N →ₗ[A] M) : g = 0 := by
  obtain ⟨l, hl⟩ := lifting_property g.rangeRestrict g.surjective_rangeRestrict LinearMap.id
  obtain ⟨p, hp⟩ := extension_property _ (LinearMap.range g).subtype_injective l
  rw [← hp, h p] at hl
  refine LinearMap.ext fun n => ?_
  have := DFunLike.congr_fun hl.symm (g.rangeRestrict n)
  simpa using congrArg Subtype.val this

private def first [IsSemisimpleModule A M] [IsSemisimpleModule A N]
    (h : ∀ f : M →ₗ[A] N, f = 0) :
    End (End A (M × N)) (M × N) where
  toFun x := (x.1, 0)
  map_add' _ _ := by simp
  map_smul' f x := by
    change ((f x).1, 0) = f (x.1, 0)
    have h₁ : (f (x.1, 0)).2 = 0 :=
      DFunLike.congr_fun (h (LinearMap.snd .. ∘ₗ f ∘ₗ LinearMap.inl ..)) _
    have h₂ : (f (0, x.2)).1 = 0 :=
      DFunLike.congr_fun
        (orthogonal_symm h (LinearMap.fst .. ∘ₗ f ∘ₗ LinearMap.inr ..)) _
    rw [show f x = f (x.1, 0) + f (0, x.2) by rw [← map_add]; simp]
    apply Prod.ext
    · simp [h₂]
    · exact h₁.symm

variable {k : Type*} [Field k] [Algebra k A]
  [Module k M] [IsScalarTower k A M]
  [Module k N] [IsScalarTower k A N]

private def tr (k M : Type*) [Field k] [Algebra k A] [AddCommGroup M]
    [Module A M] [Module k M] [IsScalarTower k A M] (a : A) : k :=
  LinearMap.trace k M (Algebra.lsmul k k M a)

private theorem tr_congr (e : M ≃ₗ[A] N) (a : A) : tr k M a = tr k N a := by
  unfold tr
  rw [← LinearMap.trace_conj' _ (e.restrictScalars k)]
  congr 1
  refine LinearMap.ext fun n => ?_
  change e (a • e.symm n) = a • n
  rw [map_smul, e.apply_symm_apply]

variable [FiniteDimensional k M] [FiniteDimensional k N]

private theorem tr_prod (a : A) : tr k (M × N) a = tr k M a + tr k N a :=
  LinearMap.trace_prodMap' (Algebra.lsmul k k M a) (Algebra.lsmul k k N a)

variable [IsSemisimpleModule A M] [IsSemisimpleModule A N] [CharZero k]

private theorem hom [Nontrivial M] (h : ∀ a : A, tr k M a = tr k N a) :
    ∃ f : M →ₗ[A] N, f ≠ 0 := by
  by_contra! hh
  have := Module.Finite.of_restrictScalars_finite k (End A (M × N)) (M × N)
  have : IsSemisimpleModule A (M × N) := by
    -- as in Mathlib.RingTheory.SimpleModule.Basic for binary product of rings
    rw [← Submodule.topEquiv.isSemisimpleModule_iff, ← LinearMap.sup_range_inl_inr]
    exact .sup (.range _) (.range _)
  obtain ⟨a, ha⟩ := Module.Finite.toModuleEnd_moduleEnd_surjective (first hh)
  have haa (x : M × N) : a • x = (x.1, 0) := DFunLike.congr_fun ha x
  have em : Algebra.lsmul k k M a = 1 :=
    LinearMap.ext fun x => congrArg Prod.fst (haa (x, 0))
  have en : Algebra.lsmul k k N a = 0 :=
    LinearMap.ext fun y => congrArg Prod.snd (haa (0, y))
  have := h a
  rw [tr, tr, em, en, map_zero, LinearMap.trace_one, Nat.cast_eq_zero] at this
  exact (finrank_pos (R := k) (M := M)).ne' this

/-- Brauer–Nesbitt in characteristic zero for semisimple modules, via traces. -/
public theorem equiv_of_trace_eq (h : ∀ a : A,
    LinearMap.trace k M (Algebra.lsmul k k M a) =
      LinearMap.trace k N (Algebra.lsmul k k N a)) :
    Nonempty (M ≃ₗ[A] N) := by
  change ∀ a : A, tr k M a = tr k N a at h
  induction d : finrank k M using Nat.strong_induction_on generalizing M N with
  | h r ih =>
    rcases subsingleton_or_nontrivial M with _|_
    · rcases subsingleton_or_nontrivial N with _|_
      · exact ⟨.ofSubsingleton ..⟩
      obtain ⟨g, hg⟩ := hom fun a => (h a).symm
      exact (hg (Subsingleton.elim ..)).elim
    obtain ⟨f, hf⟩ := hom h
    obtain ⟨P, hP⟩ := exists_isCompl (LinearMap.ker f)
    obtain ⟨Q, hQ⟩ := exists_isCompl (LinearMap.range f)
    let e := (Submodule.quotientEquivOfIsCompl _ _ hP).symm.trans f.quotKerEquivRange
    let em := Submodule.prodEquivOfIsCompl _ _ hP
    let en := Submodule.prodEquivOfIsCompl _ _ hQ.symm
    have (S : Submodule A M) : FiniteDimensional k S :=
      inferInstanceAs (FiniteDimensional k (S.restrictScalars k))
    have (S : Submodule A N) : FiniteDimensional k S :=
      inferInstanceAs (FiniteDimensional k (S.restrictScalars k))
    have h' (a : A) : tr k (LinearMap.ker f) a = tr k Q a := by
      have := h a
      rw [← tr_congr em, ← tr_congr en, tr_prod, tr_prod, tr_congr e] at this
      exact add_right_cancel this
    have lt : finrank k (LinearMap.ker f) < r := by
      rw [← d]
      exact Submodule.finrank_lt (s := (LinearMap.ker f).restrictScalars k) (by
        simpa [LinearMap.ker_eq_top] using hf)
    obtain ⟨g⟩ := ih _ lt h' rfl
    exact ⟨em.symm ≪≫ₗ g.prodCongr e ≪≫ₗ en⟩

end IsSemisimpleModule

namespace Representation
open _root_.Representation

open scoped MonoidAlgebra

variable {k G M N : Type*} [Field k] [Monoid G]
  [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]

private theorem trace_asModule (ρ : Representation k G M) (g : G) :
    LinearMap.trace k _ (Algebra.lsmul k k ρ.asModule (MonoidAlgebra.of k G g)) =
      LinearMap.trace k M (ρ g) := by
  rw [← LinearMap.trace_conj' (ρ g) ρ.asModuleEquiv.symm]
  congr 1
  refine LinearMap.ext fun m => ?_
  change MonoidAlgebra.of k G g • m = ρ.asModuleEquiv.symm (ρ g (ρ.asModuleEquiv m))
  rw [asModuleEquiv_symm_map_rho, LinearEquiv.symm_apply_apply]

/-- Semisimple representations are determined by traces, in characteristic zero. -/
public theorem equiv_of_trace_eq [CharZero k] [FiniteDimensional k M] [FiniteDimensional k N]
    {ρ : Representation k G M} {σ : Representation k G N}
    [IsSemisimpleRepresentation ρ] [IsSemisimpleRepresentation σ]
    (h : ∀ g, LinearMap.trace k M (ρ g) = LinearMap.trace k N (σ g)) :
    Nonempty (ρ.Equiv σ) := by
  have := (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mp inferInstance
  have := (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule σ).mp inferInstance
  have hs (a : k[G]) :
      LinearMap.trace k _ (Algebra.lsmul k k ρ.asModule a) =
      LinearMap.trace k _ (Algebra.lsmul k k σ.asModule a) := by
    induction a using MonoidAlgebra.induction_on with
    | of g => rw [trace_asModule, trace_asModule, h]
    | add _ _ hx hy => simp only [map_add, hx, hy]
    | smul _ _ hx => simp only [map_smul, hx]
  obtain ⟨e⟩ := IsSemisimpleModule.equiv_of_trace_eq hs
  refine ⟨.mk (ρ.asModuleEquiv.symm ≪≫ₗ e.restrictScalars k ≪≫ₗ σ.asModuleEquiv) ?_⟩
  intro g
  refine LinearMap.ext fun m => ?_
  apply σ.asModuleEquiv.symm.injective
  change σ.asModuleEquiv.symm (σ.asModuleEquiv (e (ρ.asModuleEquiv.symm (ρ g m)))) =
    σ.asModuleEquiv.symm (σ g (σ.asModuleEquiv (e (ρ.asModuleEquiv.symm m))))
  rw [asModuleEquiv_symm_map_rho, asModuleEquiv_symm_map_rho, map_smul,
    LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

end Representation

end OAI.NumberTheory.BirchSwinnertonDyer
