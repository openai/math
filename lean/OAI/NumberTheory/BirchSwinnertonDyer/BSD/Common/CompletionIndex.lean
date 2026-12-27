module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CompletionExact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ALog
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Finite generation and index formulas for completion
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open Function

variable (p : Nat.Primes) {A B : Type*} [AddCommGroup A] [AddCommGroup B]

theorem boundedPTorsion_of_fg (A : Type*) [AddCommGroup A] [Module.Finite ℤ A] :
    BoundedPTorsion p A := by
  let f : ℕ →o Submodule ℤ A :=
    ⟨fun n => (ntors A (p.val ^ n)).toIntSubmodule, monotone_nat_of_le_succ (fun n x hx => by
      change p.val ^ n • x = 0 at hx
      change p.val ^ (n+1) • x = 0
      rw [pow_succ', mul_smul, hx, smul_zero])⟩
  obtain ⟨k,hk⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance f
  refine ⟨k,fun n x hx => ?_⟩
  change x ∈ f k
  rw [hk _ (le_max_left k n)]
  exact f.monotone (le_max_right k n) hx

namespace PadicCompletion

theorem of_surjective_of_finite [Finite A] :
    Surjective (of (A:=A) p) :=
  letI : TopologicalSpace A := ⊥
  letI : DiscreteTopology A := ⟨rfl⟩
  of_surjective_of_compact p

instance [Finite A] : Finite (PadicCompletion p A) :=
  Finite.of_surjective _ (of_surjective_of_finite p)

/-- Completion preserves the p-part of the order. -/
theorem alog_of_finite (A : Type*) [AddCommGroup A] [Finite A] :
    alog p (PadicCompletion p A) = alog p A := by
  let f := of (A:=A) p
  have e : Exact f.ker.subtype f := fun a =>
    ⟨fun h => ⟨⟨a,h⟩,rfl⟩, by rintro ⟨x,rfl⟩; exact x.2⟩
  suffices alog p f.ker = 0 by
    rw [alog_exact p e Subtype.val_injective (of_surjective_of_finite p), this, zero_add]
  apply padicValNat.eq_zero_of_not_dvd
  intro h
  obtain ⟨x,hx⟩ := exists_prime_addOrderOf_dvd_card' _ h
  have hx' : p.val ^ 1 • x = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [pow_one, hx])
  let t : ntors A (p.val ^ 1) := ⟨x.val, congrArg Subtype.val hx'⟩
  have ht : t = 0 := by
    apply (ntors_map_of_bijective p 1 (boundedPTorsion_of_fg p A)).1
    rw [map_zero]; exact Subtype.ext x.2
  have : x = 0 := Subtype.ext (by change t.val = _; rw [ht]; rfl)
  rw [this, addOrderOf_zero] at hx
  exact p.property.ne_one hx.symm

/-- Finite-index comparison, allowing a change of basis of the source. -/
theorem index_congr {M : Type*} [AddCommGroup M] [Module ℤ_[p] M]
    (f : A →+ B) (hf : Injective f) (hc : Finite (B ⧸ f.range))
    (e : M ≃ₗ[ℤ_[p]] PadicCompletion p A)
    (g : M →ₗ[ℤ_[p]] PadicCompletion p B)
    (h : ∀ x, g x = map p f (e x)) :
    Injective g ∧ Finite (PadicCompletion p B ⧸ g.range) ∧
      alog p (PadicCompletion p B ⧸ g.range) = alog p (B ⧸ f.range) := by
  let q := QuotientAddGroup.mk' f.range
  have hx : Exact f q := fun _ => QuotientAddGroup.eq_zero_iff _
  have hq := QuotientAddGroup.mk'_surjective f.range
  have ht := boundedPTorsion_of_fg p (B ⧸ f.range)
  have he := map_exact p hx hq ht
  have hg : Exact g (map p q) := by
    rw [show (g : M → _) = map p f ∘ e from funext h]
    intro x
    rw [he x, Set.range_comp, e.surjective.range_eq, Set.image_univ]
  let E := hg.linearEquivOfSurjective (map_surjective p q hq)
  refine ⟨fun x y hxy => ?_, Finite.of_equiv _ E.symm.toEquiv,
    (alog_congr _ E.toEquiv).trans (alog_of_finite ..)⟩
  rw [h, h] at hxy
  exact e.injective (map_injective_of_boundedPTorsion p hx hf ht hxy)

variable (ι : Type*)

/-- ℤ_p factors are already complete. -/
theorem of_pi_padicInt_bijective :
    Bijective (of (A:=ι → ℤ_[p]) p) := by
  refine ⟨?_,of_surjective_of_compact p⟩
  rw [injective_iff_map_eq_zero]
  intro x hx
  ext i : 1
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  have : eval n (of p x) = 0 := by rw [hx,map_zero]
  obtain ⟨y,hy⟩ := (ModPow.mk_eq_zero ..).mp this
  rw [← hy]
  simp
  rw [← Nat.cast_pow, ZMod.natCast_self, zero_mul]

variable [Finite ι]

private def phi : (ι → ℤ_[p]) →ₗ[ℤ_[p]] PadicCompletion p (ι → ℤ) :=
  (Pi.basisFun ℤ_[p] ι).constr ℤ_[p] (fun i => of p (Pi.basisFun ℤ ι i))

private def intCast : (ι → ℤ) →+ (ι → ℤ_[p]) :=
  AddMonoidHom.mk' (fun x i => x i) (by intros; ext; simp)

private theorem cast_basis (i) :
    intCast p ι (Pi.basisFun ℤ ι i) = Pi.basisFun ℤ_[p] ι i := by
  classical
  ext j
  simp [intCast, Pi.single_apply]

private theorem phi_intCast (x : ι → ℤ) :
    phi p ι (intCast p ι x) = of p x := by
  have : ((phi p ι).restrictScalars ℤ).comp (intCast p ι).toIntLinearMap =
      (of p).toIntLinearMap := by
    refine (Pi.basisFun ℤ ι).ext fun i => ?_
    change phi p ι (intCast p ι _) = of p _
    rw [cast_basis, phi, Module.Basis.constr_basis]
  exact LinearMap.congr_fun this x

private theorem phi_bijective : Bijective (phi p ι) := by
  constructor
  · have h : (map p (intCast p ι)).comp (phi p ι) = ofₗ p := by
      refine (Pi.basisFun ℤ_[p] ι).ext fun i => ?_
      rw [← cast_basis, LinearMap.comp_apply, phi_intCast, map_of, ofₗ_apply]
    intro x y he
    apply (of_pi_padicInt_bijective p ι).1
    rw [← ofₗ_apply, ← ofₗ_apply, ← h, LinearMap.comp_apply, LinearMap.comp_apply, he]
  · intro x
    exact (isCompact_range (IsModuleTopology.continuous_of_linearMap (phi p ι))).isClosed.closure_subset
      (closure_mono (by rintro _ ⟨x,rfl⟩; exact ⟨_,phi_intCast p ι x⟩) (denseRange_of x))

/-- Completion of a finite free ℤ-module. -/
def piIntEquiv : (ι → ℤ_[p]) ≃ₗ[ℤ_[p]] PadicCompletion p (ι → ℤ) :=
  LinearEquiv.ofBijective (phi p ι) (phi_bijective p ι)

theorem piIntEquiv_cast (x : ι → ℤ) :
    piIntEquiv p ι (fun i => (x i : ℤ_[p])) = of p x :=
  phi_intCast p ι x

theorem piIntEquiv_single [DecidableEq ι] (i : ι) :
    piIntEquiv p ι (Pi.single i 1) = of p (Pi.single i 1) := by
  rw [← Pi.basisFun_apply, ← cast_basis]
  rw [← Pi.basisFun_apply]
  exact phi_intCast p ι _

variable {ι}

theorem index_piInt [DecidableEq ι] (f : (ι → ℤ) →+ A) (hf : Injective f)
    (hc : Finite (A ⧸ f.range))
    (g : (ι → ℤ_[p]) →ₗ[ℤ_[p]] PadicCompletion p A)
    (h : ∀ i, g (Pi.single i 1) = of p (f (Pi.single i 1))) :
    Injective g ∧ Finite (PadicCompletion p A ⧸ g.range) ∧
      alog p (PadicCompletion p A ⧸ g.range) = alog p (A ⧸ f.range) := by
  apply index_congr p f hf hc (piIntEquiv p ι)
  have : g = (map p f).comp (piIntEquiv p ι).toLinearMap :=
    (Pi.basisFun ℤ_[p] ι).ext (by simp [h, piIntEquiv_single])
  rw [this]; intros; rfl

instance [Module.Finite ℤ A] : Module.Finite ℤ_[p] (PadicCompletion p A) := by
  obtain ⟨n,f,hf⟩ := Module.Finite.exists_fin' ℤ A
  exact .of_surjective ((map p f.toAddMonoidHom).comp
    (piIntEquiv p (Fin n)).toLinearMap)
    ((map_surjective p f.toAddMonoidHom hf).comp (piIntEquiv p _).surjective)

end PadicCompletion

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
