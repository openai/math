module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.WC
public import Mathlib.RingTheory.Smooth.Basic
import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.JetProjective
import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.Fiberwise
import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.Interpolation
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Smooth.Flat

/-!
# Base change injectivity for dagger functions via Taylor coefficients
-/

public section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.DaggerRing

open Function TensorProduct
open Algebra.TensorProduct (includeRight)

variable {R A : Type} [CommRing R] [IsNoetherianRing R]
    [CommRing A] [Algebra R A] [Algebra.Smooth R A] (ε : A →ₐ[R] R)
    (domain : ∀ (k : Type) [Field k] [Algebra R k], IsDomain (k ⊗[R] A))
    {p : ℕ}

include domain

private lemma regular {x : A} (hx : ε x = 1)
    (n : ℕ) (y : ModPower p A n) (h : x • y = 0) : y = 0 := by
  let f := LinearMap.mul R A x
  have inj (k : Type) [Field k] [Algebra R k] : Injective (f.baseChange k) := by
    have := domain k
    have ne : (1 : k) ⊗ₜ[R] x ≠ 0 := by
      let a := Algebra.TensorProduct.lift (AlgHom.id R k) ((Algebra.ofId R k).comp ε)
        (fun _ _ => .all ..)
      intro h
      simpa [a,hx] using congrArg a h
    have app (z) : f.baseChange k z = (1 : k) ⊗ₜ[R] x * z := by
      induction z using TensorProduct.inductionOn with
      | add _ _ hi hj => rw [map_add,mul_add,hi,hj]
      | tmul => simp [f]
    exact fun _ _ e => mul_left_cancel₀ ne (by rwa [← app,← app])

  obtain ⟨z,rfl⟩ := ModPower.mk_surjective p n y
  rw [Algebra.smul_def, ModPower.algebraMap_eq, ← map_mul] at h
  let S := ModPower p R n
  have tz : (1 : S) ⊗ₜ[R] z = 0 := by
    apply OAI.AlgebraicGeometry.FunctionFieldBSD.Fiberwise.injective_lTensor f inj
    rw [map_zero,LinearMap.lTensor_tmul]
    let i : A →ₐ[R] S ⊗[R] A := includeRight
    let j := ModPower.factor p i.toRingHom (ModPower.nil_of_hom (algebraMap S _))
    change j (ModPower.mk p n (x * z)) = 0
    rw [h,map_zero]
  let g : S →ₐ[R] ModPower p A n :=
    { ModPower.map p n (algebraMap R A) with commutes' := fun _ => rfl }
  let q := Algebra.TensorProduct.lift g (Ideal.Quotient.mkₐ R _) (fun _ _ => .all ..)
  simpa [q, ModPower.mk] using congrArg q tz

lemma jet_ext (x : DaggerRing p A)
    (h : ∀ m : ℕ, map p (Ideal.Quotient.mk (RingHom.ker ε ^ m)) x = 0) : x = 0 := by
  have := Algebra.FiniteType.isNoetherianRing R A
  apply Weak.ext
  intro n
  rw [map_zero]
  obtain ⟨a,e⟩ := ModPower.mk_surjective p n (Weak.reduce p ⊥ n x)
  rw [← e]
  have mem (m : ℕ) : ModPower.mk p n a ∈ RingHom.ker ε ^ m •
      (⊤ : Submodule A (ModPower p A n)) := by
    have zero := congrArg (Weak.reduce p _ n) (h m)
    rw [map,Weak.reduce_map,← e,ModPower.map_mk,map_zero,ModPower.mk_eq_zero] at zero
    obtain ⟨b,hb⟩ := zero
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective b
    let a' := a - p^n * b
    have ha : a' ∈ RingHom.ker ε ^ m := Ideal.Quotient.eq.mp (by
      rw [hb,map_mul,map_pow,map_natCast])
    have eq : ModPower.mk p n a = a' • (1 : ModPower p A n) := by
      rw [Algebra.smul_def,mul_one,ModPower.algebraMap_eq]
      simp [a',ModPower.pow_eq_zero]
    rw [eq]
    exact Submodule.smul_mem_smul ha trivial
  obtain ⟨⟨r,hr⟩,e⟩ := ((RingHom.ker ε).mem_iInf_smul_pow_eq_bot_iff _).mp
    ((Submodule.mem_iInf _).mpr mem)
  apply regular ε domain (x := 1-r) (by simp [RingHom.mem_ker.mp hr])
  rw [sub_smul, one_smul, sub_eq_zero.mpr e.symm]

variable {S : Type} [CommRing S] [Algebra R S]
  (hR : WC p R) (hS : WC p S) (inj : Injective (algebraMap R S))

include hR hS inj
omit [IsNoetherianRing R] domain in
private lemma proj {B : Type} [CommRing B] [Algebra R B]
    [Module.Projective R B] [Module.Finite R B] :
    Injective (map p (includeRight : B →ₐ[R] S ⊗[R] B).toRingHom) := by
  intro x y e
  obtain ⟨x,rfl⟩ := (hR.of_projective B).unit_bijective.2 x
  obtain ⟨y,rfl⟩ := (hR.of_projective B).unit_bijective.2 y
  rw [map_unit,map_unit] at e
  have eq := Algebra.TensorProduct.includeRight_injective inj
    ((hS.of_projective _).unit_bijective.1 e)
  rw [eq]

include ε in
lemma injective_map_includeRight :
    Injective (map p (includeRight : A →ₐ[R] S ⊗[R] A).toRingHom) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  apply jet_ext ε domain
  intro n
  let q := Ideal.Quotient.mkₐ R (RingHom.ker ε ^ n)
  have := OAI.AlgebraicGeometry.FunctionFieldBSD.jet_finite ε n
  have := OAI.AlgebraicGeometry.FunctionFieldBSD.jet_projective ε n
  apply proj hR hS inj
  let q' := Algebra.TensorProduct.map (AlgHom.id R S) q
  have nat : q'.toRingHom.comp includeRight.toRingHom =
      includeRight.toRingHom.comp (Ideal.Quotient.mk (RingHom.ker ε ^ n)) := by
    ext a
    simp [q',q]
  rw [← RingHom.comp_apply,← map_comp,← nat,map_comp,RingHom.comp_apply,hx,map_zero,map_zero]

end OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.DaggerRing
