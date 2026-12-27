module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Orientation.DualitySeed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Exact
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Category.ModuleCat.Injective

public section

/-!
# Poincaré duality
For oriented pure-dimensional stages:

* Over a field, Betti cohomology is dual to compactly supported
  cohomology. Perfect when finite-dimensional; likewise on
  complementary degrees (cf. `pairAt_pd`).
* In degree one, analogous result for any coefficients, in particular
  dualized against integral compact cohomology.

Both deduced from duality with injective target.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Orientation

open Sing Function

variable {X : Type} [TopologicalSpace X] {A : Stage X}
variable (o : A.Orientation) {n : ℕ}

section Field

variable (h : ∀ x, A.dim x = n) (K : Type) [Field K]

include o h

theorem duality :
    Bijective (o.pd K).flip := by
  have : Module.Injective K K := by
    constructor
    intro P Q _ _ _ _ f hi g
    obtain ⟨l,e⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
    exact ⟨g.comp l, fun x => congrArg g (DFunLike.congr_fun e x)⟩
  exact o.duality_injective h K K

theorem pd_injective : Injective (o.pd K) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  apply (Module.forall_dual_apply_eq_zero_iff K a).mp
  intro v
  obtain ⟨b,rfl⟩ := (o.duality h K).surjective v
  exact DFunLike.congr_fun ha b

theorem finite_compact_iff :
    Module.Finite K (CompactBetti X K) ↔ Module.Finite K (Betti X K) :=
  ⟨fun _ => FiniteDimensional.of_injective _ (o.duality h K).injective,
   fun _ => FiniteDimensional.of_injective _ (o.pd_injective h K)⟩

theorem pd_perfect [Module.Finite K (Betti X K)] : (o.pd K).IsPerfPair :=
  LinearMap.IsPerfPair.of_injective' (o.pd_injective h K) (o.duality h K).injective

theorem betti_le : (Betti X K).LE n := by
  intro i hi b hb
  apply (o.duality h K).injective
  rw [map_zero]
  ext a
  change o.pd K a b = 0
  induction a using DG.induction with
  | add _ _ e e' => simp [e,e']
  | deg j a ha =>
    rcases lt_or_ge j 0 with hj|hj
    · rw [(KCo_GE _ K).H hj ha, map_zero, LinearMap.zero_apply]
    · exact o.pairAt_pd h K ha hb (by omega)

end Field

/-! ### Degree one -/

variable {R M N : Type} [CommRing R] [AddCommGroup M] [AddCommGroup N]

private theorem embed (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] :
    ∃ (I : Type) (_ : AddCommGroup I) (_ : Module R I) (_ : Module.Injective R I)
      (f : M →ₗ[R] I), Injective f := by
  let P := ModuleCat.of R M
  refine ⟨(CategoryTheory.Injective.under P : ModuleCat R), inferInstance, inferInstance, ?_,
    (CategoryTheory.Injective.ι P).hom,
    (ModuleCat.mono_iff_injective (CategoryTheory.Injective.ι P)).mp inferInstance⟩
  exact (Module.injective_iff_injective_object _ _).mpr
    (inferInstance : CategoryTheory.Injective (CategoryTheory.Injective.under P))

theorem pdOver_coeff_linear [Module R M] [Module R N]
    (f : M →ₗ[R] N) (a : CompactBetti X R) (b : Betti X M) :
    f (o.pdOver R M a b) = o.pdOver R N a (bCoeff X f.toAddMonoidHom b) :=
  o.pdOver_coeff f.toAddMonoidHom f.map_smul a b

private theorem vanish_one [Module R M]
    (h : ∀ x, A.dim x = n) {b} (hb : (Betti X M).Deg 1 b)
    (e : ∀ a, o.pdOver R M a b = 0) : b = 0 := by
  obtain ⟨I,_,_,_,f,inj⟩ := embed R M
  have : bCoeff X f.toAddMonoidHom b = 0 := by
    apply (o.duality_injective h R I).injective
    rw [map_zero]
    ext a
    rw [LinearMap.flip_apply, ← pdOver_coeff_linear, e, map_zero]; rfl
  have e0 : (⟨b,hb⟩ : (Betti X M).slice 1) = 0 :=
    bCoeff_one_injective X f.toAddMonoidHom inj (by rw [map_zero]; exact Subtype.ext this)
  exact congrArg Subtype.val e0

/-- Degree one is detected by pairings against degree n−1 compact classes. -/
theorem pdOver_one_ext [Module R M] (h : ∀ x, A.dim x = n)
    {b b'} (hb : (Betti X M).Deg 1 b) (hb' : (Betti X M).Deg 1 b')
    (e : ∀ a, (CompactBetti X R).Deg ((n:ℤ)-1) a →
      o.pdOver R M a b = o.pdOver R M a b') :
    b = b' := by
  apply sub_eq_zero.mp
  refine vanish_one (R := R) o h (hb.sub hb') (fun a => ?_)
  have z : (n:ℤ)-1 + 1 = n := by omega
  rw [← (hb.sub hb').eq, ← o.pdOver_parts h z, map_sub,
    e _ (DG.deg_part ..), sub_self]

theorem pdOver_one_lift [Module R M] (h : ∀ x, A.dim x = n)
    (u : CompactBetti X R →ₗ[R] M)
    (hu : ∀ a, u ((CompactBetti X R).part ((n:ℤ)-1) a) = u a) :
    ∃ b : Betti X M, (Betti X M).Deg 1 b ∧ ∀ a, o.pdOver R M a b = u a := by
  -- Embed into I, cokernel J.
  obtain ⟨I,_,_,_,f,inj⟩ := embed R M
  let J := I ⧸ LinearMap.range f
  let g : I →ₗ[R] J := (LinearMap.range f).mkQ
  have ex : Exact f g := LinearMap.exact_iff.mpr (Submodule.ker_mkQ _)
  -- Lift after embedding.
  obtain ⟨b0,hb0⟩ := (o.duality_injective h R I).surjective (f.comp u)
  let b := (Betti X I).part 1 b0
  have db : (Betti X I).Deg 1 b := DG.deg_part ..
  have hb (a) : o.pdOver R I a b = f (u a) := by
    dsimp only [b]
    rw [← o.pdOver_parts h (show (n:ℤ)-1+1=n by omega),
      ← LinearMap.flip_apply, hb0, LinearMap.comp_apply, hu]
  -- Cokernel sees zero, by injectivity already established for arbitrary coefficients.
  have zero : bCoeff X g.toAddMonoidHom b = 0 := by
    refine vanish_one (R := R) o h ((bCoeff X g.toAddMonoidHom).deg₀ db) (fun a => ?_)
    rw [← pdOver_coeff_linear, hb]
    exact (ex _).mpr ⟨_,rfl⟩
  -- H¹ left exact.
  obtain ⟨c,hc⟩ := (bCoeff_one_exact X f.toAddMonoidHom g.toAddMonoidHom
    inj ex ⟨b,db⟩).mp (Subtype.ext zero)
  have hc' : bCoeff X f.toAddMonoidHom c = b := congrArg Subtype.val hc
  refine ⟨c,c.2,fun a => inj ?_⟩
  rw [pdOver_coeff_linear, hc', hb]

/-- In particular, lift an additive map on integral compact cohomology. -/
theorem pd_int_one_lift (h : ∀ x, A.dim x = n)
    (u : CompactBetti X ℤ →+ M)
    (hu : ∀ a, u ((CompactBetti X ℤ).part ((n:ℤ)-1) a) = u a) :
    ∃ b : Betti X M, (Betti X M).Deg 1 b ∧ ∀ a, o.pdOver ℤ M a b = u a :=
  o.pdOver_one_lift h u.toIntLinearMap hu

/-- Degree-one Poincaré duality on slices, arbitrary coefficients. -/
theorem duality_one (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] (h : ∀ x, A.dim x = n) :
    Bijective (fun b : (Betti X M).slice 1 =>
      ((o.pdOver R M).flip b.val).comp
        ((CompactBetti X R).sliceSubmodule R ((n:ℤ)-1)).subtype) := by
  constructor
  · intro b c e
    exact Subtype.ext (o.pdOver_one_ext (R := R) h b.2 c.2 (fun a ha =>
      DFunLike.congr_fun e ⟨a,ha⟩))
  · intro u
    obtain ⟨b,db,hb⟩ := o.pdOver_one_lift h
      (u.comp ((CompactBetti X R).sliceProjLinear R _))
      (fun _ => congrArg u (Subtype.ext (DG.deg_part ..)))
    exact ⟨⟨b,db⟩, LinearMap.ext (fun a =>
      (hb a.val).trans (congrArg u (Subtype.ext a.2)))⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Orientation
