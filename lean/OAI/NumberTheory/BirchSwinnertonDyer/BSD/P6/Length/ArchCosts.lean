module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Spool
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length.Transfer
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.ArchSign
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Clearing

/-!
# Archimedean-absolute length accounting

Here we enter the real cost terms in the calculation. This works at
all height-one primes, in particular also above two.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.Length

open Common CRep Patch _root_.CategoryTheory CategoryTheory _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex Function
open Nat (Primes)

variable {R : Type} [CommRing R] (T : Submonoid R)

section
variable {A B C D E F : Type}
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
  [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]

local notation "μ" => gauge T

private theorem gauge_step {f : A →ₗ[R] B} {g : B →ₗ[R] C}
    (h : Function.Exact f g) :
    μ C = μ (Cok f) + μ (Cok g) := by
  refine gauge_exact T (fun x => ?_) (Cok.inject_descended h) (Cok.onto g)
  rw [Cok.zero_iff]
  constructor
  · rintro ⟨b,rfl⟩
    exact ⟨Cok.mk f b,rfl⟩
  · rintro ⟨y,rfl⟩
    obtain ⟨b,rfl⟩ := Cok.onto f y
    exact ⟨b,rfl⟩

private theorem gauge_stairs {f : A →ₗ[R] B} {g : B →ₗ[R] C} {h : C →ₗ[R] D}
    {i : D →ₗ[R] E} {j : E →ₗ[R] F}
    (fg : Function.Exact f g) (gh : Function.Exact g h)
    (hi : Function.Exact h i) (ij : Function.Exact i j) (sj : Surjective j) :
    μ (Cok f) ≤ μ C ∧ μ D + μ (Cok f) + μ F = μ E + μ C := by
  rw [gauge_step T fg, gauge_step T gh, gauge_step T hi,
    gauge_equiv T (Cok.equiv ij sj)]
  exact ⟨le_self_add, by ac_rfl⟩

private theorem gauge_cok_square (f : A →ₗ[R] B) (g : C →ₗ[R] D)
    (i : A ≃ₗ[R] C) (j : B ≃ₗ[R] D) (h : ∀ x, j (f x) = g (i x)) :
    μ (Cok f) = μ (Cok g) := by
  refine gauge_equiv T (Submodule.Quotient.equiv _ _ j ?_)
  rw [← LinearMap.range_comp, show j.toLinearMap.comp f = g.comp i.toLinearMap from LinearMap.ext h,
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr i.surjective)]

end

variable {S : Finset Primes} (M : CRep R (GalS ℚ S))

/-- Archimedean cost. -/
abbrev dusk (i : ℤ) := gauge T (M.leftArch.H i)

theorem dusk_kill {i : ℤ} (hi : 0 < i) (x : M.leftArch.H i) :
    (2 : R) • x = 0 := by
  have := discrete_arch ratInf
  have : Finite (GalAbs ratInf.Completion) := finite_of_compact_of_discrete
  rw [← Nat.cast_ofNat (R := R), Nat.cast_smul_eq_nsmul,
    ← gal_degree ratInf, mul_comm, mul_smul,
    M.leftArch.card_smul_H hi x, smul_zero]

theorem dusk_zero (two : (2:R) ∈ T) {i : ℤ} (hi : 0 < i) :
    dusk T M i = 0 :=
  gauge_zero fun x => ⟨2,two,dusk_kill M hi x⟩

theorem dusk_short [IsNoetherianRing R] [Module.Finite R M]
    [IsDomain (Localization T)] [IsDiscreteValuationRing (Localization T)]
    (two : (2:Localization T) ≠ 0) (n : ℕ) (hn : 0 < n) :
    dusk T M n ≠ ⊤ := by
  have : Module.Finite R (M.leftArch.cochains.X n) := by
    have := discrete_arch ratInf
    have : Finite (GalAbs ratInf.Completion) := finite_of_compact_of_discrete
    let f : M.leftArch.cochains.X n →ₗ[R] ((Fin n → GalAbs ratInf.Completion) → M) :=
      { toFun := fun (x : C(_, M)) => x
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact Module.Finite.of_injective f DFunLike.coe_injective
  have : Module.Finite R (M.leftArch.H n) :=
    Module.Finite.of_surjective _ (M.leftArch.cochains.clsMap_surjective n)
  refine length_of_tors fun x => ⟨2,two,?_⟩
  obtain ⟨s,u,y,h⟩ := (Port.std T _).clear_denom x
  apply u.smul_left_cancel.mp
  rw [smul_comm, h, ← map_ofNat (algebraMap R _), algebraMap_smul,
    ← map_smul, dusk_kill M (by exact_mod_cast hn), map_zero, smul_zero]

variable [TopologicalSpace R] [Tight R]
    [Module.Finite R M] [IsModuleTopology R M]

theorem arch_bill {p : Primes} [Algebra ℤ_[p] R] (hp : p ∈ S) :
    gauge T (Cok (forgetPr M)) ≤ dusk T M 1 ∧
    gauge T (M.plusH 2) + gauge T (Cok (forgetPr M)) + dusk T M 2 =
      gauge T (M.H 2) + dusk T M 1 := by
  rw [gauge_cok_square T (forgetPr M) (homologyMap (mappingFiber.π M.toLeft) 1).hom
    M.prEquiv M.h1Equiv.symm ?_]
  · exact gauge_stairs T
      (mappingFiber.exact₂ M.toLeft 1).ex
      (mappingFiber.exact₃ M.toLeft 1).ex
      (mappingFiber.exact₁ M.toLeft 1).ex
      (mappingFiber.exact₂ M.toLeft 2).ex
      (fun x => ((mappingFiber.exact₃ M.toLeft 2).ex x).mp
        ((plusAmp M hp 3 (by decide) (by decide)).allEq ..))
  · intro z
    exact (M.h1Equiv_symm_mk (M.toZ z)).trans (M.prEquiv_fst z).symm

end BSD.P6.Length

namespace BSD.P6.Length

open Common CRep Patch _root_.CategoryTheory CategoryTheory
open Nat (Primes)

variable {R : Type} [CommRing R]
  {S : Finset Primes} {M : CRep R (GalS ℚ S)}

/-- The cancellation rule, converting relative to minimal-absolute
lengths with archimedean corrections. `Y` and `fee • z` denote
the relative columns. -/
def Clearance (p : Primes) (T : Submonoid R) (Y z : M.Pr) (fee : R) : Prop :=
  Firm (Localization T) (entry T z) ∧
    Converts (pairIndex T Y (fee • z)) (gauge T (M.plusH 2))
      (colIndex (Localization T) (entry T z) + dusk T M 2)
      (gauge T (minimal p M) + dusk T M 1)

theorem Clearance.away {p : Primes} {T : Submonoid R} {Y z : M.Pr} {fee : R}
    (h : Clearance p T Y z fee) (two : (2:R) ∈ T) :
    Firm (Localization T) (entry T z) ∧
    Converts (pairIndex T Y (fee • z)) (gauge T (M.plusH 2))
      (colIndex (Localization T) (entry T z)) (gauge T (minimal p M)) := by
  rwa [Clearance, dusk_zero T M two (by decide), dusk_zero T M two (by decide),
    add_zero, add_zero] at h

variable [TopologicalSpace R] [Tight R]
    [Module.Finite R M] [IsModuleTopology R M]

open IsDiscreteValuationRing
variable [IsDomain R] [CharZero R]
    {p : Primes} [Algebra ℤ_[p] R] (hp : p ∈ S)
    (v : Ideal R) [v.IsPrime] [IsDiscreteValuationRing (Localization v.primeCompl)]
    {y : M} {Y z : M.Pr}

local notation "T" => v.primeCompl
local notation "μ" => gauge T
local notation "O" => Localization T
include hp

theorem absolute_step (h : Anchor M y Y) (li : LinearIndependent R ![Y,z]) :
    Firm O (entry T z) ∧
    Converts (pairIndex T Y z) (μ (M.plusH 2))
      (colIndex O (entry T z) + dusk T M 2)
      (μ (M.H 2) + dusk T M 1) := by
  obtain ⟨firm,col⟩ := boundary_cost T h li
  obtain ⟨le,arch⟩ := arch_bill v.primeCompl M hp
  have two : (2:Localization v.primeCompl) ≠ 0 := by
    rw [← map_ofNat (algebraMap R _),
      map_ne_zero_iff _ (IsLocalization.injective _ v.primeCompl_le_nonZeroDivisors)]
    exact two_ne_zero
  have fs : gauge v.primeCompl (Cok (forgetPr M)) + dusk v.primeCompl M 2 ≠ ⊤ :=
    WithTop.add_ne_top.mpr
      ⟨(le.trans_lt (lt_top_iff_ne_top.mpr (dusk_short _ M two 1 (by decide)))).ne,
        dusk_short _ M two 2 (by decide)⟩
  have k := Converts.bump (pairIndex T Y z) (μ (M.plusH 2)) fs
  rw [← add_assoc, col, ← add_assoc, arch] at k
  exact ⟨firm,k⟩

theorem clearance (h : Anchor M y Y) {fee : R}
    (li : LinearIndependent R ![Y,fee • z])
    (local_cost : μ (M.H 2) = μ (minimal p M) + toll T fee) :
    Clearance p T Y z fee := by
  obtain ⟨firm,k⟩ := absolute_step hp v h li
  refine ⟨?_, k.trans ?_⟩
  · rw [entry_smul] at firm
    exact firm.of_scale
  · rw [entry_smul] at firm ⊢
    rw [colIndex_smul firm.of_scale, local_cost, toll_eq,
      add_right_comm, add_right_comm (μ (minimal p M))]
    exact (Converts.bump _ _ (mt addVal_eq_top_iff.mp firm.scalar)).symm

end BSD.P6.Length

end OAI.NumberTheory.BirchSwinnertonDyer
