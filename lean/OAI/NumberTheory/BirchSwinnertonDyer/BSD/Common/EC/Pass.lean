module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Warp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EllDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Action
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LieBC
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.BoundedAt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PassField
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Dim
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.PassImpl

/-!
# Finite-character explicit reciprocity interface
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open Module

variable (E : EC ℚ)

def readingBasis : Basis (Fin 1) ℚ E.Lie :=
  Module.finBasisOfFinrankEq _ _ (E.finrank_lie.trans E.dim_eq_one)

@[expose] def readingForm : Module.Dual ℚ E.Lie := E.readingBasis.coord 0

@[expose] def readingOver (R : Type) [CommRing R] [Algebra ℚ R] :
    Module.Dual R (E.LieOver R) := (E.lieBasisOver R E.readingBasis).coord 0

@[expose] def readingPeriod (y : E.cofShape → ℤ) : ℂ :=
  E.readingOver ℂ (E.perZ y)

theorem readingOver_zero_iff (R : Type) [CommRing R] [Algebra ℚ R]
    (v : E.LieOver R) : E.readingOver R v = 0 ↔ v = 0 := by
  let b := E.lieBasisOver R E.readingBasis
  change b.repr v 0 = 0 ↔ _
  rw [← map_eq_zero_iff b.repr b.repr.injective, Finsupp.ext_iff]
  simp [Fin.forall_fin_one]

theorem readingPeriod_ne {y : E.cofShape → ℤ} (hy : y ≠ 0) :
    E.readingPeriod y ≠ 0 := by
  rw [readingPeriod, ne_eq, readingOver_zero_iff, map_eq_zero_iff _ E.perZ_injective]
  exact hy

open Filter Topology _root_.Matrix Matrix
open scoped LocalNorm

/-- Linear extension to complex coefficients, defined even on arbitrary
cochains; used in applications on linear combinations of cocycles.
See `PassKeel` for computation. -/
noncomputable def keelCF (E : EC ℚ) {p : Nat.Primes} (j : Warp p)
    {K : Type} [NontriviallyNormedField K] [LocalFld K]
    (emb : AlgebraicClosure ℚ →+* AlgebraicClosure K)
    (x : E.pts K) : (GalAbs K → E.cofShape → ℂ) →ₗ[ℂ] ℂ := by
  exact E.keelCFImpl j emb x

theorem keelCF_delta {p : Nat.Primes} (j : Warp p)
    {K : Type} [NontriviallyNormedField K] [LocalFld K]
    (emb : AlgebraicClosure ℚ →+* AlgebraicClosure K)
    (x : E.pts K) (t : E.cofShape → ℂ) :
    E.keelCF j emb x (fun g =>
      ((E.cof.act p (GalAbs.restrict (K := ℚ) emb.toRatAlgHom g)).map
        (fun a => j.base a)) *ᵥ t - t) = 0 := by
  exact E.keelCFImpl_delta j emb x t

abbrev keelC {p : Nat.Primes} (j : Warp p)
    (K : Port p) (x : E.pts K) : (GalAbs K → E.cofShape → ℂ) →ₗ[ℂ] ℂ :=
  @keelCF E p j K (inferInstance : NontriviallyNormedField K)
    (inferInstance : LocalFld K) K.emb x


@[expose] def readingTrace {p : Nat.Primes} (j : Warp p) (ν : GalAbs ℚ → ℂ)
    (K : Port p) (x : E.boundedOver K) : ℂ :=
  ∑ g : Gal(K/ℚ_[p]), (ν ((ratPlace p).loc (K.up g)))⁻¹ *
    j.iso (g (E.readingOver K (E.padicLogOver K x)))

/-- Local trace formula. -/
def Pass (y : E.cofShape → ℤ) {p : Nat.Primes} (j : Warp p)
    (ν : GalAbs ℚ → ℂ) (z : GalAbs ℚ → E.cofShape → ℂ) (L : ℂ) : Prop :=
  ∀ᶠ K : Port p in atTop, ∀ x : E.boundedOver K,
    E.readingPeriod y * E.keelC j K x.val (fun σ => z (K.res σ)) =
      L * E.readingTrace j ν K x

namespace Pass

variable {E} {y : E.cofShape → ℤ} {p : Nat.Primes} {j : Warp p}
    {ν : GalAbs ℚ → ℂ} {z z' : GalAbs ℚ → E.cofShape → ℂ} {a b : ℂ}

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.pass_iff :
    E.Pass y j ν z a ↔
    ∀ᶠ K : Port p in atTop, ∀ x : E.boundedOver K,
      E.readingPeriod y * E.keelC j K x.val (fun σ => z (K.res σ)) =
        a * E.readingTrace j ν K x := Iff.rfl

theorem zero : E.Pass y j ν 0 0 := by
  unfold Pass
  filter_upwards with K x
  change _ * (E.keelC j K x.val 0) = _
  rw [map_zero,mul_zero,zero_mul]

theorem add (h : E.Pass y j ν z a) (h' : E.Pass y j ν z' b) :
    E.Pass y j ν (z+z') (a+b) := by
  unfold Pass at *
  filter_upwards [h,h'] with K h h' x
  change _ * E.keelC j K x.val
    ((fun σ => z (K.res σ)) + (fun σ => z' (K.res σ))) = _
  rw [map_add,mul_add,h,h',add_mul]

theorem smul (h : E.Pass y j ν z a) (c : ℂ) :
    E.Pass y j ν (c • z) (c * a) := by
  unfold Pass at *
  filter_upwards [h] with K h x
  change _ * E.keelC j K x.val (c • (fun σ => z (K.res σ))) = _
  rw [map_smul,smul_eq_mul,mul_left_comm,h,mul_assoc]

theorem neg (h : E.Pass y j ν z a) : E.Pass y j ν (-z) (-a) := by
  simpa using h.smul (-1)

theorem sub (h : E.Pass y j ν z a) (h' : E.Pass y j ν z' b) :
    E.Pass y j ν (z-z') (a-b) := h.add h'.neg

theorem sum {ι : Type*} {f : ι → GalAbs ℚ → E.cofShape → ℂ} {g : ι → ℂ}
    (s : Finset ι) (h : ∀ i ∈ s, E.Pass y j ν (f i) (g i)) :
    E.Pass y j ν (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact add (h _ (Finset.mem_insert_self ..)) (ih fun _ hj => h _ (Finset.mem_insert_of_mem hj))

open Filter Topology Matrix

theorem coboundary (h : ν =ᶠ[𝓝 1] 1) (t : E.cofShape → ℂ) :
    E.Pass y j ν
      (fun σ => ν σ • (((E.cof.act p σ).map (fun a => j.base a)) *ᵥ t) - t)
      0 := by
  unfold Pass
  filter_upwards [Port.eventually_res p h] with K hh x
  have hs (σ) : ν (K.res σ) = 1 := hh σ
  simp only [hs,one_smul,zero_mul]
  apply mul_eq_zero_of_right
  exact @keelCF_delta E p j K (inferInstance : NontriviallyNormedField K)
    (inferInstance : LocalFld K) K.emb x.val t

end Pass

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
