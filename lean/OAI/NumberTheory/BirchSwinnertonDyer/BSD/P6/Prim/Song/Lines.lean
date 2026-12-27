module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Song.Chorus
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Song.Cadence
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Crit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.PassKeel

/-! Evaluating a test by projecting onto integral coordinates. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Song

open Common Filter Function Topology
open scoped LocalNorm

variable [Palette] {p : Nat.Primes}
    {K : Type} [NontriviallyNormedField K] [LocalFld K]
    {e : AlgebraicClosure ℚ →+* AlgebraicClosure K}

local notation "rest" => GalAbs.ratRest e
local notation "pr" => PadicInt.toZModPow
local notation "T" => P4.MatRep.toCRep (refE.cof.over p e)

open Brand Patch _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star
open scoped PowerSeries.WithPiTopology

variable {τ : Branch p}

local notation "χ" => wind τ

open CRep _root_.Matrix Matrix
variable {R : Type} [CommRing R] [Algebra ℤ_[p] R] [TopologicalSpace R]
    [IsModuleTopology ℤ_[p] R] [Module.Finite ℤ_[p] R] [Module.Free ℤ_[p] R]
    {φ : Λ p →ₐ[ℤ_[p]] R}
    {z : GalAbs ℚ → refE.cofShape → Λ p}

/-- An integral cocycle obtained by projecting at a test. -/
def Line (φ : Λ p →ₐ[ℤ_[p]] R) (z : GalAbs ℚ → refE.cofShape → Λ p)
    (l : Module.Dual ℤ_[p] R) (c : (T).Z1) : Prop :=
  ∀ g i, c g i = l (φ (z (rest g) i))

omit [Module.Finite ℤ_[p] R] [Module.Free ℤ_[p] R] in
private lemma exists_line (hφ : Continuous φ) (hz : Continuous z) (law : Law (refE.gear p χ) z)
    (triv : ∀ g, φ (χ (rest g)) = 1) (l : Module.Dual ℤ_[p] R) :
    ∃ c : (T).Z1, Line φ z l c := by
  refine ⟨Z1.mk (fun g i => l (φ (z (rest g) i))) ?_ ?_, fun _ _ => rfl⟩
  · apply continuous_pi
    exact fun i => (IsModuleTopology.continuous_of_linearMap l).comp (hφ.comp
      ((continuous_apply i).comp (hz.comp (rest).continuous)))
  intro g h
  change _ = _ + refE.cof.act p (rest g) *ᵥ _
  funext i
  have eC (a) : φ (PowerSeries.C a) = algebraMap ℤ_[p] R a := φ.commutes _
  simp [law _ _, act_eq, EC.gear_apply, mulVec, dotProduct, triv, eC, ← Algebra.smul_def]
  rfl

/-- Reassembly after projecting to coordinates. -/
theorem sings_of_lines [NormedAlgebra ℚ_[p] K]
    (hφ : Continuous φ) (hz : Continuous z) (law : Law (refE.gear p χ) z)
    (triv : ∀ g, φ (χ (rest g)) = 1) {j : Warp p} {ψ : R →+* ℂ}
    (base : ∀ x : ℤ_[p], ψ (algebraMap ℤ_[p] R x) = j.base x)
    {M : ℕ} [NeZero M] {d : ℤ} {ν : (ZMod M)ˣ →* R} {r : ℚ_[p]} {v : Paint M → K}
    (hv : ∀ a, algebraMap K _ (v a) = e (delta τ d a))
    (eval : ∀ l (c : (T).Z1), Line φ z l c → ∀ x : refE.boundedOver K,
      (M : ℚ_[p]) * (refE.keelZ p e (H1.mk c) x.val : ℚ_[p]) =
        -r * ∑ a : Paint M, (l (ν (gN a.val)) : ℚ_[p]) *
          Algebra.trace ℚ_[p] K (v a * breath K x)) :
    Sings j e τ d (ψ.toMonoidHom.comp ν) (j.base r) (rinse (ψ.comp φ.toRingHom) z) := by
  let b := Module.finBasis ℤ_[p] R
  choose c hc using fun i => exists_line hφ hz law triv (b.coord i)
  have expand (a : R) : ψ a = ∑ i, ψ (b i) * j.base (b.coord i a) := by
    simp_rw [← base, ← map_mul, ← map_sum, mul_comm (b _), ← Algebra.smul_def]
    exact congrArg ψ (b.sum_repr a).symm
  have eq : rinse (ψ.comp φ.toRingHom) z ∘ rest =
      ∑ i, ψ (b i) • fun g k => j.base (c i g k) := by
    funext g k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, show ∀ i g k, _ from hc]
    exact expand _
  refine ⟨v,hv,fun x => ?_⟩
  rw [eq, map_sum, Finset.mul_sum]
  simp_rw [show ∀ a, (ψ.toMonoidHom.comp ν) a = _ from fun a => expand (ν a), Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  erw [map_smul, refE.keelCF_Z j e _ (c i), smul_eq_mul, mul_left_comm, ← map_natCast j.base M, ← map_mul,
    eval _ _ (hc i), map_mul, map_neg, mul_left_comm _ (-_), map_sum, Finset.mul_sum]
  simp only [map_mul, mul_assoc]

omit [Module.Finite ℤ_[p] R] [Module.Free ℤ_[p] R]

local notation "L" => Gauss (Λ p)
local notation "inc" => algebraMap ℤ_[p] (Λ p)
local notation "up" => gMap inc

/-- Dual basis factor in the measure. -/
def strike (τ : Branch p) (x : Gauss (Λ p)) :=
  cross _ (gDelta * gUnit (sign τ) * x)

lemma cushion (τ : Branch p) (hφ : Continuous φ) (l : Module.Dual ℤ_[p] R) (h : ℕ) :
    ∃ V ∈ 𝓝 (0 : L), ∀ x y, x-y ∈ V → ∀ i,
      pr h (l (φ (strike τ y i))) = pr h (l (φ (strike τ x i))) := by
  have c : Continuous (strike τ) :=
    (IsModuleTopology.continuous_of_linearMap (cross (Λ p)).toLinearMap).comp
      (continuous_const.mul continuous_id)
  let f (x : L) (i) := pr h (l (φ (strike τ x i)))
  have fc : Continuous f :=
    continuous_pi fun i => (continuous_padic_zmod p h).comp <|
      (IsModuleTopology.continuous_of_linearMap l).comp <|
        hφ.comp <| (continuous_apply i).comp c
  refine ⟨_, fc.continuousAt.preimage_mem_nhds (show {f 0} ∈ _ by simp [nhds_discrete]), fun x y he i => ?_⟩
  have eq : f (x-y) i = f 0 i := congrFun he i
  rw [eq_comm, ← sub_eq_zero]
  simpa [f,strike,mul_sub] using eq

omit [TopologicalSpace R] [IsModuleTopology ℤ_[p] R]

variable {B : Rod p e} {t m n : ℕ} {M I : Type}
    {y : M → refE.pts (AlgebraicClosure K)} {wt : M → ℤ_[p]}
    {b : (Gauss ℤ_[p])ˣ}

/-- Matching a finite moment to a choir. -/
theorem Choir.strike_eq [Fintype I] (C : Choir p e t m n y wt b I)
    (τ : Branch p) (l : Module.Dual ℤ_[p] R)
    {a : I → Λ p} {k : I → ℤ_[p]} {x : L}
    (hx : x = ∑ i, a i • up (k i • (C.v i)⁻¹.val))
    (ha : ∀ i, l (φ (a i)) = wt (C.tail i)) (j) :
    l (φ (strike τ x j)) = C.moment (gUnit (sign τ)) k j := by
  rw [strike, hx, moment, gCast_gUnit, ← mul_assoc]
  rw [Finset.mul_sum, map_sum, Finset.sum_apply, map_sum, map_sum,
      Finset.mul_sum, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : up (gDelta * gUnit (sign τ)) = gDelta * gUnit (sign τ) := by simp
  rw [mul_smul_comm, ← e, ← map_mul, map_smul, cross_map, Pi.smul_apply,
      Function.comp_apply, smul_eq_mul, mul_comm, map_mul, φ.commutes,
      ← Algebra.smul_def, map_smul, smul_eq_mul, ha, mul_comm, mul_smul]
  rw [mul_smul_comm (wt _), map_smul, Pi.smul_apply, smul_eq_mul]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Song
