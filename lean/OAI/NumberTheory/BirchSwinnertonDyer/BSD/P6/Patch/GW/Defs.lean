module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Base
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ByPlace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FGP.FGPBasic

/-!
# Cocycles with local witnesses on Γ
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch
namespace GW

open Nat (Primes)
open Common Function

variable {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι]

@[expose] section

def Plain {M : Type} [AddCommGroup M] [Module R M]
    (S : Finset Primes) (ρ : RepMat Γ ι R) (z : Γ → ι → M) : Prop :=
  Law ρ z ∧ IsLocallyConstant z ∧ Quiet S z 0

def Witness {M : Type} [AddCommGroup M] [Module R M]
    (ρ : RepMat Γ ι R) (z : Γ → ι → M) (q : Primes) (v : ι → M) : Prop :=
  ∀ g ∈ (ratPlace q).decomp, z g = post ρ v g

abbrev Pr (S : Finset Primes) (ρ : RepMat Γ ι R) (B : Finset Primes)
    (M : Type) [AddCommGroup M] [Module R M] :=
  { z : (Γ → ι → M) × (↥B → ι → M) //
    Plain S ρ z.1 ∧ z.1 qbarConj = 0 ∧ ∀ q : ↥B, Witness ρ z.1 q (z.2 q) }

abbrev Du (p : Primes) (S : Finset Primes) (ρ : RepMat Γ ι R) (A : Finset Primes)
    (M : Type) [AddCommGroup M] [Module R M] :=
  { z : (Γ → ι → M) × (↥A → ι → M) //
    Plain S ρ z.1 ∧ Witness ρ z.1 p 0 ∧ ∀ q : ↥A, Witness ρ z.1 q (z.2 q) }

def cycR (p : Primes) (R : Type) [CommRing R] [Algebra ℤ_[p] R] : Γ →* R :=
  (algebraMap ℤ_[p] R).toMonoidHom.comp ((Units.coeHom _).comp (cyc ℚ p))

def twin (p : Primes) [Algebra ℤ_[p] R] (ρ : RepMat Γ ι R) : RepMat Γ ι R :=
  starM (cycR p R) ρ

end

variable {S : Finset Primes} {ρ : RepMat Γ ι R}

lemma smallRel_iff_plain {M : Type} [AddCommGroup M] [Module R M] (z : Γ → ι → M) :
    SmallRel S ρ z ↔ Plain S ρ z ∧ z qbarConj = 0 := by
  let : TopologicalSpace M := ⊥
  have : DiscreteTopology M := ⟨rfl⟩
  rw [smallRel_iff, Plain, IsLocallyConstant.iff_continuous]
  exact ⟨fun ⟨a, b, c, d⟩ => ⟨⟨a, b, c⟩, d⟩, fun ⟨⟨a, b, c⟩, d⟩ => ⟨a, b, c, d⟩⟩

variable (p : Primes) [Algebra ℤ_[p] R]

lemma quiet_cycR (hp : p ∈ S) : Quiet S (cycR p R) 1 := by
  intro q hq g hg
  have hn : (ratPlace q).p ≠ p := fun e => hq ((show q = p from e) ▸ hp)
  change algebraMap ℤ_[p] R (cyc ℚ p g).val = _
  rw [cyc_inertia _ hn hg, Units.val_one, map_one]

lemma pow_zero [Finite R] : ∃ n : ℕ, (p.val : R) ^ n = 0 :=
  ⟨alog p R, by simpa [Algebra.smul_def] using FGP.pow_alog_smul p (1 : R)⟩

variable [Finite R] [TopologicalSpace R] [DiscreteTopology R]

open Filter Topology in
lemma continuous_algebra : Continuous (algebraMap ℤ_[p] R) := by
  obtain ⟨n, h⟩ := pow_zero (R := R) p
  apply continuous_of_continuousAt_zero
  refine (continuousAt_const (y := (0 : R))).congr_of_eventuallyEq ?_
  have : 0 < (p.val : ℝ) := by exact_mod_cast p.2.pos
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℤ_[p]) (show 0 < (p.val : ℝ) ^ (-(n : ℤ)) by positivity)]
    with x hx
  rw [Metric.mem_closedBall, dist_zero_right, PadicInt.norm_le_pow_iff_mem_span_pow,
      Ideal.mem_span_singleton] at hx
  obtain ⟨y, rfl⟩ := hx
  rw [map_mul, map_pow, map_natCast, h, zero_mul]

lemma continuous_cycR : Continuous (cycR p R) :=
  (continuous_algebra p).comp (Units.continuous_val.comp (cyc_continuous ℚ p))

lemma ready_twin (hp : p ∈ S) (h : Ready S ρ) : Ready S (twin p ρ) :=
  h.dual.twist (continuous_cycR p) (quiet_cycR p hp)

end GW
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch
