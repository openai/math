module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Relation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RamificationLocal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Conj
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The parameters in Artin completion

* `logConductor` is log(norm of conductor ideal), expressed as a real number;
  here we don't require or address integrality of the conductor exponents.
  We use integration in the upper numbering; at finite level this is exactly
  the lower-numbering finite sum (see `Herbrand.IsLower.integral`).
* `dPlus`, `dMinus` (over ℚ) are multiplicities of complex conjugation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory Module

namespace BSD.Common.ArtinRep

section Conductor

variable {K : Type} [Field K] [NumberField K] [Places K]
    (A : ArtinRep K)

/-- Codimension of invariants at an upper ramification index. -/
def codim (v : FPlace K) (r : ℝ) : ℝ :=
  (A.dim : ℝ) - finrank ℂ (A.ρ.pull (v.absUpper r).subtype).invariants

/-- Local Artin conductor exponent. -/
def conductorExp (v : FPlace K) : ℝ :=
  ∫ r in Set.Ioi (-1 : ℝ), A.codim v r

/-- Log norm of the Artin conductor. -/
def logConductor : ℝ :=
  ∑' v : FPlace K, Real.log v.q * A.conductorExp v

lemma codim_nonneg (v : FPlace K) (r : ℝ) : 0 ≤ A.codim v r :=
  sub_nonneg.mpr (Nat.cast_le.mpr (Submodule.finrank_le _))

lemma conductorExp_nonneg (v : FPlace K) : 0 ≤ A.conductorExp v :=
  integral_nonneg (A.codim_nonneg v)

lemma logConductor_nonneg : 0 ≤ A.logConductor :=
  tsum_nonneg fun v => mul_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr v.one_lt_q.le))
    (A.conductorExp_nonneg v)

end Conductor

lemma logConductor_rat (A : ArtinRep ℚ) :
    A.logConductor =
      ∑' p : Nat.Primes, Real.log p.val * A.conductorExp (ratPlace p) := rfl

lemma qbarConj_sq : qbarConj ^ 2 = 1 :=
  by rw [sq, qbarConj_mul_qbarConj]

variable (A : ArtinRep ℚ)

/-- Dimension of the (+1)-eigenspace of complex conjugation. -/
def dPlus : ℕ := finrank ℂ (1 - A.ρ qbarConj).ker

/-- Dimension of the (-1)-eigenspace of complex conjugation. -/
def dMinus : ℕ := finrank ℂ (1 + A.ρ qbarConj).ker

lemma even_dim {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (T : Module.End ℂ V) (h : T ^ 2 = 1) :
    (finrank ℂ (1 - T).ker : ℂ) = (finrank ℂ V + LinearMap.trace ℂ V T) / 2 := by
  have hp : LinearMap.IsProj (1 - T).ker ((2 : ℂ)⁻¹ • (1 + T)) := by
    constructor
    · intro x
      have hx : T (T x) = x := DFunLike.congr_fun (show T * T = 1 from h) x
      simp [hx, add_comm]
    · intro x hx
      have e : T x = x := (sub_eq_zero.mp hx).symm
      simp [e, ← two_smul ℂ]
  rw [← hp.trace, map_smul, map_add, LinearMap.trace_one, smul_eq_mul, div_eq_inv_mul]

lemma dPlus_eq : (A.dPlus : ℂ) = (A.dim + A.character qbarConj) / 2 :=
  even_dim _ (by rw [← map_pow, qbarConj_sq, map_one])

lemma dMinus_eq : (A.dMinus : ℂ) = (A.dim - A.character qbarConj) / 2 := by
  rw [dMinus, ← sub_neg_eq_add, even_dim]
  · rw [map_neg, ← sub_eq_add_neg]; rfl
  · rw [neg_sq, ← map_pow, qbarConj_sq, map_one]

lemma dPlus_add_dMinus : A.dPlus + A.dMinus = A.dim := by
  apply Nat.cast_injective (R := ℂ)
  rw [Nat.cast_add, dPlus_eq, dMinus_eq]
  ring

lemma character_qbarConj :
    A.character qbarConj = (A.dPlus : ℂ) - A.dMinus := by
  rw [dPlus_eq, dMinus_eq]
  ring

@[simp] lemma dPlus_triv : (triv ℚ).dPlus = 1 := by
  apply Nat.cast_injective (R := ℂ)
  rw [dPlus_eq]
  norm_num

@[simp] lemma dMinus_triv : (triv ℚ).dMinus = 0 := by
  apply Nat.cast_injective (R := ℂ)
  rw [dMinus_eq]
  simp

variable {K : Type} [Field K] [NumberField K] [Places K]

lemma codim_zero_of_ker (B : ArtinRep K) (v : FPlace K) (r : ℝ)
    (h : v.absUpper r ≤ B.ρ.ker) : B.codim v r = 0 := by
  have : (B.ρ.pull (v.absUpper r).subtype).invariants = ⊤ := by
    rw [eq_top_iff]
    intro x _ σ
    change B.ρ σ x = x
    rw [show B.ρ _ = 1 from h σ.2]
    rfl
  rw [codim, this]
  simp [FiniteRep.dim]

@[simp] lemma codim_triv (v : FPlace K) (r : ℝ) : (triv K).codim v r = 0 :=
  codim_zero_of_ker _ _ _ (fun _ _ => rfl)

@[simp] lemma conductorExp_triv (v : FPlace K) : (triv K).conductorExp v = 0 := by
  simp [conductorExp]

@[simp] lemma logConductor_triv : (triv K).logConductor = 0 := by
  simp [logConductor]

end BSD.Common.ArtinRep

namespace BSD.Common.ArtinRep

open scoped ComplexConjugate

variable {ι : Type} [Fintype ι]

section Rational

variable {A A' : ArtinRep ℚ} {B : ι → ArtinRep ℚ} {c : ι → ℤ}

lemma Combo.dPlus (h : Combo A B c) :
    (A.dPlus : ℤ) = ∑ i, c i * (B i).dPlus := by
  apply Int.cast_injective (α := ℂ)
  have he : (A.dim : ℂ) = ∑ i, (c i : ℂ) * (B i).dim := by exact_mod_cast h.dim
  simp [dPlus_eq, he, h qbarConj, ← Finset.sum_add_distrib, Finset.sum_div,
    mul_add, ← mul_div_assoc]

lemma Combo.dMinus (h : Combo A B c) :
    (A.dMinus : ℤ) = ∑ i, c i * (B i).dMinus := by
  apply Int.cast_injective (α := ℂ)
  have he : (A.dim : ℂ) = ∑ i, (c i : ℂ) * (B i).dim := by exact_mod_cast h.dim
  simp [dMinus_eq, he, h qbarConj, ← Finset.sum_sub_distrib, Finset.sum_div,
    mul_sub, ← mul_div_assoc]

lemma Conj.at_qbarConj (h : Conj A A') :
    A.character qbarConj = A'.character qbarConj := by
  rw [h qbarConj, character_qbarConj]
  simp

lemma Conj.dPlus (h : Conj A A') : A.dPlus = A'.dPlus := by
  apply Nat.cast_injective (R := ℂ)
  rw [dPlus_eq, dPlus_eq, h.dim, h.at_qbarConj]

lemma Conj.dMinus (h : Conj A A') : A.dMinus = A'.dMinus := by
  apply Nat.cast_injective (R := ℂ)
  rw [dMinus_eq, dMinus_eq, h.dim, h.at_qbarConj]

end Rational

variable {K : Type} [Field K] [NumberField K] [Places K]
    {A A' : ArtinRep K} {B : ι → ArtinRep K} {c : ι → ℤ}

lemma Combo.codim (h : Combo A B c) (v : FPlace K) (r : ℝ) :
    A.codim v r = ∑ i, (c i : ℝ) * (B i).codim v r := by
  simp_rw [ArtinRep.codim, mul_sub, Finset.sum_sub_distrib]
  congr 1
  · exact_mod_cast h.dim
  · exact_mod_cast h.inertiaDim (v.absUpper r)

lemma Conj.codim (h : Conj A A') (v : FPlace K) (r : ℝ) :
    A.codim v r = A'.codim v r := by
  unfold ArtinRep.codim
  rw [h.dim]
  congr 2
  exact h.inertiaDim (v.absUpper r)

lemma Conj.conductorExp (h : Conj A A') (v : FPlace K) :
    A.conductorExp v = A'.conductorExp v := by
  simp_rw [ArtinRep.conductorExp, h.codim]

lemma Conj.logConductor (h : Conj A A') :
    A.logConductor = A'.logConductor := by
  simp_rw [ArtinRep.logConductor, h.conductorExp]

end BSD.Common.ArtinRep

end OAI.NumberTheory.BirchSwinnertonDyer
