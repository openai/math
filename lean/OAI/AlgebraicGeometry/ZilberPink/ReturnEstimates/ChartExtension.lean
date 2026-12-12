module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Root
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Denominator
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.EquationCosts
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.TautologicalEquations
import OAI.NumberTheory.Transcendence.Arith.Scl
import OAI.Analysis.Nash.AlgebraicBranch
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.ProductInequalitiesProofs

/-!
# Growing root charts

Start with coordinates passing independence tests, but failing
if one adds another coordinate. Allow quantitative complexity,
with a gap between the positive and negative tests.

Based particularly on ReturnBounds (see Selected, Heights.SelectProof).
Includes modifications from Heights.ProductsProof. Credits as there
and throughout.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open OAI.NumberTheory.Transcendence Arith PeriodBounds ReturnBounds
open MvPolynomial Set

variable {ι σ : Type}

/-- No relation to these costs. -/
def Avoids (d H : ℝ) (x : ι → ℂ) : Prop :=
  ∀ p, IntMvSize d H p → aeval x p = 0 → p = 0

theorem Avoids.mono {x : ι → ℂ} {d H d' H' : ℝ} (h : Avoids d H x)
    (hd : d' ≤ d) (hh : H' ≤ H) : Avoids d' H' x :=
  fun p hp => h p (hp.mono hd hh)

section factor
open Heights

variable [Fintype σ] {d H : ℝ}

private theorem irreducible_factor {a : σ → ℂ} (ha : ¬ Avoids d H a) :
    ∃ Q, IntMvSize d (H + 4 * Fintype.card σ * d) Q ∧ Irreducible Q ∧ aeval a Q = 0 := by
  unfold Avoids at ha
  push Not at ha
  obtain ⟨P,hp,hzero,hn⟩ := ha
  obtain ⟨Q,hq,hqz,R,e⟩ : ∃ Q : MvPolynomial σ ℤ, Irreducible Q ∧ aeval a Q = 0 ∧ Q ∣ P := by
    obtain ⟨t⟩ := OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.Replace.holds.split hn
    obtain ⟨hc,-,hdvd⟩ := OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.Replace.holds.count hn t
    rw [t.eq,map_mul,map_prod,aeval_C] at hzero
    obtain ⟨i,-,h⟩ := Finset.prod_eq_zero_iff.mp
      ((mul_eq_zero.mp hzero).resolve_left (Int.cast_ne_zero.mpr hc))
    exact ⟨_,t.irr i,h,hdvd i⟩
  have ne : Q * R ≠ 0 := e ▸ hn
  have deg : Q.totalDegree ≤ P.totalDegree := by
    rw [e, totalDegree_mul_of_isDomain hq.ne_zero (right_ne_zero_of_mul ne)]
    omega
  refine ⟨Q,⟨(Nat.cast_le.mpr deg).trans hp.1, ?_⟩,hq,hqz⟩
  apply (coeffBound_iff_log hq.ne_zero).mpr
  have h := (OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.Products.holds σ).integer 1 (fun i : Bool => bif i then Q else R) P hn
    (by simp [e])
  simp at h
  refine le_trans ?_ (add_le_add ((coeffBound_iff_log hn).mp hp.2)
    (mul_le_mul_of_nonneg_left hp.1 (by positivity)))
  linarith only [h,coeff_log_nonneg R]

omit [Fintype σ] in
private theorem positive_degree {a : σ → ℂ} (ha : Avoids d H a)
    {z : ℂ} {P : MvPolynomial (Option σ) ℤ}
    (hp : IntMvSize d H P) (hn : P ≠ 0)
    (hv : aeval (fun j => Option.elim j z a) P = 0) :
    0 < (optionEquivLeft ℤ σ P).natDegree := by
  by_contra! h
  let Q := (optionEquivLeft ℤ σ P).coeff 0
  have e : optionEquivLeft ℤ σ P = Polynomial.C Q :=
    Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h)
  have he := (OAI.Analysis.Nash.IsAlgGerm.eval₂_option a z P).trans hv
  rw [e, Polynomial.eval₂_C] at he
  have hz : Q = 0 := ha Q (hp.optionCoeff 0) he
  exact hn ((optionEquivLeft ℤ σ).injective (by rw [e,hz,map_zero,map_zero]))

end factor

theorem grow [Fintype ι] (k : Groups.FI) (idx : k → ι) (hi : Function.Injective idx)
    {x : ι → ℂ} {d H : ℝ}
    (hd : 10 ≤ d) (hh : d ≤ H) (m : Fintype.card ι ≤ d)
    (ha : Avoids (d^4) (d^10 * H) (x ∘ idx))
    (lacks : ∀ i ∉ range idx, ¬ Avoids d H (fun j => Option.elim j (x i) (x ∘ idx))) :
    ∃ (e : Equations idx) (hf : e.Fresh),
      let r : Root ι := ⟨k,idx,hi,e,hf⟩
      x ∈ r.base ∧ r.Size d (d^3 * H) := by
  have n := (Nat.cast_le.mpr (Fintype.card_le_of_injective _ hi)).trans m
  have hk : d ≤ d^3 * H := by scl only [hd, hh]
  have ha' : Avoids d (d^3 * H) (x ∘ idx) :=
    ha.mono (by scl only [hd]) (by scl only [hd, hh])
  have one : 1 ≤ d := by linarith
  have step (i : ι) : ∃ P, IntMvSize d (d^3 * H) P ∧ Irreducible P ∧
      aeval (fun j => Option.elim j (x i) (x ∘ idx)) P = 0 ∧
      ∀ j, idx j = i → P = X none - X (some j) := by
    by_cases h : i ∈ range idx
    · obtain ⟨j,rfl⟩ := h
      refine ⟨_,(trivialEquation_size j).intMv.mono one (one.trans hk),
        trivialEquation_irreducible j, by simp, fun j' eq => by rw [hi eq]⟩
    obtain ⟨P,hp,hq,hv⟩ := irreducible_factor (lacks i h)
    refine ⟨P,hp.mono le_rfl ?_,hq,hv,fun j hj => (h ⟨j,hj⟩).elim⟩
    rw [Fintype.card_option]
    scl only [n,hd,hh]
  choose P hp hq hv hs using step
  let e : Equations idx := ⟨P,fun j => hs _ j rfl⟩
  have hf : e.Fresh := fun i =>
    ⟨hq i, positive_degree ha' (hp i) (hq i).ne_zero (hv i)⟩
  refine ⟨e,hf,⟨?_,hv⟩,hp⟩
  refine isUnit_iff_ne_zero.mpr (mt (ha e.D ?_) hf.ne_D)
  rw [show d^10 * H = d^7 * (d^3 * H) by ring]
  exact size_D hp hd hk (by rwa [Nat.card_eq_fintype_card])
    (by rwa [Nat.card_eq_fintype_card])

end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
