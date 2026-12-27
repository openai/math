module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Coeff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Defs

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Match
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Factors.Factors


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open Modular
open scoped UpperHalfPlane

variable (E : EC ℚ)

/-- The normalized modular form attached to the elliptic curve. -/
def form : ℍ → ℂ := qsum 1 fun n => E.an n

/-- Rule for a sign of the functional equation. -/
def FrickeSign (ε : ℤ) : Prop :=
  (ε = 1 ∨ ε = -1) ∧
  ∀ z w : ℍ, (w:ℂ) = -1 / (E.conductor * (z:ℂ)) →
    E.form w = -(ε:ℂ) * E.conductor * (z:ℂ)^2 * E.form z

private theorem main :
    E.HasConductor E.conductor ∧
    QSeries 1 E.form (fun n => E.an n) ∧
    IsCuspForm (CongruenceSubgroup.Gamma0 E.conductor) 2 E.form ∧
    ∃ ε, FrickeSign E ε := by
    obtain ⟨hc,f,hf,hq,s,hs,hw⟩ := strong_match E
    have eq : E.form = f := funext fun z => (hq z).tsum_eq
    subst f
    refine ⟨hc,hq,hf,-s, by omega, fun z w he => ?_⟩
    let g := Auto.GQ.of 0 (-1) E.conductor 0 (by simpa using E.conductor_pos)
    have gw : g.real • z = w := by
      apply UpperHalfPlane.ext
      rw [Auto.GQ.moeb, he]
      simp [g]
    have h := congrFun hw z
    rw [Auto.GQ.slash_apply, gw] at h
    norm_num [Auto.GQ.det_eq] at h
    have hz : (z:ℂ) ≠ 0 := z.ne_zero
    have hN : (E.conductor:ℂ) ≠ 0 := by exact_mod_cast E.conductor_pos.ne'
    field_simp at h
    push_cast
    linear_combination h

theorem hasConductor : E.HasConductor E.conductor :=
  (main E).1

theorem qSeries_form : QSeries 1 E.form (fun n => E.an n) :=
  (main E).2.1

theorem cusp_form : IsCuspForm (CongruenceSubgroup.Gamma0 E.conductor) 2 E.form :=
  (main E).2.2.1

/-- Root number of the elliptic L-function, via modularity. -/
def rootNumber : ℤ :=
  Classical.epsilon (FrickeSign E)

theorem frickeSign : FrickeSign E E.rootNumber :=
  Classical.epsilon_spec (main E).2.2.2

theorem rootNumber_eq : E.rootNumber = 1 ∨ E.rootNumber = -1 :=
  E.frickeSign.1

/-- Fricke rule at the conductor (explicitly specifying both arguments). -/
theorem fricke (z w : ℍ) (hw : (w:ℂ) = -1 / (E.conductor * (z:ℂ))) :
    E.form w = -(E.rootNumber:ℂ) * E.conductor * (z:ℂ)^2 * E.form z :=
  E.frickeSign.2 z w hw

open Nat (Primes)

theorem factorization_conductor (q : Primes) :
    (E.conductor.factorization q : ℝ) = E.conductorExp q :=
  E.hasConductor.factorization q

theorem degree_two (q : Primes) : E.degree q = 2 ↔ ¬ q.val ∣ E.conductor := by
  rw [degree_two_iff, ← factorization_conductor, Nat.cast_eq_zero]
  rw [Nat.factorization_eq_zero_iff]
  simp [q.prop, E.conductor_pos.ne']

theorem degree_one (q : Primes) :
    E.degree q = 1 ↔ E.conductor.factorization q = 1 := by
  rw [← Nat.cast_inj (R:=ℝ) (m:=E.conductor.factorization q),
    factorization_conductor, conductorExp_eq]
  by_cases h : E.degree q = 0
  · rw [h]; constructor
    · simp
    · intro e; norm_num at e; linarith [E.swan_nonneg q]
  rw [swan_eq_zero _ h]
  have eq : E.degree q = 1 ∨ E.degree q = 2 := by have := E.degree_le q; omega
  rcases eq with e|e <;> rw [e] <;> norm_num

theorem detCoeff_eq (q : Primes) :
    E.detCoeff q = if q.val ∣ E.conductor then 0 else q.val := by
  simp [detCoeff, degree_two]

theorem ap_bad {q : Primes} (h : q.val ∣ E.conductor) :
    E.ap q = 0 ∨ E.ap q = 1 ∨ E.ap q = -1 := by
  have ne : E.degree q ≠ 2 := by simpa [degree_two] using h
  by_cases e : E.degree q = 0
  · exact Or.inl (E.ap_of_zero e)
  · exact Or.inr (E.ap_of_one (by have := E.degree_le q; omega))

/-- Full Hecke convolution rule (even when either index is zero). -/
theorem an_hecke (n d : ℕ) :
    E.an n * E.an d = ∑ e ∈ (n.gcd d).divisors,
      if e.Coprime E.conductor then (e:ℤ) * E.an (n/e * (d/e)) else 0 := by
  exact (Factors.law E).hecke_mask (Factors.pair E) n d _ E.detCoeff_eq

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
