module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide.Quote
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Cauchy
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide.Model.Tariffs

/-!
# Disk lemmas

Log excess nonnegative; the simple disk uses the identity gauge
and free tariffs.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide

variable {I J W X K : Type} [Field K]

def Gauges.id (I K : Type) [Field K] : Gauges I K where
  Q i := MvPolynomial.X i
  n _ := 1

variable [Fintype I]

lemma Gauges.id_valid (m : Model I J W) (E γ) :
    (Gauges.id I K).Valid m E γ := by
  classical
  have ff i z (h : (Gauges.id I K).Lower i z) : False := by
    simp [Lower,id,MvPolynomial.coeff_X, topTerm] at h
    exact h.1 h.2.symm
  exact
    { pos := fun _ => zero_lt_one
      top := fun i => by simp [id,topTerm]
      triangular := fun i z h => (ff i z h).elim
      strict := fun _ _ _ _ i z h => (ff i z h).elim
      small := fun _ _ _ _ _ => by simp [id,MvPolynomial.coeff_X]; split <;> simp }

variable {g : Gauges I K} {m : Model I J W} {E : Finset Nat.Primes} {γ : Nat.Primes → ℝ}

/-- Lower terms have strictly smaller degree on the principal variable. -/
lemma Gauges.Valid.lt (hg : g.Valid m E γ) (hm : m.Valid) {i z} (hz : g.Lower i z) :
    z i < g.n i := by
  classical
  have h := sub_pos.mp (hg.triangular _ _ hz)
  by_contra! bad
  refine h.not_ge ?_
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  exact (add_le_of_nonpos_left (Finset.sum_nonpos fun j _ =>
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (hm.h_neg j).le)).trans
    (mul_le_mul_of_nonpos_right (by exact_mod_cast bad) (hm.h_neg i).le)

variable [Fintype J] {o : Disk I X K} {y : I → X → K}

lemma Disk.Valid.nonneg (h : o.Valid m y E γ) (hm : m.Valid) (i σ x) :
    0 ≤ o.Y i σ x := by
  have hr j : Real.exp (o.D j σ) ≤ o.radius σ j :=
    le_mul_of_one_le_left (Real.exp_pos _).le (h.permits j).1
  have top : ((o.Q i).map σ).coeff (Finsupp.single i (o.n i)) = 1 := by
    change ((o.Q i).map σ).coeff (o.topTerm i) = 1
    rw [MvPolynomial.coeff_map,h.gauges.top,map_one]
  have bound : o.radius σ i ^ o.n i ≤ Real.exp (o.n i * (o.D i σ + o.Y i σ x)) :=
    Cauchy.leading _ _ _ top (fun z hz hk => by
      by_contra hn
      exact (h.gauges.lt hm ⟨hn,fun hc => hz (by rw [MvPolynomial.coeff_map,hc,map_zero])⟩).not_ge hk)
      (fun j => σ (y j x)) _ (fun j => (Real.exp_pos _).le.trans (hr j))
      _ (fun v hv => h.bound σ x v hv i)
  have h' := (pow_le_pow_left₀ (Real.exp_pos _).le (hr i) (o.n i)).trans bound
  rw [← Real.exp_nat_mul,Real.exp_le_exp,mul_le_mul_iff_right₀
    (by exact_mod_cast h.gauges.pos i)] at h'
  linarith

def Disk.simple (y : I → X → K) (active : I → Finset J)
    (d : I → (K →+* ℂ) → ℝ) : Disk I X K where
  toGauges := Gauges.id I K
  L i := max 1 (2 * (active i).card)
  G _ := 0
  D := d
  Y i σ x := Real.log (5 + 2 * (active i).card) +
    Real.log (max 1 (‖σ (y i x)‖ * Real.exp (-d i σ)))

variable [Nonempty J] [Finite W] [Nonempty W]

lemma Disk.simple_valid (hm : m.Valid) {active} (ha : m.Live active) (d) :
    (Disk.simple y active d).Valid m y E γ where
  gauges := Gauges.id_valid ..
  permits i := Model.permits_zero (hm.h_neg i) ha
  bound σ x v hv i := by
    simp only [simple, Gauges.id, MvPolynomial.map_X, MvPolynomial.eval_X, Nat.cast_one,
      one_mul,Real.exp_add]
    rw [Real.exp_log (by positivity),Real.exp_log (lt_max_of_lt_left zero_lt_one)]
    let z := σ (y i x)
    let r := Real.exp (d i σ)
    have hr : 0 < r := Real.exp_pos _
    let T := max 1 (‖z‖ * Real.exp (-d i σ))
    let l := 2 * ((active i).card : ℝ)
    have hl : 0 ≤ l := by unfold l; positivity
    have hz : ‖z‖ ≤ T * r := by
      rw [← div_le_iff₀ hr]
      simp [T,r,div_eq_mul_inv,Real.exp_neg]
    calc
      ‖v i‖ ≤ ‖v i - z‖ + ‖z‖ := by simpa using norm_add_le (v i - z) z
      _ ≤ max 1 l * r + T * r := add_le_add (hv i) hz
      _ ≤ r * ((5+l) * T) := by
        rw [← add_mul, mul_comm _ r]
        refine mul_le_mul_of_nonneg_left ?_ hr.le
        nlinarith [show 1 ≤ T from le_max_left .., show max 1 l ≤ 1 + l by
          exact max_le (by linarith) (by linarith)]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide
