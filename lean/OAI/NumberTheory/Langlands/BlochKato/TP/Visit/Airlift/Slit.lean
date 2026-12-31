module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Sharp
public import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Bound
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Force

/-! Prepayment for the spectator slit. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Airlift

open Real
open scoped ENNReal

variable {E : Point} {X Y : Type} [AddCommGroup X] [Module E.R X]
  [AddCommGroup Y] [Module E.R Y]

private theorem reprice (A : ACloud E X)
    {s r R K : ℝ} (one : 1 ≤ s) (hr : 0 < r) (le : r ≤ R) (k : 0 ≤ K) :
    E.h (A.ball (K*R).toNNReal) (A.ball (r/s).toNNReal) ≤
      A.rank * .ofReal (log (1+K*s) + log (R/r)) := by
  have ps : 0 < s := zero_lt_one.trans_le one
  have pr := hr.trans_le le
  have rr : 1 ≤ R/r := (one_le_div hr).mpr le
  rw [A.h_eq (Real.toNNReal_pos.mpr (by positivity))]
  refine (A.H_upper _).trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _)
  rw [← Real.toNNReal_div (by positivity), NNReal.coe_add, NNReal.coe_one,
      Real.coe_toNNReal _ (by positivity), ← log_mul (by positivity) (by positivity)]
  apply log_le_log (by positivity)
  rw [add_mul, one_mul]
  exact add_le_add rr (le_of_eq (by rw [div_div_eq_mul_div]; ring))

def slitBase (k : ℕ) (s : ℝ) : ℝ := (k:ℝ)/2 + 2 * log (1 + 2^k*s)

theorem slitBase_nonneg (k : ℕ) {s : ℝ} (ps : 0 ≤ s) : 0 ≤ slitBase k s := by
  have nn := log_nonneg (le_add_of_nonneg_right (show 0 ≤ 2^k*s by positivity))
  unfold slitBase
  positivity

/-- Here `v` is *tail* volume (slit missing fraction times seat volume).
Also works on the Long side: there v=0 makes this step free.
-/
theorem pay_slit {A : ACloud E X} {B : ACloud E Y}
    {f : X →ₗ[E.R] Y} {k : ℕ}
    {s r R v : ℝ} (one : 1 ≤ s) (hr : 0 < r) (le : r ≤ R) (hv : 0 ≤ v)
    (lip : A.Bound B f (2^k) (k*v/2))
    (rank : B.rank ≤ .ofReal (2*v))
    {x : X} (hx : x ∈ A.ball R.toNNReal) :
    E.Force (v * (slitBase k s + 2 * log (R/r)))
      (fun m => f (m • x) ∈ B.ball (r/s).toNNReal) := by
  have h := Point.Force.of_h (by positivity) (lip R ((hr.trans_le le).le)) hx
  have l := log_nonneg (le_add_of_nonneg_right
    (show 0 ≤ 2^k*s from mul_nonneg (by positivity) (zero_le_one.trans one)))
  have l' := log_nonneg ((one_le_div hr).mpr le)
  have j := (reprice B one hr le (by positivity : 0 ≤ (2:ℝ)^k)).trans
    (mul_le_mul_left rank _)
  rw [← ENNReal.ofReal_mul (by positivity)] at j
  unfold slitBase
  rw [show v * ((k:ℝ)/2 + 2*_ + 2*_) =
    k*v/2 + 2*v*(log (1+2^k*s) + log (R/r)) by ring]
  refine h.bind fun m hm => (Point.Force.of_h (by positivity) j hm).imp fun n t => ?_
  rw [mul_smul]
  rwa [show f (n • _) = _ from f.map_smul (E.of n) _]

/-- Combined cost: prepay slit at each of `j` coordinates,
then absorb Peel estimate for each coordinate. `v` seat volume. -/
def fare (j k C : ℕ) (v μ s H r R : ℝ) : ℝ :=
  j * ((1-μ)*v * (slitBase k s + 2*log (R/r))) + j*(C*v*exp (-H))

/-- Resulting radius. -/
def offer (k C : ℕ) (s H r : ℝ) : ℝ :=
  r / s * exp (C * (1+H)^2) * (1 + k^4)

theorem long_roof (j k C : ℕ) (V : ℝ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {s h v H R : ℝ}, 0 ≤ s → 0 ≤ h → v ≤ V*h → 0 ≤ H →
      fare j k C v 1 s H 1 R ≤ D*h*exp (-H) ∧
      offer k C s H 1 ≤ exp (D*(1+H)^2)/s := by
  obtain ⟨D,d1,d2,d3⟩ :
      ∃ D : ℝ, 1 ≤ D ∧ j*C*V ≤ D ∧ (C:ℝ)+k^4 ≤ D :=
    ⟨_, le_max_left _ _, le_max_of_le_right (le_max_left _ _),
      le_max_of_le_right (le_max_right _ _)⟩
  refine ⟨D,d1,fun {s h v H R} ps ph b pH => ⟨?_,?_⟩⟩
  · simp only [fare, sub_self, zero_mul, mul_zero, zero_add]
    calc
      _ ≤ j * (C*(V*h)*exp (-H)) := by gcongr
      _ = j*C*V*h*exp (-H) := by ring
      _ ≤ _ := by gcongr
  · rw [offer, mul_assoc, one_div, ← div_eq_inv_mul]
    refine div_le_div_of_nonneg_right ?_ ps
    have u : 1 + (k:ℝ)^4 ≤ exp (k^4) := by simpa only [add_comm] using add_one_le_exp ((k:ℝ)^4)
    refine (mul_le_mul_of_nonneg_left u (exp_pos _).le).trans ?_
    rw [←exp_add, exp_le_exp]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right d3 (sq_nonneg _))
    rw [add_mul]
    gcongr
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith))

theorem back_roof (j k : ℕ) {v₀ s ε : ℝ} (pv : 0 ≤ v₀) (ps : 1 ≤ s) (pe : 0 < ε) :
    ∃ μ : ℝ, 0 < μ ∧ μ < 1 ∧ ∀ C : ℕ,
      ∃ D : ℝ, 1 ≤ D ∧ ∀ {v r R : ℝ}, v ≤ v₀ → 0 < r → r ≤ R →
        fare j k C v μ s 0 r R ≤ D + ε*log (R/r) ∧
        offer k C s 0 r ≤ D*r := by
  obtain ⟨δ,d0,d1,w⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ 2*j*v₀*δ ≤ ε := by
    obtain ⟨δ,d0,d⟩ := exists_between (show 0 < min 1 (ε/(2*j*v₀+1)) by positivity)
    rw [lt_min_iff, lt_div_iff₀ (by positivity)] at d
    exact ⟨δ,d0,d.1, by linarith [d.2]⟩
  refine ⟨1-δ,by linarith,by linarith, fun C => ?_⟩
  obtain ⟨D,one,cost,gain⟩ :
      ∃ D : ℝ, 1 ≤ D ∧ j * (δ*v₀*slitBase k s) + j*(C*v₀) ≤ D ∧ offer k C s 0 1 ≤ D :=
    ⟨_, le_max_left _ _, le_max_of_le_right (le_max_left _ _),
      le_max_of_le_right (le_max_right _ _)⟩
  refine ⟨D,one,fun {v r R} b p le => ⟨?_,?_⟩⟩
  · have nn := slitBase_nonneg k (zero_le_one.trans ps)
    have ln := log_nonneg ((one_le_div p).mpr le)
    rw [fare, sub_sub_cancel, neg_zero, exp_zero, mul_one]
    calc
      _ ≤ j * (δ*v₀*(slitBase k s + 2*log (R/r))) + j*(C*v₀) := by gcongr
      _ = (j*(δ*v₀*slitBase k s) + j*(C*v₀)) + 2*j*v₀*δ*log (R/r) := by ring
      _ ≤ _ := add_le_add cost (mul_le_mul_of_nonneg_right w ln)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right gain p.le)
    unfold offer
    exact le_of_eq (by ring)

end OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Airlift
