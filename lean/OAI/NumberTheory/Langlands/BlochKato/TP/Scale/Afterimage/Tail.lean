module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Flash
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Lift

/-!
# The tail estimate for scaled independence
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Scale

open Filter

namespace Afterimage

/- In lifting through the scale windows we will use common denominators (liftD k)
and scale padding (p), and finite independence with A/B = q. The desired
output radius B is given below, where c is allowed to depend on g. -/

lemma below {a : HZ} (ha : Den a) : a.intReal ≤ M.intReal := by
  have hm : 0 < M := M_pos
  obtain ⟨b, he⟩ := ha.dvd_M
  growth [he, ha.pos, hm, (show (0:HZ) ≤ b from (pos_of_mul_pos_right (he ▸ hm) ha.pos.le).le)]

def budget (k : ℕ) (p : Padding) (c : ℝ) (n : ℕ) : ℝ :=
  (p.val.rep n * c) * liftD k n

structure Fits (k : ℕ) (p : Padding) (c : ℝ) (n : ℕ) : Prop where
  lo : 1 ≤ budget k p c n
  lo' : budget k p c n ≤ q n * budget k p c n
  hi : flash n * (q n * budget k p c n) ≤ (mg n : ℝ)
  price : p.val.rep n * (liftD k n * (flash n : ℝ)) = flash n * budget k p c n / c
  cover : 1 ≤ p.val.rep n * (liftD k n * (q n : ℝ))
  fits : p.val.rep n * (liftD k n * (q n : ℝ)) ≤ q n * budget k p c n

lemma fits {c : ℝ} (hc : 1 ≤ c) (k : ℕ) (p : Padding) :
    ∀ᶠ n in uf.f, Fits k p c n := by
  have den := den_liftD k
  have hi : ∀ᶠ n in uf.f,
      flash n * (q n * (q n * (liftD k n : ℝ))) ≤ (mg n : ℝ) := by
    growth [below (den_flash.mul (den_Q.mul (den_Q.mul den)))]
  have lo : ∀ᶠ n in uf.f, 1 ≤ p.val.rep n ∧ p.val.rep n * c ≤ q n ∧ 1 ≤ (liftD k n : ℝ) := by
    rw [eventually_and, eventually_and]
    refine ⟨?_, ?_, ?_⟩
    · growth [p.property.1]
    · growth [grows_q (p.property.2.mul (qp_std c))]
    · growth [den.one_le]
  filter_upwards [hi,lo] with n hi ⟨hp,hpq,hd⟩
  have hq : 1 ≤ (q n : ℝ) := by exact_mod_cast (q_gt_one n).le
  have h1 : 1 ≤ budget k p c n := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hp hc) hd
  have hp' := zero_le_one.trans hp
  have hd' := zero_le_one.trans hd
  refine ⟨h1, le_mul_of_one_le_left (zero_le_one.trans h1) hq, ?_, ?_, ?_, ?_⟩
  · refine le_trans ?_ hi
    unfold budget
    gcongr
  · rw [budget, eq_div_iff (zero_lt_one.trans_le hc).ne']
    ring
  · exact one_le_mul_of_one_le_of_one_le hp (one_le_mul_of_one_le_of_one_le hd hq)
  · calc
      _ ≤ (q n : ℝ) * budget k p 1 n := by rw [budget]; exact le_of_eq (by ring)
      _ ≤ _ := by unfold budget; gcongr

lemma extend {c : ℝ} (hc : 1 ≤ c) (k : ℕ) (p : Padding) :
    ∃ p' : Padding, uf.cls (budget k p c) ≤ p'.val * ((uf.cls (liftD k)).intReal * 1) := by
  rw [mul_one]
  refine ⟨⟨p.val * uf.std c, one_le_mul_of_one_le_of_one_le p.property.1 ?_,
    p.property.2.mul (qp_std c)⟩, ?_⟩
  · growth [hc]
  · change _ ≤ p.val * uf.std c * _
    unfold budget
    ultra
    exact Eventually.of_forall fun _ => le_rfl

def Affordable (ε C : ℝ) (g : ℕ) : Prop :=
  ∀ᶠ n in uf.f, C * (1 + Real.log (q n) / Real.log g) ≤ ε * unit n

lemma afford (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ g in atTop, Affordable ε C g := by
  have big : ∀ᶠ g : ℕ in atTop, C / (ε/2) ≤ Real.log g :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop _)
  filter_upwards [eventually_gt_atTop 1, big] with g hg hh
  have lg := Real.log_pos (show 1 < (g : ℝ) by exact_mod_cast hg)
  have ineq : C / Real.log g ≤ ε/2 :=
    (div_le_iff₀' lg).mpr ((div_le_iff₀ (half_pos hε)).mp hh)
  filter_upwards [unit_tendsto.eventually (eventually_ge_atTop (C / (ε/2)))] with n hn
  calc
    _ = C + C / Real.log g * unit n := by rw [unit]; ring
    _ ≤ unit n * (ε/2) + ε/2 * unit n := by
      exact add_le_add ((div_le_iff₀ (half_pos hε)).mp hn)
        (mul_le_mul_of_nonneg_right ineq (unit_pos n).le)
    _ = _ := by ring

end Afterimage
end OAI.NumberTheory.Langlands.BlochKato.TP.Scale
