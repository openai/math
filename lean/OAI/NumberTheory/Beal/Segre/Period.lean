module

public import OAI.NumberTheory.Beal.Angle
public import OAI.NumberTheory.Beal.Profile.Covers
public import OAI.NumberTheory.Beal.Profile.Energy

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Segre
open Profile Real

variable (g : Angle) {q k t : ℝ}

private lemma length_loss (hq : 2 ≤ q) :
    log ((1+g.η)/(1-g.η)) ≤ 6*g.η * log q := by
  have lq : 1/2 ≤ log q := calc
    _ = 1 - (2:ℝ)⁻¹ := by norm_num
    _ ≤ log 2 := one_sub_inv_le_log_of_pos (by norm_num)
    _ ≤ _ := log_le_log (by norm_num) hq
  have hp := g.pos
  have hm : 0 < 1 - g.η := by linarith [g.small]
  calc
    _ ≤ (1+g.η)/(1-g.η) - 1 := log_le_sub_one_of_pos (div_pos (by positivity) hm)
    _ ≤ 6*g.η * (1/2) := by
      rw [sub_le_iff_le_add, div_le_iff₀ hm]
      nlinarith [g.small]
    _ ≤ _ := mul_le_mul_of_nonneg_left lq (by positivity)

public lemma periods (hq : 2 ≤ q) (hk : 0 < k) (ht : 0 ≤ t) :
    ∃ D E : Band,
      Covers q E ∧ E.len = log q ∧
      (1 - 6*g.η) * log q ≤ D.len ∧
      (∀ r, 0 < r → r * (D.up 0 t r - 0) ≤ k) ∧
      ∀ b : Bool, EnergyLe (g.side b) (g.side (!b)) g.wide
        (E.up 0 (3*t)) (fun _ => 0) (D.up 0 t) := by
  have hq1 : 1 < q := by linarith
  have hq0 : 0 < q := by linarith
  let c := (1-g.η)/2
  let d := (1+g.η)/2
  have hc3 : 1/3 ≤ c := by unfold c; linarith [g.small]
  have hc : 0 < c := by linarith
  have hd : 0 < d := by unfold d; linarith [g.pos]
  have hcd : d < c*q := calc
    _ < c*2 := by unfold c d; linarith [g.small]
    _ ≤ _ := mul_le_mul_of_nonneg_left hq hc.le
  let a := k/(t+1)
  have ha : 0 < a := div_pos hk (by linarith)
  let E : Band :=
    ⟨d*a/q, d*a, by positivity, div_lt_self (mul_pos hd ha) hq1⟩
  let D : Band :=
    ⟨E.lo/c, a, div_pos E.pos hc, (div_lt_iff₀ hc).mpr <|
      (div_lt_iff₀ hq0).mpr (by linear_combination mul_lt_mul_of_pos_right hcd ha)⟩
  refine ⟨D,E,E.covers hq1 (mul_div_cancel₀ _ hq0.ne').le,?_,?_,?_,?_⟩
  · exact congrArg log (show d*a/(d*a/q) = q by field_simp)
  · have hratio : D.hi/D.lo = q/(d/c) := by
      change a/(d*a/q/c) = _
      field_simp
    rw [Band.len, hratio, log_div hq0.ne' (div_pos hd hc).ne']
    unfold d c
    rw [div_div_div_cancel_right₀ (show (2:ℝ) ≠ 0 by norm_num)]
    linarith only [length_loss g hq]
  · intro r hr
    rw [sub_zero]
    by_cases h : r ∈ D
    · rw [D.up_of_mem _ _ h, max_eq_right ht]
      have := (lt_div_iff₀ (by positivity : 0 < t+1)).mp h.2
      linarith only [this, hr]
    · simpa [D.up_of_notMem _ _ h] using hk.le
  · intro b x hx y hy z hz r₁ r₂ r h₁ _ hr hadd hs
    rw [mul_zero, add_zero]
    by_cases h : r ∈ D
    · have hrad : r₁ ∈ Set.Icc (c*r) (d*r) := by
        cases b
        · exact (g.radii_wide hx hy hz hr.le hadd hs).1
        · exact (g.radii_wide hy hx hz hr.le
            ((add_comm r₂ r₁).trans hadd) ((add_comm ..).trans hs)).2
      have he : r₁ ∈ E :=
        ⟨((div_le_iff₀' hc).mp h.1).trans hrad.1,
         hrad.2.trans_lt (mul_lt_mul_of_pos_left h.2 hd)⟩
      rw [D.up_of_mem _ _ h, E.up_of_mem _ _ he, max_eq_right ht,
        max_eq_right (by positivity), ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ ht
      linarith only [hrad.1, mul_le_mul_of_nonneg_right hc3 hr.le]
    · rw [D.up_of_notMem _ _ h, mul_zero]
      rcases h₁.eq_or_lt with e | h₁
      · rw [← e, zero_mul]
      · exact mul_nonneg h₁.le ((E.window_up ..).toRadial.le h₁)

end OAI.NumberTheory.Beal.Segre
