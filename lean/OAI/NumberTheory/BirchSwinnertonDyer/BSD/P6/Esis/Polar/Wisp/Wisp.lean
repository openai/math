module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Wisp.WispBase
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Garden.Tassel

/-!
# Weight one: signed formula
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Wisp

open Garden Edge Y Fleece
open BSD.Modular GF Ell Tate Tinsel
open scoped UpperHalfPlane

def tip (τ : ℍ) : Tip τ where
  t := lveil (q τ)
  tail := by
    have h := (diff_veil (qnorm τ)).analyticAt 0
    have lim : ContinuousAt (lveil (q τ)) 0 :=
      (continuousAt_id.mul h.deriv.continuousAt).div h.continuousAt (by simp [veil_zero])
    have eq : lveil (q τ) 0 = 0 := by simp [lveil]
    simpa only [eq] using lim.tendsto
  step z hz := by
    rw [v_add]
    exact lveil_step (ok_v hz)

lemma wand (τ : ℍ) (w : ℂ) :
    (tip τ).wand w = 1/2 - lfan (q τ) (v w) := by
  rw [Tip.wand, lfan, v_add, v_neg, sub_sub_eq_add_sub]
  rw [add_sub_right_comm]
  rfl

variable {D c : ℕ} [NeZero D] {P : Tile D}

private lemma half (hc : c.Coprime 6) :
    (((c-1)/2 : ℕ) : ℂ) = (c-1)/2 := by
  have odd : Odd c := Nat.coprime_two_right.mp (hc.of_dvd_right (by decide))
  obtain ⟨k,rfl⟩ := odd
  rw [show (2*k+1-1)/2 = k by omega]
  push_cast
  ring

theorem V_aria (hc : c.Coprime 6) (hp : c • P ≠ 0) (M : Label D) (τ : ℍ) :
    V c P M τ =
      -(c:ℂ)^2 * (tip τ).aria (display M P) + c * (tip τ).aria (display M (c • P)) := by
  have h : c • display M P ≠ 0 := by
    rw [← map_nsmul]
    exact (map_ne_zero_iff _ (display M).injective).mpr hp
  have a : display M P ≠ 0 := fun he => h (by rw [he, smul_zero])
  have pow (w : ℂ) : v (c*w) = v w ^ c := by
    rw [v, v, ← Complex.exp_nat_mul, mul_left_comm]
  rw [V_tinsel hc hp M τ _ (Wave.per_loc (display M P) τ), map_nsmul,
    Tip.aria_exp _ _ a, Tip.aria_expand _ _ c h, wand, wand, pow, half hc]
  ring

theorem V_ice (hc : c.Coprime 6) (hp : c • P ≠ 0) (M : Label D)
    {z : ℂ} (hz : 0 < z.im) :
    rho * V c P M z = D * ice 1 (mount M (polarize 1 (bean 0 c P))) z := by
  let τ : ℍ := ⟨z,hz⟩
  change rho * V c P M τ = _ * ice _ _ τ
  rw [V_aria hc hp, Tip.ice_polar (tip τ), sum_bean_smul 0 c P
    (fun Q => (tip τ).aria (display M Q))]
  simp [Rat.smul_def]
  field_simp [NeZero.ne (D:ℂ)]
  ring

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Wisp
