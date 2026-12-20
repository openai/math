module
public import OAI.NumberTheory.BSD.RADCOM.MRP.Record.Selection
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Length
import OAI.NumberTheory.BSD.RADCOM.C05.Perm.ChargeMoment
import OAI.NumberTheory.BSD.RADCOM.C05.Geom.StackWidth

namespace OAI.NumberTheory.BSD.RADCOM.MRP
namespace Selection
open OAI.NumberTheory.HeckeWeil.AR Sheet PermCharge Finset
open scoped BigOperators

variable {K γ κ : ℝ}

/-- Average to find a record, taking penalties for dispersion and arbitrary costs. -/
theorem pick (hK : 0 < K) (hγ : 0 < γ) (hκ : 0 < κ)
    (hsmall : (2 + 2 * K + 2 * K ^ 3) * κ ≤ γ / 2)
    {n m : ℝ} (hn : 0 < n) (hm : 0 < m)
    {R : Type} [Fintype R] {w W d c : R → ℝ}
    (sw : ∑ r, w r = m)
    (sd : ∑ r, d r ≤ K ^ 2 * m)
    (sc : ∑ r, c r ≤ κ * m)
    (sW : γ * n * m - 2 * κ * n * m ≤ ∑ r, W r)
    (hw : ∀ r, 0 ≤ w r) (hd : ∀ r, 0 ≤ d r) (hc : ∀ r, 0 ≤ c r)
    (hW : ∀ r, W r ≤ 2 * K * n * w r) :
    ∃ r, 0 < w r ∧ (γ / 4) * n * w r ≤ W r ∧ d r ≤ κ⁻¹ * w r ∧ c r ≤ w r := by
  have hs : ∑ r, ((γ / 4) * n * w r + 2 * K * n * (c r + κ * d r)) < ∑ r, W r := by
    calc
      _ = (γ / 4) * n * m + 2 * K * n * ((∑ r, c r) + κ * (∑ r, d r)) := by
          rw [sum_add_distrib, ← mul_sum, sw, ← mul_sum, sum_add_distrib, ← mul_sum]
      _ ≤ (γ / 4) * n * m + 2 * K * n * (κ * m + κ * (K ^ 2 * m)) := by gcongr
      _ < γ * n * m - 2 * κ * n * m := by
          linear_combination (n * m) * hsmall + (n * m / 4) * hγ
      _ ≤ _ := sW
  obtain ⟨r, _, hr⟩ := exists_lt_of_sum_lt hs
  have a := hc r
  have b := mul_nonneg hκ.le (hd r)
  have g : 0 ≤ (γ / 4) * n * w r := mul_nonneg (by positivity) (hw r)
  have hg : 0 ≤ 2 * K * n * (c r + κ * d r) := by positivity
  have save : c r + κ * d r < w r := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2 * K * n by positivity)
    exact (lt_of_le_of_lt (le_add_of_nonneg_left g) hr).trans_le (hW r)
  exact ⟨r, lt_of_le_of_lt (add_nonneg a b) save,
    ((le_add_of_nonneg_right hg).trans_lt hr).le,
    (le_inv_mul_iff₀ hκ).mpr ((le_add_of_nonneg_left a).trans save.le),
    (le_add_of_nonneg_right b).trans save.le⟩

variable {C : Sheet} [C.Length] {Λ I : Type} [Fintype Λ] [Fintype I] [DecidableEq I]
  [Nonempty I]

/-- RMS charge norm controls the needed expression (written to specialize both in
accuracy and in per-record width upper bounds). -/
theorem rms (X : C.Stack Λ) (π : Λ → Equiv.Perm I) (n : ℕ) :
    (𝔼 z : Fin n → Signs I, Real.sqrt n * Real.sqrt X.total.rk *
      Real.sqrt (∑ s, (X.part s).rk * (pooled (π s) z) ^ 2)) ≤ n * X.total.rk := by
  let f (z : Fin n → Signs I) := ∑ s, (X.part s).rk * (pooled (π s) z) ^ 2
  have hf z : 0 ≤ f z := sum_nonneg fun s _ => mul_nonneg (X.part s).rk_nonneg (sq_nonneg _)
  have ef : (𝔼 z, f z) = n * X.total.rk := by
    simp only [f, expect_sum_comm, ← mul_expect, expect_pooled_sq, ← sum_mul, X.rk_total]
    exact mul_comm _ _
  rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
  let a := (n : ℝ) * X.total.rk
  have ha : 0 ≤ a := mul_nonneg (Nat.cast_nonneg _) X.total.rk_nonneg
  calc
    _ ≤ 𝔼 z, (2:ℝ)⁻¹ * (a + f z) := by
      refine expect_le_expect fun z _ => ?_
      change Real.sqrt a * Real.sqrt (f z) ≤ _
      linarith [sq_nonneg (Real.sqrt a - Real.sqrt (f z)), Real.sq_sqrt ha, Real.sq_sqrt (hf z)]
    _ = _ := by
      rw [← mul_expect, expect_add_distrib, ef]
      simp [a]
      ring

variable [C.Complete] {n : ℕ}

theorem sum_width [C.Tensor] [C.Rectangle]
    {J : Type} [Fintype J] {t : Test C J} {π : Λ → Equiv.Perm J}
    {P : PermObj C Λ I} {d : Display t P.X π} {ε : ℝ}
    (hp : P.GoodWidth K γ n) (ha : d.Accurate P.F (ε * Real.sqrt n))
    (hε : ε ≤ κ) (hκ : 0 < κ) :
    γ * n * (t.Z.rk * P.X.total.rk) - 2 * κ * n * (t.Z.rk * P.X.total.rk) ≤
      ∑ r, (d.result r P.π P.F).pooledWidth n := by
  let c (z : Fin n → Signs I) s := pooled (P.π s) z
  let norm z := Real.sqrt (∑ s, (P.X.part s).rk * (c z s) ^ 2)
  have hz := t.Z.rk_nonneg
  calc
    _ ≤ t.Z.rk * P.pooledWidth n - 2 * κ * t.Z.rk * (n * P.X.total.rk) := by
      linear_combination t.Z.rk * hp.width_ge
    _ ≤ t.Z.rk * P.pooledWidth n - 2 * κ * t.Z.rk *
        𝔼 z, (Real.sqrt n * Real.sqrt P.X.total.rk * norm z) :=
      sub_le_sub_left (mul_le_mul_of_nonneg_left (rms P.X P.π n) (by positivity)) _
    _ ≤ _ := by
      simp only [PermObj.pooledWidth, Display.result, mul_expect,
        ← expect_sub_distrib, ← expect_sum_comm]
      refine expect_le_expect fun z _ => ?_
      change t.Z.rk * P.X.width P.F (c z) - _ ≤
        ∑ r, (d.Y r).width (d.grade r P.F) (c z)
      have hn : 0 ≤ norm z := Real.sqrt_nonneg _
      have h := (abs_le.mp (ha.width (c z))).1
      change -(_ * norm z) ≤ _ at h
      linear_combination h + (2 * Real.sqrt n * t.Z.rk * Real.sqrt P.X.total.rk * norm z) * hε

theorem width_le (P : PermObj C Λ I) (hK : 0 < K)
    (h : InCap (-(K * Real.sqrt n)) (K * Real.sqrt n) P.F) :
    P.pooledWidth n ≤ 2 * K * n * P.X.total.rk := by
  calc
    _ ≤ 2 * K * 𝔼 z : Fin n → Signs I, (Real.sqrt n * Real.sqrt P.X.total.rk *
        Real.sqrt (∑ s, (P.X.part s).rk * (pooled (P.π s) z) ^ 2)) := by
      rw [mul_expect]
      refine expect_le_expect fun z _ => ?_
      refine (le_abs_self _).trans ((P.X.width_cap h _).trans ?_)
      rw [P.X.size_chargeFlag]
      apply le_of_eq
      ring
    _ ≤ 2 * K * (n * P.X.total.rk) :=
      mul_le_mul_of_nonneg_left (rms P.X P.π n) (by positivity)
    _ = _ := by ring

theorem selects [RecordLaws] (hK : 0 < K) (hγ : 0 < γ) (hκ : 0 < κ)
    (hsmall : (2 + 2 * K + 2 * K ^ 3) * κ ≤ γ / 2) {K' : ℝ} (hK' : K ≤ K') (hsq : κ⁻¹ ≤ K' ^ 2) :
    Selects K γ K' (γ / 4) κ := by
  intro C _ _ _ _ _ _ _ J Λ I _ _ _ _ _ n P t π d ε cost hn hp hz hd ha hε hc sc
  have laws := RecordLaws.laws hd
  let Q r := d.result r P.π P.F
  have disp : (∑ r, (Q r).dispersion) ≤ K ^ 2 * (t.Z.rk * P.X.total.rk) := by
    calc
      _ ≤ t.Z.rk * P.dispersion := laws.sum_dispersion P.π P.F
      _ ≤ _ := by linear_combination t.Z.rk * hp.dispersion_le
  obtain ⟨r, hpos, hw, hd', hc'⟩ := pick hK hγ hκ hsmall (Nat.cast_pos.mpr hn)
    (mul_pos hz hp.pos) laws.sum_rank disp sc (sum_width hp ha hε hκ)
    (fun _ => Ob.rk_nonneg _) (fun _ => expect_nonneg fun _ _ => sq_nonneg _) hc
    (fun r => width_le (Q r) hK (laws.cap r hp.bound))
  have hl := mul_le_mul_of_nonneg_right hK' (Real.sqrt_nonneg (n : ℝ))
  exact ⟨r, ⟨hpos, laws.simple r hp.simple,
    (laws.cap r hp.bound).mono (neg_le_neg hl) hl,
    hd'.trans (mul_le_mul_of_nonneg_right hsq hpos.le),
    hw⟩, hc'⟩

end Selection

public theorem recordSelection [RecordLaws] : RecordSelection where
  selects {K γ} hK hγ := by
    have hk : 0 < K := lt_of_lt_of_le zero_lt_one hK
    let u := 2 + 2 * K + 2 * K ^ 3
    have hu : 0 < u := by unfold u; positivity
    let κ := γ / 2 / u
    have hκ : 0 < κ := by unfold κ; positivity
    have hsmall : u * κ ≤ γ / 2 := (mul_div_cancel₀ _ hu.ne').le
    refine ⟨max K (Real.sqrt κ⁻¹), le_max_left .., γ / 4, by positivity,
      κ, hκ, Selection.selects hk hγ hκ hsmall (le_max_left ..) ?_⟩
    exact (Real.sq_sqrt (inv_nonneg.mpr hκ.le)).symm.le.trans
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right ..) _)

end OAI.NumberTheory.BSD.RADCOM.MRP
