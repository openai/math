module

public import OAI.NumberTheory.Langlands.Degree.Pay

/-!
# Approximate HN transport
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Degree

variable {L : Type*} [CompleteLattice L] [Ranked L]
variable (D : Degree L) {a b c x y : L}

variable [CutOK L] {z m u d : L} {p : ℝ}

/-- Tail estimate for gain lost by intersecting, allowing for
a known piece `d` transverse to `z`. -/
theorem gain_tail
    (hn : ∀ y, D y ≤ 0) (hp : p ≤ 0)
    (hx : D.Paid x) (hm : D.Paid m) (hz : D.Paid z)
    (hmz : m ≤ z) (hdx : d ≤ x) (hdz : d ⊓ z = ⊥) :
    D.gain p x - D.gain p (x ⊓ m) ≤
      p * rk d + D.upside m z p - (D z).toReal := by
  have h₁ : D.gain p (x ⊔ z) - D.gain p z ≤ p * rk d - (D z).toReal := by
    have hg := gap_mono_left hdx z
    rw [gap_eq x z, gap, hdz, rk_bot, sub_zero] at hg
    rw [gain, gain]
    have h : (D (x ⊔ z)).toReal ≤ 0 :=
      EReal.coe_nonpos.mp ((D.coe_of_ne_bot (hx.sup hz)).trans_le (hn _))
    linarith only [mul_le_mul_of_nonpos_left hg hp, h]
  have h₂ := D.gain_sup_inf p (hx.inf hz) hm
  rw [inf_assoc, inf_eq_right.mpr hmz] at h₂
  linarith only [h₁, h₂, D.gain_sup_inf p hx hz,
    D.le_upside p ((hx.inf hz).sup hm) le_sup_right (sup_le inf_le_right hmz)]

/-- Transport estimate for an approximate HN lower piece `x`.
We expect `x` to lie in `m` modulo a diagonal `d` up to a rank error
(the gap on RHS). Goal: replace `m` by the upper part `u` cut out by
the HN threshold at `t`. In our application only that error and
the downside are known to be small in relative units, and `m` varies
with the seam, so we require some uniformity of the tail above `m`.
We arrange this by an intermediary ambient `z` with good height. -/
theorem squeeze
    (hn : ∀ y, D y ≤ 0) (hp : p ≤ 0)
    (hx : D.Paid x) (hu : D.Paid u) (hm : D.Paid m) (hz : D.Paid z)
    (hd : D d = 0)
    (hum : u ≤ m) (hmz : m ≤ z) (hdz : d ⊓ z = ⊥)
    (s t : ℝ) (hbest : D.upside u m t ≤ 0) :
    (t - s) * gap x (d ⊔ u) ≤
      (t - p) * gap x (d ⊔ m)
        + D.downside ⊥ x s + D.upside m z p - (D z).toReal := by
  let w := d ⊔ u ⊔ x
  have hdw : d ≤ w := le_sup_left.trans le_sup_left
  have huw : u ≤ w := le_sup_right.trans le_sup_left
  have hdis {v} (hv : v ≤ z) : d ⊓ v = ⊥ :=
    le_bot_iff.mp ((inf_le_inf le_rfl hv).trans_eq hdz)
  have hadd {v} (hv : v ≤ z) : rk (d ⊔ v) = rk d + rk v := by
    simpa only [hdis hv, rk_bot, add_zero] using rk_sup_add_rk_inf d v
  have huz := hum.trans hmz
  have r₁ : gap x (d ⊔ u) = rk w - (rk d + rk u) := by
    rw [gap_eq, sup_comm x, hadd huz]
  have r₂ : gap x (d ⊔ m) = rk w - rk (w ⊓ m) - rk d := by
    have e : w ⊔ m = x ⊔ (d ⊔ m) := by
      show d ⊔ u ⊔ x ⊔ m = _
      rw [sup_comm _ x, sup_assoc, sup_assoc, sup_eq_right.mpr hum]
    rw [gap_eq, ← e, hadd hmz]
    linarith only [rk_sup_add_rk_inf w m]
  rw [r₁, r₂]
  have hpd : D.Paid d := by simp [Paid, hd]
  have gd : D.gain s d = s * rk d := by simp [gain, hd]
  have low := D.gain_sup_inf s hpd hu
  rw [hdis huz, gd, gain_bot] at low
  have low' : _ ≤ D.gain s w + _ := D.gain_sup_le s (hpd.sup hu) hx
  have hw : D.Paid w := (hpd.sup hu).sup hx
  linarith only [
    low, low', D.gain_tail hn hp hw hm hz hmz hdw hdz,
    D.le_upside t (hw.inf hm) (le_inf huw hum) inf_le_right,
    hbest, D.gain_shift s p w, D.gain_shift t p (w ⊓ m), D.gain_shift t s u]

end OAI.NumberTheory.Langlands.Degree
