module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBasePrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# G iteration: the calendar

One stage at frequency F contains a finite grid of activations; its output
is ready at frequency F^H. The grid size, albeit large, is **absolute**.
As is important for lean terms we make the corresponding ℕ opaque.
Here and below a "cost" means a lower bound on valuation (price).

### Notation

We use only scoped abbreviations for three recurring rational numbers:

* `HG`: ratio of log frequencies;
* `σG`: rate unit;
* `τG`: a tiny spare rate.

They expand as literals, to play nicely with tactics like `rarith`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G

set_option autoImplicit false

public section
noncomputable section

open scoped RealArith

open ZoomCalc Ultra

scoped notation "HG" => (1000000000000000000000000000000 : ℝ)
scoped notation "σG" => (1 / 1000000000000000 : ℝ)
scoped notation "τG" => (1 / 100000000000000000000000000000000000000000000000 : ℝ)

theorem HG_pos : 0 < HG := by rarith
theorem sigma_pos : 0 < σG := by rarith
theorem tau_pos : 0 < τG := by rarith
theorem tau_mul : τG * HG = σG / 100 := by rarith

private opaque count : {n : ℕ // n = 21199999999999999999999999999980} := ⟨_,rfl⟩

/-- Number of activations in a stage. -/
def nAct : ℕ := count.val

theorem nAct_cast : (nAct : ℝ) = 21199999999999999999999999999980 := by
  rw [nAct, count.property, Nat.cast_ofNat]

theorem nAct_pos : 0 < nAct :=
  Nat.cast_pos.mp (by rw [nAct_cast]; rarith)

abbrev Act := Fin nAct

@[expose] section

/-- Price for stage of height k, after i activations. Residual target is
three times this. -/
def fee (k i : ℕ) : ℝ := (1 + i/20) * k

/-- Price of wave data activated in interval i, before other weights. -/
def stake (k i : ℕ) : ℝ := fee k i - k/100

/-- Soft rate (inverse-width cost) after i activations. -/
def pace (i : ℕ) : ℝ := σG * (1 + (i:ℝ)/nAct)

/-- Frequency exponent of a stage slot grid (relative to the
inverse zoom in that stage). -/
def pitchRate (i : ℕ) : ℝ := (pace i + pace (i+1))/2

end

theorem fee_zero (k : ℕ) : fee k 0 = k := by simp [fee]

theorem fee_succ (k i : ℕ) : fee k (i+1) = fee k i + k/20 := by
  unfold fee
  rw [Nat.cast_add, Nat.cast_one]
  rarith

theorem fee_end (k : ℕ) : fee k nAct = HG * (106 * k / 100) := by
  unfold fee
  rw [nAct_cast]
  rarith

theorem fee_mono (k : ℕ) : Monotone (fee k) :=
  monotone_nat_of_le_succ fun i => by
    rw [fee_succ]
    rarith [Nat.cast_nonneg (α:=ℝ) k]

theorem le_fee (k i : ℕ) : ↑k ≤ fee k i :=
  (fee_zero k).symm.le.trans (fee_mono k (Nat.zero_le _))

theorem le_stake (k i : ℕ) : 99 * k / 100 ≤ stake k i := by
  unfold stake
  rarith [le_fee k i]

theorem pace_strict : StrictMono pace :=
  strictMono_nat_of_lt_succ fun i => by
    unfold pace
    rw [nAct_cast, Nat.cast_add, Nat.cast_one]
    rarith

theorem pace_zero : pace 0 = σG := by
  unfold pace; rw [nAct_cast, Nat.cast_zero]; rarith

theorem pace_end : pace nAct = 2 * σG := by
  unfold pace; rw [nAct_cast]; rarith

theorem pace_bounds {i : ℕ} (hi : i ≤ nAct) :
    σG ≤ pace i ∧ pace i ≤ 2 * σG :=
  ⟨pace_zero ▸ pace_strict.monotone (Nat.zero_le _),
    pace_end ▸ pace_strict.monotone hi⟩

theorem pace_lt_pitchRate (i : ℕ) : pace i < pitchRate i := by
  unfold pitchRate
  rarith [pace_strict (Nat.lt_succ_self i)]

theorem pitchRate_lt (i : ℕ) : pitchRate i < pace (i+1) := by
  unfold pitchRate
  rarith [pace_strict (Nat.lt_succ_self i)]

theorem pitchRate_bounds {i : ℕ} (hi : i < nAct) :
    σG < pitchRate i ∧ pitchRate i < 2 * σG :=
  ⟨(pace_bounds hi.le).1.trans_lt (pace_lt_pitchRate i),
    (pitchRate_lt i).trans_le (pace_bounds hi).2⟩

/-! ## Frequency scales in the iteration

Fix `[Zoom]`. Often but not always the frequency is the reciprocal
of the zoom parameter. We write `freqR r` for the (real, family)
frequency whose ratio of logs to this usual frequency is r.
At such a scale the unit F^(-p) reads `mon (r * p)` in K.

* Stage arguments: r = 1.
* Initial construction: r as large as desired.
* Stage output analysis (peeling): r = HG.

In real formulas the argument F will be plain frequency; in K formulas it
will usually be convenient to have r instead.
-/

variable [Zoom]

@[expose] def freqR (r : ℝ) : Hy ℝ := Zoom.big ^ r

section

variable [UIdx]

theorem freqR_pos (r : ℝ) : 0 < freqR r := Real.rpow_pos_of_pos Zoom.big_pos _

theorem freqR_one : freqR 1 = Zoom.big := Real.rpow_one _

theorem freqR_mul (r p : ℝ) : freqR (r*p) = freqR r ^ p := Real.rpow_mul Zoom.big_pos.le ..

theorem freqR_neg_pow (r p : ℝ) : freqR r ^ (-p) = stepR (r*p) := by
  rw [← freqR_mul, freqR, mul_neg]
  rfl

end

theorem reads_neg_pow (r p : ℝ) : Reads (mon (r*p)) (freqR r ^ (-p)) := by
  simp only [freqR_neg_pow]
  exact .mon _

theorem reads_pow (r p : ℝ) : Reads (mon (r*(-p))) (freqR r ^ p) := by
  simpa only [neg_neg] using reads_neg_pow r (-p)

theorem freqR_gt_one {r : ℝ} (hr : 0 < r) : Ev (1 < freqR r) := by
  simpa only [freqR, stepR, neg_zero, Real.rpow_zero, neg_neg] using stepR_lt (neg_neg_of_pos hr)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G
