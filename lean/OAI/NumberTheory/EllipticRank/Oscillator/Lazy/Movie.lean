module
public import OAI.NumberTheory.EllipticRank.Oscillator.Lazy.Dial

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Ramp
open NSA Growth

namespace Drift
open ScaleSeq Igneous Disk Curve
set_option synthInstance.maxSize 4096

theorem slides {g : Scale} {a b : ℕˢ} (h : a ≤ b) (m : g.Mod b)
    (f : ℕˢ → g.R) (lf : Legal f)
    (s : ∀ i, a ≤ i → i < b → f (i+1) ≤ f i) : f b ≤ f a := by
  have h' : g.Mod ((b-a:ℕˢ):ℝˢ) := by
    have : 0 ≤ ((b-a:ℕˢ):ℝˢ) ∧ ((b-a:ℕˢ):ℝˢ) ≤ b := by standardize; exact ⟨by positivity, Nat.cast_le.mpr (by omega)⟩
    trop
  have d := Legal.descend (f:=fun i => f (a+i)) (by legal) h' (fun i hi => by
    rw [← add_assoc]; exact s _ (by cash) (by cash))
  rwa [show a + (b-a) = b by cash,add_zero] at d

theorem pay {g : Scale} {n : ℕˢ} (m : g.Mod n)
    (f : ℕˢ → g.R) (lf : Legal f) (p : g.R)
    (s : ∀ i < n, f i - f (i+1) ≥ p) : g.res n * p ≤ f 0 - f n := by
  have := Scale.small_hFin m
  have e : f n - f 0 ≤ Scale.sum (fun _ : HFin n => -p) := by
    rw [← lf.sum_step]
    exact Scale.sum_mono (by legal) (by legal)
      (fun i => by cash [s (hval i) (by standardize; exact i.isLt)])
  rw [Scale.sum_const, show hcard (HFin n) = n by standardize; simp] at e
  cash

/-- Schedule of frames obtained by lazy taps in descending epochs,
including compatibility and legality requirements. -/
structure Movie (V : Disk scl) (T : Type) [AddCommGroup T] where
  frame : ℕˢ → V.Curve T
  tap : ℕˢ → T
  doubles (i : ℕˢ) (h : i ≤ kTop) : tap (i+1) = tap i + tap i
  compatible (a b) : Compatible (frame a) (frame b)
  legal_nudge : Legal (fun a b => (frame a).nudge (frame b))
  legal_e : Legal (fun a k => (frame a).e (tap k))
  prelude (k : ℕˢ) (hk : k < kTop) (j : ℕˢ) (hj : j < kTop) :
    let a := slot (k+1) + j
    (j ≤ k ∧ Lazy (frame a) (frame (a+1)) (tap (k-j)) (1/2)) ∨
    (k < j ∧ Lazy (frame a) (frame (a+1)) 0 (1/2))
  epilogue (k : ℕˢ) (hk : k < kTop) (j : ℕˢ) (hj : j < repeats) :
    let a := slot (k+1) + kTop + j
    Lazy (frame a) (frame (a+1)) (tap k) R⁻¹

namespace Movie
variable {V : Disk scl} {T : Type} [AddCommGroup T] (q : Movie V T)

def nudge (a b) := (q.frame a).nudge (q.frame b)
def e (a k) := (q.frame a).e (q.tap k)

@[legal] theorem legal_nudge' : Legal q.nudge := q.legal_nudge
@[legal] theorem legal_e' : Legal q.e := q.legal_e

@[cash_rule rhs] theorem nudge_nn (a b) : 0 ≤ q.nudge a b := V.nn ..
@[simp] theorem nudge_self (a) : q.nudge a a = 0 := V.self _
theorem nudge_triangle (a b c) : q.nudge a c ≤ q.nudge a b + q.nudge b c := V.triangle ..
@[cash_rule rhs] theorem e_nn (a k) : 0 ≤ q.e a k := Curve.e_nn ..

def step (a k) := q.e a k - q.e a (k+1)/4

/-- Squared-length cost at the k-th dyadic pitch,
scaled back to units of finest pitch. -/
def energy (a k) := q.e a k * shrinkBy k ^ 2
@[cash_rule rhs] theorem energy_nn (a k) : 0 ≤ q.energy a k := by unfold energy; cash

theorem step_eq (a k) (h : k ≤ kTop) :
    q.step a k = (q.frame a).step (q.tap k) := by
  unfold step e Curve.step
  rw [q.doubles _ h]

theorem energy_step (a k) (h : k ≤ kTop) :
    q.energy a k - q.energy a (k+1) = q.step a k * shrinkBy k ^ 2 := by
  unfold step energy; rw [← shrink_step k h]; ring

theorem step_nn (a k) (h : k ≤ kTop) : 0 ≤ q.step a k := by rw [step_eq _ _ _ h]; cash

@[legal] theorem legal_energy : Legal q.energy := by unfold energy; legal
@[legal] theorem legal_step : Legal q.step := by unfold step; legal

theorem mod_top : scl.Mod kTop := by trop [bounds]
theorem mod_below {a b : ℕˢ} (m : scl.Mod b) (h : a ≤ b) : scl.Mod a := by
  have : 0 ≤ (a:ℝˢ) ∧ (a:ℝˢ) ≤ b := by standardize with h; exact ⟨by positivity,Nat.cast_le.mpr h⟩
  trop

theorem energy_anti (a) {i j} (h : i ≤ j) (b : j ≤ kTop) :
    q.energy a j ≤ q.energy a i := by
  refine slides h (mod_below mod_top b) (q.energy a) (by legal) ?_
  intro k _ l
  exact sub_nonneg.mp ((q.energy_step a k (l.le.trans b)).symm ▸ by
    cash [q.step_nn a k (l.le.trans b)] : 0 ≤ q.energy a k - q.energy a (k+1))

def stretch (k) := scl.res (ruler k)
@[legal] theorem legal_stretch : Legal stretch := by
  unfold stretch; exact Scale.legal_res_of_mod (by legal) (fun _ => by trop)

theorem stretch_id (k) : stretch k ^ 2 * shrinkBy k ^ 2 = 1 := by
  rw [← mul_pow]
  have : stretch k * shrinkBy k = 1 := by unfold stretch shrinkBy; rw [← Scale.res_mul (by trop) (by trop), mul_inv_cancel₀ (by trop),Scale.res_one]
  rw [this]; ring

def gap (a k) := (q.energy a 0 - q.energy a k) * stretch k ^ 2
@[legal] theorem legal_gap : Legal q.gap := by unfold gap; legal

theorem gap_eq (a k) :
    q.energy a 0 = (q.e a k + q.gap a k) * shrinkBy k ^ 2 := by
  unfold gap
  rw [add_mul,mul_assoc,stretch_id]
  unfold energy; ring

theorem gap_nn (a k) (h : k ≤ kTop) : 0 ≤ q.gap a k := by
  unfold gap; cash [q.energy_anti a (by cash : 0 ≤ k) h]

/-- Squared defect allowance: also tracks fine energy lost. -/
def bag (a k) := max (q.step a k) (q.gap a k / R^12)
@[legal] theorem legal_bag : Legal q.bag := by unfold bag; simp only [div_eq_mul_inv]; legal
theorem bag_nn (a k) (h : k ≤ kTop) : 0 ≤ q.bag a k := by unfold bag; cash [q.step_nn a k h]
theorem bag_step (a k) : q.step a k ≤ q.bag a k := le_max_left ..
theorem bag_gap (a k) : q.gap a k ≤ q.bag a k * R^12 :=
  (div_le_iff₀ (by cash : 0 < R^12)).mp (le_max_right ..)

theorem slope (a b k) (h : k ≤ kTop)
    {s : scl.R} (sp : 0 ≤ s) (old : q.step a k ≤ s^2) :
    q.e a k - q.e b k ≤ 4*s*q.nudge a b + 2*s^2 :=
  (q.compatible a b).slope _ sp (by rwa [q.step_eq a k h] at old)

end Movie
end Drift
end OAI.NumberTheory.RankCircuits.Ramp
