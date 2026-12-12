module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Scale.QuadraticBound
public import OAI.AlgebraicGeometry.ZilberPink.Grid.Scale.Growth
import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.SlowClass
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeGrids.Conjugation
import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.SpacePurity
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Helpers.Close
import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.SlowClassProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.RowHeatProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.RowHeatResults

/-!
Gather absolute step and sweep estimates; pair coordinates as functions.

This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.Tuning
open OAI.NumberTheory.Transcendence.PeriodBounds

open SweepEstimates Vec
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.Aura.holds
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.CurtainClaim.holds
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.HeatingClaim.holds
open scoped Aura Compass Kinetic

def off (e : Engine) (s : ℝ) (x y : Pod' e) := (x.Ds s y).toReal + (y.Ds s x).toReal
abbrev debt (e : Engine) := off e (1/8)
abbrev back (e : Engine) (i : Bool) := clamp e.k cutoff (beacon e i)
abbrev Couple (e : Engine) := Bool → Pod' e
def tune (e : Engine) (x : Couple e) : Couple e :=
  let y := step e.k cutoff (x false,x true)
  fun i => cond i y.2 y.1
abbrev Tunable (e : Engine) (x : Couple e) := ∀ i, Ready e (x i)
def fee (e : Engine) (x : Couple e) := flight e (x false) (x true)
def offset (e : Engine) (i : Bool) (x : Pod' e) := dist x (beacon e i)^2

structure ShiftCost (e : Engine) (q : ℝ) : Prop where
  high : 100000 ≤ q
  big : 1 ≤ rho e
  spread (i j) : dist (beacon e i) (beacon e j)^2 ≤ q * rho e
  home (i) : offset e i (back e i) ≤ q
  motion {x : Couple e} (hx : Tunable e x) (i : Bool) :
    let y := tune e x
    max (offset e i (y i)) (fee e y * localShift e) ≤
      q * (localShift e + offset e false (x false) + offset e true (x true))
  turn {x y : Couple e} (hx : Tunable e x) (hy : Tunable e y) :
    |debt e (x false) (y false) - debt e (x true) (y true)| ≤
      q * (1 + fee e x + fee e y)

variable {e : Engine} {x y : Couple e}

lemma ready_back (e : Engine) (i) : Ready e (back e i) := ⟨_,beacon_maxwell _ _,rfl⟩

lemma ready_close : ∃ b, ∀ (e : Engine) (x : Pod' e), Ready e x → x.Close b e.k := by
  obtain ⟨b,f⟩ := clamp_close cutoff
  refine ⟨b, ?_⟩
  rintro e _ ⟨x,hx,rfl⟩
  exact f e.fuel.k_one _

lemma ready_good {u} (h : Ready e u) : u.Localized ∧ u.Maxwell :=
  ⟨h.localized e.fuel.k_one,h.maxwell⟩

lemma ready_edge {u v} (h : Ready e u) (j : Ready e v) : Edge u v :=
  h.edge j e.fuel.k_one

lemma warm (e : Engine) : Warmth e.arena gauge e.k cutoff :=
  HeatingClaim.warmth Meter.canonical e.fuel.k_one _

lemma tunable_out (hx : Tunable e x) : Tunable e (tune e x) := by
  have h := (warm e).preserves (x := (x false,x true)) ⟨hx _,hx _⟩
  rintro (_|_)
  · exact h.1
  exact h.2

lemma flight_nonneg {u v} (h : Ready e u) (j : Ready e v) : 0 ≤ flight e u v :=
  mul_nonneg (zero_le_one.trans e.fuel.k_one) ((Meter.atA Meter.canonical).nonneg (h.arc j e.fuel.k_one))

lemma fee_nonneg (h : Tunable e x) : 0 ≤ fee e x := flight_nonneg (h _) (h _)

lemma flight_tune (hx : Tunable e x) (hy : Tunable e y) (i) :
    flight e (tune e x i) (tune e y i) ≤
      flight e (x false) (y false) + flight e (x true) (y true) + 10000 := by
  have h (i) := flight_nonneg (tunable_out hx i) (tunable_out hy i)
  have a := ((warm e).compares (x := (x false,x true)) (y := (y false,y true))
    ⟨hx _,hx _⟩ ⟨hy _,hy _⟩).2.cost
  have hk := zero_lt_one.trans_le e.fuel.k_one
  have t := mul_le_mul_of_nonneg_left a hk.le
  rw [mul_add,mul_add,mul_add,mul_div_cancel₀ _ hk.ne'] at t
  refine le_trans ?_ t
  cases i
  · exact le_add_of_nonneg_right (h true)
  exact le_add_of_nonneg_left (h false)

lemma debt_tune (hx : Tunable e x) (hy : Tunable e y) :
    debt e (tune e x false) (tune e y false) + debt e (tune e x true) (tune e y true) ≤
      debt e (x false) (y false) + debt e (x true) (y true) + 20000 := by
  let s : ℝ := 1/8
  have hs : 0 ≤ s := by unfold s; norm_num
  have dir {x y : Couple e} (hx : Tunable e x) (hy : Tunable e y) :
      ((tune e x false).Ds s (tune e y false)).toReal +
        ((tune e x true).Ds s (tune e y true)).toReal ≤
      ((x false).Ds s (y false)).toReal + ((x true).Ds s (y true)).toReal + error := by
    have a := ((warm e).compares (x := (x false,x true)) (y := (y false,y true))
      ⟨hx _,hx _⟩ ⟨hy _,hy _⟩).2.defect hs
    have p (i) := (StateSpace.Ds_lt_top hs (ready_good (hx i)).1 (ready_good (hy i)).1).ne
    have f := ENNReal.add_ne_top.mpr ⟨p false,p true⟩
    have q (i) := (StateSpace.Ds_lt_top hs
      (ready_good (tunable_out hx i)).1 (ready_good (tunable_out hy i)).1).ne
    conv_rhs => rw [← ENNReal.toReal_add (p _) (p _),
      ← ENNReal.toReal_ofReal (show 0 ≤ error by unfold error; norm_num),
      ← ENNReal.toReal_add f ENNReal.ofReal_ne_top]
    rw [← ENNReal.toReal_add (q _) (q _)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨f,ENNReal.ofReal_ne_top⟩) a
  unfold debt off
  unfold error s at dir
  linear_combination (dir hx hy) + (dir hy hx)

lemma low_debt {x y : Pod' e} (hx : x.Localized ∧ x.Maxwell) (hy : y.Localized ∧ y.Maxwell) :
    debt e x y ≤ 8 * dist x y ^ 2 + 2 := by
  have self {x : Pod' e} (h : x.Localized ∧ x.Maxwell) : (x.D x).toReal ≤ 1 := by
    rw [StateSpace.RMaxwell_D_self (StateSpace.Maxwell_real h.2) h.1]
    simp
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hs : (0:ℝ) ≤ 1/8 := by norm_num
  have a := step_pad hy.1 hx.1 hs
  rw [dist_comm] at a
  unfold debt off
  linarith only [a,step_pad hx.1 hy.1 hs,self hx,self hy]

lemma off_beacon {x y} (hx : Ready e x) (hy : Ready e y) (i) :
    off e (1/4) x (beacon e i) ≤ debt e x y + (8 * offset e i y + 2) := by
  have hs : (0:ℝ) ≤ 1/8 := by norm_num
  have dir {x z : Pod' e} (ax : x.Localized) (az : z.Localized) :
      (x.Ds (1/4) z).toReal ≤ (x.Ds (1/8) y).toReal + (y.Ds (1/8) z).toReal := by
    have p := (StateSpace.Ds_lt_top hs ax (ready_good hy).1).ne
    have q := (StateSpace.Ds_lt_top hs (ready_good hy).1 az).ne
    rw [← ENNReal.toReal_add p q, show (1:ℝ)/4 = 1/8+1/8 by norm_num]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨p,q⟩) (StateSpace.Ds_triangle hs hs ..)
  obtain ⟨a,h⟩ := beacon_close
  have ax := (ready_good hx).1
  have az := StateSpace.Close.localized (h e i)
  refine le_trans ?_ (add_le_add_right (low_debt (ready_good hy) ⟨az,beacon_maxwell _ _⟩) _)
  unfold debt off
  linear_combination (dir ax az) + (dir az ax)

private lemma spread_bound :
    ∃ u : ℝ, ∀ e, 1 ≤ rho e → ∀ i j, dist (beacon e i) (beacon e j)^2 ≤ u * rho e := by
  obtain ⟨D,b,h⟩ := Theta.beam {1,conjMatrix Unit} (by simp)
    (by simp [abs_det_conjMatrix])
  refine ⟨8*(1+D^2), fun e he i j => ?_⟩
  let z := AmbientSpace.step e.arena .unit (Unit × Bool) 0
  have d (i) : dist (beacon e i).val z ≤ √(rho e) + D := by
    cases i
    · exact (h e).2.1 (conjMatrix Unit) (by simp)
    · simpa only [StateSpace.act_one, beacon] using! (h e).2.1 1 (by simp)
  have d2 : dist (beacon e i) (beacon e j) ≤ 2 * (√(rho e) + D) := by
    rw [two_mul]; exact (dist_triangle_right _ _ z).trans (add_le_add (d i) (d j))
  refine (pow_le_pow_left₀ dist_nonneg d2 _).trans ?_
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left add_sq_le (sq_nonneg _)).trans ?_
  rw [Real.sq_sqrt (zero_le_one.trans he)]
  linear_combination 8 * (le_mul_of_one_le_right (sq_nonneg D) he)

theorem charge : ∃ Q : ℕ, 100000 ≤ Q ∧ ∀ e, ↑Q ≤ e.k → 1 ≤ rho e → ShiftCost e Q := by
  obtain ⟨P,hP⟩ := reactor
  obtain ⟨N,hN⟩ := beacon_clamp
  obtain ⟨u,hu⟩ := spread_bound
  obtain ⟨a,close⟩ := ready_close
  obtain ⟨C,hC⟩ := sweep_bound .unit (by simp) a (1/8) (by norm_num)
  obtain ⟨Q,hQ⟩ := exists_nat_ge (max (max (100000:ℝ) (2*C)) (max u (max P N)))
  simp only [max_le_iff] at hQ
  rcases hQ with ⟨⟨hi,hc⟩,hu',hp,hn⟩
  refine ⟨Q, by exact_mod_cast hi, ?_⟩
  intro e he hr
  refine ⟨hi,hr,fun i j => (hu e hr i j).trans
    (mul_le_mul_of_nonneg_right hu' (zero_le_one.trans hr)),
    fun i => (hN e (hn.trans he) i).trans hn, ?_, ?_⟩
  · intro x hx i
    dsimp only
    obtain ⟨d,f⟩ := hP e (hp.trans he) hr (x false,x true) ⟨hx _,hx _⟩
    rw [add_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hp
      (add_nonneg (zero_le_one.trans (scud_ineq hr).1) (sumSq_nonneg e (x false,x true))))
    refine max_le (le_trans ?_ d) f
    cases i
    · exact le_add_of_nonneg_right (sq_nonneg _)
    exact le_add_of_nonneg_left (sq_nonneg _)
  · intro x y hx hy
    let d (x y : Couple e) (i) := ((x i).Ds (1/8) (y i)).toReal
    have half {x y : Couple e} (hx : Tunable e x) (hy : Tunable e y) :
        |d x y false - d x y true| ≤ C * (1 + fee e x + fee e y) := by
      have h := hC e (by linarith) (x false) (x true) (y false) (y true)
        (ready_edge (hx _) (hx _)) (ready_edge (hy _) (hy _))
        (close _ _ (hx _)) (close _ _ (hx _)) (close _ _ (hy _)) (close _ _ (hy _))
      rw [mul_add e.k, ← add_assoc 1] at h
      exact (le_add_of_nonneg_left (abs_nonneg _)).trans h
    unfold debt off
    rw [add_sub_add_comm]
    refine (abs_add_le ..).trans ((add_le_add (half hx hy) (half hy hx)).trans ?_)
    rw [add_right_comm 1 (fee e y), ← two_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hc (by linarith only [fee_nonneg hx,fee_nonneg hy])

end OAI.AlgebraicGeometry.ZilberPink.Grid.Tuning
