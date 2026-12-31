module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Epoch.Rate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRootPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APIInputs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.PastActionAPIConeAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRootRunAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsErgoWeight

/-!
# Frequency and rate helpers

Tools for using the critical slots in the early-return argument.
In particular `Leak.Band.timeConfined` gives a time-frequency ceiling
modulo negligible error.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Keep shared context of infrastructure/estimates across internal lemmas.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section
open scoped Ultra.Auction

/-!
## Rates for the early estimates

In particular we keep track of a normalization (`allowance`) on
short windows.
-/

section
namespace Front.Epoch
open Ultra RM Years Micro Action Null
open scoped FastInstances FastInstances.Normed

open scoped Years.TimePrice

variable [Request] [Design] [Scene]

private theorem mhuge : Huge 0 m⁻¹ := by
  intro x hx
  obtain ⟨a,ha⟩ := std_zero_iff.mp hx
  price [ha]

namespace Rates

@[scoped price_rule faint 0] theorem faint_gap : 1 ≺[faint] m⁻¹ := mhuge.one_strict

@[scoped price_rule coarse 0] theorem coarse_gap : m⁻¹ ≐[coarse] 1 := mhuge.same_poly

attribute [scoped price_def] allowance Hot

end Rates

open scoped Rates

theorem tiny_of_steps {p x A : Hy ℝ} (hp : Ev (0 < p)) (h : p ≺[faint] 1)
    (hA : A ≲[coarse] 1) (g : ∀ n : ℕ, x ≲[faint] p ^ n * A) :
    x ≺[coarse] 1 := by
  have h₁ : 1 ≺[faint] p⁻¹ := by aprice [hp, h]
  have hh : Huge 0 p⁻¹ := by
    intro r hr
    obtain ⟨a,ha⟩ := std_zero_iff.mp hr
    aprice [hp, h₁, ha]
  have le : coarse ≤ Budget.poly 0 p⁻¹ := (mhuge.poly_le_iff_lt hh).mpr h₁
  have hh' : x ≺[Budget.poly 0 p⁻¹] max 1 |A| := by
    refine hh.strict_poly_iff.mpr ?_
    intro e he
    obtain ⟨a,ha⟩ := std_zero_iff.mp he
    obtain ⟨n,hn⟩ := exists_nat_gt a
    have hg : Ev (p⁻¹ ^ a * |x| < |max 1 (abs A)|) := by
      aprice [hp, h, hn, g n]
    filter_upwards [ha, hg] with u he hu
    rwa [he]
  aprice [hh', le, hA]

variable [Sparse]

theorem M_faint : 1 ≲[faint] M := by
  refine mhuge.bound_subpow_iff.mpr ?_
  intro ε he hp
  obtain ⟨a, ha⟩ := std_zero_iff.mp he
  have h : 0 < a := by price [hp, ha]
  have he : Ev (|1| ≤ m⁻¹ ^ a * |M|) := by price [h]
  filter_upwards [he, ha] with i hi hia
  rwa [hia]

variable [Pace] [Timing] [Span] [GoodSpan]

theorem amp_low (t : Hy ℝ) : Ev (m / 2 ≤ amp t) := by
  price [Timing.mu_lower t, Timing.amp_lower t]

theorem amp_coarse (t : Hy ℝ) : amp t ≐[coarse] 1 := by
  price [amp_low t, Timing.amp_upper t]

theorem allowance_coarse (t : Hy ℝ) : allowance t ≐[coarse] 1 := by
  price [amp_coarse t]

theorem P_coarse (t : Hy ℝ) : P t ≐[coarse] 1 := by
  price [Timing.P_lower t, Timing.P_upper t]

variable {i : HPane}

theorem Hot.high (h : Hot i) : Ev (N ^ (-0.001 : ℝ) / m ≤ P (mark i)) :=
  (Timing.hot _ h).mono fun hp => hp.1

theorem Hot.main (h : Hot i) : Ev (W (mark i) * amp (mark i) = 1) := by
  have e := (Timing.hot _ h).mono fun hp => hp.2
  filter_upwards [e, Timing.main _ e] with u hw he
  rwa [he]

theorem cool (h : ¬ Hot i) : Ev (P (mark i) * amp (mark i) ≤ N ^ (-10 * eps)) := by
  price [h]

theorem W_high (t : Hy ℝ) : W t ≲[coarse] 1 := by
  price [Timing.W_amp t, amp_coarse t]

end Front.Epoch
end

/-!
## Band confinement helpers

Tools for the reversal. This is angular-independent, spectral confinement
of fields, allowing a negligible L² tail. Compare `Confined` in the
input conditions of the action estimates.

Includes `Leak.Band.timeConfined`: temporal confinement on any slightly
wider bandwidth.
-/

open Front.Epoch
open Ultra RM Years Micro Action Null
open scoped FastInstances FastInstances.Normed
open scoped Years.TimePrice Front.Epoch.Rates

section
variable [Request] [Design] [Scene]
variable {I J : Type} {p q : Hy ℝ}
  {f g : Hy (CIdx → ℝ)} {x y : Hy (CField I)}

theorem RM.Moot.dom_ev (h : Moot x) (e : Ev (∀ j, ‖y j‖ ≤ ‖x j‖)) : Moot y := by
  apply RBall.dom h
  intro j
  simp only [Wt.one_apply, one_mul]
  have : Ev (‖y j‖ ≤ ‖x j‖) := e.mono fun h => h j
  aprice [this]

namespace Null.Confined

theorem of_moot (h : Moot x) : Confined f p x := by
  apply h.dom_ev
  refine .of_forall fun j => ?_
  split
  · exact le_rfl
  · simp

theorem zero : Confined (I := I) f p 0 :=
  of_moot RBall.zero

theorem congr (h : Confined f p x) (e : Ev (x = y)) : Confined f p y :=
  RBall.congr h (e.mono fun e => by dsimp only; rw [e])

theorem of_supp (e : Ev (∀ j : CIdx × I, p < f j.1 → x j = 0)) :
    Confined f p x := by
  refine RBall.congr RBall.zero (e.mono fun h => ?_)
  funext j
  split
  · exact (h j ‹_›).symm
  · rfl

theorem add (hx : Confined f p x) (hy : Confined f p y) : Confined f p (x + y) := by
  refine RBall.congr (RBall.add hx hy) (.of_forall ?_)
  intro
  funext j
  simp only [Pi.add_apply]
  split <;> simp

theorem neg (hx : Confined f p x) : Confined f p (-x) := by
  refine RBall.congr (RBall.neg hx) (.of_forall ?_)
  intro
  funext j
  simp only [Pi.neg_apply]
  split <;> simp

theorem sub (hx : Confined f p x) (hy : Confined f p y) : Confined f p (x - y) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

theorem rsmul {a : Hy ℝ} (hx : Confined f p x) (ha : a ≲[coarse] 1) :
    Confined f p (a • x) := by
  have h := RBall.rsmul hx ha
  simp only [mul_one] at h
  refine RBall.congr h (.of_forall ?_)
  intro
  funext j
  simp only [Pi.smul_apply]
  split <;> simp

theorem dom (hx : Confined f p x)
    (e : Ev (∀ j : CIdx × I, q < g j.1 → y j ≠ 0 → p < f j.1 ∧ ‖y j‖ ≤ ‖x j‖)) :
    Confined g q y := by
  apply Moot.dom_ev hx
  refine e.mono fun e j => ?_
  dsimp only
  split
  · by_cases h : y j = 0
    · simp [h]
    · obtain ⟨h1,h2⟩ := e j ‹_› h
      simpa [h1]
  · simp

theorem mono (hx : Confined f p x) (e : Ev (p ≤ q)) : Confined f q x :=
  hx.dom (e.mono fun h _ hi _ => ⟨lt_of_le_of_lt h hi, le_rfl⟩)

omit [Request] [Design] [Scene] in
private theorem apply_congr {X Y : Arr I} {T : MatOp I J} {j : J}
    (h : ∀ i, T.get j i ≠ 0 → X i = Y i) : T X j = T Y j := by
  rw [T.ap_eq, T.ap_eq, pair, pair]
  congr 1
  funext i
  by_cases hi : T.get j i = 0
  · simp [MatOp.col, MatOp.dag, hi]
  · rw [h i hi]

theorem map {T : Hy (COp I J)} (hx : Confined f p x)
    (h : OMB coarse 1 1 T 1)
    (e : Ev (∀ j i, T.get j i ≠ 0 → q < g j.1 → p < f i.1)) :
    Confined g q (T x) := by
  let y : Hy (CField I) := fun j => if p < f j.1 then x j else 0
  have hy : Moot (T y) := by
    have : Moot y := hx
    simpa only [mul_one] using (RBd.ap_right h this)
  apply hy.dom_ev
  refine e.mono fun e j => ?_
  dsimp only
  split
  next hj =>
    have : T x j = T y j := apply_congr fun i hi => by simp [y, e j i hi hj]
    rw [this]
  · simp

theorem fst {z : Hy (CField (I ⊕ J))} (hz : Confined f p z) :
    Confined f p (sumLeft z) := by
  refine hz.map (RBd.of_ball (.of_forall (mbd_sumLeft 1))) (.of_forall ?_)
  intro _ j i h
  classical
  simp [sumLeft, MatOp.reindex_get, unit_apply] at h
  subst i
  exact id

theorem snd {z : Hy (CField (I ⊕ J))} (hz : Confined f p z) :
    Confined f p (sumRight z) := by
  refine hz.map (RBd.of_ball (.of_forall (mbd_sumRight 1))) (.of_forall ?_)
  intro _ j i h
  classical
  simp [sumRight, MatOp.reindex_get, unit_apply] at h
  subst i
  exact id

theorem left (hx : Confined f p x) :
    Confined f p ((@sumLeft I J)† x) := by
  refine hx.map (RBd.of_ball (.of_forall (mbd_sumLeft_dag 1))) (.of_forall ?_)
  intro _ j i h
  classical
  simp [MatOp.dag_get, sumLeft, MatOp.reindex_get, unit_apply] at h
  subst j
  exact id

theorem right (hx : Confined f p x) :
    Confined f p ((@sumRight J I)† x) := by
  refine hx.map (RBd.of_ball (.of_forall (mbd_sumRight_dag 1))) (.of_forall ?_)
  intro _ j i h
  classical
  simp [MatOp.dag_get, sumRight, MatOp.reindex_get, unit_apply] at h
  subst j
  exact id

theorem time (hx : Confined lam p x) : TimeConfined p x :=
  hx.dom (.of_forall fun _ hj _ =>
    ⟨hj.trans_le ((abs_tau_le _).trans (tlam_le_lam _)), le_rfl⟩)

end Null.Confined
end

namespace RM.InCone

variable [Period] [JointAPI] {w : ℝ} {x : Wave}

theorem support_freq (hx : InCone w x) {j : CIdx × WaveIx} (hj : x j ≠ 0) :
    ∃ k, degreeOK (S3.deg j.1.2) k ∧
      coneOK w j.2.1 j.1.1 (waveFreq (S3.deg j.1.2) k) := by
  have ex : ∃ i, (coneCut w).get j i ≠ 0 := by
    by_contra hn
    apply hj
    rw [← hx.fixed]
    suffices (coneCut w) x j = (coneCut w) 0 j from this.trans (by simp)
    exact Null.Confined.apply_congr fun i hi => False.elim (hn ⟨_, hi⟩)
  obtain ⟨i, hi⟩ := ex
  rw [coneCut, spectralCut, csp_eq] at hi
  obtain ⟨ht, hs, hd, k, hk, h⟩ := cjoint_support _ hi
  rw [ht, hs, hd]
  exact ⟨k, hk, of_not_not fun g => h (ite_eq_right g)⟩

theorem support_lam (hx : InCone w x) (hw : w ≤ 0.5)
    {j : CIdx × WaveIx} (hj : x j ≠ 0) :
    lam j.1 ≤ 7 * |tau j.1.1| ∧ lam j.1 ≤ 7 * slam j.1.2 := by
  obtain ⟨k, hk, h⟩ := hx.support_freq hj
  have hi := slam_le_waveFreq hk
  let n := waveFreq (S3.deg j.1.2) k
  have lo : (n : ℝ) ≤ 3 * slam j.1.2 := by
    have : n ≤ 3 * (S3.deg j.1.2 + 1) := by
      have := hk.1
      unfold n waveFreq
      omega
    unfold slam
    exact_mod_cast this
  have ht : abs (|tau j.1.1| - n) ≤ 0.5 * n := by
    have := (abs_abs_sub_abs_le_abs_sub _ _).trans (h.mono hw)
    simpa [n,abs_mul,Sense.abs_val] using this
  obtain ⟨ht1,ht2⟩ := abs_le.mp ht
  have hh : lam j.1 ≤ |tau j.1.1| + slam j.1.2 := by
    have z := lam_sq j.1
    have := slam_pos j.1.2
    apply le_of_sq_le_sq _ (by positivity)
    rw [add_sq, z, sq_abs]
    linarith only [show 0 ≤ 2 * |tau j.1.1| * slam j.1.2 by positivity]
  exact ⟨by linarith only [ht1,hi,hh], by linarith only [ht2,lo,hh,slam_pos j.1.2]⟩

end RM.InCone

variable [Request] [Design] [Scene]

theorem Null.TimeConfined.lam_bound [JointAPI] {p : Hy ℝ} {x : Hy Wave} {w : ℝ}
    (hx : TimeConfined p x) (hw : w ≤ 0.5) (hc : Ev (InCone w x)) :
    Confined lam (7 * p) x :=
  Confined.dom hx (hc.mono fun h _ hj ne =>
    ⟨by linarith only [hj, (h.support_lam hw ne).1], le_rfl⟩)

namespace Leak.Band

variable [BandAPI] {I : Type} [Fintype I] {x : Hy (CField I)} {l p q : Hy ℝ}

private theorem tail {i : Lane} (hx : Band i l p x) (hp : p ≺[faint] q)
    (hq : Ev (0 < q)) {f : Hy (CIdx → ℝ)}
    (hf : ∀ n : ℕ, Ev (∀ j : CIdx × I, q < f j.1 → q ^ n ≤ (i.wt n).val j)) :
    Confined f q x := by
  obtain ⟨A,hA,hw⟩ := hx.reg_width
  have hsize : OBall faint 1 x (max 1 |A|) := hw.ball.trans (by aprice [])
  let y : Hy (CField I) := fun j => if q < f j.1 then x j else 0
  have hg (n : ℕ) : OBall faint 1 y ((|p|/q)^n * max 1 |A|) := by
    have hs := hx.sob hsize (by aprice []) n
    refine (RBall.dom_mul (c := (q^n)⁻¹) hs ?_).trans ?_
    · intro j
      simp only [Wt.one_apply, one_mul]
      by_cases h : Ev (q < f j.1)
      · have hh : Ev (q^n ≤ (i.wt n).val j ∧ ‖y j‖ = ‖x j‖) := by
          filter_upwards [h, hf n] with u hu he
          exact ⟨he j hu, by simp [y,hu]⟩
        aprice [hq, hh]
      · have hh : Ev (‖y j‖ = 0) := by
          filter_upwards [ev_not.mpr h] with u hu
          simp [y,hu]
        aprice [hh]

    · aprice [hq]
  have pn := hx.axes.p_ne
  have hsmall : wnorm 1 y ≺[coarse] 1 :=
    tiny_of_steps (by aprice [hq, pn]) (by aprice [hp, hq]) (by aprice [hA])
      (fun n => (hg n).norm)
  change Moot y
  refine RBall.iff.mpr ⟨(hg 0).fits, ?_⟩
  aprice [hsmall]

/-- Bandwidth implies frequency confinement in time. -/
theorem timeConfined (hx : Bw l p x) (hp : p ≺[faint] q) (hq : Ev (0 < q)) :
    TimeConfined q x := by
  refine tail hx hp hq (fun n => hq.mono fun h j hj => ?_)
  rw [Lane.wt_T, temp_apply, Real.rpow_natCast]
  exact pow_le_pow_left₀ h.le (hj.le.trans (abs_tau_le _)) n

theorem confined (hx : FullBw l p x) (hp : p ≺[faint] q) (hq : Ev (0 < q)) :
    Confined lam q x := by
  refine tail hx hp hq (fun n => hq.mono fun h j hj => ?_)
  rw [Lane.wt_F, full_apply, Real.rpow_natCast]
  exact pow_le_pow_left₀ h.le hj.le n

end Leak.Band

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
