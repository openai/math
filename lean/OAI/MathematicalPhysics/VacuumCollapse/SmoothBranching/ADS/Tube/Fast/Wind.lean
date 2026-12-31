module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.FastAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Fast.ZeroIVP

/-!
# Energy estimate in frequency variables

For our time ODE, the large term will be skew (a frequency-dependent
phase). Rotate it away before applying Grönwall. We obtain sharp
bounds on values, then induct for derivatives on the frequency side.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Fast

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix DecArith FilterAll
open CEFE Ultra
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise Fleet

sb_fix_matrix

open Filter Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma norm_spin (θ : ℝ) (u : CX E) : ‖spinC θ u‖ ≤ 2 * ‖u‖ := by
  have h : ‖rotC u‖ = ‖u‖ := by
    simp [Prod.norm_def, rotC, max_comm]
  rw [spinC, scaleC_eq, unitC]
  apply (norm_add_le ..).trans
  simp only [norm_smul, Real.norm_eq_abs, h]
  rw [← add_mul]
  gcongr
  exact (add_le_add (Real.abs_cos_le_one _) (Real.abs_sin_le_one _)).trans (by norm_num)

private lemma norm_spun (θ : ℝ) (u : CX E) : ‖u‖ ≤ 2 * ‖spinC θ u‖ := by
  simpa only [← spinC_add, neg_add_cancel, spinC_zero] using norm_spin (-θ) (spinC θ u)

private lemma spin_deriv [FiniteDimensional ℝ E] {u : ℝ → CX E} {u' : CX E} {p : ℝ → ℝ}
    {a t : ℝ} (du : HasDerivAt u u' t) (dp : HasDerivAt p a t) :
    HasDerivAt (fun s => spinC (p s) (u s)) (spinC (p t) (u' + a • rotC (u t))) t := by
  have d := (cd_unitC.differentiable (by simp) (p t)).hasFDerivAt.comp_hasDerivAt t dp
  rw [fderiv_unitC] at d
  rw [(spinC_lin _).map_add, (spinC_lin _).map_smul, spinC_rot,
    show rotC (spinC (p t) (u t)) = scaleC (rotC (unitC (p t))) (u t)
      from (biC_rot_left biSMul _ _).symm,
    ← scaleC_bi.smul_left]
  exact ContinuousLinearMap.hasDerivAt_of_bilinear (B := scaleC_bi.toContinuousBilinearMap)
    (fun _ => d) (fun _ => du)

private lemma bound_gronwall {d K e t T : ℝ} (hd : 0 ≤ d) (hK : 0 < K) (he : 0 ≤ e)
    (ht : 0 ≤ t) (hT : t ≤ T) :
    gronwallBound d K e t ≤ Real.exp (K*T) * (d + t*e) := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(K*t))) (Real.exp_pos (K*t)).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  rw [gronwallBound_of_K_ne_0 hK.ne']
  refine le_trans ?_ (show Real.exp (K*t) * (d+t*e) ≤ _ from by gcongr)
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left h he]

def cost (K T : ℝ) := 4 * Real.exp (4*K*T)

private lemma energy [FiniteDimensional ℝ E] {u u' : ℝ → CX E} {p : ℝ → ℝ}
    {a t K T e : ℝ}
    (hat : a ≤ t) (hT : t-a ≤ T) (hK : 0 < K) (he : 0 ≤ e)
    (du : ∀ s, HasDerivAt u (u' s) s)
    (cp : Continuous p)
    (bound : ∀ s ∈ Set.Icc a t, ‖u' s + p s • rotC (u s)‖ ≤ K * ‖u s‖ + e) :
    ‖u t‖ ≤ cost K T * (‖u a‖ + (t-a) * e) := by
  let φ s := ∫ r in a..s, p r
  have dφ (s) : HasDerivAt φ (p s) s := intervalIntegral.integral_hasDerivAt_right
    (cp.intervalIntegrable ..) (cp.stronglyMeasurableAtFilter ..) cp.continuousAt
  let v s := spinC (φ s) (u s)
  let v' s := spinC (φ s) (u' s + p s • rotC (u s))
  have dv (s) : HasDerivAt v (v' s) s := spin_deriv (du s) (dφ s)
  have hb (s) (hs : s ∈ Set.uIcc a t) : ‖v' s‖ ≤ 4*K*‖v s‖ + 2*e := by
    rw [Set.uIcc_of_le hat] at hs
    calc
      _ ≤ 2 * _ := norm_spin _ _
      _ ≤ 2 * (K * ‖u s‖ + e) := by gcongr; exact bound s hs
      _ ≤ 2 * (K * (2 * ‖v s‖) + e) := by gcongr; exact norm_spun _ _
      _ = _ := by ring
  have g := norm_le_gronwall (fun s _ => (dv s).hasDerivWithinAt) (norm_spin _ _) hb
  rw [abs_of_nonneg (sub_nonneg.mpr hat)] at g
  calc
    ‖u t‖ ≤ 2 * ‖v t‖ := norm_spun _ _
    _ ≤ 2 * (Real.exp (4*K*T) * (2*‖u a‖+(t-a)*(2*e))) := by
      gcongr
      exact g.trans (bound_gronwall (by positivity) (by positivity)
        (by positivity) (sub_nonneg.mpr hat) hT)
    _ = _ := by unfold cost; ring

variable [Setup]

abbrev Rate := Signal →L[ℝ] Signal

/-- Hypotheses on the frequency-side coefficient. We have the symbol
estimates of a Coat. And the non-skew part is strictly bounded.
-/
structure Stable (A : HF Rate) : Prop where
  coat : Coat 0 A
  skew : ∃ K : ℝ, 0 < K ∧ Ev (∃ p : Fld ℝ, Continuous p ∧
    ∀ z ∈ slab, ∀ u, ‖A z u - p z • rotC u‖ ≤ K * ‖u‖)

def Interval (a t : Hy ℝ) :=
  Ev (firstTime ≤ a ∧ a ≤ t ∧ t ≤ topTime)

variable {a t : Hy ℝ} {x : Hy (V 3)} {z : Hy (V 4)}

lemma Interval.slab (h : Interval a t) {s : Hy ℝ} (hs : Ev (s ∈ Set.Icc a t)) :
    Ev (tx s x ∈ slab) :=
  filter_all _ => ⟨(¡h).1.trans (¡hs).1, (¡hs).2.trans (¡h).2.2⟩

lemma interval_start (hz : Ev (z ∈ slab)) : Interval firstTime (z 0) :=
  filter_all _ => ⟨le_rfl, ¡hz⟩

variable [Ready]

lemma Interval.le (h : Interval a t) : Ev (‖t-a‖ ≤ 1) := by
  filter_upwards [h, span] with i hi hp
  rcases hi with ⟨h₁,h₂,h₃⟩
  rw [Real.norm_of_nonneg (sub_nonneg.mpr h₂)]
  unfold topTime at h₃
  darith [h₁, h₃, hp.after]

lemma Interval.length (h : Interval a t) : Size 0 (t-a) :=
  (Size.const (1 : ℝ)).smaller (.of_le (.of_forall (norm_nonneg _)) h.le)

namespace Stable
open SmoothBranching.Extensions
open scoped Toll.Tactic RealArith

variable {A : HF Rate} {u : HF Signal} {v c d : ℝ}

/-- Pointwise ODE estimate. `u` can have nonzero initial data. -/
lemma step (hA : Stable A) (hu : Ev (ContDiff ℝ ∞ u))
    (h : Interval a t) (hlen : Size d (t-a))
    (hi : Size v (u (tx a x)))
    (hf : ∀ s : Hy ℝ, Ev (s ∈ Set.Icc a t) → Size c (wind A u (tx s x)))
    (hv : v ≤ d + c) :
    Size v (u (tx t x)) := by
  have hc : Ev (Continuous (wind A u)) := by
    filter_upwards [hu, hA.coat.cd] with i u A
    exact ((u.pd 0 (by simp)).add (A.clm_apply u)).continuous
  have hm : Ev (∃ r ∈ Set.Icc a t, IsMaxOn (fun s => ‖wind A u (tx s x)‖) (Set.Icc a t) r) :=
    filter_all _ => isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (¡h).2.1)
      ((¡hc).comp (continuous_id.tx continuous_const)).norm.continuousOn
  obtain ⟨r, hr⟩ := ev_exists.mp hm
  obtain ⟨K,hK,hp⟩ := hA.skew
  have hl : Size v (cost K 1 * (‖u (tx a x)‖ + (t-a) * ‖wind A u (tx r x)‖)) := by
    have Q : Size (d+c) ((t-a) * ‖wind A u (tx r x)‖) := by
      toll [hlen, (hf r (ev_and.mp hr).1).norm]
    toll [Size.const (cost K 1), hi.norm, Q.mono hv]
  apply hl.smaller
  refine .of_le (.of_forall (norm_nonneg _)) ?_
  filter_upwards [h, h.le, hu, hr, hp] with i hi hl hd hm he
  obtain ⟨p,hp,hk⟩ := he
  refine energy (p := fun s => p (tx s x)) hi.2.1 ((Real.le_norm_self _).trans hl) hK (norm_nonneg _)
    (fun s => hasDerivAt_tx_left ((hd.differentiable (by simp)) (tx s x)))
    (hp.comp (continuous_id.tx continuous_const)) ?_
  intro s hs
  have hy : tx s x ∈ slab := ⟨hi.1.trans hs.1, hs.2.trans hi.2.2⟩
  let y := tx s x
  change ‖pd 0 u y + p y • rotC (u y)‖ ≤ _
  rw [show pd 0 u y + p y • rotC (u y) = wind A u y - (A y (u y) - p y • rotC (u y)) by
    unfold wind; abel, add_comm (K * _)]
  exact (norm_sub_le ..).trans (add_le_add (hm.2 hs) (hk _ hy _))

/-- A variant useful for the bootstrap. Combines a short-time
forcing estimate with an improved value bound later.
Take d=0 also to get the basic estimate on values.
-/
lemma gain (hA : Stable A) (hu : Ev (ContDiff ℝ ∞ u)) (hd : d ≤ b/3)
    (hi : ∀ x : Hy (V 3), Size d (u (tx firstTime x)))
    (hf : ∀ y : Hy (V 4), Ev (y ∈ slab) → Size 0 (wind A u y))
    (hf' : ∀ y : Hy (V 4), Ev (y ∈ slab ∧ separated ≤ y 0) → Size d (wind A u y))
    (hz : Ev (z ∈ slab)) :
    Size d (u z) := by
  have early (t : Hy ℝ) (ht : Interval firstTime t) (he : Ev (t ≤ separated)) :
      Size d (u (tx t (sp z))) := by
    have hm : Size (b/3) (separated - firstTime) := by
      have he : Size (b/3) (w^(b/3) + 2 * w^b) := by
        toll [Size.wp (b/3), Size.const (2 : ℝ), (Size.wp b).mono (show b/3 ≤ b by darith [Setup.b_pos])]
      exact he.congr (.of_forall (by intro; unfold separated firstTime τ; ring))
    have hl : Size (b/3) (t - firstTime) :=
      hm.smaller (.of_le (.of_forall (norm_nonneg _)) (filter_all _ =>
        (Real.norm_of_nonneg (sub_nonneg.mpr (¡ht).2.1)).trans_le
          (sub_le_sub_right ¡he _)))
    exact hA.step hu ht hl (hi _) (fun _ hs => hf _ (ht.slab hs)) (by rwa [add_zero])
  suffices Size d (u (tx (z 0) (sp z))) by simpa only [tx_sp]
  by_cases he : Ev (z 0 ≤ separated)
  · exact early _ (interval_start hz) he
  have ht : Interval separated (z 0) :=
    filter_all _ => ⟨crossing_after.le.trans (le_add_of_nonneg_right (wppos _).le),
      le_of_not_ge ¡(ev_not.mpr he), (¡hz).2⟩
  have hl : Interval firstTime separated :=
    filter_all _ => ⟨le_rfl, (¡ht).1, (¡ht).2.1.trans (¡ht).2.2⟩
  exact hA.step hu ht ht.length (early _ hl (.of_forall le_rfl))
    (fun _ hs => hf' _ ((ht.slab hs).and (filter_all _ => (¡hs).1))) (by rw [zero_add])

lemma bud_zero (hA : Stable A) (hu : Ev (ContDiff ℝ ∞ u))
    (hi : Ev (∀ x, u (tx firstTime x) = 0))
    (hf : Bud 0 v (wind A u)) : Bud 0 v u := by
  refine ⟨hu, fun z hz => ?_⟩
  let h := interval_start (ev_and.mp hz).1
  suffices ∀ c : ℝ, c = v ∨ ¬NearAxis z → Size c (u z) from
    ⟨this _ (.inl rfl), fun hn c => this c (.inr hn)⟩
  intro c hc
  suffices Size c (u (tx (z 0) (sp z))) by simpa only [tx_sp]
  refine hA.step hu h h.length (Size.zero.congr (filter_all _ => ((¡hi) _).symm))
    (c := c) (fun s hs => ?_) (by rw [zero_add])
  have eq [UIdx] : transverse (tx s (sp z)) = transverse z := by ext i; fin_cases i <;> rfl
  have ho : OnBox (tx s (sp z)) :=
    (h.slab hs).and (by simpa only [WithinBox, eq] using (ev_and.mp hz).2)
  rcases hc with rfl|hn
  · exact (hf.2 _ ho).1
  · exact (hf.2 _ ho).2 (by simpa only [NearAxis, eq]) _

lemma bud (hA : Stable A) (hu : Ev (ContDiff ℝ ∞ u))
    (hi : Ev (∀ x, u (tx firstTime x) = 0))
    {n : ℕ} (hf : Bud n v (wind A u)) : Bud n v u := by
  induction n generalizing v u with
  | zero => exact hA.bud_zero hu hi hf
  | succ n ih =>
    have h := ih hu hi hf.lower
    refine ⟨h, fun i => ?_⟩
    cases i using Fin.cases with
    | zero =>
      have m : Bud n v (fun z => A z (u z)) :=
        (Bud.bi (.id ℝ _) hA.coat h).mono (by rw [zero_add])
      exact ((hf.lower.sub m).mono (sub_le_self _ (pay_nn _))).congr
        (.of_forall (funext fun z => add_sub_cancel_right ..))
    | succ i =>
      let j := i.succ
      apply ih (filter_all _ => (¡hu).pd _ (by simp))
      · filter_upwards [hi, hu] with k he hd x
        rw [← pd_tx_right (hd.differentiable (by simp) _),
          show (fun y => u (tx firstTime y)) = 0 from funext he, pd_zero]
      have m : Bud n (v-pay j) (fun z => pd j A z (u z)) :=
        (Bud.bi (.id ℝ _) (hA.coat.pd j) h).mono (by rarith)
      apply ((hf.2 j).sub m).congr
      filter_upwards [hu, hA.coat.cd] with k hd ha
      funext z
      have d := hd.differentiable (by simp) z
      have da := ha.differentiable (by simp) z
      simp only [Pi.sub_apply, wind]
      have d' : ContDiff ℝ ∞ (pd 0 u) := hd.pd _ (by simp)
      rw [show wind A u = pd 0 u + fun y => A y (u y) from rfl,
        pd_add (d'.differentiable (by simp) z) (da.clm_apply d),
        pd_clm_apply da d, pd_comm (hd.contDiffAt.of_le (by exact WithTop.coe_le_coe.mpr le_top)) j]
      abel

lemma output (hA : Stable A) {f : HF Signal} (hf : Sharp v f) :
    Sharp v (ride A f) := by
  have b : Ev (Boxed (ride A f)) := filter_all _ => Ride.box ¡hA.coat.cd ¡hf.box
  exact sharp_of b fun n =>
    hA.bud (filter_all _ => (¡b).cd) (.of_forall Ride.init)
      ((hf.bud n).congr (filter_all _ => (Ride.solves ¡hA.coat.cd ¡hf.cd).symm))

omit [Ready] in
lemma wind_ghost (hA : Stable A) (hu : Ghost Sharp u) : Ghost Sharp (wind A u) := by
  intro v
  unfold wind
  exact (((hu (v + pay 0)).pd 0).mono (show v ≤ _ by rarith)).add
    ((Sharp.bi (.id ℝ _) hA.coat (hu v)).mono (by rw [zero_add]))

end Stable

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Fast
