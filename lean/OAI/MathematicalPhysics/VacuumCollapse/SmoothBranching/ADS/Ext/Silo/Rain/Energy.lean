module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Rain.Run
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Rain.Flywheel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Screw.BridgeTimeLaws
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeSpeed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Passing to approximate optical integrals

For ADS `roptic`. We deliberately ask for estimates on a section
(unit momenta), and only through a growing time window.

* Per-step test, including exact agreement with axial momentum on
  seam regions;
* Swapping from approximate to final metric. First-order distance
  beats energy-derivative cost and target drift even after synchronizing
  lanes against one common year clock;
* Changing rotating frame. Hamiltonian computation uses only the null
  root with its positive orientation and a feature special to rotations
  (conservation of axial momentum by the frame map).

`Power` captures the result in one lane; we glue the energies at the end.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Rain

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open Sky.Photon _root_.Set Function _root_.Filter Ultra Stage
open scoped FastInstances FastInstances.Normed
open scoped _root_.Matrix _root_.ContDiff Topology Matrix.Norms.Elementwise FastInstances.Elementwise

/-! ## Boundedness of jets -/

theorem band_shell : Band ⊆ shell := by
  rintro x hx
  change |rad (sp x) - 3| ≤ 0.1 at hx
  obtain ⟨hl, hu⟩ := abs_le.mp hx
  change rad (sp x) ∈ Ioo 2.7398 3.2602
  constructor <;> linarith

theorem band_compact {a b : ℝ} :
    IsCompact {x ∈ Band | x 0 ∈ Icc a b} := by
  let s := {x : V 3 | |rad x - 3| ≤ 0.1}
  have hc : IsCompact s := by
    refine (isCompact_rad_le 4).of_isClosed_subset
      (isClosed_le (continuous_rad.sub continuous_const).abs continuous_const) ?_
    intro x hx
    change |rad x - 3| ≤ 0.1 at hx
    change rad x ≤ 4
    linarith [(abs_le.mp hx).2]
  have h : {x ∈ Band | x 0 ∈ Icc a b} = (fun z => tx z.1 z.2) '' ((Icc a b) ×ˢ s) := by
    ext x
    constructor
    · exact fun hx => ⟨(x 0, sp x), ⟨hx.2,hx.1⟩, tx_sp x⟩
    · rintro ⟨⟨t,y⟩,⟨ht,hy⟩,rfl⟩
      refine ⟨?_, ht⟩
      change sp (tx t y) ∈ s
      rw [sp_tx]
      exact hy
  rw [h]
  exact (isCompact_Icc.prod hc).image (continuous_fst.tx continuous_snd)

section

/-- Time periodicity. -/
def periodic (g : Cloth ℝ) (T : ℝ) : Prop :=
  Periodic g (Pi.single 0 T)

variable {g g' : Cloth ℝ} {T : ℝ}

theorem periodic.sub (h : periodic g T) (h' : periodic g' T) :
    periodic (g-g') T := Periodic.sub h h'

theorem periodic.zsmul (h : periodic g T) (n : ℤ) :
    periodic g (n • T) := by rw [periodic, Pi.single_smul]; exact Periodic.zsmul h n

theorem periodic.roll (h : periodic g T) (hT : 0 < T) (p : V 4) :
    ∃ v : V 4, sp (p+v) = sp p ∧ (p+v) 0 ∈ Icc 0 T ∧ (fun z => g (z+v)) = g := by
  obtain ⟨n, hn⟩ := (existsUnique_add_zsmul_mem_Ico hT (p 0) 0).exists
  rw [zero_add] at hn
  refine ⟨Pi.single 0 (n • T), ?_, ?_, funext (h.zsmul n)⟩
  · rw [sp_add, sp_single_zero, add_zero]
  · rw [Pi.add_apply, Pi.single_eq_same]
    exact ⟨hn.1, hn.2.le⟩

theorem periodic.jnorm_bound (h : periodic g T) (hT : 0 < T) {k : ℕ} {C : ℝ}
    (b : ∀ p ∈ shell, |p 0| ≤ T → jnorm k g p ≤ C) :
    ∀ p ∈ shell, jnorm k g p ≤ C := by
  intro p hp
  obtain ⟨v, he, ht, hg⟩ := h.roll hT p
  rw [← hg, jnorm_comp_add_right]
  apply b
  · change rad (sp (p+v)) ∈ Ioo 2.7398 3.2602
    rw [he]
    exact hp
  · rw [abs_of_nonneg ht.1]
    exact ht.2

theorem periodic.compact (h : periodic g T) (hT : 0 < T)
    (cd : ∀ p ∈ Band, ContDiffAt ℝ ∞ g p) :
    IsCompact (jet g '' Band) := by
  have he : jet g '' Band = jet g '' {x ∈ Band | x 0 ∈ Icc 0 T} := by
    refine Subset.antisymm ?_ (image_mono fun _ hx => hx.1)
    rintro _ ⟨p,hp,rfl⟩
    obtain ⟨v, he, ht, hg⟩ := h.roll hT p
    refine ⟨p+v, ⟨?_,ht⟩, ?_⟩
    · change |rad (sp (p+v)) - 3| ≤ 0.1
      rw [he]
      exact hp
    · rw [jet, jet, congrFun hg p, ← fderiv_comp_add_right, hg]
  rw [he]
  exact band_compact.image_of_continuousOn fun x hx =>
    ((cd _ hx.1).continuousAt.prodMk
      ((cd _ hx.1).continuousAt_fderiv (by simp))).continuousWithinAt

end

open scoped Pointwise in
theorem Run.compact [Request] [Design] [Forecast] [Block] [Play] [UIdx] [Forecast.Ready]
    {l : Lane} {h : Hall ℝ} {v : Cloth ℝ} {f : ℕ → Cloth ℝ}
    (r : Run l h v f) {T : ℝ} (hT : 0 < T) (hp : periodic v T) :
    ∃ k, IsCompact k ∧ (∀ a ∈ k, Sliced a.1) ∧ jet (endState f) '' Band ⊆ k := by
  have hd : ∀ x ∈ Band, ContDiffAt ℝ ∞ v x :=
    r.start ▸ fun x hx => (r.note 0).cd x (band_shell hx)
  have hc := hp.compact hT hd
  have he : IsClosed {j : MatrixJet | j.1.IsSymm} :=
    isClosed_eq continuous_fst.matrix_transpose continuous_fst
  refine ⟨_, ((isCompact_closedBall 0 (h.d ^ aim h.lane)).add hc).inter_right he, ?_, ?_⟩
  · rintro _ ⟨⟨j,hj,_,⟨x,hx,rfl⟩,rfl⟩,hs⟩
    refine r.space.safety _ (band_shell hx) _ hs ?_
    rw [Prod.fst_add, jet, add_sub_cancel_right]
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def] at hj
    exact (max_le_iff.mp hj).1
  · rintro _ ⟨x,hx,rfl⟩
    have hx' := band_shell hx
    refine ⟨mem_add.mpr ⟨_,?_,_,⟨x,hx,rfl⟩,sub_add_cancel ..⟩, (r.sliced hx').isSymm⟩
    rw [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm]
    exact (dist_jet ((r.state.cd x hx').differentiableAt (by simp))
      ((hd x hx).differentiableAt (by simp))).trans <|
      (jnorm_mono (s_pos (by decide))).trans (r.close hx')

/-! ## Point tests -/

structure Slit (s η : ℝ) (z : Pt) : Prop where
  band : z.1 ∈ Band
  radial : R s z.1 ∈ Icc 0.0001 0.102
  unit : rad z.2 = 1
  cone : signal s z ≤ η

theorem Slit.ne {s η : ℝ} {z : Pt} (h : Slit s η z) : z.2 ≠ 0 :=
  rad_pos_iff.mp (by rw [h.unit]; exact zero_lt_one)

/-- Cost `a`, residual `e`. -/
structure Needle (s b a e : ℝ) (g : Field4) (Y : Pt → ℝ) (z : Pt) : Prop where
  diff : DifferentiableAt ℝ Y z
  lower : b ≤ |Y z|
  transition : R s z.1 ≤ 0.0005 ∨ 0.098 ≤ R s z.1 →
    abs (|Y z| - |pPhi z|) ≤ 0.0001
  cost : ‖fderiv ℝ Y z‖ ≤ a
  euler : |fderiv ℝ Y z (0,z.2) - Y z| ≤ e
  drift : |fderiv ℝ Y z (flow g z)| ≤ e

section
variable {s b a e : ℝ} {g : Field4} {Y : Pt → ℝ} {z : Pt}

theorem Needle.congr {g' : Field4} {Y' : Pt → ℝ}
    (h : Needle s b a e g Y z)
    (hg : g' =ᶠ[𝓝 z.1] g) (hy : Y' =ᶠ[𝓝 z] Y) :
    Needle s b a e g' Y' z where
  diff := h.diff.congr_of_eventuallyEq hy
  lower := by rw [hy.eq_of_nhds]; exact h.lower
  transition := by rw [hy.eq_of_nhds]; exact h.transition
  cost := by rw [hy.fderiv_eq]; exact h.cost
  euler := by rw [hy.eq_of_nhds, hy.fderiv_eq]; exact h.euler
  drift := by
    have hh : H g' =ᶠ[𝓝 z] H g :=
      (continuous_fst.continuousAt.eventually hg).mono fun _ hx => by rw [H, H, hx]
    rw [hy.fderiv_eq, flow, hh.fderiv_eq]
    exact h.drift

theorem Needle.weaken {a' e' : ℝ} (h : Needle s b a e g Y z)
    (ha : a ≤ a') (he : e ≤ e') :
    Needle s b a' e' g Y z :=
  ⟨h.diff, h.lower, h.transition, h.cost.trans ha, h.euler.trans he, h.drift.trans he⟩

theorem Needle.change {g' : Field4} {a' e' r : ℝ} (h : Needle s b a e g Y z)
    (hflow : ‖flow g' z - flow g z‖ ≤ r) (ha : a ≤ a') (he : a*r + e ≤ e') :
    Needle s b a' e' g' Y z := by
  have ha0 : 0 ≤ a := (norm_nonneg _).trans h.cost
  have hweak := h.weaken ha ((le_add_of_nonneg_left
    (mul_nonneg ha0 ((norm_nonneg _).trans hflow))).trans he)
  refine { hweak with drift := ?_ }
  rw [← sub_add_cancel (flow g' z) (flow g z), map_add]
  refine (abs_add_le _ _).trans ((add_le_add ?_ h.drift).trans he)
  exact ((fderiv ℝ Y z).le_opNorm _).trans (mul_le_mul h.cost hflow (norm_nonneg _) ha0)
end

theorem Slit.lower {s η : ℝ} {z : Pt} (h : Slit s η z) (hη : η ≤ 0.000001) :
    0.00005 ≤ |pPhi z| := by
  have hr : 1 ≤ rad (sp z.1) := by
    have hb : |rad (sp z.1) - 3| ≤ 0.1 := h.band
    linarith only [(abs_le.mp hb).1]
  have hp : 0.00005 ≤ |pitch z| := by
    have hc := h.cone
    rw [signal, max_le_iff, min_le_iff, max_le_iff] at hc
    rcases hc.2 with h1|⟨_,h1⟩
    · linarith only [hη, (abs_le.mp h1).2, h.radial.1, le_abs_self (pitch z)]
    · linarith only [hη, h1]
  rw [pitch, h.unit, mul_one, abs_div, abs_neg,
    abs_of_pos (zero_lt_one.trans_le hr), le_div_iff₀ (zero_lt_one.trans_le hr)] at hp
  linarith only [hp, hr]

theorem quiet_needle :
    ∃ B : ℝ, ∀ {s η b a e : ℝ} {g : Field4} {z : Pt},
      η ≤ 0.000001 → b ≤ 0.00005 → B ≤ a → 0 ≤ e →
      Slit s η z → Sliced (g z.1) → DifferentiableAt ℝ g z.1 → Ax.ToricAt g z.1 →
        Needle s b a e g pPhi z := by
  obtain ⟨B,hB⟩ := ((band_compact (a := 0) (b := 0)).prod (isCompact_rad_eq 1))
    |>.exists_bound_of_continuousOn (pPhi_cd.continuous_fderiv (by simp)).continuousOn
  refine ⟨B, ?_⟩
  intro s η b a e g z hη hb ha he h hs hd ht
  refine ⟨pPhi_diff z, hb.trans (h.lower hη), ?_, ?_, ?_, ?_⟩
  · norm_num
  · have heq : fderiv ℝ pPhi z = fderiv ℝ pPhi (tx 0 (sp z.1), z.2) := by
      apply ContinuousLinearMap.ext
      intro w
      rw [dpPhi, dpPhi]
      rfl
    rw [heq]
    refine le_trans (hB _ ?_) ha
    refine ⟨⟨?_, le_rfl, le_rfl⟩, h.unit⟩
    change |rad (sp (tx 0 (sp z.1))) - 3| ≤ 0.1
    rw [sp_tx]
    exact h.band
  · rw [pPhi_euler, sub_self, abs_zero]
    exact he
  · rw [axle hs hd ht h.ne, abs_zero]
    exact he

/-! ## Energy test -/

def seam (h : Hall ℝ) (x : V 4) : Prop :=
  h.level x ≤ 0 ∨ h.lane = .main ∧ -0.0993 ≤ h.off x

def slot (h : Hall ℝ) (x : V 4) : Prop :=
  -0.27 * span h ≤ h.level x ∧ (h.lane = .main → h.floor x ≤ 0.0488)

/-- Test with window `T`, lower bound `b`, derivative cost `a`, error `e`. -/
structure Gauge (h : Hall ℝ) (T b a e : ℝ) (g : Field4) (Y : Pt → ℝ) : Prop where
  eqn : ∀ z : Pt, z.1 ∈ Band → |z.1 0| ≤ T → seam h z.1 → Y z = pPhi z
  slit : ∀ z : Pt, Slit h.s (h.eta / 4) z → slot h z.1 → |z.1 0| ≤ T →
    Needle h.s b a e g Y z

section
variable [Request] [Design] [Forecast] [Block]

def base (d : ℝ) : ℝ := d ^ s 400 / 2

def Guard (h : Hall ℝ) : Prop :=
  h.eta ≤ 0.000001 ∧ h.d ^ s 400 ≤ 0.000001

def energy (a : Mark) (h : Hall ℝ) (g : Field4) : Prop :=
  a.i ≠ 0 → Guard h →
    ∃ Y, Gauge h (due a 214)⁻¹ (base h.d) (due a 204)⁻¹ (due a 214) g Y

/-! ## Synchronization -/

variable [Play] [UIdx]

/-- Derivative budget for all lanes taken together. -/
def clock (i : ℕ) : ℝ := (due (year .main i) 209)⁻¹

theorem clock_pos (i : ℕ) : 0 < clock i := inv_pos.mpr due_pos

theorem clock_tends : Tendsto clock atTop atTop := by
  apply tendsto_inv_nhdsGT_zero.comp
  exact tendsto_nhdsWithin_iff.mpr
    ⟨year_due _ (by decide), .of_forall fun _ => due_pos⟩

private theorem year_mul (l l' : Lane) {p q : ℚ} (hp : Menu.Fine p) (hq : Menu.Fine q)
    (hpq : p < q) {B : ℝ} (hB : 0 ≤ B) (k : ℕ) :
    ∀ᶠ i in atTop, B * due (year l' i) q ≤ due (year l i) p ^ k := by
  have ht := (year_due l hp.1).const_mul B
  rw [mul_zero] at ht
  filter_upwards [year_sep l l' hp hq hpq (k+1), ht.eventually_le_const zero_lt_one] with i hi h
  refine (mul_le_mul_of_nonneg_left hi hB).trans ?_
  rw [pow_succ', ← mul_assoc]
  exact mul_le_of_le_one_left (pow_nonneg due_pos.le _) h

/-- Availability of energies through growing windows. -/
def Power (h : Hall ℝ) (g : Field4) : Prop :=
  ∀ L : ℝ, 0 < L → ∀ᶠ i in atTop,
    ∃ Y, Gauge h (clock i * L) (base d) (clock i / L) (clock i * L)⁻¹ g Y

theorem Run.power [Forecast.Ready]
    {l : Lane} {h : Hall ℝ} {v : Cloth ℝ} {f : ℕ → Cloth ℝ}
    (r : Run l h v f) {T : ℝ} (hT : 0 < T) (hp : periodic v T) (guard : Guard h)
    (hen : ∀ i, energy (year l i) h (f i)) :
    Power h (endState f) := by
  obtain ⟨k,hk,hs,hjet⟩ := r.compact hT hp
  obtain ⟨δ,hδ,C,hC,hf⟩ := flow_stable hk hs
  intro L hL
  have a : Menu.Fine 204 := by decide
  have b : Menu.Fine 209 := by decide
  have c : Menu.Fine 214 := by decide
  have d' : Menu.Fine 220 := by decide
  filter_upwards [eventually_gt_atTop 0, (year_due l d'.1).eventually_le_const hδ,
    year_mul l .main a b (by decide) hL.le 1,
    year_mul l l c d' (by decide) hC 2,
    year_mul .main l b c (by decide) (mul_nonneg hL.le (by norm_num : (0:ℝ) ≤ 2)) 1]
    with i hi hsmall h1 h2 h3
  obtain ⟨Y,hY⟩ := hen i (Nat.cast_ne_zero.mpr hi.ne') guard
  rw [r.scale] at hY
  have hsum : 2 * due (year l i) 214 ≤ (clock i * L)⁻¹ := by
    rw [mul_inv, clock, inv_inv, ← div_eq_mul_inv, le_div_iff₀' hL]
    rwa [mul_assoc, pow_one] at h3
  have hwin : clock i * L ≤ (due (year l i) 214)⁻¹ := by
    apply (le_inv_comm₀ (mul_pos (clock_pos i) hL) due_pos).mpr
    rw [two_mul] at hsum
    exact (le_add_of_nonneg_right due_pos.le).trans hsum
  refine ⟨Y, fun z hz ht => hY.eqn z hz (ht.trans hwin), ?_⟩
  intro z hsl hw ht
  have hz := band_shell hsl.band
  have hd := (r.state.cd _ hz).differentiableAt (by simp)
  have hd' := ((r.note i).cd _ hz).differentiableAt (by simp)
  have hdist := (dist_jet hd hd').trans (r.tail hz i)
  have hflow := hf _ _ z hsl.unit hd hd' (hjet (mem_image_of_mem _ hsl.band)) (hdist.trans hsmall)
  refine (hY.slit z hsl hw (ht.trans hwin)).change
    (hflow.trans (mul_le_mul_of_nonneg_left hdist hC)) ?_ ?_
  · rw [clock, div_eq_mul_inv, mul_comm, ← mul_inv]
    exact inv_anti₀ (mul_pos hL due_pos) (by rwa [pow_one] at h1)
  · rw [two_mul] at hsum
    refine le_trans (add_le_add ?_ le_rfl) hsum
    rw [inv_mul_le_iff₀ due_pos]
    rw [sq] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right (due_le a.1 c.1 (by decide)) due_pos.le)

end

namespace Turn

/-! ## Screw turns in phase space -/

def tw (θ : ℝ) (x : V 3) : V 3 :=
  vec3 (Real.cos θ * x 0 - Real.sin θ * x 1)
    (Real.sin θ * x 0 + Real.cos θ * x 1) (x 2)

private def axis (x : V 3) : V 3 :=
  vec3 (-x 1) (x 0) 0

private theorem tx_tw (t θ : ℝ) (x : V 3) :
    tx t (tw θ x) = Ax.rot θ (tx t x) := ext4 rfl rfl rfl rfl

private theorem tw_dot (θ : ℝ) (x y : V 3) :
    tw θ x ⬝ᵥ tw θ y = x ⬝ᵥ y := by
  simp only [dotProduct, Fin.sum_univ_three, tw, vec3_0, vec3_1, vec3_2]
  linear_combination (x 0 * y 0 + x 1 * y 1) * Real.sin_sq_add_cos_sq θ

private theorem tw_tw (θ : ℝ) (x : V 3) : tw θ (tw (-θ) x) = x := by
  rw [← sp_tx 0 (tw θ _), tx_tw, tx_tw, Ax.rot_rot_neg, sp_tx]

private theorem tw_rad (θ : ℝ) (x : V 3) : rad (tw θ x) = rad x := by
  rw [rad, tw_dot, ← rad]

private theorem axis_tw (θ : ℝ) (x : V 3) : axis (tw θ x) = tw θ (axis x) := by
  apply vecExt3 <;> simp [axis, tw] <;> ring

private theorem pPhi_axis (z : Pt) :
    pPhi z = axis (sp z.1) ⬝ᵥ z.2 := by
  simp [pPhi, dotProduct, Fin.sum_univ_three, axis, sp]
  ring

private theorem dpPhi_axis (z w : Pt) :
    fderiv ℝ pPhi z w = axis (sp z.1) ⬝ᵥ w.2 - axis z.2 ⬝ᵥ sp w.1 := by
  have h : sp (spin z).1 = axis (sp z.1) := vecExt3 rfl rfl rfl
  have h' : (spin z).2 = axis z.2 := vecExt3 rfl rfl rfl
  rw [dpPhi, pair, h, h']

private theorem tw_deriv {θ : ℝ → ℝ} {x : ℝ → V 3} {rate : ℝ} {v : V 3} {t : ℝ}
    (hr : HasDerivAt θ rate t) (hx : HasDerivAt x v t) :
    HasDerivAt (fun s => tw (θ s) (x s))
      (tw (θ t) (v + rate • axis (x t))) t := by
  have h := hasDerivAt_pi.mp hx
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · convert! (hr.cos.mul (h 0)).sub (hr.sin.mul (h 1)) using 1
    simp [tw, axis]
    ring
  · convert! (hr.sin.mul (h 0)).add (hr.cos.mul (h 1)) using 1
    simp [tw, axis]
    ring
  · simpa [tw, axis] using h 2

private theorem pair_smul (a : ℝ) (v w : Pt) :
    pair (a • v) w = a * pair v w := by
  rw [pair, pair, Prod.smul_fst, Prod.smul_snd, sp_smul, smul_dotProduct, smul_dotProduct,
    smul_eq_mul, smul_eq_mul, mul_sub]

private theorem pair_ext {u v : Pt} (h : u.1 0 = v.1 0)
    (he : ∀ w : Pt, w.1 0 = 0 → pair u w = pair v w) :
    u = v := by
  apply Prod.ext
  · rw [← tx_sp u.1, ← tx_sp v.1, h]
    apply congrArg
    funext i
    simpa [pair] using he (0, Pi.single i 1) rfl
  · funext i
    simpa [pair] using he (tx 0 (Pi.single i 1), 0) rfl

open T
variable (c : Screw ℝ)

/-- Map on point × spatial covector; note this goes from source
to target, thus opposite to pullback. -/
def wind (z : Pt) : Pt :=
  (c.map z.1, tw (c.b * z.1 0) z.2)

private theorem map_eq (x : V 4) :
    c.map x = tx (c.a * x 0) (tw (c.b * x 0) (sp x)) :=
  ext4 rfl rfl rfl rfl

private theorem map_space (x : V 4) :
    sp (c.map x) = tw (c.b * x 0) (sp x) := by rw [map_eq, sp_tx]

theorem wind_rad (z : Pt) : rad (wind c z).2 = rad z.2 := tw_rad _ _

theorem wind_phi (z : Pt) : pPhi (wind c z) = pPhi z := by
  rw [pPhi_axis, wind, map_space, axis_tw, tw_dot, ← pPhi_axis]

theorem jet_time (x v : V 4) :
    (c.jet x *ᵥ v) 0 = c.a * v 0 := by
  change ((Ax.rotM _ * _) *ᵥ v) 0 = _
  rw [← Matrix.mulVec_mulVec, Ax.rotM_mulVec]
  change (c.roll x *ᵥ v) 0 = _
  simp [Screw.roll, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

variable [Screw.Theory]

theorem map_rad (x : V 4) : rad (sp (c.map x)) = rad (sp x) :=
  Screw.Theory.real.radius _ _

theorem map_R (s : ℝ) (x : V 4) : R s (c.map x) = R s x := by
  rw [R, map_rad, ← R]

theorem wind_signal (s : ℝ) (z : Pt) :
    signal s (wind c z) = signal s z := by
  rw [signal, radial, pitch, wind_rad, wind_phi, wind, map_R, map_rad, map_space, tw_dot]
  rfl

theorem wind_slit {s η η' : ℝ} {z : Pt} (h : Slit s η z) (he : η ≤ η') :
    Slit s η' (wind c z) where
  band := by
    change |rad (sp (c.map z.1)) - 3| ≤ 0.1
    rw [map_rad]
    exact h.band
  radial := by rw [wind, map_R]; exact h.radial
  unit := by rw [wind_rad]; exact h.unit
  cone := by rw [wind_signal]; exact h.cone.trans he

theorem wind_cd : ContDiff ℝ ∞ (wind c) := by
  have he : (fun z : Pt => tw (c.b * z.1 0) z.2) =
      (fun z => sp (Ax.rot (c.b * z.1 0) (tx 0 z.2))) := by
    funext z; rw [← tx_tw, sp_tx]
  refine ((Screw.Theory.smooth c).comp contDiff_fst).prodMk ?_
  rw [he]
  exact (Ax.contDiff_rot (contDiff_const.mul (contDiff_pi.mp contDiff_fst _))
    (contDiff_const.tx contDiff_snd)).sp

theorem wind_diff (z : Pt) : DifferentiableAt ℝ (wind c) z :=
  (wind_cd c).differentiable (by simp) z

private theorem wind_deriv (z v : Pt) :
    fderiv ℝ (wind c) z v =
      (tx (c.a * v.1 0)
        (tw (c.b * z.1 0) (sp v.1 + (c.b * v.1 0) • axis (sp z.1))),
       tw (c.b * z.1 0) (v.2 + (c.b * v.1 0) • axis z.2)) := by
  let f (t : ℝ) := z + t • v
  have hd : HasDerivAt f v 0 := by
    simpa [f] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add z
  have ht := (hasDerivAt_pi.mp hd.fst) 0
  have hθ := ht.const_mul c.b
  have hd' := (wind_diff c (f 0)).hasFDerivAt.comp_hasDerivAt 0 hd
  rw [← show f 0 = z by simp [f]]
  apply hd'.unique
  simp only [Function.comp_def, wind, map_eq]
  exact ((ht.const_mul c.a).tx (tw_deriv hθ (HasDerivAt.sp hd.fst))).prodMk (tw_deriv hθ hd.snd)

private theorem wind_pair (z v w : Pt) (hw : w.1 0 = 0) :
    pair (fderiv ℝ (wind c) z v) (fderiv ℝ (wind c) z w) =
      pair v w + (c.b * v.1 0) * fderiv ℝ pPhi z w := by
  simp only [pair, wind_deriv, hw, mul_zero, zero_smul, add_zero, sp_tx, tw_dot, dpPhi_axis,
    add_dotProduct, smul_dotProduct, smul_eq_mul]
  ring

private theorem wind_horiz (z v : Pt) (h : v.1 0 = 0) :
    ∃ w : Pt, w.1 0 = 0 ∧ fderiv ℝ (wind c) z w = v := by
  refine ⟨(tx 0 (tw (-(c.b * z.1 0)) (sp v.1)), tw (-(c.b * z.1 0)) v.2), rfl, ?_⟩
  simp only [wind_deriv, tx_zero, mul_zero, zero_smul, add_zero, sp_tx, tw_tw]
  rw [← h, tx_sp]

theorem pull_sliced (ha : 0 < c.a) {g : Field4} {x : V 4}
    (hs : Sliced (g (c.map x))) : Sliced (c.pull g x) :=
  hs.pull_of_zero (by rw [Screw.Theory.real.det]; exact ha.ne')
    (fun v h => by rw [jet_time, h, mul_zero])

theorem root_wind (ha : 0 < c.a) {g : Field4} {z : Pt}
    (hs : Sliced (g (c.map z.1))) :
    H (c.pull g) z = c.a * H g (wind c z) - c.b * pPhi z := by
  refine root_pull (A := c.jet z.1) (p := (wind c z).2) hs
    (by rw [Screw.Theory.real.det]; exact ha.ne') ha (jet_time _ _) ?_
  let h := H g (wind c z)
  change (c.jet _)ᵀ *ᵥ tx (-h) (tw _ _) = tx (-(c.a * h - _)) _
  rw [Screw.Theory.real.jet_roll, Matrix.transpose_mul, ← Matrix.mulVec_mulVec,
    tx_tw, Ax.transpose_rotM, Ax.rotM_mulVec, Ax.rot_neg_rot]
  apply ext4 <;>
    simp [Screw.roll, Matrix.mulVec, dotProduct, Fin.sum_univ_four, pPhi] <;> try rfl
  ring!

/-- The screw changes the Hamiltonian by a multiple of the rotation
generator (above); the resulting term in the Hamiltonian identity
matches exactly with the symplectic pairing from differentiating the
changing angle. -/
theorem wind_flow (ha : 0 < c.a) {g : Field4} {z : Pt}
    (hs : ∀ᶠ x in 𝓝 (c.map z.1), Sliced (g x))
    (hd : DifferentiableAt ℝ g (c.map z.1)) (hp : (wind c z).2 ≠ 0) :
    fderiv ℝ (wind c) z (flow (c.pull g) z) = c.a • flow g (wind c z) := by
  have he : H (c.pull g) =ᶠ[𝓝 z]
      (fun w => c.a • H g (wind c w) - c.b • pPhi w) := by
    filter_upwards [((Screw.Theory.smooth (k := ∞) c).continuous.comp
      continuous_fst).continuousAt.eventually hs] with _ hx using root_wind c ha hx
  have hg := (H_deriv (z := wind c z) hd hs.self_of_nhds hp).differentiableAt
  have hd' := ((hg.hasFDerivAt.comp z (wind_diff c z).hasFDerivAt).const_smul c.a).sub
    ((pPhi_diff z).hasFDerivAt.const_smul c.b)
  have ht : (flow (c.pull g) z).1 0 = 1 := rfl
  apply pair_ext
  · have hv : (flow g (wind c z)).1 0 = 1 := rfl
    simp only [wind_deriv, tx_zero, ht, Prod.smul_fst, Pi.smul_apply, hv, smul_eq_mul]
  · intro v hv
    obtain ⟨w, hw, rfl⟩ := wind_horiz c z v hv
    rw [wind_pair _ _ _ _ hw, pair_flow _ _ hw, pair_smul, pair_flow _ _ hv, ht,
      (hd'.congr_of_eventuallyEq he).fderiv, mul_one]
    simp

private def size (v : Pt) : ℝ := max (max ‖v.1 0‖ (rad (sp v.1))) (rad v.2)

theorem wind_bound :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ z : Pt, z.1 ∈ Band → rad z.2 = 1 →
      ‖fderiv ℝ (wind c) z‖ ≤ C := by
  have hc : Continuous size := ((continuous_pi_iff.mp continuous_fst _).norm.max
    (continuous_rad.comp continuous_fst.sp)).max (continuous_rad.comp continuous_snd)
  have hf : Continuous (fun p : Pt × Pt => size (fderiv ℝ (wind c) p.1 p.2)) :=
    hc.comp ((((wind_cd c).continuous_fderiv (by simp)).comp continuous_fst).clm_apply continuous_snd)
  obtain ⟨B,hB⟩ := (((band_compact (a := 0) (b := 0)).prod
    (isCompact_rad_eq 1)).prod (isCompact_closedBall 0 1)).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max 1 B, le_max_left .., fun z hz hp => ?_⟩
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (zero_le_one.trans (le_max_left ..))
  intro v hv
  let z' : Pt := (tx 0 (sp z.1), z.2)
  have he : size (fderiv ℝ (wind c) z v) = size (fderiv ℝ (wind c) z' v) := by
    simp only [wind_deriv, size, z', sp_tx, tx_zero, tw_rad]
  have hb (w : Pt) : ‖w‖ ≤ size w := by
    rw [Prod.norm_def]
    conv_lhs => rw [← tx_sp w.1, norm_tx]
    exact max_le_max (max_le_max le_rfl (norm_le_rad _)) (norm_le_rad _)
  refine (hb _).trans ?_
  rw [he]
  refine (le_abs_self _).trans ((hB (z',v) ?_).trans (le_max_right ..))
  refine ⟨⟨⟨?_, le_rfl, le_rfl⟩, hp⟩, ?_⟩
  · change |rad (sp (tx 0 (sp z.1))) - 3| ≤ 0.1
    rw [sp_tx]
    exact hz
  · exact Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hv.le)

theorem needle {g : Field4} {s b a e : ℝ} {Y : Pt → ℝ} {z : Pt}
    (ha : 0 < c.a) (hs : ∀ᶠ x in 𝓝 (c.map z.1), Sliced (g x))
    (hd : DifferentiableAt ℝ g (c.map z.1)) (hp : (wind c z).2 ≠ 0)
    (h : Needle s b a e g Y (wind c z)) {B : ℝ} (hB : 1 ≤ B) (haB : c.a ≤ B)
    (hc : ‖fderiv ℝ (wind c) z‖ ≤ B) :
    Needle s b (a*B) (B*e) (c.pull g) (Y ∘ wind c) z := by
  have hrad : fderiv ℝ (wind c) z (0,z.2) = (0,(wind c z).2) := by
    have ht (θ) : tw θ 0 = 0 := by apply vecExt3 <;> simp [tw]
    simp [wind_deriv, wind, ht]
  have he : 0 ≤ e := (abs_nonneg _).trans h.euler
  refine ⟨h.diff.comp z (wind_diff c z), h.lower, ?_, ?_, ?_, ?_⟩
  · rw [Function.comp_apply, ← wind_phi c z, ← map_R c]
    exact h.transition
  · rw [fderiv_comp z h.diff (wind_diff c z)]
    exact (ContinuousLinearMap.opNorm_comp_le ..).trans
      (mul_le_mul h.cost hc (norm_nonneg _) ((norm_nonneg _).trans h.cost))
  · rw [fderiv_comp z h.diff (wind_diff c z), ContinuousLinearMap.comp_apply, hrad]
    exact h.euler.trans (le_mul_of_one_le_left he hB)
  · rw [fderiv_comp z h.diff (wind_diff c z), ContinuousLinearMap.comp_apply,
      wind_flow c ha hs hd hp, map_smul, smul_eq_mul, abs_mul, abs_of_pos ha]
    exact mul_le_mul haB h.drift (abs_nonneg _) (zero_le_one.trans hB)

end Turn

open T Turn Ultra Stage

variable [Request] [Design] [Forecast] [Block] [Play] [UIdx]

/-- Using power in a different frame (for disk lanes). -/
theorem Power.turn [Screw.Theory] {h : Hall ℝ} {v g : Cloth ℝ}
    (p : Power h g) (s : State h v g) (hl : h.lane ≠ .main)
    (c : Screw ℝ) (ha : 0 < c.a)
    (hlevel : ∀ x ∈ Band, h.level (c.map x) = h.level x) :
    Power h (c.pull g) := by
  obtain ⟨C,hC,hc⟩ := wind_bound c
  let B := max C c.a
  have hB : 1 ≤ B := hC.trans (le_max_left ..)
  have hpos : 0 < B := zero_lt_one.trans_le hB
  have haB : c.a ≤ B := le_max_right ..
  have him (x) (hx : x ∈ Band) : c.map x ∈ Band := by
    change |rad (sp _) - 3| ≤ 0.1
    rw [map_rad]
    exact hx
  intro L hL
  filter_upwards [p (L*B) (mul_pos hL hpos)] with i hi
  have hwin (z : Pt) (hz : |z.1 0| ≤ clock i * L) :
      |(wind c z).1 0| ≤ clock i * (L*B) := by
    change |c.a * z.1 0| ≤ _
    rw [abs_mul, abs_of_pos ha, ← mul_assoc, mul_comm _ B]
    exact mul_le_mul haB hz (abs_nonneg _) hpos.le
  obtain ⟨Y,hY⟩ := hi
  refine ⟨Y ∘ wind c, ?_, ?_⟩
  · intro z hz ht hseam
    rw [Function.comp_apply, ← wind_phi c z]
    refine hY.eqn _ (him _ hz) (hwin _ ht) (Or.inl ?_)
    rw [wind, hlevel _ hz]
    exact hseam.resolve_right (fun hm => hl hm.1)
  · intro z hz hw ht
    have hx := band_shell (him _ hz.band)
    have hs := wind_slit c hz le_rfl
    have hw' : slot h (wind c z).1 := by
      refine ⟨?_, fun hm => (hl hm).elim⟩
      rw [wind, hlevel _ hz.band]
      exact hw.1
    have hsl : ∀ᶠ x in 𝓝 (c.map z.1), Sliced (g x) :=
      (eventually_mem_set.mpr (isOpen_shell.mem_nhds hx)).mono s.sliced
    have hn := needle c ha hsl ((s.cd _ hx).differentiableAt (by simp)) hs.ne
      (hY.slit _ hs hw' (hwin _ ht)) hB haB ((hc z hz.band hz.unit).trans (le_max_left ..))
    rwa [← mul_assoc, mul_inv_rev, mul_inv_cancel_left₀ hpos.ne',
      ← div_div, div_mul_cancel₀ _ hpos.ne'] at hn

/-! ## Low by gluing

One quiet sector, using axial momentum directly; one sector per lane.
Matching exactly on overlaps of sectors. Though we only estimate errors
on a closed region in phase space, overlap matching applies through
a neighborhood of the test point. No derivative bounds on partitions,
or even choice of continuous partitions, required.
-/

section
omit [Request] [Design] [Forecast] [Block] [Play] [UIdx]

/-- Pointwise gluing helper, for metrics and integrals alike. -/
def glue {α β : Type*} [Inhabited α] (p : α → Prop) (f : α → β) : β :=
  f (Classical.epsilon p)

theorem glue_at {α β : Type*} [Inhabited α] {p : α → Prop} {f : α → β} {a : α}
    (ha : p a) (h : ∀ b, p b → f b = f a) : glue p f = f a :=
  h _ (Classical.epsilon_spec ⟨a,ha⟩)

theorem band_mem_nhds {s : ℝ} (hs : 0 < s) (h : s ≤ 0.1) {x : V 4}
    (h₁ : 0.0001 ≤ R s x) (h₂ : R s x ≤ 0.102) :
    Band ∈ 𝓝 x := by
  have hx : |rad (sp x) - 3| < 0.1 := by
    rw [R, le_div_iff₀ hs] at h₁
    rw [R, div_le_iff₀ hs] at h₂
    rw [abs_lt]
    constructor <;> linarith
  exact ((Ax.continuous_srad.sub continuous_const).abs).continuousAt (ge_mem_nhds hx)

end

theorem low_of_sectors
    {s η : ℝ} (hs : 0 < s) (hs' : s ≤ 0.1) (hη : η ≤ 0.000001) (hb : base d ≤ 0.00005)
    {g : Field4} (v : Option Lane → Field4) (h : Lane → Hall ℝ)
    (hs_lane : ∀ l, (h l).s = s) (hη_lane : ∀ l, η ≤ (h l).eta / 4)
    (p : ∀ l, Power (h l) (v (some l)))
    (o : V 4 → Option Lane → Prop)
    (cover : ∀ x ∈ Band, ∃ l, o x l)
    (op : ∀ x ∈ Band, ∀ l, o x l → ∀ᶠ y in 𝓝 x, o y l)
    (local_eq : ∀ x ∈ Band, ∀ l, o x l → g =ᶠ[𝓝 x] v l)
    (tor : ∀ x ∈ Band, o x none →
      Sliced (v none x) ∧ DifferentiableAt ℝ (v none) x ∧ Ax.ToricAt (v none) x)
    (test : ∀ x ∈ Band, ∀ l, o x (some l) → slot (h l) x)
    (overlap : ∀ x ∈ Band, ∀ l, o x (some l) → ∀ l', o x l' → some l ≠ l' → seam (h l) x) :
    Low s η g := by
  have hp : 0 < base d := div_pos (pow_pos d_pos _) (by norm_num)
  refine ⟨(base d)⁻¹, (one_le_inv₀ hp).mpr (hb.trans (by norm_num)), ?_⟩
  intro L hL
  obtain ⟨B,hB⟩ := quiet_needle
  have hpL : 0 < L := zero_lt_one.trans_le hL
  obtain ⟨i,hA,hall⟩ := ((clock_tends.eventually (eventually_ge_atTop (max 1 B))).and
    (eventually_all.mpr fun l => p l (L+1) (add_pos hpL zero_lt_one))).exists
  choose Y hY using hall
  let W (l : Option Lane) := l.elim pPhi Y
  let F (z : Pt) := glue (o z.1) (fun l => W l z)
  have hi := clock_pos i
  have hpad : clock i * L < clock i * (L+1) :=
    mul_lt_mul_of_pos_left (lt_add_one _) hi
  refine ⟨clock i, (le_max_left ..).trans hA, F, ?_⟩
  intro z hcone hr hr' ht hu
  have hnb := band_mem_nhds hs hs' hr hr'
  have hx := mem_of_mem_nhds hnb
  obtain ⟨l,hl⟩ := cover _ hx
  have he : F =ᶠ[𝓝 z] W l := by
    filter_upwards [continuous_fst.continuousAt.eventually (op _ hx _ hl),
      continuous_fst.continuousAt hnb,
      (continuous_pi_iff.mp continuous_fst 0).abs.continuousAt
        (ge_mem_nhds (ht.trans_lt hpad))]
      with w hw hx' ht'
    have hloc (l₁ l₂ : Option Lane) (h₁ : o w.1 l₁) (h₂ : o w.1 l₂) (hne : l₁ ≠ l₂) :
        W l₁ w = pPhi w := by
      cases l₁ with
      | none => rfl
      | some l₁ =>
        exact (hY l₁).eqn _ hx' ht' (overlap _ hx' _ h₁ _ h₂ hne)
    apply glue_at hw
    intro j hj
    by_cases h : j = l
    · rw [h]
    · exact (hloc _ _ hj hw h).trans (hloc _ _ hw hj (Ne.symm h)).symm
  have hn : Needle s (base d) (clock i) (clock i * L)⁻¹ (v l) (W l) z := by
    have hp' := mul_pos hi hpL
    cases l with
    | none =>
      obtain ⟨hs, hd, ha⟩ := tor _ hx hl
      exact hB hη hb ((le_max_right ..).trans hA) (inv_pos.mpr hp').le
        ⟨hx, ⟨hr,hr'⟩,hu,hcone.2⟩ hs hd ha
    | some l =>
      rw [← hs_lane l]
      have hz : Slit (h l).s ((h l).eta / 4) z := by
        rw [hs_lane]
        exact ⟨hx, ⟨hr,hr'⟩,hu,hcone.2.trans (hη_lane l)⟩
      exact ((hY l).slit _ hz (test _ hx _ hl) (ht.trans hpad.le)).weaken
        (div_le_self hi.le (le_add_of_nonneg_left hpL.le)) (inv_anti₀ hp' hpad.le)
  have hn' := hn.congr (local_eq _ hx _ hl) he
  exact ⟨hn'.diff, by rw [inv_inv]; exact hn'.lower,
    hn'.transition, hn'.cost, hn'.euler, hn'.drift⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Rain
