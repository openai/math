module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.UpTail
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.UpAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Static.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetric
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Middle.GateJets
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Vac
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Physical.Restore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Evolution.ManODEEvolution
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Geometry
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManWeyl
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Middle.Model.Tide.Expansion
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Conormal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps

/-!
# Driving the model estimate

Given a model of the packed state and its local witnesses, extract
the linearized solution, verify the inputs to the sharper
symmetric-system theorem (`Far.Up.API`), and read off the tail bounds.

Second, prepare metric inputs in stereo coordinates, frame them
and use the soft packing formulas. Thus establish `TailAPI`.

Part of the model AF upgrade.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Model.Driver

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
sb_fix_matrix

noncomputable section
open SmoothBranching.Extensions
section

open _root_.Set _root_.Filter Real
open scoped Topology _root_.ContDiff
  FastInstances FastInstances.Normed
open Middle hiding Base

abbrev Param := ℝ × ℝ
abbrev Wave (E : Type) := Param → V 4 → E
abbrev weight := massWeight true
abbrev core : Set (V 4) := {z | z 0 ∈ Ioo 0 1}
abbrev rim : Set (V 4) := {z | z 0 ∈ Ico 0 1}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {z : V 4}

/-- The corner scaling law as a germ in parameter. -/
def Scales {B : Type} (f : Wave B) : Prop :=
  ∀ {R : ℝ}, 0 < R → ∀ {z}, z ∈ core →
    ∀ᶠ a : Param × V 4 in 𝓝 (0, z), f a.1 (shift R a.2) = f (rescale R a.1) a.2

lemma weight_atTop : Tendsto weight atTop atTop := massWeight_tendsto true

lemma weight_good : Weight atTop weight :=
  ⟨(weight_atTop.eventually (eventually_gt_atTop 0)).mono (fun _ h => h.ne'),
    0, tendsto_inv_atTop_zero.comp weight_atTop⟩

lemma par_rate {s : ℝ} (hs : s < 1) :
    Tendsto (fun R => exp (s * log R) • par R) atTop (𝓝 0) := by
  have h := sub_pos.mpr hs
  refine ((tendsto_rpow_neg_atTop h).prodMk_nhds
    ((isLittleO_log_rpow_atTop h).tendsto_div_nhds_zero)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with R hR
  have ha : exp (s * log R) * R⁻¹ = (R ^ (1 - s))⁻¹ := by
    nth_rw 2 [← exp_log hR]
    rw [rpow_def_of_pos hR, ← exp_neg, ← exp_neg, ← exp_add]
    congr 1
    ring
  simp only [rpow_neg hR.le, par, Prod.smul_mk, smul_eq_mul, ← mul_assoc, ha, div_eq_mul_inv]
  rw [mul_comm (log R)]

lemma par_zero : Tendsto par atTop (𝓝 0) := by
  simpa using par_rate zero_lt_one

lemma par_root :
    Tendsto (fun R => √(weight R) • par R) atTop (𝓝 0) := by
  refine (par_rate (s := 3 / 4) (by norm_num)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with R hR
  have h : √(weight R) = exp (3 / 4 * log R) := by
    unfold weight
    rw [massWeight_exp hR]
    change √(exp (3 * log R / 2)) = _
    rw [show (3 * log R / 2) = 3 / 4 * log R + 3 / 4 * log R by ring,
      exp_add, ← sq, sqrt_sq (exp_pos _).le]
  rw [h]

def response (f : Wave E) (z : V 4) : Param →L[ℝ] E :=
  (fderiv ℝ (Function.uncurry f) (0, z)).comp (ContinuousLinearMap.inl ℝ _ _)

def linear (f : Wave E) (z : V 4) : E := response f z (1, 0)

/-- First approximation with the log term. -/
def chord (f : Wave E) (R : ℝ) (z : V 4) : E := f 0 z + response f z (par R)

lemma expansion [CompleteSpace E] {k : ℕ∞ω} {f : Wave E} (hk : k ≠ ω)
    (hf : ContDiffAt ℝ (k + 1 + 1) (Function.uncurry f) (0, z)) :
    Tracks k atTop weight (chord f) (fun R => f (par R)) z := by
  refine (Middle.Model.Tide.taylor hk hf par_zero par_root).congr ?_ .rfl
  filter_upwards [tendsto_fst.eventually (weight_atTop.eventually (eventually_ge_atTop 0))] with p hp
  rw [sq_sqrt hp, chord, sub_add_eq_sub_sub]
  rfl

lemma response_curve {f : Wave E}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (0, z)) (p : Param) :
    HasDerivAt (fun s : ℝ => f (s • p) z) (response f z p) 0 := by
  have d : HasDerivAt (fun s : ℝ => s • p) p 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const p
  have d' : HasFDerivAt (Function.uncurry f) (fderiv ℝ (Function.uncurry f) (0, z))
      ((0 : ℝ) • p, z) := by simpa using hf.hasFDerivAt
  exact d'.comp_hasDerivAt (0 : ℝ) (f := fun s : ℝ => (s • p, z)) (d.prodMk (hasDerivAt_const ..))

lemma response_cd {k : ℕ∞ω} {f : Wave E}
    (hf : ContDiffAt ℝ (k + 1) (Function.uncurry f) (0, z)) :
    ContDiffAt ℝ k (response f) z :=
  ((hf.fderiv_right le_rfl).comp z (contDiffAt_const.prodMk contDiffAt_id)).clm_comp contDiffAt_const

/-- Parameter-family regularity. -/
abbrev Joint {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] (k : ℕ∞ω) (a : B → V 4 → E) (p : B) (z : V 4) :=
  ContDiffAt ℝ k (Function.uncurry a) (p, z)

lemma Joint.slice {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {k : ℕ∞ω} {p : B} {u : B → V 4 → E} (h : Joint k u p z) :
    ContDiffAt ℝ k (u p) z :=
  h.comp z (contDiffAt_const.prodMk contDiffAt_id)

lemma slice_conv {k : ℕ∞ω} {f : Wave E}
    (hf : ContDiffAt ℝ k (Function.uncurry f) (0, z)) :
    TendsCAt k atTop (fun R => f (par R)) (f 0) z :=
  ((tendsCAt_const par_zero).prodMk tendsCAt_id).post hf

lemma Scales.root {B : Type} {f : Wave B} (hs : Scales f) {R : ℝ}
    (hR : 0 < R) (hz : z ∈ core) : f 0 (shift R z) = f 0 z := by
  simpa [rescale] using! (hs hR hz).self_of_nhds

lemma Scales.chord {f : Wave E} (hs : Scales f)
    (hf : ∀ z ∈ core, DifferentiableAt ℝ (Function.uncurry f) (0, z)) {R : ℝ}
    (hR : 0 < R) (hz : z ∈ core) :
    linear f (shift R z) = response f z (par R) := by
  have hz' : shift R z ∈ core := by simpa [core, shift_zero] using hz
  have lhs := response_curve (hf _ hz') (1, 0)
  have t : Tendsto (fun s : ℝ => (s • ((1, 0) : Param), z)) (𝓝 0) (𝓝 (0, z)) := by
    simpa using ((show Tendsto id (𝓝 (0 : ℝ)) (𝓝 0) from tendsto_id).smul
      (tendsto_const_nhds (x := ((1, 0) : Param)))).prodMk_nhds (tendsto_const_nhds (x := z))
  refine lhs.unique ((response_curve (hf _ hz) _).congr_of_eventuallyEq ?_)
  filter_upwards [t.eventually (hs hR hz)] with s hs
  have h : rescale R (s • (1, 0)) = s • par R := by
    ext <;> simp [rescale, par, mul_comm, mul_left_comm]
  exact hs.trans (congrArg (fun p => f p z) h)

/-- When the model respects an identity to high precision along the
actual parameter curve, both zeroth and first order coefficients are
determined separately. We only use the first-direction conclusion. -/
lemma readout [CompleteSpace E] {f : Param → E}
    (h : ContDiffAt ℝ 2 f 0)
    (he : Tendsto (fun R => weight R • f (par R)) atTop (𝓝 0)) :
    f 0 = 0 ∧ HasDerivAt (fun s : ℝ => f (s • (1, 0))) 0 0 := by
  have h0 : f 0 = 0 := by
    have ha := (tendsto_inv_atTop_zero.comp weight_atTop).smul he
    rw [zero_smul] at ha
    refine tendsto_nhds_unique (h.continuousAt.tendsto.comp par_zero) (ha.congr' ?_)
    filter_upwards [weight_good.1] with R hR using inv_smul_smul₀ hR _
  let F : Wave E := fun p _ => f p
  have hf : ContDiffAt ℝ 2 (Function.uncurry F) (0, 0) := h.comp (f := Prod.fst) (0, 0) contDiffAt_fst
  have hex := expansion (k := 0) (by decide) hf
  let L := response F 0
  have ta : Tendsto (fun R => weight R • (f (par R) - (f 0 + L (par R)))) atTop (𝓝 0) := by
    have t' := (TendsCAt.tendsto hex).comp (tendsto_id.prodMk tendsto_const_nhds)
    exact t'
  simp only [h0, zero_add] at ta
  have tw : Tendsto (fun R => weight R • L (par R)) atTop (𝓝 0) := by
    simpa [← smul_sub] using he.sub ta
  have t : Tendsto (fun R => L (1, 0) + log R • L (0, 1)) atTop (𝓝 0) := by
    have ht := (tendsto_inv_atTop_zero.comp tendsto_sqrt_atTop).smul tw
    rw [zero_smul] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with R hR
    change (√R)⁻¹ • (R * √R) • _ = _
    rw [smul_smul, mul_left_comm, inv_mul_cancel₀ (sqrt_pos.mpr hR).ne', mul_one,
      ← map_smul, ← map_smul, ← map_add]
    apply congrArg L
    ext <;> simp [par, hR.ne']
  have ht := tendsto_inv_atTop_zero.comp tendsto_log_atTop
  have hv : L (0, 1) = 0 := by
    have t₁ := ht.smul t
    have t₂ := (ht.smul (tendsto_const_nhds (x := L (1, 0)))).add
      (tendsto_const_nhds (x := L (0, 1)))
    rw [zero_smul] at t₁
    rw [zero_smul, zero_add] at t₂
    refine tendsto_nhds_unique t₂ (t₁.congr' ?_)
    filter_upwards [tendsto_log_atTop.eventually (eventually_gt_atTop 0)] with R hR
    rw [Function.comp_apply, smul_add, inv_smul_smul₀ hR.ne']
  simp only [hv, smul_zero, add_zero] at t
  have hv' : L (1, 0) = 0 := tendsto_nhds_unique tendsto_const_nhds t
  refine ⟨h0, ?_⟩
  exact hv' ▸ response_curve (hf.differentiableAt (by decide)) (1, 0)

/-! ## Local linearized equation -/

variable {ι : Type} [Fintype ι]
variable {P : Profile ι} {W : Wave (ι → ℝ)}

/-- Contact with the model through `k` jets at a positive-`Y` point. -/
abbrev Echo (k : ℕ∞ω) (f : Wave E) (f' : ℝ → V 4 → E) (z : V 4) : Prop :=
  Pair k atTop weight (fun R => f (par R)) f' (f 0) z

lemma echo_chord [CompleteSpace E]
    {k : ℕ∞ω} {f : Wave E} {aux : ℝ → V 4 → E} (hk : k ≠ ω)
    (hf : ContDiffAt ℝ (k + 1 + 1) (Function.uncurry f) (0, z))
    (h : Echo k f aux z) : Pair k atTop weight (chord f) aux (f 0) z :=
  let t := expansion hk hf
  ⟨t.symm.tends weight_good h.left, h.right, t.trans h.track⟩

lemma cd_residual (hp : P.Good true) (Y : ℝ) :
    ContDiff ℝ ∞ (Function.uncurry (P.residual Y)) := by
  let J := (ι → ℝ) × (Fin 4 → ι → ℝ)
  have x : ContDiff ℝ ∞ (fun p : J => p.1) := contDiff_fst
  have d k i : ContDiff ℝ ∞ (fun p : J => p.2 k i) :=
    contDiff_pi.mp (contDiff_pi.mp contDiff_snd k) i
  have s := hp.smooth_src.comp ((contDiff_const (c := η Y)).prodMk x)
  unfold Function.uncurry Profile.residual
  refine contDiff_pi.mpr fun i =>
    ((contDiff_const.mul (d _ i)).add ?_).sub
      ((contDiff_const.mul (ContDiff.sum fun a _ => ContDiff.sum fun j _ =>
        (contDiff_pi.mp (contDiff_pi.mp ((hp.smooth_A a).comp x) i) j).mul
          (d _ j))).add (contDiff_pi.mp s i))
  cases P.incoming i
  · exact contDiff_const
  · exact contDiff_const.mul ((d _ _).add
      (ContDiff.sum fun a _ => (contDiff_pi.mp x _).mul (d _ _)))

lemma at_residual {aux : V 4 → ι → ℝ} :
    P.At aux z ↔ P.residual (z 0) (aux z) (grad aux z) = 0 :=
  ⟨fun h => funext fun i => sub_eq_zero.mpr (h i),
    fun h i => sub_eq_zero.mp (congrFun h i)⟩

/-- A local sequence of solutions in high contact implies the model
solves through first order. -/
lemma sound (hp : P.Good true)
    (hw : ContDiffAt ℝ 4 (Function.uncurry W) (0, z))
    (hex : ∃ aux, Echo 1 W aux z ∧ ∀ᶠ R in atTop, P.At (aux R) z) :
    P.At (W 0) z ∧ P.Lin (W 0) (linear W) z := by
  obtain ⟨aux, hV, hsol⟩ := hex
  have hc := echo_chord (by decide) (hw.of_le (by decide)) hV
  let τ (p : Param) (y : V 4) := W 0 y + response W y p
  have hd := response_cd (k := 3) hw
  have h0 := Joint.slice (hw.of_le (show 3 ≤ _ by decide))
  have ht : ContDiffAt ℝ 3 (Function.uncurry τ) (0, z) :=
    (h0.comp (0, z) contDiffAt_snd).add
      ((hd.comp (0, z) contDiffAt_snd).clm_apply contDiffAt_fst)
  have hg : ContDiffAt ℝ 2 (fun p => grad (τ p) z) 0 :=
    contDiffAt_pi.mpr fun i => (ht.fderiv contDiffAt_const le_rfl).clm_apply contDiffAt_const
  have ht' : ContDiffAt ℝ 2 (fun p => τ p z) 0 :=
    (ht.of_le (by decide)).comp (f := fun p => (p, z)) 0 (contDiffAt_id.prodMk contDiffAt_const)
  have hres := cd_residual hp (z 0)
  let r p := P.residual (z 0) (τ p z) (grad (τ p) z)
  have hr : ContDiffAt ℝ 2 r 0 :=
    (hres.of_le (by decide)).contDiffAt.comp 0 (ht'.prodMk hg)
  have t := ((hc.of_le (show 0 ≤ _ by decide)).prod hc.grad).post hres.contDiffAt (by decide)
  have te : Tendsto (fun R => weight R • (r (par R) -
      P.residual (z 0) (aux R z) (grad (aux R) z))) atTop (𝓝 0) := by
    have t' := (TendsCAt.tendsto t.track.symm).comp (tendsto_id.prodMk tendsto_const_nhds)
    exact t'
  obtain ⟨ha, hb⟩ := readout hr (te.congr' <| hsol.mono fun R hR => by
    rw [at_residual.mp hR, sub_zero])
  constructor
  · have he : τ 0 = W 0 := funext fun _ => by simp [τ]
    rw [← he, at_residual]
    exact ha
  unfold Profile.Lin
  refine hb.congr_of_eventuallyEq (.of_forall fun s => ?_)
  have he : τ (s • (1, 0)) = fun y => W 0 y + s • linear W y :=
    funext fun _ => by simp only [τ, linear, map_smul]
  have hl : DifferentiableAt ℝ (fun y => s • linear W y) z := by
    have cl : ContDiffAt ℝ 3 (linear W) z := hd.clm_apply contDiffAt_const
    exact (cl.differentiableAt (by decide)).const_smul s
  dsimp only [r]
  rw [he]
  congr 1
  funext i
  rw [grad, pd_fun_add (h0.differentiableAt (by decide)) hl, pd_fun_const_smul]

/-! ## Bounds from corner windows -/

lemma small_eta {Y : ℝ} (hY : Y ∈ Ioc 0 1) : η Y ≤ 1 :=
  (η_mono hY.1 hY.2).trans (by simp [η, Y2s])

lemma lift_fee (k n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u v : V 4 → E} {z}, z ∈ core → ContDiffAt ℝ k v z →
      u =ᶠ[𝓝 z] (fun x => η (x 0) ^ n • v x) →
      ContDiffAt ℝ k u z ∧ cnorm k u z ≤ C * jnorm k v z * η (z 0) ^ n := by
  let c := etaFee k n
  let d := zoomFee k 1
  have hc : 0 < c := etaFee_pos ..
  have hd : 0 < d := zoomFee_pos ..
  refine ⟨2 ^ k * c * d, by positivity, ?_⟩
  intro u v z hz hv h
  have hj := cnorm_le_jnorm hz.1 hz.2.le hv
  have he := (cd_eta (m := k) hz.1).pow n
  refine ⟨(he.smul hv).congr_of_eventuallyEq h, ?_⟩
  rw [cnorm_congr hz.1 h]
  refine (cnorm_smul hz.1 he hv).trans ?_
  rw [cnorm_eta_pow]
  have hp := pow_pos (η_pos (z 0)) n
  change 2 ^ k * (c * _) * _ ≤ _
  refine (mul_le_mul_of_nonneg_left hj (by positivity)).trans_eq ?_
  unfold d
  ring

def baseSlice (s : Set ℝ) : Set (V 4) :=
  {z | z 0 ∈ s ∧ z 1 = 0 ∧ ‖sp (sp z)‖ ≤ 8}

lemma slice_compact {s : Set ℝ} (hs : IsCompact s) : IsCompact (baseSlice s) := by
  let lift (p : ℝ × V 2) := tx p.1 (tx 0 p.2)
  have hc : Continuous lift := continuous_fst.tx (continuous_const.tx continuous_snd)
  convert (hs.prod (isCompact_closedBall (0 : V 2) 8)).image hc using 1
  ext z
  constructor
  · rintro ⟨hy, ht, hx⟩
    refine ⟨(z 0, sp (sp z)), ⟨hy, by simpa using hx⟩, ?_⟩
    change tx (z 0) (tx 0 _) = z
    rw [show (0 : ℝ) = sp z 0 from ht.symm, tx_sp, tx_sp]
  · rintro ⟨p, ⟨hy, hx⟩, rfl⟩
    exact ⟨hy, rfl, by simpa [lift] using hx⟩

lemma slice_factor {s : Set ℝ} (hy : z 0 ∈ s) (hx : ‖sp (sp z)‖ ≤ 8) {r : ℝ} (ht : z 1 = -log r) :
    ∃ x ∈ baseSlice s, shift r x = z := by
  let x := z - Pi.single 1 (-log r)
  have e : shift r x = z := sub_add_cancel ..
  rw [← e, shift_zero] at hy
  rw [← e, shift_ang] at hx
  exact ⟨x, ⟨hy, by simp [x, ht], hx⟩, e⟩

lemma shift_tx (r : ℝ) (t : ℝ) (p : V 4) : shift r (tx t (sp p)) = tx t (sp (shift r p)) := by
  rw [← tx_sp (shift r (tx t _)), shift_zero, tx_zero]
  simp only [shift, sp_add, sp_tx]

lemma cnorm_slide (k : ℕ) (u : V 4 → E) (r : ℝ) (z : V 4) :
    cnorm k u (shift r z) = cnorm k (u ∘ shift r) z := by
  have h (p : V 4) : shift r (fromLog p) = fromLog (shift r p) := by
    unfold fromLog
    rw [shift_tx, shift_zero]
  have he : (u ∘ shift r) ∘ fromLog = fun p => (u ∘ fromLog) (shift r p) :=
    funext fun p => congrArg u (h p)
  unfold cnorm
  rw [he, show toLog (shift r z) = shift r (toLog z) by unfold toLog; rw [shift_tx, shift_zero]]
  exact (jnorm_comp_add_right ..).symm

/-- A window family estimate, uniform on a compact section (possibly
including through the face). Restores powers of η and the weight. -/
lemma gain {s : Set ℝ} (hs : IsCompact s) (hs' : s ⊆ Ico 0 1)
    {u : V 4 → E} {a w : ℝ → ℝ} (hw : ∀ r > 0, 0 < w (-log r) ∧ a r = (w (-log r))⁻¹)
    {k n : ℕ}
    (h : ∀ z : V 4, z 0 ∈ s → ∃ v : ℝ → V 4 → E, TendsCAt k atTop v 0 z ∧
      ∀ᶠ q : ℝ × V 4 in atTop ×ˢ 𝓝 z, q.2 0 ∈ s → 0 < q.2 0 →
        a q.1 • (u ∘ shift q.1) =ᶠ[𝓝 q.2] fun x => η (x 0) ^ n • v q.1 x)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atBot, ∀ z : V 4, z 0 ∈ s → 0 < z 0 → z 1 = t → ‖sp (sp z)‖ ≤ 8 →
      cnorm k u z ≤ ε * w t * η (z 0) ^ n := by
  obtain ⟨C, hC, hf⟩ := lift_fee (E := E) k n
  have hlocal : ∀ᶠ r in atTop, ∀ z ∈ baseSlice s, z 0 ∈ s → 0 < z 0 →
      cnorm k u (shift r z) ≤ ε * w (-log r) * η (z 0) ^ n := by
    refine (slice_compact hs).eventually_all fun z hz => ?_
    obtain ⟨v, hv, he⟩ := h z hz.1
    have hj := hv.tendsto_jnorm le_rfl
    rw [jnorm_zero_fun] at hj
    filter_upwards [hv.eventually_contDiffAt le_rfl (by simp), he,
        hj.eventually (ge_mem_nhds (div_pos hε hC)), tendsto_fst.eventually (eventually_gt_atTop 0)]
      with ⟨r, x⟩ hcd he hj hr hy hy'
    obtain ⟨hw, ha⟩ := hw r hr
    obtain ⟨hc, hb⟩ := hf ⟨hy', (hs' hy).2⟩ hcd (he hy hy')
    let g := a r • (u ∘ shift r)
    have hg : cnorm k g x ≤ ε * η (x 0)^n :=
      hb.trans (mul_le_mul_of_nonneg_right ((le_div_iff₀' hC).mp hj) (pow_pos (η_pos _) n).le)
    have eq : w (-log r) • g = u ∘ shift r := by
      unfold g
      rw [ha, smul_inv_smul₀ hw.ne']
    rw [cnorm_slide, ← eq, cnorm_const_smul hy' _ hc, Real.norm_of_nonneg hw.le]
    exact (mul_le_mul_of_nonneg_left hg hw.le).trans_eq (by ring)
  have t : Tendsto (fun t => exp (-t)) atBot atTop :=
    tendsto_exp_atTop.comp tendsto_neg_atBot_atTop
  filter_upwards [t.eventually hlocal] with t ht z hy hy' he hz
  obtain ⟨x, hx, rfl⟩ := slice_factor (r := exp (-t)) hy hz (by rw [log_exp, neg_neg, he])
  rw [shift_zero] at hy hy' ⊢
  simpa using ht x hx hy hy'

/-! ## The model-to-estimate argument -/

abbrev below : Set (V 4) := {z | z 0 ∈ Ioo 0 (1 / 2)}

lemma below_core : below ⊆ core := fun _ hz =>
  ⟨hz.1, lt_trans hz.2 (by norm_num)⟩

lemma core_open : IsOpen core := isOpen_Ioo.preimage (continuous_apply _)

/-- Per-slot regularity down to the face, after a weight is factored out. -/
def Mild (W : Wave (ι → ℝ)) (i : ι) (r : ℕ) : Prop :=
  ∃ n ≥ r, ∃ c : Wave ℝ,
    (∀ z ∈ rim, ContDiffAt ℝ 33 (Function.uncurry c) (0, z)) ∧
    ∀ p z, W p z i = η (z 0) ^ n * c p z

def Baseline (P : Profile ι) (C : ℝ) (U : V 4 → ι → ℝ) : Prop :=
  ∀ z ∈ below, ‖sp (sp z)‖ < 8 → ∀ i,
    cnorm 32 (fun x => U x i) z ≤ C * η (z 0)^P.r i

/-- Inputs for the abstract driver. `W` is the packed model,
`X` is the physical state. -/
structure Signal (P : Profile ι) (C G T : ℝ) (W : Wave (ι → ℝ))
    (X : V 4 → ι → ℝ) : Prop where
  cd {z : V 4} : z ∈ core → ContDiffAt ℝ 50 (Function.uncurry W) (0, z)
  scale : Scales W
  mild (i : ι) : Mild W i (P.tier i)
  root : Baseline P C (W 0)
  tests {z : V 4} : z ∈ core → ∃ aux, Echo 1 W aux z ∧ ∀ᶠ R in atTop, P.At (aux R) z
  gate {z : V 4} : z 0 = G →
    ∃ aux, Echo 32 W aux z ∧
    ∀ᶠ q : ℝ × V 4 in atTop ×ˢ 𝓝 z, q.2 0 = G →
      aux q.1 =ᶠ[𝓝 q.2] X ∘ shift q.1
  state {z : V 4} : z 0 ∈ Ioc 0 G → z 1 < T →
    ContDiffAt ℝ 32 X z ∧ ∀ᶠ y in 𝓝 z, P.At X y

namespace Signal

variable {C G T : ℝ} {X : V 4 → ι → ℝ} (h : Signal P C G T W X)
include h

lemma cd_l (hz : z ∈ core) : ContDiffAt ℝ 32 (linear W) z :=
  (response_cd ((h.cd hz).of_le (by decide))).clm_apply contDiffAt_const

lemma scale_l {R : ℝ} (hR : 0 < R) (hz : z ∈ core) :
    linear W (shift R z) = response W z (par R) :=
  Scales.chord h.scale (fun _ hy => (h.cd hy).differentiableAt (by decide)) hR hz

lemma bound_l (i : ι) :
    ∀ᶠ t in atBot, ∀ z ∈ below, z 1 = t → ‖sp (sp z)‖ ≤ 8 →
      cnorm 32 (fun x => linear W x i) z ≤ exp (7 * t / 8) * η (z 0)^P.tier i := by
  obtain ⟨n, hn, c, hc, eq⟩ := h.mild i
  let s := Icc (0 : ℝ) (1 / 2)
  have hs : s ⊆ Ico 0 1 := fun _ hy => ⟨hy.1, hy.2.trans_lt (by norm_num)⟩
  let a (r : ℝ) := exp (7 / 8 * log r)
  let w (t : ℝ) := exp (7 * t / 8)
  have hw (r : ℝ) (_ : 0 < r) : 0 < w (-log r) ∧ a r = (w (-log r))⁻¹ :=
    ⟨exp_pos _, by unfold a w; rw [← exp_neg]; congr 1; ring⟩
  refine (gain (u := fun x => linear W x i) (n := n) (k := 32)
    isCompact_Icc hs hw ?_ zero_lt_one).mono fun t ht z hz he hx => ?_
  swap
  · have h₁ := ht z ⟨hz.1.le, hz.2.le⟩ hz.1 he hx
    rw [one_mul] at h₁
    have hle := small_eta ⟨hz.1, (below_core hz).2.le⟩
    exact h₁.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (η_pos _).le hle hn) (exp_pos _).le)
  intro z hz
  refine ⟨fun R x => response c x (a R • par R), ?_, ?_⟩
  · have ht := (response_cd (k := 32) (hc z (hs hz))).tendsCAt.clm_apply
      (tendsCAt_const (par_rate (s := 7 / 8) (by norm_num)))
    exact ht.congr (.of_forall fun _ => rfl) (.of_forall fun _ => map_zero _)
  filter_upwards [tendsto_fst.eventually (eventually_gt_atTop 0)] with ⟨R, y⟩ hR hys hy
  filter_upwards [core_open.mem_nhds (show y ∈ core from ⟨hy, (hs hys).2⟩)] with x hx
  change a R • linear W (shift R x) i = η (x 0) ^ n • response c x (a R • par R)
  rw [h.scale_l hR hx, ← Pi.smul_apply, ← map_smul]
  let p := a R • par R
  have d := hasDerivAt_pi.mp (response_curve ((h.cd hx).differentiableAt (by decide)) p) i
  have d' := response_curve ((hc x ⟨hx.1.le, hx.2⟩).differentiableAt (by decide)) p
  exact d.unique ((d'.const_mul _).congr_of_eventuallyEq (.of_forall fun _ => eq _ _))

lemma bound_gate (hg : G ∈ Ioo 0 (1 / 2)) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : ℝ, ∀ z : V 4, z 0 = G → z 1 < b → ‖sp (sp z)‖ < 8 →
      ContDiffAt ℝ 32 X z ∧ ∀ i,
        cnorm 32 (fun y => X y i - W 0 y i - linear W y i) z ≤ ε * wt true (z 1) := by
  have co : G ∈ Ioo 0 1 := ⟨hg.1, hg.2.trans (by norm_num)⟩
  have hs : {G} ⊆ Ico 0 1 := singleton_subset_iff.mpr ⟨co.1.le, co.2⟩
  have hw (r : ℝ) (hr : 0 < r) :
      0 < wt true (-log r) ∧ weight r = (wt true (-log r))⁻¹ :=
    ⟨wt_pos .., by rw [wt, weight, massWeight_exp hr, mul_neg, neg_div, exp_neg, inv_inv]⟩
  refine (eventually_atBot.1
    (gain (u := X - W 0 - linear W) (n := 0) (k := 32) isCompact_singleton hs hw ?_ hε)).elim fun b hb => ?_
  swap
  · refine ⟨min b T, ?_⟩
    intro z hz ht hx
    have hz' : z ∈ core := by show z 0 ∈ Ioo 0 1; rwa [hz]
    have hx' := (h.state ⟨hz'.1, hz.le⟩ (lt_min_iff.mp ht).2).1
    refine ⟨hx', fun i => ?_⟩
    have he := hb _ (lt_min_iff.mp ht).1.le z hz hz'.1 rfl hx.le
    rw [pow_zero, mul_one] at he
    exact (cnorm_apply hz'.1 ((hx'.sub (Joint.slice ((h.cd hz').of_le (by decide)))).sub
      (h.cd_l hz')) i).trans he
  intro z hz
  obtain ⟨aux, ha, he⟩ := h.gate hz
  have hz' : z ∈ core := by
    change z 0 = G at hz
    show z 0 ∈ Ioo 0 1
    rwa [hz]
  refine ⟨_, (echo_chord (by decide) ((h.cd hz').of_le (by decide)) ha).track, ?_⟩
  filter_upwards [tendsto_fst.eventually (eventually_gt_atTop 0), he,
    tendsto_snd.eventually (core_open.mem_nhds hz')] with ⟨R, y⟩ hR he hy he' _
  filter_upwards [he he', core_open.mem_nhds hy] with x hxe hx
  dsimp only [chord, Pi.smul_apply, Function.comp_apply, Pi.sub_apply] at *
  rw [hxe, h.scale_l hR hx, Scales.root h.scale hR hx, sub_add_eq_sub_sub, pow_zero, one_smul]

lemma drive (hp : P.Good true) (reach : P.Reach C G)
    (hc : 0 < C) (hg : G ∈ Ioo 0 (1 / 2)) :
    ∃ D b : ℝ, 0 < D ∧ ∀ z : V 4, z 0 ∈ Ioc 0 G → z 1 < b → ‖sp (sp z)‖ < 6 →
      ContDiffAt ℝ 20 X z ∧
      ∀ i, cnorm 20 (fun x => X x i) z ≤ D * η (z 0) ^ P.tier i := by
  obtain ⟨b, hb⟩ := eventually_atBot.mp (eventually_all.mpr h.bound_l)
  have result : ∃ D b' : ℝ, ∀ z : V 4, 0 < z 0 → z 0 ≤ G → z 1 < b' → ‖sp (sp z)‖ < 6 →
      ContDiffAt ℝ 20 X z ∧
      ∀ i, cnorm 20 (fun y => X y i - W 0 y i - linear W y i) z ≤
        D * wt true (z 1) * η (z 0) ^ P.tier i := by
    refine reach (m := 20) (by decide) (T := min b T) hg.2 X (W 0) (linear W)
      ?_ ?_ (fun _ => h.bound_gate hg)
    · intro z hy hy' ht hx
      have hz := below_core (show z ∈ below from ⟨hy, hy'⟩)
      have hu := Joint.slice ((h.cd hz).of_le (show 32 ≤ _ by decide))
      obtain ⟨ha, hl⟩ := sound hp ((h.cd hz).of_le (by decide)) (h.tests hz)
      exact ⟨hu, h.cd_l hz, ha, hl, fun i => ⟨h.root z ⟨hy, hy'⟩ hx i,
        hb _ (lt_min_iff.mp ht).1.le i z ⟨hy, hy'⟩ rfl hx.le⟩⟩
    · intro z hy hy' ht _
      obtain ⟨ha, hs⟩ := h.state ⟨hy, hy'⟩ (lt_min_iff.mp ht).2
      exact ⟨ha.of_le (by decide), hs⟩
  obtain ⟨D, b', hout⟩ := result
  refine ⟨|D| + 1 + C, min b' (min b 0), by positivity, ?_⟩
  intro z hy ht hx
  simp only [lt_min_iff] at ht
  have hz₀ : z ∈ below := ⟨hy.1, hy.2.trans_lt hg.2⟩
  have hz := below_core hz₀
  obtain ⟨cd, ho⟩ := hout z hy.1 hy.2 ht.1 hx
  refine ⟨cd, fun i => ?_⟩
  let A := fun y => W 0 y i
  let B := fun y => linear W y i
  let H := fun y => X y i
  have cA : ContDiffAt ℝ 20 A z :=
    contDiffAt_pi.mp (Joint.slice ((h.cd hz).of_le (show 20 ≤ _ by decide))) i
  have cB : ContDiffAt ℝ 20 B z :=
    contDiffAt_pi.mp ((h.cd_l hz).of_le (show 20 ≤ _ by decide)) i
  have cH : ContDiffAt ℝ 20 H z := contDiffAt_pi.mp cd i
  have hx' : ‖sp (sp z)‖ < 8 := hx.trans (by norm_num)
  have pw := pow_pos (η_pos (z 0)) (P.tier i)
  have ha : cnorm 20 A z ≤ C * η (z 0) ^ P.tier i :=
    (cnorm_mono (by decide : 20 ≤ 32)).trans ((h.root z hz₀ hx' i).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (η_pos _).le
        (small_eta ⟨hy.1, hz.2.le⟩) (hp.tier_r i)) hc.le))
  have hb' : cnorm 20 B z ≤ 1 * η (z 0) ^ P.tier i := by
    have hw : exp (7 * z 1 / 8) ≤ 1 := exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
        (by norm_num) ht.2.2.le) (by norm_num))
    exact (cnorm_mono (by decide : 20 ≤ 32)).trans
      ((hb _ ht.2.1.le i z hz₀ rfl hx'.le).trans (mul_le_mul_of_nonneg_right hw pw.le))
  have hh : cnorm 20 (H - A - B) z ≤ |D| * η (z 0)^P.tier i := by
    have hw : wt true (z 1) ≤ 1 := by simpa [wt] using wt_mono true ht.2.2.le
    exact (ho i).trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul (le_abs_self _) hw (wt_pos ..).le (abs_nonneg _)).trans_eq (mul_one _)) pw.le)
  rw [add_mul, add_mul]
  have h₁ := cnorm_add (u := H - A - B) hy.1 ((cH.sub cA).sub cB) cB
  have h₂ := cnorm_add (u := H - A) hy.1 (cH.sub cA) cA
  rw [sub_add_cancel] at h₁ h₂
  exact h₂.trans (add_le_add (h₁.trans (add_le_add hh hb')) ha)

end Signal

/-! ## Uniform baseline -/

/-- A family of numerators (for the flat state), regular down to the
face and vanishing there. -/
def Calm (f : ℝ → V 4 → ℝ) (n : ℕ) : Prop :=
  ∃ u : ℝ → V 4 → ℝ,
    ∀ a ∈ Icc (0 : ℝ) (1 / 2), ∀ z ∈ rim, ContDiffAt ℝ 33 (Function.uncurry u) (a, z) ∧
      (z 0 = 0 → u a z = 0) ∧
      (0 < z 0 → f a z = η (z 0)^n * u a z / z 0)

lemma Calm.resolve {f : ℝ → V 4 → ℝ} {n : ℕ} (hf : Calm f n) :
    ∃ v : ℝ × V 4 → ℝ, ∀ a ∈ Icc (0 : ℝ) (1 / 2), ∀ z ∈ rim,
      ContDiffAt ℝ 32 v (a, z) ∧ (0 < z 0 → f a z = η (z 0)^n • v (a, z)) := by
  obtain ⟨u, hu⟩ := hf
  let s := Icc (0 : ℝ) (1 / 2)
  let A (p : ℝ × V 4) := (p.1, tx 0 (sp p.2))
  let Φ := Function.uncurry u
  let e : ℝ × V 4 := (0, tx 1 0)
  let v p := segDeriv Φ (A p) p e
  have hcv : Convex ℝ rim := convex_Ico 0 (1 : ℝ) |>.linear_preimage
    (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0)
  refine ⟨v, ?_⟩
  intro a ha z hz
  have hA : tx 0 (sp z) ∈ rim := ⟨le_rfl, zero_lt_one⟩
  have hseg : segment ℝ (A (a, z)) (a, z) ⊆ s ×ˢ rim :=
    ((convex_Icc ..).prod hcv).segment_subset ⟨ha, hA⟩ ⟨ha, hz⟩
  have hcd p (hp : p ∈ segment ℝ (A (a, z)) (a, z)) :
      ContDiffAt ℝ 33 Φ p := (hu _ (hseg hp).1 _ (hseg hp).2).1
  have hd : ContDiffAt ℝ 32 A (a, z) :=
    contDiffAt_fst.prodMk (contDiffAt_const.tx contDiffAt_snd.sp)
  constructor
  · exact ((hd.tendsCAt (l := pure ())).segDeriv tendsCAt_id
      (fun p hp => (hcd p hp).tendsCAt) le_rfl (by decide)).contDiffAt.clm_apply contDiffAt_const
  intro hy
  have ht := segDeriv_apply_sub (fun p hp => (hcd p hp).of_le (by decide))
  have hA₀ : Φ (A (a, z)) = 0 := (hu _ ha _ hA).2.1 rfl
  have he : (a, z) - A (a, z) = z 0 • e := by
    apply sub_eq_iff_eq_add.mpr
    simp [A, e, Prod.smul_mk, Prod.mk_add_mk, ← tx_smul, ← tx_add]
  rw [he, map_smul, hA₀, sub_zero] at ht
  change z 0 * v (a, z) = u a z at ht
  rw [(hu _ ha _ hz).2.2 hy, ← ht, mul_comm (z 0), ← mul_assoc, mul_div_cancel_right₀ _ hy.ne']
  rfl

lemma uniform_slice {A X B : Type}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {k : ℕ} {v : A × X → B} {s : Set (A × X)} (hs : IsCompact s)
    (hc : ∀ p ∈ s, ContDiffAt ℝ k v p) :
    ∃ B : ℝ, ∀ a y, (a, y) ∈ s → jnorm k (fun x => v (a, x)) y ≤ B := by
  have hj : ContinuousOn (jnorm k v) s :=
    fun p hp => (hc p hp).continuousAt_jnorm.continuousWithinAt
  obtain ⟨D, hD⟩ := (hs.image_of_continuousOn hj).bddAbove
  let L : X →L[ℝ] A × X := ContinuousLinearMap.inr ..
  refine ⟨max 1 ‖L‖ ^ k * D, fun a y hy => ?_⟩
  have eq x : (a, 0) + L x = (a, x) := by simp [L]
  have c : ContDiffAt ℝ k (fun p => v ((a, 0) + p)) (L y) :=
    ContDiffAt.comp (f := fun p => (a, 0) + p) _ (by simpa only [eq] using hc _ hy)
      (contDiffAt_const.add contDiffAt_id)
  have h := jnorm_comp_clm L c
  rw [jnorm_comp_add_left] at h
  simp only [eq] at h
  exact h.trans (mul_le_mul_of_nonneg_left (hD (mem_image_of_mem _ hy)) (by positivity))

lemma calm_fee {f : ℝ → V 4 → ℝ} {n : ℕ} (hf : Calm f n)
    (hs : ∀ a ∈ Icc (0 : ℝ) (1 / 2), ∀ R : ℝ, 0 < R → ∀ z ∈ core, f a (shift R z) = f a z) :
    ∃ C, ∀ a ∈ Icc (0 : ℝ) (1 / 2), ∀ z ∈ below, ‖sp (sp z)‖ ≤ 8 →
      cnorm 32 (f a) z ≤ C * η (z 0)^n := by
  obtain ⟨v, hv⟩ := hf.resolve
  let s := Icc (0 : ℝ) (1 / 2)
  obtain ⟨B, hB⟩ := uniform_slice (k := 32) (v := v) (s := s ×ˢ baseSlice s)
    (isCompact_Icc.prod (slice_compact isCompact_Icc)) (fun _ hz =>
      (hv _ hz.1 _ ⟨hz.2.1.1, hz.2.1.2.trans_lt (by norm_num)⟩).1)
  obtain ⟨D, hD, hd⟩ := lift_fee (E := ℝ) 32 n
  refine ⟨D * B, fun a ha z hz hx => ?_⟩
  obtain ⟨y, hy, hr⟩ := slice_factor (s := s) (r := exp (-z 1)) ⟨hz.1.le, hz.2.le⟩ hx (by simp)
  let R := exp (-z 1)
  have he : y 0 = z 0 := (shift_zero R y).symm.trans (congrFun hr 0)
  have hc : y ∈ core := by
    show y 0 ∈ Ioo 0 1
    rw [he]
    exact below_core hz
  have cd := (hv a ha y ⟨hc.1.le, hc.2⟩).1.comp y (contDiffAt_const.prodMk contDiffAt_id)
  have eq : f a ∘ shift R =ᶠ[𝓝 y] (fun x => η (x 0)^n • v (a, x)) :=
    (core_open.eventually_mem hc).mono fun x hx =>
      (hs _ ha _ (exp_pos _) x hx).trans ((hv _ ha _ ⟨hx.1.le, hx.2⟩).2 hx.1)
  have bound := (hd hc cd eq).2
  rw [← cnorm_slide, show shift R y = z from hr, he] at bound
  exact bound.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hB a y ⟨ha, hy⟩) hD.le)
    (pow_pos (η_pos _) n).le)

lemma calm_root {flat : ℝ → V 4 → ι → ℝ}
    (hh : ∀ i, ∃ n ≥ P.r i, Calm (fun a z => flat a z i) n)
    (hs : ∀ a ∈ Icc (0 : ℝ) (1 / 2), ∀ R : ℝ, 0 < R →
      ∀ z ∈ core, flat a (shift R z) = flat a z) :
    ∃ C, 0 < C ∧ ∀ a ∈ Icc (0 : ℝ) (1 / 2), Baseline P C (flat a) := by
  choose n hn hh using hh
  choose c hc using fun i => calm_fee (hh i)
    (fun a ha R hR z hz => congrFun (hs a ha R hR z hz) i)
  obtain ⟨C, hC⟩ := Finite.bddAbove_range c
  refine ⟨max 1 C, zero_lt_one.trans_le (le_max_left ..), fun a ha z hz hx i =>
    (hc i a ha z hz hx.le).trans ?_⟩
  refine (mul_le_mul_of_nonneg_right ((hC (mem_range_self i)).trans (le_max_right 1 _))
    (pow_pos (η_pos _) _).le).trans ?_
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (η_pos _).le (small_eta ⟨hz.1, (below_core hz).2.le⟩) (hn i))
    (zero_le_one.trans (le_max_left ..))

/-! ## Toward local inputs

Pass from global metrics to local representatives in a stereo chart.
Record also the flat facts on a slightly bigger open set through Scri.
-/
open scoped _root_.Matrix Matrix.Norms.Elementwise FastInstances.Elementwise
variable {b : Bool} {F : Form}

/-- Model in stereo coordinates. -/
def chart (b : Bool) (F : Form) : Form := fun p => localMetric b (F p)

/-- Static flat metric in stereo coordinates. -/
def flat (b : Bool) : Met := localMetric b (Static.h 0)

abbrev strip : Set (V 4) := {z | z 0 ∈ Ioo (-1 / 4) (9 / 4)}

lemma strip_open : IsOpen strip := isOpen_Ioo.preimage (continuous_apply _)

lemma core_rim : core ⊆ rim := fun _ hz => ⟨hz.1.le, hz.2⟩

lemma rim_strip : rim ⊆ strip := fun _ hz =>
  ⟨lt_of_lt_of_le (by norm_num) hz.1, lt_trans hz.2 (by norm_num)⟩

lemma zone (b : Bool) (hz : z ∈ strip) : Static.Zone 0 (stereo b z) :=
  ⟨Static.outer_zero.mpr (sp_stereo_ne_zero b z), hz⟩

lemma local_eq {g h : Met} (he : g (stereo b z) = h (stereo b z)) :
    localMetric b g z = localMetric b h z :=
  congrArg (fun m => pull m (jacmat (stereo b) z)) he

lemma chart_scale (hf : Regular F) (b : Bool) : Scales (chart b F) := by
  intro R hR z hz
  have c : Continuous (fun p : Param × V 4 => (p.1, stereo b p.2)) :=
    continuous_fst.prodMk ((contDiff_stereo (k := 1) b).continuous.comp continuous_snd)
  filter_upwards [(c.tendsto (0, z)).eventually (hf.scale (sp_stereo_ne_zero b z) hz hR)] with p he
  rw [chart, ← Function.comp_apply (f := localMetric b _) (g := shift R), ← local_cloth hR]
  exact local_eq he

lemma chart_cd (hf : Regular F) (b : Bool) (hz : z ∈ rim) :
    ContDiffAt ℝ 100 (Function.uncurry (chart b F)) (0, z) := by
  let q := ((0 : Param), z)
  have c := (hf.cd (sp_stereo_ne_zero b z) hz).comp (f := fun p => (p.1, stereo b p.2)) q
    (contDiffAt_fst.prodMk ((contDiff_stereo b).contDiffAt.comp q contDiffAt_snd))
  have d := c.pull (((contDiff_stereo b).contDiffAt.jacmat le_rfl).comp (f := Prod.snd) q contDiffAt_snd)
  exact d

section
variable [Static.API]

lemma flat_shift {R : ℝ} (hR : 0 < R) (hz : z ∈ strip) :
    flat b (shift R z) = flat b z := by
  rw [flat, ← Function.comp_apply (f := localMetric b _) (g := shift R), ← local_cloth hR]
  apply local_eq
  simpa only [Middle.Gate.cloth, mul_zero] using (zone b hz).zoneFacts.pull_dil hR

lemma flat_cd (b : Bool) (hz : z ∈ strip) : ContDiffAt ℝ 100 (flat b) z :=
  (((zone b hz).zoneFacts.h_smooth.cd.of_le (by decide)).comp _ (contDiff_stereo b).contDiffAt).pull
    ((contDiff_stereo b).contDiffAt.jacmat le_rfl)

lemma flat_shape (b : Bool) (hz : z ∈ strip) : Shape (flat b z) (z 0) :=
  dn_iff_shape.mp (zone b hz).zoneFacts.dn

lemma flat_weyl [CurvatureAPI] (b : Bool) (hz : z ∈ strip) (hz' : z 0 = 0) :
    Coord.weyl (flat b) z = 0 := by
  rw [flat, localMetric, ((zone b hz).zoneFacts.metric.of_le (by decide)).weyl_pullback
    (contDiff_stereo b).contDiffAt (det_stereo_ne b z), (zone b hz).weyl_scri hz']
  simpa only [sub_self] using sub_pull4 0 0 (jacmat (stereo b) z)

lemma chart_flat (hf : Regular F) (b : Bool) (hz : z ∈ rim) :
    chart b F 0 z = flat b z := by
  have t : Tendsto (fun y => tx y (sp z)) (𝓝[>] z 0) (𝓝 z) := by
    have c : Continuous (fun y => tx y (sp z)) := continuous_id.tx continuous_const
    simpa only [tx_sp] using (c.tendsto (z 0)).mono_left (nhdsWithin_le_nhds (s := Ioi _))
  refine tendsto_nhds_unique_of_eventuallyEq
    ((Joint.slice (chart_cd hf b hz)).continuousAt.tendsto.comp t)
    ((flat_cd b (rim_strip hz)).continuousAt.tendsto.comp t) ?_
  filter_upwards [Ioo_mem_nhdsGT hz.2] with y hy
  exact local_eq (hf.flat (sp_stereo_ne_zero b _) ⟨hz.1.trans_lt hy.1, hy.2⟩)

lemma chart_shape (hf : Regular F) (b : Bool) (hz : z ∈ rim) : Shape (chart b F 0 z) (z 0) := by
  rw [chart_flat hf b hz]
  exact flat_shape b (rim_strip hz)

end

lemma chart_echo (hf : Regular F) (hz : z ∈ core)
    {w : ℝ → Met} (hw : FitsAt F w (stereo b z)) :
    Echo 99 (chart b F) (fun R => localMetric b (w R)) z := by
  have c := hf.cd (sp_stereo_ne_zero b z) (core_rim hz)
  change Tracks 100 atTop weight (fun R => F (par R)) w _ at hw
  have h : Echo 100 F w (stereo b z) :=
    ⟨slice_conv c, hw.tends weight_good (slice_conv c), hw⟩
  exact (Pair.refl (contDiff_stereo b).contDiffAt.tendsCAt).pullMetric h (by decide)

lemma chart_gate (hf : Regular F) (b : Bool) {h : Met} {G : ℝ} (hg : Gate F G h)
    (hz : z ∈ core) (hz' : z 0 = G) :
    ∃ aux, Echo 99 (chart b F) aux z ∧
      ∀ᶠ q : ℝ × V 4 in atTop ×ˢ 𝓝 z, q.2 0 = G →
        aux q.1 =ᶠ[𝓝 q.2] localMetric b h ∘ shift q.1 := by
  obtain ⟨w, hw, he⟩ := hg _ (sp_stereo_ne_zero b z) hz'
  change Middle.Gate.LocEq _ G w (fun R => Middle.Gate.cloth R h) _ at he
  refine ⟨_, chart_echo hf hz hw, ?_⟩
  filter_upwards [he.stereo, tendsto_fst.eventually (eventually_gt_atTop 0)] with q hq hr
  rw [← local_cloth hr]
  exact hq

/-! ## Primitives

Regularity, covariance and germ-local testing for the Y primitive.
For framing below. -/

open Physical (integralY integralY_eq cd_integralY pd_integralY)
variable {G : ℝ}

abbrev Along (G : ℝ) (z : V 4) (Q : V 4 → Prop) : Prop :=
  ∀ y ∈ uIcc G (z 0), Q (tx y (sp z))

lemma Along.finish {Q : V 4 → Prop} (h : Along G z Q) : Q z := by
  simpa only [tx_sp] using h _ right_mem_uIcc

lemma along_self {Q : V 4 → Prop} (h : z 0 = G) (hq : Q z) : Along G z Q := by
  subst G
  simpa [Along]

lemma along_in {s : Set ℝ} (hs : s.OrdConnected) (hg : G ∈ s) (hz : z 0 ∈ s) :
    Along G z (fun x => x 0 ∈ s) :=
  fun _ hy => hs.uIcc_subset hg hz hy

lemma along_core (hg : G ∈ Ioo 0 1) (hz : z ∈ core) :
    Along G z (· ∈ core) := along_in ordConnected_Ioo hg hz

lemma along_rim (hg : G ∈ Ico 0 1) (hz : z ∈ rim) :
    Along G z (· ∈ rim) := along_in ordConnected_Ico hg hz

lemma thicken_param {B : Type} [TopologicalSpace B] {b : B} {Q : B × V 4 → Prop}
    (h : Along G z (fun y => ∀ᶠ p in 𝓝 (b, y), Q p)) :
    ∀ᶠ p in 𝓝 (b, z), Along G p.2 (fun y => Q (p.1, y)) := by
  refine Evolution.eventually_uIcc tendsto_const_nhds
    (((continuous_apply 0).comp continuous_snd).tendsto _) ?_
  intro y hy
  rw [← nhds_prod_eq]
  exact ((continuous_fst.fst.prodMk
    (continuous_snd.tx continuous_fst.snd.sp)).tendsto ((b, z), y)).eventually (h y hy)

lemma thicken {Q : V 4 → Prop}
    (h : Along G z (fun y => ∀ᶠ x in 𝓝 y, Q x)) : ∀ᶠ x in 𝓝 z, Along G x Q := by
  refine Evolution.eventually_uIcc tendsto_const_nhds ((continuous_apply 0).tendsto _) ?_
  intro y hy
  rw [← nhds_prod_eq]
  exact ((continuous_snd.tx continuous_fst.sp).tendsto _).eventually (h y hy)

lemma primitive_shift {u v : V 4 → ℝ} {R : ℝ}
    (h : Along G z (fun y => u (shift R y) = v y)) :
    integralY G u (shift R z) = integralY G v z := by
  rw [integralY_eq, integralY_eq, shift_zero]
  apply intervalIntegral.integral_congr
  intro y hy
  dsimp
  rw [← h y hy, shift_tx]

variable {u : Wave ℝ} {k : ℕ∞ω}

lemma primitive_joint {U : E → V 4 → ℝ} {a : E → ℝ} {p : E} (hk : k ≠ ω)
    (ha : ContDiffAt ℝ k a p)
    (hu : Along (a p) z (fun y => ContDiffAt ℝ k (Function.uncurry U) (p, y))) :
    ContDiffAt ℝ k (fun q => integralY (a q.1) (U q.1) q.2) (p, z) := by
  simp only [integralY_eq]
  refine (ha.comp (p, z) contDiffAt_fst).integral
    (r₀ := fun q => U q.1.1 (tx q.2 (sp q.1.2)))
    ((contDiffAt_apply ℝ _ 0 z).comp (p, z) contDiffAt_snd) ?_ hk
  intro y hy
  exact (hu y hy).comp (f := fun q => (q.1.1, tx q.2 (sp q.1.2))) ((p, z), y)
     (contDiffAt_fst.fst.prodMk (contDiffAt_snd.tx contDiffAt_fst.snd.sp))

def Primitive (u v : V 4 → ℝ) (z : V 4) : Prop :=
  ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ v y ∧ pd 0 v y = u y

lemma primitive {v : V 4 → ℝ} (h : Along G z (fun y => ContDiffAt ℝ 1 v y)) :
    Primitive v (integralY G v) z := by
  filter_upwards [thicken (fun y hy => (h y hy).eventually (by decide))] with x hx
  exact ⟨(cd_integralY (by decide) hx).differentiableAt (by decide), pd_integralY hx⟩

/-- Echo passes through primitives based at the point. -/
lemma echo_integral {w : ℝ → V 4 → ℝ}
    (h : Echo (k + 1) u w z) (hk : k ≤ ∞) :
    Echo k (fun p => integralY (z 0) (u p)) (fun R => integralY (z 0) (w R)) z := by
  let s := interp weight (fun R => u (par R)) w
  refine (Pair.eval (A := fun i r => integralY (z 0) (s i r)) weight_good hk ?_).congr
    (.of_forall fun q => by simp only [s, interp_left])
    ((tendsto_fst.eventually weight_good.1).mono fun q hq => by simp only [s, interp_right _ _ hq]) .rfl
  intro r
  simp only [integralY_eq]
  let g (p : (ℝ × V 4) × ℝ) := (p.1.1, tx p.2 (sp p.1.2))
  have cg : ContDiffAt ℝ (k + 1) g ((r, z), z 0) :=
    contDiffAt_fst.fst.prodMk (contDiffAt_snd.tx contDiffAt_fst.snd.sp)
  have hk' : k + 1 ≤ ∞ := add_le_add_left hk 1
  refine (tendsCAt_fixed (c := z 0)).integral
    (r := fun R p => s R (g p).1 (g p).2)
    (r₀ := fun p => u 0 (g p).2)
    (((contDiffAt_apply ℝ _ 0 z).comp (r, z) contDiffAt_snd).tendsCAt)
    ?_ (hk'.trans_lt (by decide)).ne
  intro y hy
  have : y = z 0 := by simpa using hy
  subst y
  exact cg.tendsCAt.andThen (by simpa [g] using h.interp r)

/-- Local test for the primitive based at G, even though only
germ-local data for the integrand are provided. -/
lemma echo_primitive {w : ℝ → V 4 → ℝ}
    (h : Echo (k + 1) u w z) (hk : k ≤ ∞)
    (hu : Along G z (fun y => ContDiffAt ℝ (k + 1) (Function.uncurry u) (0, y))) :
    ∃ v, Echo k (fun p => integralY G (u p)) v z ∧
      ∀ᶠ R in atTop, Primitive (w R) (v R) z := by
  -- seed with the model, correct using a germ-local difference
  let base p := integralY G (u p)
  let change p := integralY (z 0) (u p)
  let v R := integralY (z 0) (w R)
  refine ⟨fun R => base (par R) - change (par R) + v R, ?_, ?_⟩
  · have hk' : k + 1 ≤ ∞ := add_le_add_left hk 1
    have c : ContDiffAt ℝ (k + 1) (Function.uncurry base) (0, z) :=
      primitive_joint (hk'.trans_lt (by decide)).ne contDiffAt_const hu
    have a : Echo k change v z := echo_integral h hk
    have e := (slice_conv (c.of_le le_self_add)).sub a.left
    have p := ((Pair.refl e).prod a).post (contDiffAt_fst.add contDiffAt_snd) hk
    exact p.congr (.of_forall fun _ => sub_add_cancel ..) (.of_forall fun _ => rfl)
      (.of_forall fun _ => sub_add_cancel ..)
  have ha : ∀ᶠ p : Param × V 4 in 𝓝 (0, z),
      Along G p.2 (fun y => ContDiffAt ℝ 1 (Function.uncurry u) (p.1, y)) :=
    thicken_param (Q := fun q => ContDiffAt ℝ 1 (Function.uncurry u) q)
      (fun y hy => ((hu y hy).of_le le_add_self).eventually (by decide))
  filter_upwards [(par_zero.prodMk_nhds tendsto_const_nhds).eventually ha,
    (tendsto_id.prodMk tendsto_const_nhds).eventually
      (h.right.eventually_contDiffAt le_add_self (by decide))] with R ha hb
  have cu : Along G z (fun y => ContDiffAt ℝ 1 (u (par R)) y) :=
    fun y hy => Joint.slice (ha y hy)
  have p : Primitive (u (par R)) (base (par R)) z := primitive cu
  have q : Primitive (u (par R)) (change (par R)) z :=
    primitive (along_self rfl (Along.finish cu))
  have r : Primitive (w R) (v R) z := primitive (along_self rfl hb)
  filter_upwards [p, q, r] with y hp hq hr
  refine ⟨(hp.1.sub hq.1).add hr.1, ?_⟩
  rw [pd_add (hp.1.sub hq.1) hr.1, pd_sub hp.1 hq.1, hp.2, hq.2, hr.2, sub_self, zero_add]

/-! ## More jet tools -/

variable {R : ℝ}

/-- Two fields agree as germs after window translation. -/
def Slides {B : Type} (R : ℝ) (a c : V 4 → B) (z : V 4) : Prop :=
  ∀ᶠ x in 𝓝 z, a (shift R x) = c x

lemma Slides.eq {B : Type} {a c : V 4 → B} (h : Slides R a c z) :
    a (shift R z) = c z := by
  unfold Slides at h
  exact h.self_of_nhds

lemma Slides.germ {B : Type} {a c : V 4 → B} (h : Slides R a c z) :
    ∀ᶠ x in 𝓝 z, Slides R a c x := Eventually.eventually_nhds h

lemma slides_one {B : Type} {a c : V 4 → B} : Slides 1 a c z ↔ a =ᶠ[𝓝 z] c := by
  simp [Slides, shift, EventuallyEq]

lemma Scales.slides {B : Type} {a : Wave B} (h : Scales a) (hR : 0 < R) (hz : z ∈ core) :
    ∀ᶠ p : Param × V 4 in 𝓝 (0, z), Slides R (a p.1) (a (rescale R p.1)) p.2 := by
  filter_upwards [(h hR hz).eventually_nhds] with p hp
  exact (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hp

lemma Slides.pd {a c : V 4 → E} (h : Slides R a c z) (i : Fin 4) :
    Slides R (pd i a) (pd i c) z := by
  filter_upwards [h.germ] with x hx
  have hx' : (fun y => a (y + Pi.single 1 (-log R))) =ᶠ[𝓝 x] c := hx
  rw [SmoothBranching.pd, SmoothBranching.pd, ← hx'.fderiv_eq, fderiv_comp_add_right]
  rfl

lemma station {a : V 4 → E} (ha : DifferentiableAt ℝ a z)
    (h : ∀ R : ℝ, 0 < R → a (shift R z) = a z) :
    pd 1 a z = 0 := by
  let e : V 4 := Pi.single 1 1
  have d : HasDerivAt (fun t : ℝ => z + t • e) e 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add z
  have da := ha.hasFDerivAt
  rw [show z = z + (0 : ℝ) • e by simp] at da
  have dc := da.comp_hasDerivAt (0 : ℝ) (f := fun t : ℝ => z + t • e) d
  simp only [zero_smul, add_zero] at dc
  refine dc.unique ((hasDerivAt_const _ (a z)).congr_of_eventuallyEq (.of_forall fun t => ?_))
  have he : t • e = Pi.single 1 t := by
    ext i
    by_cases hi : i = 1 <;> simp [hi, e]
  simpa [Function.comp, shift, he] using h (exp (-t)) (exp_pos _)

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]

lemma Joint.pd {a : B → V 4 → E} {p : B} (h : Joint (k + 1) a p z) (i : Fin 4) :
    Joint k (fun b => pd i (a b)) p z := by
  have hc : ContDiffAt ℝ (k + 1) (Function.uncurry (fun b : B × V 4 => a b.1)) ((p, z), z) :=
    h.comp (f := fun b => (b.1.1, b.2)) ((p, z), z) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  exact (hc.fderiv contDiffAt_snd le_rfl).clm_apply contDiffAt_const

variable {a : Wave E} {w : ℝ → V 4 → E}

lemma Echo.pd [CompleteSpace E]
    (h : Echo (k + 1) a w z) (i : Fin 4) (hk : k ≤ ∞) :
    Echo k (fun p => pd i (a p)) (fun r => pd i (w r)) z :=
  h.grad.post (contDiffAt_apply ℝ _ i _) hk

lemma echo_pi {a : Wave (ι → E)} {w : ℝ → V 4 → ι → E}
    (h : ∀ i, Echo k (fun p x => a p x i) (fun r x => w r x i) z) :
    Echo k a w z :=
  ⟨.pi fun i => (h i).left, .pi fun i => (h i).right, TendsCAt.pi fun i => (h i).track⟩

lemma Echo.lower {l : ℕ∞ω} (h : Echo k a w z) (hl : l ≤ k) : Echo l a w z :=
  h.of_le hl

lemma Joint.lower {a : B → V 4 → E} {p : B} {l : ℕ∞ω}
    (h : Joint k a p z) (hl : l ≤ k) : Joint l a p z :=
  h.of_le hl

end

open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
  FastInstances FastInstances.Normed FastInstances.Elementwise

open Coord.CurvatureFn (j2)
open Middle (Met Pair)
open Physical

variable {z : V 4} {R G : ℝ} {b : Bool}
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] {p : B}

/-! ## The anchored frame operation -/

abbrev Screen := V 4 → Mat 2 2

/-- Seed frame. -/
def seed (K : Met) : Screen := canonical ∘ K

def spinRate (K : Met) : V 4 → ℝ := spin K (seed K)

def phase (G : ℝ) (K : Met) := integralY G (spinRate K)

def turn (K : Met) (θ : V 4 → ℝ) : Screen := fun z => rot (θ z) * seed K z

/-- The anchored frame: seed frame rotated by the integrated phase,
as in `Physical.correct`. -/
def frame (G : ℝ) (K : Met) : Screen := turn K (phase G K)

variable {K K' : Met} {H : B → Met} {anchor : B → ℝ}

/-- A regular family limiting to the right shape. -/
structure Ready (H : B → Met) (p : B) (z : V 4) : Prop where
  cd : Joint 100 H p z
  shape : Shape (H p z) (z 0)

lemma joint_const {k : ℕ∞ω} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : V 4 → E} (h : ContDiffAt ℝ k u z) (p : B) : Joint k (fun _ => u) p z :=
  h.comp (f := Prod.snd) (p, z) contDiffAt_snd

lemma ready_vac (hv : LocalVac 100 K z) (p : B) : Ready (fun _ => K) p z :=
  ⟨joint_const hv.cd p, hv.shape.self_of_nhds⟩

lemma Ready.j_seed (h : Ready H p z) : Joint 62 (fun a => seed (H a)) p z :=
  (cd_canonical h.shape.posDef).comp (f := Function.uncurry H) (p, z) (h.cd.of_le (by decide))

lemma Ready.j_rate (h : Ready H p z) : Joint 61 (fun a => spinRate (H a)) p z := by
  have hd := h.j_seed.pd (k := 61) 0
  have hc := (h.cd.of_le (show 61 ≤ _ by decide)).prodMk
    ((h.j_seed.of_le (by decide)).prodMk hd)
  exact cd_spinFn.contDiffAt.comp _ hc

lemma joint_phase
    (ha : ContDiffAt ℝ 60 anchor p)
    (h : Along (anchor p) z (Ready H p)) :
    Joint 60 (fun a => phase (anchor a) (H a)) p z :=
  primitive_joint (by decide) ha (fun y hy => (h y hy).j_rate.of_le (by decide))

lemma joint_frame
    (ha : ContDiffAt ℝ 60 anchor p)
    (h : Along (anchor p) z (Ready H p)) :
    Joint 60 (fun a => frame (anchor a) (H a)) p z :=
  (cd_rot.contDiffAt.comp _ (joint_phase ha h)).matrix_mul
    (h.finish.j_seed.of_le (by decide))

lemma framed_turn {θ : V 4 → ℝ} (hv : LocalVac 100 K z)
    (hc : ContDiffAt ℝ 60 θ z) (hd : Primitive (spinRate K) θ z) :
    Framed 60 K (turn K θ) z := by
  have hs : ContDiffAt ℝ 60 (seed K) z :=
    ((ready_vac hv (0 : ℝ)).j_seed.slice).of_le (by decide)
  have ho : ∀ᶠ w in 𝓝 z, Ortho (K w) (seed K w) :=
    hv.shape.mono fun _ hw => ortho_canonical hw.posDef
  refine ⟨hv.of_le (by decide), (cd_rot.contDiffAt.comp _ hc).matrix_mul hs,
    ho.mono (fun _ hw => ortho_mul hw (rot_mul_transpose _)), ?_⟩
  filter_upwards [hv.cd.eventually (by decide), hs.eventually (by decide), ho.eventually_nhds, hd]
    with y hy hs ho hd
  exact parallel_rot (hy.differentiableAt (by decide)) (hs.differentiableAt (by decide))
    ho hd.1 hd.2

lemma framed_frame (hv : Along G z (LocalVac 100 K)) :
    Framed 60 K (frame G K) z :=
  framed_turn hv.finish
    (joint_phase contDiffAt_const (fun y hy => ready_vac (hv y hy) (0 : ℝ))).slice
    (primitive (fun y hy => (ready_vac (hv y hy) (0 : ℝ)).j_rate.slice.of_le (by decide)))

lemma slide_frame (h : Along G z (Slides R K K')) :
    Slides R (frame G K) (frame G K') z := by
  have hs y (hy : y ∈ uIcc G (z 0)) :
      Slides R (seed K) (seed K') (tx y (sp z)) :=
    Eventually.mono (h y hy) (fun _ hx => congrArg canonical hx)
  have hr y (hy : y ∈ uIcc G (z 0)) :
      Slides R (spinRate K) (spinRate K') (tx y (sp z)) := by
    filter_upwards [h y hy, hs y hy, (hs y hy).pd 0] with x hx hs hd
    unfold spinRate spin
    rw [hx, hs, hd]
  have hf : Along G z (Slides R (seed K) (seed K')) := hs
  filter_upwards [hf.finish, thicken hr] with x hs hr
  unfold frame turn phase
  rw [hs, primitive_shift hr]

/-! ## Frames in contact with a model -/

variable {F : Form} {w : ℝ → Met}

lemma echo_seed (e : Echo 99 F w z) (hs : Shape (F 0 z) (z 0)) :
    Echo 99 (fun a => seed (F a)) (fun r => seed (w r)) z :=
  e.post (cd_canonical hs.posDef) (by decide)

lemma echo_rate (e : Echo 99 F w z) (hs : Shape (F 0 z) (z 0)) :
    Echo 61 (fun a => spinRate (F a)) (fun r => spinRate (w r)) z := by
  have s := echo_seed e hs
  have d := (s.lower (show 61 + 1 ≤ _ by decide)).pd 0 (by decide)
  have h := (e.of_le (show 61 ≤ _ by decide)).prod ((s.of_le (by decide)).prod d)
  exact h.post cd_spinFn.contDiffAt (by decide)

lemma echo_turn (e : Echo 99 F w z) (hs : Shape (F 0 z) (z 0))
    {v : ℝ → V 4 → ℝ} (h : Echo 60 (fun a => phase G (F a)) v z) :
    Echo 60 (fun a => frame G (F a)) (fun r => turn (w r) (v r)) z := by
  have s := (echo_seed e hs).of_le (show 60 ≤ _ by decide)
  exact ((h.post cd_rot.contDiffAt (by decide)).prod s).post
    (contDiffAt_fst.matrix_mul contDiffAt_snd) (by decide)

/-- For a gate proxy the anchored frame itself follows the model. -/
lemma echo_gate (e : Echo 99 F w z) (hs : Shape (F 0 z) (z 0)) (hz : z 0 = G) :
    Echo 60 (fun a => frame G (F a)) (fun r => frame G (w r)) z := by
  subst G
  exact echo_turn e hs (echo_integral (echo_rate e hs) (by decide))

/-- Transport local physical witnesses through the framing step.
We need not use actual anchored frames here: the input fields may
not even be controlled on the whole segment to the anchor. -/
lemma echo_test (e : Echo 99 F w z)
    (h : Along G z (Ready F 0))
    (hv : ∀ᶠ r in atTop, LocalVac 100 (w r) z) :
    ∃ v, Echo 60 (fun a => frame G (F a)) v z ∧
      ∀ᶠ r in atTop, Framed 60 (w r) (v r) z := by
  have hs := h.finish.shape
  obtain ⟨v, he, hp⟩ := echo_primitive (k := 60) (echo_rate e hs) (by decide)
    (fun y hy => (h y hy).j_rate)
  refine ⟨_, echo_turn e hs he, ?_⟩
  have hc : ∀ᶠ r in atTop, ContDiffAt ℝ 60 (v r) z :=
    (tendsto_id.prodMk tendsto_const_nhds).eventually
      (he.right.eventually_contDiffAt le_rfl (by decide))
  filter_upwards [hv, hc, hp] with r hv hc hp
  exact framed_turn hv hc hp

/-! ## The soft jet -/

lemma Joint.grad {k : ℕ∞ω} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : B → V 4 → E} (h : Joint (k + 1) u p z) :
    Joint k (fun a => grad (u a)) p z :=
  contDiffAt_pi.mpr fun i => h.pd i

def hessian (K : Met) (z : V 4) : Fin 4 → Fin 4 → Mat 4 4 :=
  fun i j => pd i (pd j K) z

lemma joint_j2 (h : Joint ((50 + 1) + 1 + 1) H p z) :
    Joint (50 + 1) (fun a => j2 (H a)) p z := by
  have hess : Joint (50 + 1) (fun a => hessian (H a)) p z :=
    contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => (h.pd j).pd i
  have h₀ := h.lower (show (50 + 1) + 1 ≤ _ by decide)
  have hd := (h₀.of_le (show (50 + 1) ≤ _ by decide)).prodMk (h₀.grad.prodMk hess)
  exact hd

lemma echo_j2 (e : Echo ((50 + 1) + 1 + 1) F w z) :
    Echo (50 + 1) (fun a => j2 (F a)) (fun r => j2 (w r)) z := by
  have hess : Echo (50 + 1) (fun a => hessian (F a)) (fun r => hessian (w r)) z :=
    echo_pi fun i => echo_pi fun j => (e.pd j (by decide)).pd i (by decide)
  have e₀ := e.lower (show (50 + 1) + 1 ≤ _ by decide)
  have hd := (e₀.of_le (show (50 + 1) ≤ _ by decide)).prod (e₀.grad.prod hess)
  exact hd

variable {E E' : Screen} {A : B → Screen} {A₀ : Param → Screen} {v : ℝ → Screen}

lemma joint_softJet (h : Joint 100 H p z) (e : Joint 60 A p z) :
    Joint 50 (fun a => softJet (H a) (A a)) p z := by
  have y := joint_const (k := 50) (contDiffAt_apply ℝ _ 0 z) p
  have c := joint_j2 (h.lower (by decide))
  have d := e.lower (show 50 + 1 ≤ _ by decide)
  have hc := y.prodMk ((c.of_le (by decide)).prodMk
    (c.grad.prodMk ((d.of_le (by decide)).prodMk d.grad)))
  exact hc

lemma echo_softJet (h : Echo 99 F w z) (e : Echo 60 A₀ v z) :
    Echo 50 (fun a => softJet (F a) (A₀ a)) (fun r => softJet (w r) (v r)) z := by
  have y : Echo 50 (fun _ x => x 0) (fun _ x => x 0) z :=
    Pair.refl (contDiffAt_apply ℝ _ 0 z).tendsCAt
  have c := echo_j2 (h.lower (by decide))
  have d := e.lower (show 50 + 1 ≤ _ by decide)
  have hc := y.prod ((c.of_le (by decide)).prod
    (c.grad.prod ((d.of_le (by decide)).prod d.grad)))
  exact hc

lemma slide_j2 (h : Slides R K K' z) :
    Slides R (j2 K) (j2 K') z := by
  filter_upwards [h.germ] with x hx
  exact Prod.ext hx.eq (Prod.ext (funext fun i => (hx.pd i).eq)
    (funext fun i => funext fun j => ((hx.pd j).pd i).eq))

lemma slide_softJet (h : Slides R K K' z) (e : Slides R E E' z) :
    Slides R (softJet K E) (softJet K' E') z := by
  filter_upwards [(slide_j2 h).germ, e.germ] with x hx he
  exact Prod.ext (Middle.shift_zero ..) (Prod.ext hx.eq
    (Prod.ext (funext fun i => (hx.pd i).eq) (Prod.ext he.eq (funext fun i => (he.pd i).eq))))

/-! ## Soft extension of the packed state -/

variable {ι : Type} {P : Profile ι} {pack : Packing ι}

/-- The data in `Soft`. -/
structure Recipe (P : Profile ι) (pack : Packing ι) where
  a : ι → ℕ
  u : ι → SoftJet → ℝ
  tier (i : ι) : P.tier i ≤ a i
  smooth (i : ι) (o : SoftJet) : Shape o.2.1.1 o.1 → ContDiffAt ℝ ∞ (u i) o
  agrees (i : ι) (K : Met) (E : Screen) (z : V 4) :
    0 < z 0 → Framed 5 K E z →
    pack K E z i = η (z 0) ^ a i * u i (softJet K E z)
  sharp (i : ι) : P.r i ≤ a i ∨ P.r i ≤ a i + 16 ∧
    (∀ K E z, RegularBoundary K E z → u i (softJet K E z) = 0)

lemma recipe (h : P.Soft pack) : Nonempty (Recipe P pack) := by
  choose a u ht hc he hv using h
  exact ⟨a, u, ht, hc, he, hv⟩

namespace Recipe

variable (D : Recipe P pack)

/-- Smooth factor available through Scri. -/
def factor (K : Met) (E : Screen) (i : ι) (z : V 4) := D.u i (softJet K E z)

def slot (i : ι) (o : SoftJet) := η o.1 ^ D.a i * D.u i o

def state : Packing ι := fun K E z i => D.slot i (softJet K E z)

/-- State on the anchored frame. -/
def ship (G : ℝ) (K : Met) : V 4 → ι → ℝ :=
  D.state K (frame G K)

lemma slot_cd (i : ι) (o : SoftJet) (hy : 0 < o.1) (hs : Shape o.2.1.1 o.1) :
    ContDiffAt ℝ ∞ (D.slot i) o :=
  (((contDiffAt_η hy).comp o contDiffAt_fst).pow _).mul (D.smooth i o hs)

lemma factor_cd (ha : ContDiffAt ℝ 60 anchor p)
    (h : Along (anchor p) z (Ready H p)) (i : ι) :
    Joint 50 (fun a => D.factor (H a) (frame (anchor a) (H a)) i) p z := by
  have j := joint_softJet h.finish.cd (joint_frame ha h)
  exact ContDiffAt.comp (p, z)
    ((D.smooth i _ h.finish.shape).of_le (by decide)) j

lemma ship_cd [Fintype ι] (hy : 0 < z 0) (h : Along G z (Ready H p)) :
    Joint 50 (fun a => D.ship G (H a)) p z := by
  have j := joint_softJet h.finish.cd (joint_frame contDiffAt_const h)
  exact contDiffAt_pi.mpr fun i =>
    ContDiffAt.comp (p, z) ((D.slot_cd i _ hy h.finish.shape).of_le (by decide)) j

lemma state_echo [Fintype ι] (h : Echo 99 F w z) (e : Echo 60 A₀ v z)
    (hy : 0 < z 0) (hs : Shape (F 0 z) (z 0)) :
    Echo 50 (fun a => D.state (F a) (A₀ a)) (fun r => D.state (w r) (v r)) z := by
  have j := echo_softJet h e
  exact echo_pi fun i => j.post (D.slot_cd i _ hy hs) (by decide)

lemma ship_slide (h : Along G z (Slides R K K')) :
    Slides R (D.ship G K) (D.ship G K') z := by
  filter_upwards [slide_softJet h.finish (slide_frame h)] with x hx
  exact funext fun i => congrArg (D.slot i) hx

lemma ship_scale (hg : G ∈ Ioo 0 1) (h : Scales F) :
    Scales (fun a => D.ship G (F a)) := by
  intro r hr z hz
  let Q := fun q : Param × V 4 => Slides r (F q.1) (F (rescale r q.1)) q.2
  have t := thicken_param (Q := Q)
    (fun y hy => h.slides hr (along_core hg hz y hy))
  exact t.mono fun _ he => (D.ship_slide he).eq

lemma nearby (hy : 0 < z 0) (h : Framed 60 K E z) :
    ∀ᶠ x in 𝓝 z, 0 < x 0 ∧ Framed 60 K E x :=
  (((continuous_apply 0).tendsto z).eventually (lt_mem_nhds hy)).and h.eventually

lemma eq_pack (hy : 0 < z 0) (h : Framed 60 K E z) :
    pack K E =ᶠ[𝓝 z] D.state K E :=
  (nearby hy h).mono fun x hx =>
    funext fun i => D.agrees i K E x hx.1 (hx.2.of_le (by decide))

lemma at_state [Fintype ι] (hs : P.Supports pack) (hy : 0 < z 0) (h : Framed 60 K E z) :
    P.At (D.state K E) z := by
  have he := D.eq_pack hy h
  have hd : grad (pack K E) z = grad (D.state K E) z :=
    funext fun _ => he.pd_eq
  rw [at_residual, ← he.self_of_nhds, ← hd, ← at_residual]
  exact (hs.physical hy (h.of_le (by decide))).2.1

end Recipe

/-! ## The flat ship: calm uniformly in the anchor -/

abbrev anchors := Icc (0 : ℝ) (1 / 2)

lemma anchor_rim (hg : G ∈ anchors) : G ∈ Ico 0 1 :=
  ⟨hg.1, hg.2.trans_lt (by norm_num)⟩

section Flat

variable [Static.API]

lemma flat_ready (b : Bool) (hg : G ∈ anchors) (hz : z ∈ rim) :
    Along G z (Ready (fun _ => flat b) G) := by
  intro y hy
  have ht := rim_strip (along_rim (anchor_rim hg) hz y hy)
  exact ⟨joint_const (flat_cd b ht) _, flat_shape b ht⟩

lemma flat_slides (b : Bool) (hg : G ∈ anchors) (hr : 0 < R) (hz : z ∈ rim) :
    Along G z (Slides R (flat b) (flat b)) := by
  intro y hy
  have ht := rim_strip (along_rim (anchor_rim hg) hz y hy)
  exact (strip_open.eventually_mem ht).mono fun _ hx => flat_shift hr hx

variable [CurvatureAPI]

/-- Boundary trace facts, including stationarity in this framing. -/
lemma flat_boundary (b : Bool) (hg : G ∈ anchors) (hz : z ∈ rim) (hz' : z 0 = 0) :
    RegularBoundary (flat b) (frame G (flat b)) z := by
  have ht := rim_strip hz
  have ck := flat_cd b ht
  have ce := (joint_frame contDiffAt_id (flat_ready b hg hz)).slice
  exact {
    boundary := hz'
    cd := ck.of_le (by decide)
    frame_cd := ce.of_le (by decide)
    shape := (strip_open.eventually_mem ht).mono fun _ hx _ =>
      ⟨flat_shape b hx, (zone b hx).stereoFacts.bsh⟩
    weyl := flat_weyl b ht hz'
    station := station ((cd_sigma.contDiffAt.comp z ck).differentiableAt (by decide))
      (fun _ hr => congrArg σ (flat_shift hr ht))
    station_frame := station (ce.differentiableAt (by decide))
      (fun _ hr => (slide_frame (flat_slides b hg hr hz)).eq)
  }

lemma Recipe.flat_calm (D : Recipe P pack) (b : Bool) (i : ι) :
    ∃ n ≥ P.r i, Calm (fun g z => D.ship g (flat b) z i) n := by
  let u g := D.factor (flat b) (frame g (flat b)) i
  have hc g (hg : g ∈ anchors) z (hz : z ∈ rim) : Joint 33 u g z :=
    (D.factor_cd contDiffAt_id (flat_ready b hg hz) i).of_le (by decide)
  have he g z : D.ship g (flat b) z i = η (z 0) ^ D.a i * u g z := rfl
  rcases D.sharp i with h|⟨h, hv⟩
  · refine ⟨_, h, fun g z => u g z * z 0, ?_⟩
    intro g hg z hz
    dsimp only
    refine ⟨(hc g hg z hz).mul (joint_const (contDiffAt_apply ℝ _ 0 z) g),
      fun hy => by rw [hy, mul_zero], ?_⟩
    intro hy
    rw [he, ← mul_assoc, mul_div_cancel_right₀ _ hy.ne']
  · refine ⟨_, h, u, ?_⟩
    intro g hg z hz
    dsimp only
    refine ⟨hc g hg z hz, fun hy => hv _ _ _ (flat_boundary b hg hz hy), ?_⟩
    intro hy
    rw [he, pow_add, η_pow hy, mul_right_comm _ (z 0), mul_div_cancel_right₀ _ hy.ne']

lemma Recipe.uniform [Fintype ι] (D : Recipe P pack) (b : Bool) :
    ∃ C, 0 < C ∧ ∀ G ∈ anchors, Baseline P C (D.ship G (flat b)) :=
  calm_root (D.flat_calm b) (fun _ hg _ hr _ hz =>
    (D.ship_slide (flat_slides b hg hr (core_rim hz))).eq)

end Flat

/-! ## Bringing together model, proxies and actual solution -/

variable {T C : ℝ}

/-- The actual global vacuum hypothesis. -/
def Actual (G T : ℝ) (h : Met) : Prop :=
  ∀ x : V 4, sp x ≠ 0 → x 0 ∈ Ioc 0 G → t x < T → StripVac 100 h x

variable {h : Met}

lemma actual_local [CurvatureAPI] (hv : Actual G T h) (b : Bool)
    (hz : z 0 ∈ Ioc 0 G) (ht : z 1 < T) :
    Along G z (LocalVac 100 (localMetric b h)) := by
  have hg : G ∈ Ioc 0 G := ⟨hz.1.trans_le hz.2, le_rfl⟩
  intro y hy
  have hy' := along_in ordConnected_Ioc hg hz y hy
  exact (Vac.vac_iff (by decide) hy'.1).mp
    (hv _ (sp_stereo_ne_zero b _) hy' (by rw [t_stereo]; exact ht))

namespace Recipe

variable (D : Recipe P pack)
variable [Static.API]

lemma chart_baseline (hg : G ∈ Ioo 0 1) (hf : Regular F)
    (hc : Baseline P C (D.ship G (flat b))) :
    Baseline P C (D.ship G (chart b F 0)) := by
  intro z hz hx i
  have h : Along G z (Slides 1 (chart b F 0) (flat b)) :=
    fun y hy => slides_one.mpr
      ((core_open.eventually_mem (along_core hg (below_core hz) y hy)).mono
        fun _ hy => chart_flat hf b (core_rim hy))
  have he := slides_one.mp (D.ship_slide h)
  exact (cnorm_congr hz.1 (he.fun_comp (· i))).trans_le (hc z hz hx i)

variable [CurvatureAPI] [Fintype ι]

lemma signal (hg : G ∈ Ioo 0 1) (hs : P.Supports pack)
    (hc : Baseline P C (D.ship G (flat b))) (hf : Regular F) (ht : Tests F)
    (ha : Gate F G h) (hv : Actual G T h) :
    Signal P C G T (fun p => D.ship G (chart b F p)) (D.ship G (localMetric b h)) := by
  have hr z (hz : z ∈ rim) : Along G z (Ready (chart b F) 0) := by
    intro y hy
    have hx := along_rim ⟨hg.1.le, hg.2⟩ hz y hy
    exact ⟨chart_cd hf b hx, chart_shape hf b hx⟩
  refine {
    cd := fun hz => D.ship_cd hz.1 (hr _ (core_rim hz))
    scale := D.ship_scale hg (chart_scale hf b)
    mild := fun i =>
      ⟨_, D.tier i, _, fun z hz => (D.factor_cd contDiffAt_const (hr z hz) i).of_le (by decide),
        fun _ _ => rfl⟩
    root := D.chart_baseline hg hf hc
    tests := ?_
    gate := ?_
    state := ?_
  }
  · intro z hz
    obtain ⟨w, hw, hvac⟩ := ht _ (sp_stereo_ne_zero b z) hz
    have e := chart_echo hf hz hw
    have h := hr z (core_rim hz)
    obtain ⟨v, ev, hv'⟩ := echo_test e h
      (hvac.mono fun _ => (Vac.vac_iff (by decide) hz.1).mp)
    exact ⟨_, (D.state_echo e ev hz.1 h.finish.shape).lower (by decide),
      hv'.mono fun _ hv' => D.at_state hs hz.1 hv'⟩
  · intro z hz'
    have hz : z ∈ core := by show z 0 ∈ Ioo 0 1; rwa [hz']
    obtain ⟨w, e, he⟩ := chart_gate hf b ha hz hz'
    have hshape := (hr z (core_rim hz)).finish.shape
    have edata := D.state_echo e (echo_gate e hshape hz') hz.1 hshape
    refine ⟨fun r => D.ship G (w r), edata.lower (by decide), ?_⟩
    filter_upwards [he] with q he hq
    have hsl : Slides q.1 (localMetric b h) (w q.1) q.2 := (he hq).symm
    exact EventuallyEq.symm (D.ship_slide (along_self hq hsl))
  · intro z hz hz'
    have hv' := actual_local hv b hz hz'
    have cd := D.ship_cd hz.1 (fun y hy => ready_vac (hv' y hy) (0 : ℝ))
    exact ⟨cd.slice.of_le (by decide),
      (nearby hz.1 (framed_frame hv')).mono fun _ hy => D.at_state hs hy.1 hy.2⟩

include D in
lemma tiny [UpAPI] (hp : P.Good true) (hs : P.Supports pack) (b : Bool) :
    ∀ᶠ G in 𝓝[>] (0 : ℝ), ∀ T F h, Regular F → Tests F → Gate F G h →
      Actual G T h → SharpTail P pack (localMetric b h) G T := by
  obtain ⟨C, hC, hbase⟩ := D.uniform b
  filter_upwards [UpAPI.reach P hp C,
      Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)]
    with G reach hg T F h hf ht ha hv
  have s := D.signal ⟨hg.1, hg.2.trans (by norm_num)⟩ hs
    (hbase G ⟨hg.1.le, hg.2.le⟩) hf ht ha hv
  obtain ⟨c, t, hc, hbound⟩ := s.drive hp reach hC hg
  obtain ⟨t', ht'⟩ := exists_lt (min t T)
  obtain ⟨ht', ht''⟩ := lt_min_iff.mp ht'
  refine ⟨frame G _, fun _ hz hz' _ => framed_frame (actual_local hv b hz hz'), t', ht'', c, hc, ?_⟩
  intro z hz hz' hx i
  have he := D.eq_pack hz.1 (framed_frame (actual_local hv b hz (hz'.trans ht'')))
  exact (cnorm_congr hz.1 (he.fun_comp (· i))).trans_le
    ((hbound z hz (hz'.trans ht') (hx.trans (by norm_num))).2 i)

end Recipe

public theorem tailAPI [UpAPI] [Static.API] [CurvatureAPI] : TailAPI := by
  constructor
  intro ι _ P pack hp hs hsoft
  obtain ⟨D⟩ := recipe hsoft
  filter_upwards [eventually_all.mpr (D.tiny hp hs)] with G hg T F h hf ht ha hv b
  exact hg b T F h hf ht ha hv

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Far.Model.Driver.tailAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Model.Driver
