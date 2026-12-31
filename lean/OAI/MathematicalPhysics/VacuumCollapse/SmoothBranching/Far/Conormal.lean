module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Common
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormComp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Conormal calculus on the far strip

The jet norm `cnorm` in the positive half-space uses the log transverse coordinate.
This file collects

* algebra and smooth composition,
* comparison with `jnorm` (uniform down to Y=0 in one direction),
* control of the Euler and tangential derivatives,
* power weights.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far

set_option autoImplicit false

public section
noncomputable section

open SmoothBranching.Extensions

open _root_.Set _root_.Filter Topology
open scoped _root_.ContDiff FastInstances

variable {k : ℕ} {p z : V 4} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {u v : V 4 → E} {m : ℕ∞ω} {B : ℝ}

theorem eventually_pos (hz : 0 < z 0) : ∀ᶠ w in 𝓝 z, 0 < w 0 :=
  (continuous_apply (0 : Fin 4)).continuousAt.eventually (lt_mem_nhds hz)

theorem tendsto_fromLog (hz : 0 < z 0) : Tendsto fromLog (𝓝 (toLog z)) (𝓝 z) := by
  have h := (contDiff_fromLog (k := 0)).continuous.continuousAt (x := toLog z)
  rwa [ContinuousAt, fromLog_toLog hz] at h

theorem cd_fromLog (hz : 0 < z 0) (hu : ContDiffAt ℝ m u z) :
    ContDiffAt ℝ m (u ∘ fromLog) (toLog z) :=
  ContDiffAt.comp _ (by rwa [fromLog_toLog hz]) contDiff_fromLog.contDiffAt

theorem cd_of_fromLog (hz : 0 < z 0) (hu : ContDiffAt ℝ m (u ∘ fromLog) (toLog z)) :
    ContDiffAt ℝ m u z :=
  (hu.comp z (contDiffAt_toLog hz)).congr_of_eventuallyEq <|
    (eventually_pos hz).mono fun _ h => (congrArg u (fromLog_toLog h)).symm

theorem continuousAt_cnorm (hz : 0 < z 0) (hu : ContDiffAt ℝ k u z) :
    ContinuousAt (cnorm k u) z :=
  (cd_fromLog hz hu).continuousAt_jnorm.comp (contDiffAt_toLog (k := 0) hz).continuousAt

theorem cnorm_nonneg (k : ℕ) (u : V 4 → E) (z : V 4) :
    0 ≤ cnorm k u z := jnorm_nonneg ..

theorem cnorm_const (k : ℕ) (c : E) (z : V 4) :
    cnorm k (fun _ => c) z = ‖c‖ := jnorm_const ..

theorem cnorm_zero_fun : cnorm k (0 : V 4 → E) z = 0 :=
  jnorm_zero_fun

theorem cnorm_neg : cnorm k (-u) z = cnorm k u z :=
  jnorm_neg (f := u ∘ fromLog)

section

variable (hz : 0 < z 0)
include hz

theorem cnorm_add (hu : ContDiffAt ℝ k u z) (hv : ContDiffAt ℝ k v z) :
    cnorm k (u + v) z ≤ cnorm k u z + cnorm k v z :=
  jnorm_add (cd_fromLog hz hu) (cd_fromLog hz hv)

theorem cnorm_sub (hu : ContDiffAt ℝ k u z) (hv : ContDiffAt ℝ k v z) :
    cnorm k (u - v) z ≤ cnorm k u z + cnorm k v z :=
  jnorm_sub (cd_fromLog hz hu) (cd_fromLog hz hv)

theorem cnorm_le_sub_add (hu : ContDiffAt ℝ k u z) (hv : ContDiffAt ℝ k v z) :
    cnorm k u z ≤ cnorm k (u - v) z + cnorm k v z := by
  simpa only [sub_add_cancel] using cnorm_add (u := u - v) hz (hu.sub hv) hv

theorem cnorm_const_smul (a : ℝ) (hu : ContDiffAt ℝ k u z) :
    cnorm k (a • u) z = ‖a‖ * cnorm k u z :=
  jnorm_const_smul a (cd_fromLog hz hu)

theorem cnorm_smul {a : V 4 → ℝ} (ha : ContDiffAt ℝ k a z) (hu : ContDiffAt ℝ k u z) :
    cnorm k (a • u) z ≤ 2 ^ k * cnorm k a z * cnorm k u z :=
  jnorm_smul (cd_fromLog hz ha) (cd_fromLog hz hu)

theorem cnorm_mul {a b : V 4 → ℝ} (ha : ContDiffAt ℝ k a z) (hb : ContDiffAt ℝ k b z) :
    cnorm k (a * b) z ≤ 2 ^ k * cnorm k a z * cnorm k b z :=
  cnorm_smul hz ha hb

theorem cnorm_clm_comp (L : E →L[ℝ] F) (hu : ContDiffAt ℝ k u z) :
    cnorm k (L ∘ u) z ≤ ‖L‖ * cnorm k u z :=
  jnorm_clm_comp L (cd_fromLog hz hu)

theorem cnorm_comp {g : E → F} (hg : ContDiffAt ℝ k g (u z))
    (hu : ContDiffAt ℝ k u z) (hB : cnorm k u z ≤ B) :
    cnorm k (g ∘ u) z ≤ jetFactor k B * jnorm k g (u z) := by
  rw [← fromLog_toLog hz] at hg
  have := jnorm_comp_bound (f := u ∘ fromLog) hg (cd_fromLog hz hu) hB
  rw [Function.comp_apply, fromLog_toLog hz] at this
  exact this

variable {w : V 4 → E × F}

theorem cnorm_prod (hw : ContDiffAt ℝ k w z) :
    cnorm k w z = max (cnorm k (fun x => (w x).1) z) (cnorm k (fun x => (w x).2) z) :=
  jnorm_prod (cd_fromLog hz hw)

theorem cnorm_fst (hw : ContDiffAt ℝ k w z) :
    cnorm k (fun x => (w x).1) z ≤ cnorm k w z :=
  (le_max_left ..).trans_eq (cnorm_prod hz hw).symm

theorem cnorm_snd (hw : ContDiffAt ℝ k w z) :
    cnorm k (fun x => (w x).2) z ≤ cnorm k w z :=
  (le_max_right ..).trans_eq (cnorm_prod hz hw).symm

theorem cnorm_prodMk {u' : V 4 → F} (hu : ContDiffAt ℝ k u z)
    (hu' : ContDiffAt ℝ k u' z) :
    cnorm k (fun x => (u x, u' x)) z = max (cnorm k u z) (cnorm k u' z) :=
  cnorm_prod hz (hu.prodMk hu')

variable {ι : Type*} [Fintype ι] {R : ι → Type*}
  [∀ i, NormedAddCommGroup (R i)] [∀ i, NormedSpace ℝ (R i)] {g : V 4 → ∀ i, R i}

theorem cnorm_apply (hg : ContDiffAt ℝ k g z) (i : ι) :
    cnorm k (fun x => g x i) z ≤ cnorm k g z :=
  jnorm_apply (cd_fromLog hz hg) i

theorem cnorm_pi_le_iff (hg : ContDiffAt ℝ k g z) (hB : 0 ≤ B) :
    cnorm k g z ≤ B ↔ ∀ i, cnorm k (fun x => g x i) z ≤ B :=
  jnorm_pi_le_iff (cd_fromLog hz hg) hB

end

theorem cnorm_comp_compact {s : Set E} {g : E → F} (hs : IsCompact s)
    (hg : ∀ x ∈ s, ContDiffAt ℝ k g x) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃u : V 4 → E⦄ ⦃z : V 4⦄, 0 < z 0 → ContDiffAt ℝ k u z →
      u z ∈ s → cnorm k u z ≤ B → cnorm k (g ∘ u) z ≤ C := by
  obtain ⟨C, hc, h⟩ := jnorm_comp_compact (E := V 4) hs hg B
  exact ⟨C, hc, fun _ _ hz hu hx => h (cd_fromLog hz hu)
    (by rwa [Function.comp_apply, fromLog_toLog hz])⟩

theorem cnorm_comp_sub [CompleteSpace F] {s : Set E} {g : E → F} (hs : IsCompact s)
    (hg : ∀ x ∈ s, ContDiffAt ℝ (k + 1) g x) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃u v : V 4 → E⦄ ⦃z : V 4⦄, 0 < z 0 →
      ContDiffAt ℝ k u z → ContDiffAt ℝ k v z → u z ∈ s → v z ∈ s →
      cnorm k u z ≤ B → cnorm k v z ≤ B →
      cnorm k (g ∘ u - g ∘ v) z ≤ C * cnorm k (u - v) z := by
  obtain ⟨C, hc, h⟩ := jnorm_comp_sub (E := V 4) hs hg B
  exact ⟨C, hc, fun _ _ _ hz hu hv hx hy => h (cd_fromLog hz hu) (cd_fromLog hz hv)
    (by rwa [Function.comp_apply, fromLog_toLog hz])
    (by rwa [Function.comp_apply, fromLog_toLog hz])⟩

/-! ## Comparison with ordinary jet norms -/

private def transverse (p : V 4) : V 4 := tx (s2Y (p 0)) 0
private def tangential (p : V 4) : V 4 := tx 0 (sp p)

/-- Price for passing to the conormal jet norm on `0 < Y ≤ G`. -/
def zoomFee (k : ℕ) (G : ℝ) : ℝ :=
  jetFactor k (G * jnorm k transverse 0 + jnorm k tangential 0)

theorem zoomFee_pos (k : ℕ) (G : ℝ) : 0 < zoomFee k G := jetFactor_pos ..

variable {L G : ℝ}

theorem cnorm_le_jnorm (hz : 0 < z 0) (hG : z 0 ≤ G) (hu : ContDiffAt ℝ k u z) :
    cnorm k u z ≤ zoomFee k G * jnorm k u z := by
  have eq : (fun p => fromLog (toLog z + p) - tangential z) =
      z 0 • transverse + tangential := by
    funext p
    have h : s2Y ((toLog z + p) 0) = z 0 * s2Y (p 0) := by
      rw [← s2Y_Y2s hz, Pi.add_apply, toLog_zero]
      rw [s2Y, mul_add, Real.exp_add]; rfl
    rw [fromLog, h, sp_add, sp_toLog, Pi.add_apply, Pi.smul_apply]
    unfold tangential transverse
    rw [← tx_sub, ← tx_smul, ← tx_add, sub_zero, add_sub_cancel_left, smul_zero, zero_add, add_zero]
  have ht : ContDiffAt ℝ k transverse 0 :=
    ((contDiff_s2Y.comp (contDiff_apply ..)).tx contDiff_const).contDiffAt
  have ht' : ContDiffAt ℝ k tangential 0 := (contDiff_const.tx contDiff_sp).contDiffAt
  unfold cnorm zoomFee
  rw [show jnorm k u z = jnorm k u (fromLog (toLog z)) by rw [fromLog_toLog hz]]
  apply jnorm_comp_center (a := tangential z) (by rwa [fromLog_toLog hz])
    contDiff_fromLog.contDiffAt
  have hadd := jnorm_comp_add_left k (fun p => fromLog p - tangential z) (toLog z) 0
  rw [eq, add_zero] at hadd
  rw [← hadd]
  refine (jnorm_add (f := z 0 • transverse) (contDiffAt_const.smul ht) ht').trans ?_
  rw [jnorm_const_smul _ ht, Real.norm_of_nonneg hz.le]
  exact add_le_add_left (mul_le_mul_of_nonneg_right hG (jnorm_nonneg ..)) _

/-- Price for recovering the ordinary jet norm on `L ≤ Y ≤ G`, `L > 0`. -/
def unzoomFee (k : ℕ) (L G : ℝ) : ℝ :=
  jetFactor k (sSup ((fun r => jnorm k toLog (tx r 0)) '' Icc L G))

theorem unzoomFee_pos (k : ℕ) (L G : ℝ) : 0 < unzoomFee k L G := jetFactor_pos ..

theorem jnorm_le_cnorm (hL : 0 < L) (hz : z 0 ∈ Icc L G) (hu : ContDiffAt ℝ k u z) :
    jnorm k u z ≤ unzoomFee k L G * cnorm k u z := by
  have hpos := hL.trans_le hz.1
  have huv : u =ᶠ[𝓝 z] (u ∘ fromLog) ∘ toLog :=
    (eventually_pos hpos).mono fun _ h => (congrArg u (fromLog_toLog h)).symm
  rw [jnorm_congr huv]
  unfold unzoomFee cnorm
  apply jnorm_comp_center (a := tangential z) (cd_fromLog hpos hu) (contDiffAt_toLog hpos)
  have eq : (fun p => toLog p - tangential z) =
      (fun p => toLog (p + -tangential z)) := by
    funext p
    rw [← sub_eq_add_neg, toLog, toLog, Pi.sub_apply, sp_sub]
    unfold tangential
    rw [← tx_sub, tx_zero, sp_tx, sub_zero, sub_zero]
  have eq' : z + -tangential z = tx (z 0) 0 := by
    calc
      _ = tx (z 0) (sp z) - tx 0 (sp z) := by rw [tx_sp]; rfl
      _ = _ := by rw [← tx_sub, sub_zero, sub_self]
  rw [eq, jnorm_comp_add_right, eq']
  have hc : ContinuousOn (fun r => jnorm k toLog (tx r 0)) (Icc L G) :=
    fun r hr => ((contDiffAt_toLog (z := tx r 0) (hL.trans_le hr.1)).continuousAt_jnorm.comp
      (f := fun s => tx s 0) (continuousAt_id.tx continuousAt_const)).continuousWithinAt
  exact le_csSup (isCompact_Icc.image_of_continuousOn hc).bddAbove (mem_image_of_mem _ hz)

/-! ## Euler and tangential derivatives -/

theorem differentiable_fromLog : Differentiable ℝ fromLog :=
  contDiff_fromLog.differentiable one_ne_zero

private theorem pd_fromLog (i : Fin 4) (p : V 4) : pd i fromLog p =
    tx (s2Y (p 0) * (-2 * (Pi.single i 1 : V 4) 0)) (sp (Pi.single i 1)) := by
  have h := ((hasFDerivAt_apply (𝕜 := ℝ) 0 p).const_mul (-2)).exp
  unfold fromLog s2Y
  rw [pd_tx h.differentiableAt (differentiable_sp p), h.pd, pd_sp]
  rfl

theorem pd_zero_fromLog (p : V 4) :
    pd 0 fromLog p = Pi.single 0 (-2 * s2Y (p 0)) := by
  rw [pd_fromLog, Pi.single_eq_same, sp_single_zero, tx_single_zero, mul_one, mul_comm]

theorem pd_succ_fromLog (p : V 4) (i : Fin 3) :
    pd i.succ fromLog p = Pi.single i.succ 1 := by
  rw [pd_fromLog, Pi.single_eq_of_ne i.succ_ne_zero.symm, sp_single_succ, mul_zero,
    mul_zero, tx_single_succ]

theorem pd_zero_comp_fromLog (hu : DifferentiableAt ℝ u (fromLog p)) :
    pd 0 (u ∘ fromLog) p = (-2 * s2Y (p 0)) • pd 0 u (fromLog p) := by
  rw [pd_comp hu (differentiable_fromLog p), pd_zero_fromLog, pd,
    ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]

theorem pd_succ_comp_fromLog (hu : DifferentiableAt ℝ u (fromLog p)) (i : Fin 3) :
    pd i.succ (u ∘ fromLog) p = pd i.succ u (fromLog p) := by
  rw [pd_comp hu (differentiable_fromLog p), pd_succ_fromLog]
  rfl

private theorem eventually_diff (hz : 0 < z 0) (hu : ContDiffAt ℝ (k + 1) u z) :
    ∀ᶠ p in 𝓝 (toLog z), DifferentiableAt ℝ u (fromLog p) :=
  tendsto_fromLog hz ((hu.eventually (by simp)).mono
    fun _ h => h.differentiableAt (by simp))

theorem cnorm_pd_succ (hz : 0 < z 0) (hu : ContDiffAt ℝ (k + 1) u z) (i : Fin 3) :
    cnorm k (pd i.succ u) z ≤ cnorm (k + 1) u z := by
  have eq : pd i.succ (u ∘ fromLog) =ᶠ[𝓝 (toLog z)] pd i.succ u ∘ fromLog :=
    (eventually_diff hz hu).mono fun _ h => pd_succ_comp_fromLog h _
  exact (jnorm_congr eq.symm).le.trans (jnorm_pd (cd_fromLog hz hu) _)

theorem cnorm_euler (hz : 0 < z 0) (hu : ContDiffAt ℝ (k + 1) u z) :
    cnorm k (fun w => w 0 • pd 0 u w) z ≤ cnorm (k + 1) u z := by
  have eq : (fun w => w 0 • pd 0 u w) ∘ fromLog =ᶠ[𝓝 (toLog z)]
      (-1/2 : ℝ) • pd 0 (u ∘ fromLog) := by
    filter_upwards [eventually_diff hz hu] with p hp
    rw [Pi.smul_apply, pd_zero_comp_fromLog hp, smul_smul, ← mul_assoc]
    norm_num
    rfl
  rw [cnorm, jnorm_congr eq, jnorm_const_smul _ ((cd_fromLog hz hu).pd _ le_rfl)]
  exact (mul_le_of_le_one_left (jnorm_nonneg ..) (by norm_num)).trans
    (jnorm_pd (cd_fromLog hz hu) _)

/-! ## Power weights -/

theorem η_s2Y (s : ℝ) : η (s2Y s) = Real.exp (-s/8) := by rw [η, Y2s_s2Y]

theorem η_mono {Y Y' : ℝ} (h : 0 < Y) (hle : Y ≤ Y') : η Y ≤ η Y' :=
  Real.exp_le_exp.mpr <| div_le_div_of_nonneg_right
    (neg_le_neg (div_le_div_of_nonneg_right
      (neg_le_neg (Real.log_le_log h hle)) (by norm_num))) (by norm_num)

theorem cd_eta (hz : 0 < z 0) : ContDiffAt ℝ m (fun w => η (w 0)) z :=
  (contDiffAt_η hz).comp z (f := fun w => w 0) (contDiff_apply ..).contDiffAt

theorem cd_eta_zpow (hz : 0 < z 0) (r : ℤ) : ContDiffAt ℝ m (fun w => η (w 0)^r) z := by
  cases r with
  | ofNat n =>
    simpa only [Int.ofNat_eq_natCast, zpow_natCast] using (cd_eta (m := m) hz).pow n
  | negSucc n =>
    simp only [zpow_negSucc]
    exact ((cd_eta hz).pow _).inv (pow_ne_zero _ (η_pos _).ne')

/-- Conormal norm multiplier for powers of η. -/
def etaFee (k : ℕ) (r : ℤ) : ℝ :=
  jnorm k ((fun z => η (z 0)^r) ∘ fromLog) 0

theorem etaFee_one_le (k : ℕ) (r : ℤ) : 1 ≤ etaFee k r := by
  unfold etaFee
  refine le_trans ?_ (norm_le_jnorm ..)
  simp [fromLog_zero, η_s2Y]

theorem etaFee_pos (k : ℕ) (r : ℤ) : 0 < etaFee k r :=
  zero_lt_one.trans_le (etaFee_one_le ..)

theorem cnorm_eta_zpow (k : ℕ) (r : ℤ) (z : V 4) :
    cnorm k (fun w => η (w 0)^r) z = etaFee k r * η (z 0)^r := by
  let e := (fun w => η (w 0)^r) ∘ fromLog
  have he : ContDiffAt ℝ k e 0 :=
    (cd_eta_zpow (fromLog_pos _) _).comp _ contDiff_fromLog.contDiffAt
  have eq : (fun p => e (toLog z + p)) = η (z 0)^r • e := by
    funext p
    unfold e
    rw [Pi.smul_apply, smul_eq_mul, Function.comp_apply, Function.comp_apply, fromLog_zero,
      η_s2Y, fromLog_zero, η_s2Y, Pi.add_apply, neg_add, add_div, Real.exp_add, mul_zpow]
    rfl
  have := jnorm_comp_add_left k e (toLog z) 0
  rw [add_zero, eq, jnorm_const_smul _ he, Real.norm_of_nonneg (zpow_pos (η_pos _) _).le,
    mul_comm] at this
  exact this.symm

theorem cnorm_eta_pow (k r : ℕ) (z : V 4) :
    cnorm k (fun w => η (w 0)^r) z = etaFee k r * η (z 0)^r := by
  simpa only [zpow_natCast] using cnorm_eta_zpow k r z

theorem cnorm_eta (k : ℕ) (z : V 4) :
    cnorm k (fun w => η (w 0)) z = etaFee k 1 * η (z 0) := by
  simpa only [zpow_one] using cnorm_eta_zpow k 1 z

theorem cnorm_Y (k : ℕ) (hz : 0 < z 0) :
    cnorm k (fun w => w 0) z = etaFee k 16 * z 0 := by
  have eq : (fun w : V 4 => η (w 0)^16) =ᶠ[𝓝 z] (fun w => w 0) :=
    (eventually_pos hz).mono fun _ h => η_pow h
  rw [← cnorm_congr hz eq, cnorm_eta_pow, η_pow hz]
  rfl

/-- Paying a fixed multiplier and shifting the exponent of a power weight. -/
theorem cnorm_shift (hz : 0 < z 0) (hu : ContDiffAt ℝ k u z) {D : ℝ} {s : ℤ}
    (h : cnorm k u z ≤ D * η (z 0)^s) (r : ℤ)
    (he : v =ᶠ[𝓝 z] (fun w => η (w 0)^r • u w)) :
    cnorm k v z ≤ (2^k * etaFee k r) * D * η (z 0)^(r + s) := by
  rw [cnorm_congr hz he]
  refine (cnorm_smul hz (cd_eta_zpow hz r) hu).trans ?_
  refine (mul_le_mul_of_nonneg_left h
    (mul_nonneg (pow_nonneg (by norm_num) _) (cnorm_nonneg ..))).trans_eq ?_
  rw [cnorm_eta_zpow, zpow_add₀ (η_pos _).ne']
  ring

/-- Extract jet control after weighting. -/
theorem cnorm_unweight (hz : 0 < z 0) (hu : ContDiffAt ℝ k u z) (n : ℕ)
    (he : u =ᶠ[𝓝 z] (fun w => η (w 0)^n • v w)) :
    η (z 0)^n * cnorm k v z ≤ (2^k * etaFee k (-n)) * cnorm k u z := by
  have he' : v =ᶠ[𝓝 z] (fun w => η (w 0)^(-(n:ℤ)) • u w) := by
    filter_upwards [he] with w hw
    rw [hw, zpow_neg, zpow_natCast, inv_smul_smul₀ (pow_ne_zero n (η_pos _).ne')]
  have h := cnorm_shift hz hu (D := cnorm k u z) (s := 0) (by rw [zpow_zero, mul_one]) _ he'
  rw [add_zero, zpow_neg, zpow_natCast, ← div_eq_mul_inv] at h
  exact (le_div_iff₀' (pow_pos (η_pos _) n)).mp h

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far
