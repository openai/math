module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align.Backdrop
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Restoring the boundary gauge for launch

Correct the portrait through macroscopic radii so that for short times
its second jet at the wall is that of the standard (empty) metric.
It originally arrives with this normalization only up to pullback by
a twist (a reparametrized clock and a rotation depending on time).

* At the wall we can use the inverse twist for this. First shorten it
  so it's only the inverse through short times and globally small.
* Interpolate radially, projecting back to same radius. This way
  we can make no change through (say) unit radius.
* The action on compact metrics is just pullback; we have control
  globally in time since we only move points well into the
  macroscopic regime.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align.Native

set_option autoImplicit false

noncomputable section

open SmoothBranching.Extensions
open scoped RealArith

open Ultra _root_.Filter Canvas
open scoped _root_.ContDiff Real _root_.Matrix Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

@[expose] public section

def fade (s : ℝ) : ℝ := Real.smoothTransition (2 - 100 * s ^ 2)
def slow (s : ℝ) : ℝ := fade s * s

/-- Inverse twist through short times, stopped at long times. -/
def roll (t : Twist) : Twist where
  clock s := s + fade s * (t.inv.clock (slow s) - slow s)
  rot s := t.inv.rot (slow s)

def band (x : V 3) : ℝ := Real.smoothTransition (2 * (x ⬝ᵥ x) - 5 / 2)

def leanTo (t : Twist) (p : V 4) : V 4 :=
  p + band (sp p) • ((roll t).map p - p)

/-- Dressing map into the original portrait. -/
def dress (t : Twist) : Gauge where
  map p :=
    let q := leanTo t p
    tx (q 0) ((rad (sp p) / rad (sp q)) • sp q)
  scale _ := 1

variable [Request] [Design] [Scene] [Portraits]

def gauge [UIdx] : Gauge := dress Portraits.twist

def model [UIdx] : Backdrop where
  g := gauge.act portrait.g
  fill := gauge.act portrait.fill
  mass := portrait.mass

def twist [UIdx] : Twist := Portraits.twist.comp (roll Portraits.twist)

class API : Prop where
  small : Gauge.Small .base (M ^ (0.42 : ℝ)) gauge (Canvas.ball 1)
  core : Ev (∀ p : V 4, rad (sp p) ≤ 1 → gauge.Agree .ident p)
  ok : Backdrop.IsModel Portraits.δ 0.42 model
  aligned : Ev (twist.Aligned model.g)
  restored : Ev (∀ p : V 4, |p 0| ≤ 1 / 10 → twist.map p = p)
  wall : Ev (∀ p : V 4, |p 0| ≤ 1 / 10 → rad (sp p) = π / 2 →
    Portraits.twist.map (gauge.map p) = p)

end

/-! ## Shortening the inverse twist

To stop the rotation, just slow the argument. It becomes constant,
though not necessarily identity. -/

lemma fade_cd : ContDiff ℝ ∞ fade :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2)))

lemma slow_cd : ContDiff ℝ ∞ slow := fade_cd.mul contDiff_id

lemma fade_one {s : ℝ} (hs : |s| ≤ 1/10) : fade s = 1 :=
  Real.smoothTransition.one_of_one_le (by
    have h := pow_le_pow_left₀ (abs_nonneg _) hs 2
    rw [sq_abs] at h
    rarith [h])

lemma fade_zero {s : ℝ} (hs : 1/5 ≤ |s|) : fade s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by
    have h := pow_le_pow_left₀ (by norm_num) hs 2
    rw [sq_abs] at h
    rarith [h])

lemma slow_bound (s : ℝ) : |slow s| ≤ 1/5 := by
  rcases le_total (1/5) |s| with h | h
  · rw [slow, fade_zero h, zero_mul, abs_zero]; norm_num
  · rw [slow, fade, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)).trans h

local notation "J" => AllJetAt Budget.base

section

variable {p : Hy (V 4)} {C : ℝ} {A : Hy ℝ}

lemma finite_cost {x : Hy ℝ} (h : Ev (0 ≤ x ∧ x ≤ C)) :
    x ≲[Budget.base] 1 :=
  Budget.bound_base.mpr ((Bound.of_le (ev_and.mp h).1 (ev_and.mp h).2).trans (.const C))

lemma jet_t (hp : Ev (|p 0| ≤ C)) : J 1 (fun q => q 0) p :=
  AllJetAt.of_clm (L := fun [UIdx] => (ContinuousLinearMap.proj 0 : V 4 →L[ℝ] ℝ))
    (Budget.bound_base.mpr (.const _))
    (finite_cost (hp.mono fun h => ⟨abs_nonneg _, h⟩))

lemma jet_sp (hp : Ev (rad (sp p) ≤ C)) : J 1 sp p :=
  AllJetAt.of_clm (L := spCLM 3)
    (Budget.bound_base.mpr (.const _))
    (finite_cost (hp.mono fun h => ⟨norm_nonneg _, (norm_le_rad _).trans h⟩))

lemma jet_tx {t : Hy (V 4 → ℝ)} {x : Hy (V 4 → V 3)}
    (ht : J A t p) (hx : J A x p) : J A (fun q => tx (t q) (x q)) p :=
  (ht.prodMk hx).map (txCLE 3).toContinuousLinearMap

lemma jet_slow (p : Hy (V 4)) :
    J 1 (fun q => slow (q 0)) p ∧ J 1 (fun q => fade (q 0)) p := by
  rcases ev_or.mp (show Ev (|p 0| ≤ 1 ∨ 1 < |p 0|) from .of_forall (le_or_gt ..))
    with h | h

  · have hI : Ev (p 0 ∈ Set.Icc (-1) 1) := h.mono fun h => abs_le.mp h
    exact ⟨(jet_t h).comp_left (.of_compact isCompact_Icc (fun _ _ => slow_cd.contDiffAt) hI),
      (jet_t h).comp_left (.of_compact isCompact_Icc (fun _ _ => fade_cd.contDiffAt) hI)⟩
  · have he : Ev (∀ᶠ q in 𝓝 p, fade (q 0) = 0) := by
      exact h.mono fun h =>
        ((continuous_apply _).abs.continuousAt.eventually (lt_mem_nhds h)).mono
          fun _ h => fade_zero ((by norm_num : (1:ℝ)/5 ≤ 1).trans h.le)
    constructor
    · apply AllJetAt.zero.congr
      exact he.mono fun h => h.mono fun q h => by change slow (q 0) = 0; rw [slow, h, zero_mul]
    · exact AllJetAt.zero.congr he

end

section

variable [Request] [Design] [Scene]

local notation "eps" => M ^ (0.43 : ℝ)

lemma eps_tiny [Sparse] : eps ≺[Budget.base] 1 := by price []

def rigid (t : Twist) : Gauge := ⟨t.map, fun _ => 1⟩

variable [Portraits] [PortraitAPI] [Twist.API] [Gauge.API]

local notation "t₀" => Portraits.twist

variable [Sparse]

lemma rigid_small : Gauge.Small .base eps (rigid t₀) (Canvas.tube 0.5) := by
  refine Gauge.API.small_intro eps_tiny ?_ ?_ ?_
  · filter_upwards [PortraitAPI.aligned] with _ h
    intro p hp
    refine ⟨hp.1, .of_forall fun _ =>
      ⟨(Twist.API.smooth_map h.toGood).contDiffAt, contDiffAt_const⟩, ?_⟩
    simp only [rigid, one_mul, factor, Twist.API.rad_map h.toGood]
  · intro p hp
    obtain ⟨hr, ht⟩ := ev_and.mp hp
    obtain ⟨hc, hm⟩ := PortraitAPI.twist_close ht
    have hx := ((jet_t ht).comp_left hm).bilinear
      isBoundedBilinearMap_matrix_mulVec.toContinuousLinearMap (jet_sp hr)
    simp only [mul_one] at hx
    apply (jet_tx ((jet_t ht).comp_left hc) hx).congr
    refine .of_forall (.of_forall fun q => ?_)
    change (t₀).map q - q = tx (_ - q 0) ((_ - 1) *ᵥ sp q)
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, tx_sub, tx_sp]
    rfl
  · simp only [rigid, sub_self]
    exact fun _ _ => .zero

variable {p : Hy (V 4)}

lemma inv_jet (hp : Ev (p ∈ Canvas.tube (1/5))) : J eps ((t₀).inv.map - id) p := by
  obtain ⟨i, hi, hinv⟩ := Gauge.API.small_inverse rigid_small
    (K := 1/5) (.of_forall (by norm_num)) (by price [])
  refine (hi.map hp).congr ?_
  filter_upwards [hinv, hp, PortraitAPI.aligned] with _ hinv hp h
  filter_upwards [(hinv.right p hp).1] with q hq
  have hq' : (t₀).inv.map q = i.map q := by
    change (t₀).map (i.map q) = q at hq
    calc
      _ = ((t₀).inv.map ∘ (t₀).map) (i.map q) := by rw [Function.comp_apply, hq]
      _ = _ := by rw [← Twist.comp_map, Twist.API.inv_comp h.toGood, Twist.ident_map]; rfl
  exact congrArg (· - q) hq'

def mild (p : V 4) := tx (slow (p 0)) (sp p)

lemma roll_jet (hp : Ev (rad (sp p) ≤ π/2)) : J eps ((roll t₀).map - id) p := by
  obtain ⟨hj, hf⟩ := jet_slow p
  have hm : J 1 mild p := jet_tx hj (jet_sp hp)
  have hm' : Ev (mild p ∈ Canvas.tube (1/5)) := by
    exact hp.mono fun h => ⟨by simpa only [mild, sp_tx], slow_bound _⟩
  have hd := hm.comp_left (inv_jet hm')
  have ht := hf.mul (hd.apply 0)
  simp only [one_mul] at ht
  refine (jet_tx ht (hd.map (spCLM 3))).congr (.of_forall (.of_forall fun q => ?_))
  change (roll t₀).map q - q = tx _ (sp ((t₀).inv.map (mild q) - mild q))
  rw [← tx_sp ((roll t₀).map q - q)]
  simp only [Pi.sub_apply, id_eq, sp_sub, Twist.map_time, Twist.sp_map,
    roll, mild, tx_zero, sp_tx, add_sub_cancel_left]

lemma clock_jet {s : Hy ℝ} (hs : Ev (|s| ≤ 1/5)) :
    J eps ((roll t₀).clock - id) s := by
  have h := AllJetAt.id (finite_cost (show Ev (0 ≤ ‖s‖ ∧ ‖s‖ ≤ 1/5)
    from hs.mono fun h => ⟨norm_nonneg _, h⟩))
  have hl : J 1 (fun x => tx x (0 : V 3)) s :=
    (h.prodMk (.zero (F := V 3))).map (txCLE 3).toContinuousLinearMap
  exact (hl.comp_left (roll_jet (.of_forall (by intro; rw [sp_tx, rad_zero]; positivity)))).apply 0

end

lemma roll_clock_far (t : Twist) {s : ℝ} (h : 1/5 ≤ |s|) : (roll t).clock s = s := by
  simp only [roll, fade_zero h, zero_mul, add_zero]

lemma roll_clock_cd {t : Twist} (ht : t.inv.Good) : ContDiff ℝ ∞ (roll t).clock :=
  contDiff_id.add (fade_cd.mul ((ht.smooth_clock.comp slow_cd).sub slow_cd))

lemma good_roll {t : Twist} (ht : t.inv.Good)
    (hd : ∀ s, |s| ≤ 1/5 → ‖fderiv ℝ ((roll t).clock - id) s‖ < 1) :
    (roll t).Good := by
  have hp (s : ℝ) : 0 < deriv (roll t).clock s := by
    rcases le_or_gt |s| (1/5) with h | h
    · have h' := hd s h
      rw [← norm_deriv_eq_norm_fderiv,
        deriv_sub ((roll_clock_cd ht).differentiable (by decide) _) differentiableAt_id,
        deriv_id, Real.norm_eq_abs, abs_lt] at h'
      rarith [h'.1]
    · have he : (roll t).clock =ᶠ[𝓝 s] id :=
        (continuous_abs.continuousAt.eventually (lt_mem_nhds h)).mono
          fun s h => roll_clock_far t h.le
      rw [he.deriv_eq, deriv_id]; exact one_pos
  refine ⟨roll_clock_cd ht, ht.smooth_rot.comp slow_cd,
    ⟨(strictMono_of_deriv_pos hp).injective,
      (roll_clock_cd ht).continuous.surjective ?_ ?_⟩, hp, fun _ => ht.ortho _⟩
  · exact tendsto_id.congr' ((eventually_ge_atTop (1/5)).mono fun s h =>
      (roll_clock_far t (h.trans (le_abs_self s))).symm)
  · exact tendsto_id.congr' ((eventually_le_atBot (-(1/5))).mono fun s h =>
      (roll_clock_far t ((le_neg.mpr h).trans (neg_le_abs s))).symm)

lemma tiny_lt {x A : Hy ℝ} (h : x ≲[Budget.base] A) (h' : A ≺[Budget.base] 1)
    {C : ℝ} (hC : 0 < C) : Ev (|x| < C) := by
  simpa only [abs_one, mul_one] using
    ((Budget.bound_base.mp h).trans_strict (Budget.strict_base.mp h')).lt_mul hC

/-! ## Radial interpolation

The projected map agrees with `leanTo` wherever that already preserves
radius. Away from those regimes the denominator in the projection is
well controlled. -/

lemma band_cd : ContDiff ℝ ∞ band := Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (contDiff_id.dotProduct contDiff_id)).sub contDiff_const)

lemma lean_cd [Twist.API] {t : Twist} (ht : (roll t).Good) :
    ContDiff ℝ ∞ (leanTo t) :=
  contDiff_id.add ((band_cd.comp contDiff_sp).smul ((Twist.API.smooth_map ht).sub contDiff_id))

lemma lean_core (t : Twist) {p : V 4} (hp : rad (sp p) ≤ 1) :
    leanTo t =ᶠ[𝓝 p] id := by
  have h : rad (sp p) ^ 2 < 5 / 4 := (pow_le_one₀ (rad_nonneg _) hp).trans_lt (by norm_num)
  filter_upwards [((continuous_rad.comp continuous_sp).pow 2).continuousAt.eventually
    (gt_mem_nhds h)] with q hq
  change rad (sp q)^2 < _ at hq
  rw [leanTo, band, ← rad_sq, Real.smoothTransition.zero_of_nonpos (by rarith [hq]), zero_smul,
    add_zero]; rfl

lemma dress_eq {t : Twist} {p : V 4} (h : rad (sp (leanTo t p)) = rad (sp p)) :
    (dress t).map p = leanTo t p := by
  suffices h' : (rad (sp p) / rad (sp (leanTo t p))) • sp (leanTo t p) = sp (leanTo t p) by
    simp only [dress, h', tx_sp]
  rw [← h]
  by_cases he : sp (leanTo t p) = 0
  · rw [he, smul_zero]
  · rw [div_self (rad_pos_iff.mpr he).ne', one_smul]

lemma dress_core (t : Twist) {p : V 4} (hp : rad (sp p) ≤ 1) :
    (dress t).Agree .ident p := by
  refine ⟨?_, .rfl⟩
  filter_upwards [lean_core t hp] with q hq
  exact (dress_eq (by rw [hq]; rfl)).trans hq

lemma dress_wall [Twist.API] {t : Twist} (ht : (roll t).Good)
    {p : V 4} (hp : rad (sp p) = π/2) :
    (dress t).map =ᶠ[𝓝 p] (roll t).map := by
  have h : 3/2 < rad (sp p) := by rw [hp]; rarith [Real.pi_gt_three]
  filter_upwards [((continuous_rad.comp continuous_sp).continuousAt.eventually
    (lt_mem_nhds h))] with q hq
  have hl : leanTo t q = (roll t).map q := by
    change 3/2 < rad (sp q) at hq
    have hh := pow_le_pow_left₀ (by norm_num) hq.le 2
    rw [leanTo, band, ← rad_sq, Real.smoothTransition.one_of_one_le (by rarith [hh]),
      one_smul, add_sub_cancel]
  exact (dress_eq (by rw [hl, Twist.API.rad_map ht])).trans hl

lemma dress_regular [Twist.API] {t : Twist} (ht : (roll t).Good)
    {p : V 4} (hp : 1 < rad (sp p) → 0 < rad (sp (leanTo t p))) :
    (∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ (dress t).map q) ∧
    rad (sp ((dress t).map p)) = rad (sp p) := by
  rcases le_or_gt (rad (sp p)) 1 with h | h
  · have he := (dress_core t h).1
    refine ⟨he.eventuallyEq_nhds.mono fun _ he => contDiffAt_id.congr_of_eventuallyEq he, ?_⟩
    rw [he.eq_of_nhds]; rfl
  have h₁ := rad_pos_iff.mp (zero_lt_one.trans h)
  have h₂ := rad_pos_iff.mp (hp h)
  constructor
  · filter_upwards [continuous_sp.continuousAt.eventually_ne h₁,
      (lean_cd ht).sp.continuous.continuousAt.eventually_ne h₂] with q h₁ h₂
    exact ((contDiff_apply ℝ ℝ 0).comp (lean_cd ht)).contDiffAt.tx
      ((((contDiffAt_rad h₁).comp q contDiff_sp.contDiffAt).div
        (ContDiffAt.comp (g := rad) q (contDiffAt_rad h₂) (lean_cd ht).sp.contDiffAt)
        (rad_pos_iff.mpr h₂).ne').smul (lean_cd ht).sp.contDiffAt)
  · simp only [dress, sp_tx, rad_smul]
    rw [abs_of_nonneg (div_nonneg (rad_nonneg _) (hp h).le), div_mul_cancel₀ _ (hp h).ne']

/-- A reciprocal for estimating the radial ratio minus one. -/
def delta (z : V 3 × V 3) : ℝ :=
  ((rad z.1 + rad z.2) * rad z.2)⁻¹

lemma jet_ratio {x y : Hy (V 4 → V 3)} {p : Hy (V 4)} {A : Hy ℝ}
    (hx : J 1 x p) (hy : J 1 y p) (hd : J A (x - y) p)
    (hx' : Ev (rad (x p) ∈ Set.Icc (1/2) 4))
    (hy' : Ev (rad (y p) ∈ Set.Icc (1/2) 4)) :
    J A (fun q => rad (x q) / rad (y q) - 1) p := by
  let S : Set (V 3) := rad ⁻¹' Set.Icc (1/2) 4
  have hc : IsCompact S := (isCompact_rad_le 4).of_isClosed_subset
    (isClosed_Icc.preimage continuous_rad) (fun _ h => h.2)
  have hp {v} (h : v ∈ S) : 0 < rad v := (by norm_num : (0:ℝ) < 1/2).trans_le h.1
  have hδ : J 1 (fun q => delta (x q, y q)) p := by
    refine (hx.prodMk hy).comp_left (.of_compact (hc.prod hc) ?_ (ev_and.mpr ⟨hx',hy'⟩))
    intro z hz
    have h₁ : ContDiffAt ℝ ∞ (rad ∘ Prod.fst) z :=
      (contDiffAt_rad (rad_pos_iff.mp (hp hz.1))).comp z contDiffAt_fst
    have h₂ : ContDiffAt ℝ ∞ (rad ∘ Prod.snd) z :=
      (contDiffAt_rad (rad_pos_iff.mp (hp hz.2))).comp z contDiffAt_snd
    exact ((h₁.add h₂).mul h₂).inv
      (mul_pos (add_pos (hp hz.1) (hp hz.2)) (hp hz.2)).ne'
  have h := (hd.bilinear isBoundedBilinearMap_dotProduct.toContinuousLinearMap (hx.add hy)).mul hδ
  simp only [mul_one] at h
  refine h.congr ?_
  filter_upwards [hy', (hy 0).cd] with _ hy' hy
  filter_upwards [(continuous_rad.continuousAt.comp hy.continuousAt).eventually
    (lt_mem_nhds (hp hy'))] with q hq
  change 0 < rad (y q) at hq
  have hsum := add_pos_of_nonneg_of_pos (rad_nonneg (x q)) hq
  change _ = ((x q - y q) ⬝ᵥ (x q + y q)) *
    ((rad (x q) + rad (y q)) * rad (y q))⁻¹
  rw [sub_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm (y q) (x q),
    ← rad_sq, ← rad_sq]
  field_simp
  ring

section

variable [Request] [Design] [Scene] [Portraits] [PortraitAPI] [Twist.API] [Gauge.API] [Sparse]
local notation "t₀" => Portraits.twist
local notation "eps" => M ^ (0.43 : ℝ)
variable {p : Hy (V 4)}

lemma roll_good : Ev ((roll t₀).Good) := by
  have hd : Ev (∀ s, |s| ≤ 1/5 → ‖fderiv ℝ ((roll t₀).clock - id) s‖ < 1) :=
    ev_forall.mpr fun s => ev_imp.mpr fun h =>
      (tiny_lt (clock_jet h).fderiv.val eps_tiny one_pos).mono fun h => (le_abs_self _).trans_lt h
  filter_upwards [PortraitAPI.aligned, hd] with _ h hd
  exact good_roll (Twist.API.good_inv h.toGood) hd

lemma lean_jet (hp : Ev (rad (sp p) ≤ π / 2)) : J eps (leanTo t₀ - id) p := by
  have h := ((jet_sp hp).comp_left (.of_compact (isCompact_rad_le _)
    (fun _ _ => band_cd.contDiffAt) hp)).smul (roll_jet hp)
  simp only [one_mul] at h
  exact h.congr (.of_forall (.of_forall fun q => by
    simp only [leanTo, Pi.sub_apply, id_eq, add_sub_cancel_left]))

lemma lean_sp (hp : Ev (rad (sp p) ≤ π / 2)) :
    J eps (sp - sp ∘ leanTo t₀) p := by
  refine ((lean_jet hp).neg.map (spCLM 3)).congr (.of_forall (.of_forall fun q => ?_))
  change sp q - sp _ = sp (-(leanTo t₀ q - q))
  rw [neg_sub, sp_sub]

lemma lean_range (hp : Ev (rad (sp p) ≤ π / 2)) :
    Ev (1 < rad (sp p) → rad (sp (leanTo t₀ p)) ∈ Set.Icc (1/2) 4) := by
  filter_upwards [hp, tiny_lt (lean_sp hp).val eps_tiny
    (by norm_num : (0:ℝ) < 1/4)] with _ hp h
  intro hr
  have h' := (abs_rad_sub_rad_le (sp p) (sp (leanTo t₀ p))).trans (rad_le _)
  have hs : √(3:ℕ) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  rw [abs_norm] at h
  obtain ⟨h₁, h₂⟩ := abs_le.mp (h'.trans
    (mul_le_mul hs h.le (norm_nonneg _) (by norm_num)))
  exact ⟨by rarith [hr, h₂], by rarith [hp, h₁, Real.pi_lt_four]⟩

lemma dress_jet (hp : Ev (rad (sp p) ≤ π / 2)) : J eps (gauge.map - id) p := by
  rcases ev_or.mp (show Ev (rad (sp p) ≤ 1 ∨ 1 < rad (sp p)) from .of_forall (le_or_gt ..))
    with h | h
  · refine AllJetAt.zero.congr (h.mono fun h => (dress_core t₀ h).1.mono fun q hq => ?_)
    exact sub_eq_zero.mpr hq
  have hx := jet_sp hp
  have hy : J 1 (sp ∘ leanTo t₀) p :=
    (hx.sub ((lean_sp hp).mono eps_tiny.bound)).congr
      (.of_forall (.of_forall fun q => (sub_sub_cancel _ _).symm))
  have h₁ : Ev (rad (sp p) ∈ Set.Icc (1/2) 4) := by
    filter_upwards [hp, h] with _ hp h using ⟨by rarith [h], by rarith [hp, Real.pi_lt_four]⟩
  have hj := (jet_ratio hx hy (lean_sp hp) h₁ (h.mp (lean_range hp))).smul hy
  simp only [mul_one] at hj
  refine (jet_tx ((lean_jet hp).apply 0) (hj.sub (lean_sp hp))).congr
    (.of_forall (.of_forall fun q => ?_))
  simp only [Pi.sub_apply, gauge, dress, id_eq, Function.comp_apply, sub_smul,
    one_smul, sub_sub_sub_cancel_right, tx_sub, tx_sp]

lemma dress_ok : Ev (∀ p : V 4, rad (sp p) ≤ π/2 →
    (∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ gauge.map q) ∧ rad (sp (gauge.map p)) = rad (sp p)) := by
  refine ev_forall.mpr fun p => ev_imp.mpr fun hp => ?_
  filter_upwards [roll_good, lean_range hp] with _ h hr
  exact dress_regular h fun hp => (by norm_num : (0:ℝ) < 1/2).trans_le (hr hp).1

lemma dress_small : Gauge.Small .base (M ^ (0.42 : ℝ)) gauge (Canvas.ball 1) := by
  have hb : Canvas.ball 1 = {p | rad (sp p) ≤ π/2} := by simp only [Canvas.ball, one_mul]
  simp only [hb]
  refine Gauge.API.small_intro (by price []) ?_
    (fun _ hp => (dress_jet hp).mono (by price [])) ?_
  · filter_upwards [dress_ok] with _ h
    intro p hp
    refine ⟨hp, (h p hp).1.mono fun _ h => ⟨h, contDiffAt_const⟩, ?_⟩
    rw [factor, factor, (h p hp).2]
    exact (one_mul _).symm
  · simp only [gauge, dress, sub_self]
    exact fun _ _ => .zero

end

lemma restore [Twist.API] {t : Twist} (ht : t.Good) {p : V 4} (hp : |p 0| ≤ 1/10) :
    (t.comp (roll t)).map p = p := by
  have he : (roll t).map p = t.inv.map p := by
    simp only [Twist.map, roll, slow, fade_one hp, one_mul, add_sub_cancel]
  rw [Twist.comp_map, Function.comp_apply, he, ← Function.comp_apply (f := t.map),
    ← Twist.comp_map, Twist.API.comp_inv ht, Twist.ident_map]; rfl

lemma dress_late (t : Twist) {p : V 4} (hp : 1/5 ≤ |p 0|) :
    (dress t).map p 0 = p 0 := by
  simp only [dress, tx_zero, leanTo, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Twist.map_time,
    roll_clock_far t hp, sub_self, smul_zero, add_zero]

section

variable [Request] [Design] [Scene] [Portraits] [PortraitAPI] [Twist.API] [Gauge.API] [Sparse]

lemma gauge_tube {p : Hy (V 4)} (hp : Ev (p ∈ Canvas.tube 0.5)) :
    Ev (gauge.map p ∈ Canvas.tube 0.5) := by
  obtain ⟨hr, ht⟩ := ev_and.mp hp
  filter_upwards [hr, ht, dress_ok, tiny_lt ((dress_jet hr).apply 0).val eps_tiny
    (by norm_num : (0:ℝ) < 1/4)] with _ hr ht h hm
  refine ⟨(h p hr).2.le.trans hr, ?_⟩
  rcases le_or_gt (1/5) |p 0| with hp | hp
  · rwa [gauge, dress_late _ hp]
  rw [abs_norm, Real.norm_eq_abs] at hm
  rw [← sub_add_cancel (gauge.map p 0) (p 0)]
  exact ((abs_add_le ..).trans
    (add_le_add hm.le hp.le)).trans (by norm_num)

end

/-! ## Twisted jets -/

lemma mul_zero_two {g h : V 4 → Mat 4 4} {p : V 4}
    (hg : ContDiffAt ℝ 2 g p) (hh : ContDiffAt ℝ 2 h p)
    (hz : jnorm 2 g p = 0 ∨ jnorm 2 h p = 0) :
    jnorm 2 (fun q => g q * h q) p = 0 := by
  have ht := jnorm_bilinear (k := 2)
    isBoundedBilinearMap_matrix_mul.toContinuousLinearMap hg hh
  change jnorm 2 (fun q => g q * h q) p ≤ _ at ht
  refine le_antisymm (ht.trans ?_) (jnorm_nonneg ..)
  rcases hz with hz | hz <;> simp only [hz, mul_zero, zero_mul, le_refl]

public lemma pull_zero_two {g : V 4 → Mat 4 4} {f : V 4 → V 4} {p : V 4}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiffAt ℝ 2 g (f p)) (hz : jnorm 2 g (f p) = 0) :
    jnorm 2 (Coord.pullback f g) p = 0 := by
  have hf' : ContDiffAt ℝ 2 f p := hf.contDiffAt.of_le (by decide)
  have hc : jnorm 2 (g ∘ f) p = 0 := by
    refine le_antisymm ((jnorm_comp (k := 2) hg hf').trans ?_) (jnorm_nonneg ..)
    rw [hz, mul_zero, zero_mul]
  have hj : ContDiffAt ℝ 2 (jacmat f) p := hf.contDiffAt.jacmat (by decide)
  have hj' := hg.comp p hf'
  have h := mul_zero_two hj.matrix_transpose hj' (.inr hc)
  exact mul_zero_two (hj.matrix_transpose.matrix_mul hj') hj (.inl h)

lemma act_dress (t : Twist) (g : V 4 → Mat 4 4) :
    (dress t).act g = Coord.pullback (dress t).map g := by
  funext p
  simp only [dress, Gauge.act, one_pow, one_smul]

lemma pullback_sub (f : V 4 → V 4) (g h : V 4 → Mat 4 4) :
    Coord.pullback f g - Coord.pullback f h = Coord.pullback f (g - h) := by
  funext q
  simp only [Pi.sub_apply, Coord.pullback, pull, sub_mul, mul_sub]

lemma align_dress [Twist.API] [EmptyAPI]
    {t : Twist} {g : V 4 → Mat 4 4} (ht : t.Aligned g)
    (hr : (roll t).Good)
    (hg : ∀ q : V 4, rad (sp q) = π / 2 → ContDiffAt ℝ ∞ g q) :
    (t.comp (roll t)).Aligned ((dress t).act g) where
  toGood := Twist.API.good_comp ht.toGood hr
  match_jet p hp := by
    have ht' := Twist.API.smooth_map ht.toGood
    have hr' := Twist.API.smooth_map hr
    rw [act_dress, jnorm_congr ((Coord.pullback_congr (dress_wall hr hp) g).sub .rfl),
      Twist.comp_map, show Coord.pullback _ emptyMetric =
        Coord.pullback (roll t).map (Coord.pullback t.map emptyMetric) from
          funext fun _ => Coord.pullback_comp (ht'.differentiable (by decide) _)
            (hr'.differentiable (by decide) _) _,
      pullback_sub]
    have hp' := (Twist.API.rad_map hr p).trans hp
    refine pull_zero_two hr' (((hg _ hp').of_le (by decide)).sub ?_) (ht.match_jet _ hp')
    exact Coord.contDiffAt_pullback (EmptyAPI.smooth.contDiffAt.of_le (by decide))
      (ht'.contDiffAt.of_le (by decide))

/-! ## Macroscopic estimates -/

def spatialEmpty (x : V 3) := emptyMetric (tx 0 x)

lemma spatial_cd [EmptyAPI] : ContDiff ℝ ∞ spatialEmpty :=
  EmptyAPI.smooth.comp (contDiff_const.tx contDiff_id)

public lemma empty_jet [EmptyAPI] {p : Hy (V 4)} (hp : Ev (rad (sp p) ≤ π/2)) :
    J 1 emptyMetric p := by
  have h : emptyMetric = spatialEmpty ∘ sp :=
    funext fun p => emptyMetric_eq_of_sp (sp_tx ..).symm
  rw [h]
  exact (jet_sp hp).comp_left
    (.of_compact (isCompact_rad_le _) (fun _ _ => spatial_cd.contDiffAt) hp)

lemma seg_radius {p q v : V 4} {r : ℝ} (hp : rad (sp p) ≤ r) (hq : rad (sp q) ≤ r)
    (hv : v ∈ segment ℝ p q) : rad (sp v) ≤ r := by
  obtain ⟨a, b, ha, hb, he, rfl⟩ := hv
  rw [sp_add, sp_smul, sp_smul]
  apply (rad_add_le _ _).trans
  rw [rad_smul, rad_smul, abs_of_nonneg ha, abs_of_nonneg hb]
  exact (add_le_add (mul_le_mul_of_nonneg_left hp ha)
    (mul_le_mul_of_nonneg_left hq hb)).trans_eq (by rw [← add_mul, he, one_mul])

section

variable [Request] [Design] [Scene] [Portraits] [PortraitAPI] [Twist.API] [Gauge.API] [Sparse]
variable {p : Hy (V 4)}

local notation "eps" => M ^ (0.43 : ℝ)

lemma gauge_rad (hp : Ev (rad (sp p) ≤ π/2)) :
    Ev (rad (sp (gauge.map p)) = rad (sp p)) := by
  filter_upwards [hp, dress_ok] with _ hp h using (h p hp).2

lemma transfer_sub (hp : Ev (rad (sp p) ≤ π/2))
    {b : Budget} {A : Hy ℝ} {g h : Hy (V 4 → Mat 4 4)}
    (hg : AllJetAt b A (g - h) (gauge.map p)) :
    AllJetAt b A (gauge.act g - gauge.act h) p := by
  have hs : AllJetAt b 1 gauge.scale p :=
    .const (b.bound_one.mpr (b.const ‖(1:ℝ)‖))
  have hm := ((dress_jet hp).mono eps_tiny.bound).mono_budget b.base_le
  refine (Gauge.API.jet_act hm hs hg).congr (.of_forall ?_)
  simp only [gauge, act_dress, pullback_sub]
  exact .rfl

variable [EmptyAPI]

lemma transfer (hp : Ev (rad (sp p) ≤ π/2)) {A : Hy ℝ} {g : Hy (V 4 → Mat 4 4)}
    (hA : eps ≲ A) (hg : J A (g - emptyMetric) (gauge.map p)) :
    J A (gauge.act g - emptyMetric) p := by
  have he : J eps (gauge.act emptyMetric - emptyMetric) p := by
    refine Gauge.API.jet_act_sub eps_tiny.bound (dress_jet hp) ?_ ?_
    · simp only [gauge, dress, sub_self]; exact .zero
    intro q hq
    apply empty_jet
    filter_upwards [hp, gauge_rad hp, hq] with _ hp hr hq using
      seg_radius hp (hr.le.trans hp) hq
  exact ((transfer_sub hp hg).add (he.mono (Budget.bound_base.mpr hA))).congr
    (.of_forall (.of_forall fun _ => (sub_add_sub_cancel ..).symm))

lemma fill_close (hp : Ev (p ∈ Canvas.tube 0.5)) :
    J eps (model.fill - emptyMetric) p :=
  transfer (ev_and.mp hp).1 (.refl _)
    (PortraitAPI.model.fill_close (gauge_tube hp))

lemma global_limit (hp : 1 ≲ rad (sp p)) (hr : Ev (rad (sp p) ≤ π/2)) :
    ∃ A : Hy ℝ, A ≺ 1 ∧ J A (model.g - emptyMetric) p := by
  have he := gauge_rad hr
  have hp' : 1 ≲ rad (sp (gauge.map p)) := hp.congr (.of_forall rfl) (he.mono Eq.symm)
  obtain ⟨A,hA,hg⟩ := PortraitAPI.model.world.macro_limit hp'
    (by filter_upwards [hr, he] with _ hr he using he.le.trans hr)
  rcases bound_total eps A with h | h
  · exact ⟨_, hA, transfer hr h hg⟩
  · exact ⟨_, Budget.strict_base.mp eps_tiny,
      transfer hr (.refl _) (hg.mono (Budget.bound_base.mpr h))⟩

end

lemma sliced_near_empty [EmptyAPI] {p : Hy (V 4)} {g : Hy (V 4 → Mat 4 4)}
    (hp : Ev (rad (sp p) ≤ π/2))
    {A : Hy ℝ} (hA : A ≺[Budget.base] 1) (hg : J A (g - emptyMetric) p) :
    Ev ((g p).IsSymm → Sliced (g p)) := by
  obtain ⟨δ,hδ,h⟩ := ((isCompact_rad_le (π/2)).image spatial_cd.continuous)
    |>.exists_thickening_subset_open isOpen_sliced (by
      rintro _ ⟨x,hx,rfl⟩ _
      exact EmptyAPI.sliced (by
        rw [sp_tx]; exact lt_of_le_of_lt hx (half_lt_self Real.pi_pos)))
  filter_upwards [hp, tiny_lt hg.val hA hδ] with _ hp h'
  apply h
  rw [Metric.mem_thickening_iff]
  refine ⟨emptyMetric p, ⟨sp p, hp, emptyMetric_eq_of_sp (sp_tx ..)⟩, ?_⟩
  rwa [dist_eq_norm, ← abs_norm]

lemma pull_symm {g : Mat 4 4} (hg : g.IsSymm) (B : Mat 4 4) :
    (pull g B).IsSymm := by
  rw [Matrix.IsSymm, pull, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hg.eq, mul_assoc]

lemma dress_symm (t : Twist) {g : V 4 → Mat 4 4} {p : V 4}
    (hg : Sliced (g ((dress t).map p))) :
    ((dress t).act g p).IsSymm := by
  rw [act_dress]
  exact pull_symm hg.isSymm _

/-! ## Returning to all-scale conditions -/

lemma phys_congr (a : ℝ) {g h : V 4 → Mat 4 4} {p : V 4}
    (he : g =ᶠ[𝓝 p] h) : phys a g =ᶠ[𝓝 p] phys a h :=
  he.mono fun q h => by rw [phys, phys, h]

public lemma core_congr [Request] [Design] [Moment] {g h : V 4 → Mat 4 4} {p : V 4}
    (he : g =ᶠ[𝓝 (m • p)] h) : corePhysical g =ᶠ[𝓝 p] corePhysical h :=
  phys_congr _ (he.comp_tendsto (show Continuous (fun p : V 4 => m • p) by fun_prop).continuousAt)

section

variable [Request] [Design] [Scene] [Portraits] [Gauge.API]

lemma core_eq [UIdx] {p : V 4} (hp : rad (sp p) ≤ 1) (g : V 4 → Mat 4 4) :
    gauge.act g =ᶠ[𝓝 p] g := by
  nth_rw 2 [← Gauge.API.ident_act g]
  exact Gauge.API.agree_act (dress_core _ hp) _

lemma macro_core [UIdx] {p : V 4} (hp : rad (sp p) ≤ 1) :
    model.g =ᶠ[𝓝 p] portrait.g :=
  core_eq hp _

lemma core_fill [UIdx] {p : V 4} (hp : rad (sp p) ≤ 1) :
    model.fill =ᶠ[𝓝 p] portrait.fill :=
  core_eq hp _

lemma core_core [UIdx] {p : V 4} (hp : m * rad (sp p) ≤ 1) :
    corePhysical model.g =ᶠ[𝓝 p] corePhysical portrait.g :=
  core_congr (macro_core (by rwa [sp_smul, rad_smul, abs_of_pos m_pos]))

variable [PortraitAPI] [Twist.API] [Sparse] [EmptyAPI]

lemma fill_basic :
    Ev (∀ p ∈ Canvas.tube 0.5, Basic 1 ∞ model.fill p) := by
  refine ev_forall.mpr fun p => ev_imp.mpr fun hp => ?_
  have hs := sliced_near_empty (ev_and.mp hp).1 eps_tiny (fill_close hp)
  filter_upwards [hp, hs, gauge_tube hp, dress_small.good, PortraitAPI.model.fill_basic]
    with _ hp hs hq hd hb
  exact Gauge.API.basic_act (hd p (by rw [ball, Set.mem_ofPred_eq, one_mul]; exact hp.1)) (hb _ hq)
    (hs (dress_symm _ (hb _ hq).sliced))

lemma solution :
    Ev (∀ p ∈ outerTube Portraits.δ, Solution 1 ∞ model.g p) := by
  refine ev_forall.mpr fun p => ev_imp.mpr fun hp => ?_
  obtain ⟨hr, hp'⟩ := ev_and.mp hp
  have hq : Ev (gauge.map p ∈ outerTube Portraits.δ) := by
    filter_upwards [hp, gauge_rad hp'] with _ hp hr
    rwa [outerTube, Set.mem_ofPred_eq, hr]
  have hs : Ev (Sliced (model.g p)) := by
    rcases ev_or.mp (show Ev (rad (sp p) ≤ 1 ∨ 1 ≤ rad (sp p)) from .of_forall (le_total ..))
      with h | h
    · filter_upwards [h, hp, PortraitAPI.model.world.solution] with _ h hp hg
      rw [(macro_core h).eq_of_nhds]
      exact (hg p hp).sliced
    obtain ⟨A,hA,hg⟩ := global_limit (.of_le (.of_forall zero_le_one) h) hp'
    filter_upwards [sliced_near_empty hp' (Budget.strict_base.mpr hA) hg,
      PortraitAPI.model.world.solution, hq] with _ h hg hq
    exact h (dress_symm _ (hg _ hq).sliced)
  filter_upwards [hp', hq, hs, dress_small.good, PortraitAPI.model.world.solution]
    with _ hp hq hs hd hg
  simp only [ball, Set.mem_ofPred_eq, one_mul] at hd
  refine Gauge.API.solution_act (hd p hp) ?_ (hg _ hq) hs
  intro hi
  filter_upwards [((continuous_rad.comp continuous_sp).continuousAt.eventually
    (gt_mem_nhds hi))] with q hq using hd _ hq.le

end

lemma win_lim (p : V 4) : Tendsto (win p) (𝓝 0) (𝓝 p) := by
  have h : Continuous (win p) := by unfold win; fun_prop
  simpa only [win_zero] using h.tendsto 0

section

variable [Request] [Design] [Scene] [Sparse]

lemma ring_width :
    Ev (∀ p : V 4, rad (sp p) ≤ 3.4 → m * rad (sp p) ≤ 1) := by
  have h : Ev (m * 3.4 ≤ 1) := by price []
  exact h.mono fun h p hp => (mul_le_mul_of_nonneg_left hp m_pos.le).trans h

variable [Portraits] [PortraitAPI] [Gauge.API] [Twist.API] [EmptyAPI]

lemma world : World Portraits.δ model.g where
  solution := solution
  ring_limit hp := by
    apply Bound.trans_strict _ (PortraitAPI.model.world.ring_limit hp)
    refine .of_le (.of_forall (norm_nonneg _)) ?_
    filter_upwards [hp, ring_width] with _ hp h
    rw [(core_core (h _ hp.2)).eq_of_nhds]
  ring_bounded := by
    filter_upwards [PortraitAPI.model.world.ring_bounded, ring_width] with _ h hw
    obtain ⟨B,hB⟩ := h
    refine ⟨B, fun p hp hp' => ?_⟩
    rw [jnorm_congr (core_core (hw p hp'))]
    exact hB p hp hp'
  core_limit {p} hp hr hn := by
    obtain ⟨A,hA,h⟩ := PortraitAPI.model.world.core_limit hp hr hn
    refine ⟨A,hA,h.congr ?_⟩
    have hh : Ev (m * rad (sp p) ≤ 1) := by price [hr]
    exact hh.mono fun h => (core_core h).sub .rfl
  ann_limit {p} hm hr := by
    obtain ⟨A,hA,h⟩ := PortraitAPI.model.world.ann_limit hm hr
    refine ⟨A,hA,h.congr ?_⟩
    have hh : Ev (rad (sp p) ≤ 1) := by price [hr]
    exact hh.mono fun h => ((phys_congr _ (macro_core h)).comp_tendsto (win_lim p)).sub .rfl
  macro_limit := global_limit

lemma ok : Backdrop.IsModel Portraits.δ 0.42 model where
  δ_pos := PortraitAPI.model.δ_pos
  δ_le := PortraitAPI.model.δ_le
  world := world
  mass := PortraitAPI.model.mass
  fill_basic := fill_basic
  fill_close hp := (fill_close hp).mono (by price [])
  fill_center := by
    have he : ∀ [UIdx], model.fill 0 = portrait.fill 0 :=
      (core_fill (p := 0) (by rw [sp_zero, rad_zero]; exact zero_le_one)).eq_of_nhds
    simp only [he]
    exact PortraitAPI.model.fill_center
  residual hp := by
    apply (PortraitAPI.model.residual hp).congr
    filter_upwards [hp] with _ hp
    have he := phys_congr 1 (core_fill (hp.2.trans (by norm_num)))
    filter_upwards [he, he.eventuallyEq_nhds] with q h he
    dsimp only
    rw [Coord.ricci_congr he, h]
  leading {p} hp hm := by
    apply (PortraitAPI.model.leading hp hm).congr
    filter_upwards [hp] with _ hp
    have hr := hp.1.trans (by norm_num : (0.2:ℝ) ≤ 1)
    exact (((phys_congr _ (macro_core hr)).sub (phys_congr _ (core_fill hr))).sub .rfl).comp_tendsto
      (win_lim p)
  far {p} hp := by
    obtain ⟨hp, hr⟩ := ev_and.mp hp
    have h := (ev_and.mp hp).1
    have h' : Ev (0.1 ≤ rad (sp (gauge.map p))) := by
      filter_upwards [hr, gauge_rad h] with _ hr he using hr.trans he.ge
    exact transfer_sub h (PortraitAPI.model.far (ev_and.mpr ⟨gauge_tube hp,h'⟩))

public theorem makeAPI : API where
  small := dress_small
  core := .of_forall fun _ h => dress_core _ h
  ok := ok
  aligned := by
    have hm : Ev (m * (2 - 2 * Portraits.δ) ≤ 1) := by price []
    have hm' : Ev (m * (2 - 2 * Portraits.δ) ≤ π/2) :=
      hm.mono fun h => h.trans (by rarith [Real.pi_gt_three])
    filter_upwards [hm', roll_good, PortraitAPI.aligned, PortraitAPI.model.world.solution]
      with _ hm hr ht hg
    exact align_dress ht hr fun q hq => (hg q ⟨hm.trans hq.ge,hq.le⟩).cd
  restored := PortraitAPI.aligned.mono fun h _ hp => restore h.toGood hp
  wall := by
    filter_upwards [roll_good, PortraitAPI.aligned] with _ hr ht
    intro p hp hw
    rw [gauge, (dress_wall hr hw).eq_of_nhds, ← Function.comp_apply (f := Portraits.twist.map),
      ← Twist.comp_map]
    exact restore ht.toGood hp

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Align.Native.makeAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align.Native
