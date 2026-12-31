module

public import OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Radiation.Frames.Pull
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Tilt
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The estimates on news spaces

At each scale R in time we work with ordinary jets in rescaled variables.
These match precisely the anisotropic powers in the seminorm. In the
compactness argument we use the ultrapower and its pointwise jet calculus.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Radiation.Frames.Label

open scoped Extensions.Matrix

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
sb_fix_matrix

noncomputable section

open SmoothBranching.News SmoothBranching.NP Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

open SmoothBranching.Ultra
open SmoothBranching SmoothBranching.Extensions

def radius (p : V 4) := 1 + |p 0|
lemma radius_pos (p) : 0 < radius p := by unfold radius; positivity

variable (l : Label)

lemma skyCompact : IsCompact sky := by
  apply (isCompact_rad_le 1).of_isClosed_subset
  · exact isClosed_eq continuous_rad continuous_const
  · exact fun _ h => le_of_eq h

/-! ## Scale comparison -/

lemma radius_one (p) : 1 ≤ radius p := le_add_of_nonneg_right (abs_nonneg _)

lemma radius_bound : ∃ C > 0, ∀ p ∈ cyl, radius (l.map p) ≤ C * radius p := by
  obtain ⟨C, hC⟩ := skyCompact.bddAbove_image
    (f := fun n => 1 + |l.c n| + |l.b n|)
    (fun _ hn => ((continuousAt_const.add (l.cd_c hn).continuousAt.abs).add
      (l.cd_b hn).continuousAt.abs).continuousWithinAt)
  refine ⟨max 1 C, zero_lt_one.trans_le (le_max_left ..), fun p hp => ?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_right
    ((hC (mem_image_of_mem _ (show sp p ∈ sky from hp))).trans (le_max_right ..))
    (radius_pos p).le)
  have h := abs_add_le (l.b (sp p) * p 0) (l.c (sp p))
  rw [radius, map_t, u, radius]
  rw [abs_mul] at h
  linarith only [h, abs_nonneg (p 0), abs_nonneg (l.b (sp p)),
    mul_nonneg (abs_nonneg (l.c (sp p))) (abs_nonneg (p 0))]

variable {l} {r : Label}

lemma comparable (hi : LeftInvOn r.map l.map cyl) :
    ∃ C > 0, ∀ p ∈ cyl, radius p ≤ C * radius (l.map p) := by
  obtain ⟨C, hC, h⟩ := r.radius_bound
  exact ⟨C, hC, fun _ hp => by simpa only [hi hp] using h _ (l.mem hp)⟩

public lemma pull_band (hi : LeftInvOn r.map l.map cyl) (R : ℝ) :
    ∃ R' : ℝ, ∀ f, (∀ p, R ≤ |p 0| → f p = 0) →
      ∀ p, R' ≤ |p 0| → l.pull f p = 0 := by
  obtain ⟨C, hC, h⟩ := comparable hi
  refine ⟨C * (1 + R), fun f hf p hp => ?_⟩
  rw [pull]
  split
  · rfl
  · have ht : C * (1 + R) ≤ radius (toCyl p) :=
      hp.trans (le_add_of_nonneg_left zero_le_one)
    have hle := le_of_mul_le_mul_left (ht.trans (h _ (toCyl_mem ‹_›))) hC
    rw [hf _ (le_of_add_le_add_left hle), act_zero]

lemma ratio_range (hi : LeftInvOn r.map l.map cyl) :
    ∃ c > 0, ∃ C : ℝ, ∀ p ∈ cyl, radius p / radius (l.map p) ∈ Icc c C := by
  obtain ⟨C, _, h⟩ := comparable hi
  obtain ⟨D, hD, g⟩ := l.radius_bound
  exact ⟨_, inv_pos.mpr hD, C, fun _ hp =>
    ⟨(le_div_iff₀ (radius_pos _)).mpr ((inv_mul_le_iff₀ hD).mpr (g _ hp)),
      (div_le_iff₀ (radius_pos _)).mpr (h _ hp)⟩⟩

/-! ## Rescaling time -/

def stretch (R : ℝ) (p : V 4) := tx (R * p 0) (sp p)
def here (p : V 4) := stretch (radius p)⁻¹ p

lemma stretch_here (p : V 4) : stretch (radius p) (here p) = p := by
  rw [here, stretch, stretch, tx_zero, sp_tx, mul_inv_cancel_left₀ (radius_pos p).ne', tx_sp]

lemma cd_stretch (R : ℝ) : ContDiff ℝ ∞ (stretch R) :=
  (contDiff_const.mul (contDiff_apply ℝ ℝ 0)).tx contDiff_sp

def belt := {p : V 4 | p ∈ cyl ∧ |p 0| ≤ 1}

lemma compact_belt : IsCompact belt := by
  have e : belt = (fun z => tx z.1 z.2) '' (Icc (-1) 1 ×ˢ sky) :=
    Set.ext fun p => ⟨fun h => ⟨(p 0, sp p), ⟨abs_le.mp h.2, h.1⟩, tx_sp p⟩, by
      rintro ⟨_, ⟨ht, hn⟩, rfl⟩
      exact ⟨tx_mem_cyl.mpr hn, abs_le.mpr ht⟩⟩
  rw [e]
  exact (isCompact_Icc.prod skyCompact).image (continuous_fst.tx continuous_snd)

lemma here_mem {p} (hp : p ∈ cyl) : here p ∈ belt := by
  refine ⟨tx_mem_cyl.mpr hp, ?_⟩
  rw [here, stretch, tx_zero, abs_mul, abs_inv, abs_of_pos (radius_pos _),
      inv_mul_le_iff₀ (radius_pos _), mul_one]
  exact le_add_of_nonneg_left zero_le_one

def rescale (w : ℝ) (p : V 4) (f : News) : News :=
  radius p ^ w • (f ∘ stretch (radius p))

lemma cd_rescale (k : ℕ) (w : ℝ) {p : V 4} {f : News} (hf : ContDiffAt ℝ ∞ f p) :
    ContDiffAt ℝ k (rescale w p f) (here p) :=
  (contDiffAt_const.smul ((show ContDiffAt ℝ ∞ f (stretch (radius p) (here p))
    from by rwa [stretch_here]).comp _ (cd_stretch _).contDiffAt)).of_le
      (WithTop.coe_le_coe.mpr le_top)

lemma pds_rescale (z : List (Fin 4)) (w : ℝ) {p : V 4} {f : News} (hf : ContDiffAt ℝ ∞ f p) :
    ‖pds z (rescale w p f) (here p)‖ = ‖pds z f p‖ * radius p ^ (w + z.count 0) := by
  let d : V 4 := fun i => if i = 0 then radius p else 1
  have ed : stretch (radius p) = fun y => 0 + d * y := by
    funext y i
    rw [stretch, zero_add, Pi.mul_apply]
    cases i using Fin.cases
    · rw [tx_zero, show d 0 = radius p from ite_eq_left rfl]
    · rename_i i
      rw [tx_succ, show d i.succ = 1 from ite_eq_right (Fin.succ_ne_zero _), one_mul]
      rfl
  have prod : (z.map d).prod = radius p ^ z.count 0 := by
    induction z with
    | nil => simp
    | cons i z ih =>
      rw [List.map_cons, List.prod_cons, ih, List.count_cons]
      by_cases hi : i = 0
      · simp only [hi, d, ↓reduceIte, beq_self_eq_true, pow_succ']
      · simp [hi, d]
  have ep := stretch_here p
  simp only [ed] at ep
  have hc : ContDiffAt ℝ z.length f (0 + d * here p) := by
    rw [ep]
    exact hf.of_le (WithTop.coe_le_coe.mpr le_top)
  rw [rescale, ed, pds_const_smul, TiltAt.pds_affine hc, ep, prod, smul_smul,
      ← Real.rpow_natCast, ← Real.rpow_add (radius_pos _), norm_smul, mul_comm]
  rw [Real.norm_of_nonneg (Real.rpow_pos_of_pos (radius_pos _) _).le]

/-! ## Transition map between the two rescaled charts

Although each time scale is unbounded, this map is smooth in
compact parameters (ratio of scales, reciprocal of target scale).
The parameters are frozen during differentiation.
-/
abbrev Params := ℝ × ℝ

variable (l)
def params (p : V 4) : Params :=
  (radius p / radius (l.map p), (radius (l.map p))⁻¹)

def arg (y : V 4) := sp (toCyl y)

/-- New rescaled coordinates to old rescaled coordinates. -/
def transition (z : Params × V 4) :=
  tx (z.1.1 * l.b (arg z.2) * z.2 0 + z.1.2 * l.c (arg z.2)) (l.ψ (arg z.2))

lemma cd_arg {p} (hp : p ∈ cyl) : ContDiffAt ℝ ∞ arg p :=
  contDiff_sp.contDiffAt.comp _ (cd_toCyl (cyl_sp_ne hp))

lemma arg_mem {p} (hp : p ∈ cyl) : arg p ∈ sky := toCyl_mem (cyl_sp_ne hp)

lemma cd_transition {z : Params × V 4} (h : z.2 ∈ cyl) :
    ContDiffAt ℝ ∞ l.transition z := by
  have ha := arg_mem h
  have d := (cd_arg h).comp z contDiffAt_snd
  have t := (contDiff_apply ℝ ℝ (0 : Fin 4) (n := ∞)).contDiffAt.comp z contDiffAt_snd
  exact ((((contDiffAt_fst.fst.mul ((l.cd_b ha).comp z (f := arg ∘ Prod.snd) d)).mul t).add
    (contDiffAt_fst.snd.mul ((l.cd_c ha).comp z (f := arg ∘ Prod.snd) d))).tx
      ((l.cd_ψ ha).comp z (f := arg ∘ Prod.snd) d))

lemma arg_stretch (R : ℝ) (y : V 4) : arg (stretch R y) = arg y := by
  simp only [arg, stretch, toCyl, sp_tx, Function.comp_apply]

lemma transition_eq (p y : V 4) :
    l.transition (l.params p, y) =
      stretch (radius (l.map p))⁻¹ (l.map (toCyl (stretch (radius p) y))) := by
  have e : sp (toCyl (stretch (radius p) y)) = arg y := arg_stretch ..
  rw [transition, stretch, map_sp, map_t, u, e]
  congr 1
  simp only [params, toCyl, stretch, tx_zero]
  ring

lemma transition_here {p} (hp : p ∈ cyl) :
    l.transition (l.params p, here p) = here (l.map p) := by
  rw [transition_eq, stretch_here, toCyl_eq hp]
  rfl

lemma rescale_pull (w : ℝ) {p} (hp : p ∈ cyl) (f : News) :
    rescale w p (l.pull f) =ᶠ[𝓝 (here p)]
      fun y => (l.params p).1 ^ w • l.act (arg y)
        (rescale w (l.map p) f (l.transition (l.params p, y))) := by
  have ht : Tendsto (stretch (radius p)) (𝓝 (here p)) (𝓝 p) := by
    have e := ((cd_stretch (radius p)).continuous.tendsto (here p))
    rwa [stretch_here] at e
  have he (y) :
      stretch (radius (l.map p)) (l.transition (l.params p, y)) =
        l.map (toCyl (stretch (radius p) y)) := by
    rw [transition_eq, stretch, stretch, sp_tx, tx_zero,
        mul_inv_cancel_left₀ (radius_pos _).ne', tx_sp]
  filter_upwards [ht.eventually (l.pull_germ f hp)] with y g
  have ha := arg_stretch (radius p) y
  unfold arg at ha
  rw [rescale, rescale, Pi.smul_apply, Function.comp_apply, g, ha,
      Pi.smul_apply, Function.comp_apply, he, act, act, Matrix.mul_smul, Matrix.smul_mul,
      smul_smul, params]
  simp only [Real.div_rpow (radius_pos p).le (radius_pos _).le,
    div_mul_cancel₀ _ (Real.rpow_pos_of_pos (radius_pos (l.map p)) w).ne', arg]

/-! ## Pointwise finite-order jets in the ultrapower -/

def mm : Mat 3 3 →L[ℝ] Mat 3 3 →L[ℝ] Mat 3 3 :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (LinearMap.mul ℝ (Mat 3 3)))

variable {l} {p : Hy (V 4)}

lemma order (k : ℕ) : (k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

lemma params_mem (hi : LeftInvOn r.map l.map cyl) :
    ∃ K : Set Params, IsCompact K ∧ (∀ z ∈ K, 0 < z.1) ∧ MapsTo l.params cyl K := by
  obtain ⟨a, ha, b, h⟩ := ratio_range hi
  exact ⟨Icc a b ×ˢ Icc 0 1, isCompact_Icc.prod isCompact_Icc, fun _ hz => ha.trans_le hz.1.1,
    fun _ hp => ⟨h _ hp, (inv_pos.mpr (radius_pos _)).le, inv_le_one_of_one_le₀ (radius_one _)⟩⟩

lemma transition_jet (hi : LeftInvOn r.map l.map cyl) (hp : Ev (p ∈ cyl)) (k : ℕ) :
    JetAt .base k 1 (fun y => l.transition (l.params p, y)) (here p) := by
  obtain ⟨K, hK, _, hm⟩ := params_mem hi
  have hq : JetAt .base k 1 (fun y => y) (here p) :=
    .of_compact compact_belt (fun _ _ => contDiffAt_id) (hp.mono fun h => here_mem h)
  have hz : JetAt .base k 1 (fun z => z) (l.params p) :=
    .of_compact hK (fun _ _ => contDiffAt_id) (hp.mono fun h => hm h)
  have ht : JetAt .base k 1 l.transition (l.params p, here p) :=
    .of_compact (hK.prod compact_belt) (fun _ h => (l.cd_transition h.2.1).of_le (order _))
      (hp.mono fun h => ⟨hm h, here_mem h⟩)
  exact ((JetAt.const hz.val).prodMk hq).comp_left ht (.const _)

lemma weight_jet (hi : LeftInvOn r.map l.map cyl) (hp : Ev (p ∈ cyl)) (k : ℕ) (w : ℝ) :
    JetAt .base k 1 (fun _ => (l.params p).1 ^ w) (here p) := by
  obtain ⟨K, hK, hpos, hm⟩ := params_mem hi
  have hz : JetAt .base k 1 (fun z : Params => z.1 ^ w) (l.params p) :=
    .of_compact hK (fun _ h => contDiffAt_fst.rpow contDiffAt_const (hpos _ h).ne')
      (hp.mono fun h => hm h)
  exact JetAt.const hz.val

lemma rescale_pull_jet (hi : LeftInvOn r.map l.map cyl) (hp : Ev (p ∈ cyl))
    {f : Hy News} {c : Hy ℝ} {w : ℝ} {k : ℕ}
    (hf : JetAt .base k c (rescale w (l.map p) f) (here (l.map p))) :
    JetAt .base k c (rescale w p (l.pull f)) (here p) := by
  have hj := hf.congr_point (y := l.transition (l.params p, here p))
    (hp.mono fun h => (l.transition_here h).symm)
  have hx := (transition_jet hi hp k).comp_left hj (.const _)
  have cd y (hy : y ∈ belt) : ContDiffAt ℝ k (l.J ∘ arg) y :=
    ((l.cd_J (arg_mem hy.1)).comp _ (cd_arg hy.1)).of_le (order k)
  have hJ : JetAt .base k 1 (l.J ∘ arg) (here p) :=
    .of_compact compact_belt cd (hp.mono fun h => here_mem h)
  have hT : JetAt .base k 1 (fun y => (l.J (arg y))ᵀ) (here p) :=
    .of_compact compact_belt (fun y hy => (cd y hy).matrix_transpose) (hp.mono fun h => here_mem h)
  have hM := (hJ.bilinear mm hx (.const _)).bilinear mm hT (.const _)
  have h := (weight_jet hi hp k w).smul hM (.const _)
  simp only [one_mul, mul_one] at h
  exact h.congr (hp.mono fun h => l.rescale_pull _ h f)

lemma of_control {f : Hy News} {c : Hy ℝ} {k : ℕ} {w : ℝ}
    (h : Ev (p ∈ cyl ∧ ContDiffAt ℝ ∞ f p ∧ Control k w f c)) :
    JetAt .base k c (rescale w p f) (here p) := by
  refine JetAt.of_std_pds (h.mono fun h => cd_rescale k w h.2.1) fun z hz =>
    .of_le (.of_forall (norm_nonneg _)) (h.mono fun h => ?_)
  rw [pds_rescale z w h.2.1]
  exact h.2.2 _ hz _ h.1

/-- Uniform jet estimate, returned to raw coordinates. -/
public lemma pull_bounded (hi : LeftInvOn r.map l.map cyl) (k : ℕ) (w : ℝ) :
    ∃ C > 0, ∀ {f : News} {c : ℝ},
      (∀ p ∈ cyl, ContDiffAt ℝ ∞ f p) → Control k w f c → Control k w (l.pull f) (C * c) := by
  obtain ⟨C, hC, h⟩ := uniformizeBound
    (fun t : V 4 × News × ℝ =>
      t.1 ∈ cyl ∧ (∀ p ∈ cyl, ContDiffAt ℝ ∞ t.2.1 p) ∧ Control k w t.2.1 t.2.2)
    (fun t => jnorm k (rescale w t.1 (l.pull t.2.1)) (here t.1))
    (fun t => t.2.2)
    (fun t ht => Budget.bound_base.mp
      (rescale_pull_jet hi ht.left (of_control (p := l.map t.1) (ht.mono fun h =>
        ⟨l.mem h.1, h.2.1 _ (l.mem h.1), h.2.2⟩))).bound)
  refine ⟨C, hC, ?_⟩
  intro f c hf hc z hz p hp
  have hpos : 0 ≤ c :=
    (mul_nonneg (norm_nonneg _) (Real.rpow_pos_of_pos (radius_pos p) _).le).trans
      (hc _ hz _ hp)
  have hd := l.cd_pull hf hp
  rw [show 1 + |p 0| = radius p from rfl, ← pds_rescale z w hd]
  have hb : |jnorm k (rescale w p (l.pull f)) (here p)| ≤ C * |c| :=
    ev_const.mp h (p, f, c) ⟨hp, hf, hc⟩
  rw [abs_of_nonneg hpos] at hb
  exact (norm_pds_le_jnorm (cd_rescale k w hd) hz).trans ((le_abs_self _).trans hb)

end

end OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Radiation.Frames.Label
