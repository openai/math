module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Ideal.Stage

/-!
# The stage: pasting affine and static gauge (VI §JC2)

Construct the AP metric `μ` itself, and the canvas-coordinate late
part `χ` of the transition out of AP. They will work on an open
neighborhood of the cut (or its late part, respectively); in
particular the transitions are local diffeomorphisms and the metric
is exactly in AP gauge there. The metric works even for the buffered
range. Here we do the local parts of this, in particular:

* `Stage.Contact`: local verification of the AP chart (late part).
* `Stage.buffered`: buffered metric validity as required.
* `Stage.contact`: coverage of the late part.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Ideal

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix

open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

lemma ValidAt.mono {k l a z} (h : ValidAt l a z) (hle : k ≤ l) : ValidAt k a z :=
  ⟨h.lt, h.metric.of_le hle, h.cross, h.ricci⟩

/-!
## Affine flight map

On the upper part (affine continuation), `sail` maps collar coordinates
into the AP chart. The formulas are fixed by continuation of the
AP advanced time, rotation of generators by the inverse of the
chosen Turn, and affine change of the depth d for the AP-inverse-W
coordinate. `reach` is its inverse. `Sea` specifies their useful
collar-coordinate range. The two important derivatives are
`d_time` (advanced time differential) and `d_inward` (effect of
varying d).
-/

namespace Stage
open SmoothBranching
open SmoothBranching.ADS Canvas SmoothBranching.Coord
variable {a : Canvas} {r : NP.Rig} {m δ : ℝ} {s : Shot}
variable (b : Stage a r m δ s)
variable {p z : V 4} {d w : ℝ}
variable {n : V 3}

def yr (p : V 4) := Y (sp p)
def size (_ : Stage a r m δ s) (p) := s.ε * (rimR a.R (yr p) - p 0)

def sail (p) :=
  ap (s.high (yr p)) (b.size p)⁻¹ (s.t.rev (dir (sp p)))

def reach (_ : Stage a r m δ s) (z : V 4) : V 4 :=
  let y := Function.invFunOn s.high smallY (z 0)
  tx (rimR a.R y - (W z)⁻¹ / s.ε) (lift y (s.t.act (N z)))

structure Sea (p : V 4) : Prop where
  small : yr p ∈ smallY
  narrow : Narrow a.R (yr p)
  low : 1 / 2 < b.size p

@[simp] lemma sail_time : b.sail p 0 = s.high (yr p) := rfl

variable {b}

namespace Sea
open SmoothBranching.Extensions
open scoped SmoothBranching.RealArith
variable (h : b.Sea p)
include h

lemma ypos : 0 < yr p := h.small.1
lemma ne : sp p ≠ 0 := rad_pos_iff.mp (by rarith [show 0 < rad (sp p) - 1 from h.ypos])

lemma pos : 0 < b.size p := by rarith [h.low]
lemma lt : (b.size p)⁻¹ < 2 := (inv_range h.low).2
lemma unit : rad (s.t.rev (dir (sp p))) = 1 := (s.t.rad_rev _).trans (rad_dir h.ne)

lemma sail_W : W (b.sail p) = (b.size p)⁻¹ := W_ap _ h.lt h.unit
lemma sail_N : N (b.sail p) = s.t.rev (dir (sp p)) := N_ap _ h.lt h.unit
lemma w_lt : W (b.sail p) < 2 := h.sail_W.trans_lt h.lt
lemma w_pos : 0 < W (b.sail p) := (inv_pos.mpr h.pos).trans_eq h.sail_W.symm

lemma y_cd : ContDiffAt ℝ ∞ yr p := (Y_cd h.ne).comp p contDiff_sp.contDiffAt

lemma inv_high :
    Function.invFunOn s.high smallY (b.sail p 0) = yr p :=
  s.high_anti.injOn.leftInvOn_invFunOn h.small

lemma reach_sail : b.reach (b.sail p) = p := by
  simp only [reach, h.inv_high, h.sail_W, h.sail_N, Turn.act_rev, yr, lift_dir,
    inv_inv, size, mul_div_cancel_left₀ _ s.pos.ne', sub_sub_cancel, tx_sp]

lemma inv_diff : DifferentiableAt ℝ (Function.invFunOn s.high smallY) (b.sail p 0) := by
  have d := (s.high_cd h.small).hasStrictDerivAt' (s.high_deriv h.small) (by simp)
  have n : 1 - 2 * yr p ≠ 0 := ne_of_gt (by rarith [h.small.2])
  have d' := d.hasStrictFDerivAt_equiv (by simp [s.pos.ne', h.ypos.ne', n])
  have e : Function.invFunOn s.high smallY ∘ s.high =ᶠ[𝓝 (yr p)] id :=
    (isOpen_Ioo.eventually_mem h.small).mono fun _ hx => s.high_anti.injOn.leftInvOn_invFunOn hx
  exact d'.to_localInverse.hasFDerivAt.differentiableAt.congr_of_eventuallyEq
    (d'.localInverse_unique e)

variable [Static.API]

lemma size_cd : ContDiffAt ℝ ∞ b.size p :=
  contDiffAt_const.mul (((h.narrow.rimR_cd h.ypos).comp p h.y_cd).sub
    (contDiff_apply ℝ ℝ (0 : Fin 4)).contDiffAt)

lemma ev : ∀ᶠ q in 𝓝 p, b.Sea q := by
  filter_upwards [h.y_cd.continuousAt.eventually (isOpen_Ioo.eventually_mem h.small),
    h.y_cd.continuousAt.eventually h.narrow.ev, h.size_cd.continuousAt.eventually (lt_mem_nhds h.low)]
  exact fun _ => Sea.mk

lemma cd : ContDiffAt ℝ ∞ b.sail p :=
  cd_apAt ((s.high_cd h.small).comp p h.y_cd) (h.size_cd.inv h.pos.ne')
    (s.t.rev.contDiff.contDiffAt.comp p
      ((contDiffAt_dir h.ne).comp _ contDiff_sp.contDiffAt))

lemma left : b.reach ∘ b.sail =ᶠ[𝓝 p] id := h.ev.mono fun _ h => h.reach_sail

lemma reach_diff : DifferentiableAt ℝ b.reach (b.sail p) := by
  have y := h.inv_diff.comp (f := fun z : V 4 => z 0) _ (differentiableAt_apply _ _)
  have r := (h.narrow.rimR_cd h.ypos).differentiableAt (by simp)
  rw [← h.inv_high] at r
  exact ((r.comp (f := _ ∘ fun z : V 4 => z 0) _ y).sub
    ((((cd_W h.w_lt).inv h.w_pos.ne').div_const _).differentiableAt one_ne_zero)).tx
    ((differentiableAt_const _ |>.add y).smul (s.t.act.differentiableAt.comp _ (diff_N h.w_lt)))

lemma chart : Chart a.n b.sail p := by
  refine ⟨a.n_one, h.ev.mono fun _ h => h.cd.of_le a.n_top, ?_⟩
  have e := h.left.jacmat_eq
  rw [jacmat_comp h.reach_diff (h.cd.differentiableAt (by simp)), jacmat_id] at e
  exact right_ne_zero_of_mul
    (by rw [← Matrix.det_mul, e, Matrix.det_one]; exact one_ne_zero)

lemma d_time (ξ) :
    fderiv ℝ b.sail p ξ 0 =
      -s.ε * (rate (sp p) / yr p ^ 2) * fderiv ℝ Y (sp p) (sp ξ) := by
  have dy := ((Y_cd h.ne).differentiableAt one_ne_zero).hasFDerivAt
  have dh := (s.high_deriv h.small).hasFDerivAt.comp p
    (dy.comp p (spCLM 3).hasFDerivAt)
  rw [eval_time h.chart.diff (h := s.high ∘ yr)
    (Eventually.of_forall fun _ => rfl), dh.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul, spCLM_apply, rate, yr, div_div]
  ring

lemma d_inward :
    fderiv ℝ b.sail p (Pi.single 0 1) =
      (s.ε * W (b.sail p) ^ 2) • inward (b.sail p) := by
  refine (h.chart.diff.hasFDerivAt.comp_hasDerivAt_of_eq _
    (hasDerivAt_tx_left' (p 0) (sp p)) (tx_sp p).symm).unique ?_
  rw [h.sail_W]
  let w d := (s.ε * (rimR a.R (yr p) - d))⁻¹
  have dw : HasDerivAt w (s.ε * (b.size p)⁻¹ ^ 2) (p 0) := by
    have u := (((hasDerivAt_id' (p 0)).const_sub (rimR a.R (yr p))).const_mul s.ε).inv h.pos.ne'
    exact u.congr_deriv (by rw [mul_neg_one, neg_neg, inv_pow, div_eq_mul_inv]; rfl)
  apply ((ap_hasDerivAt (s.high (yr p)) h.lt h.unit).scomp_of_eq _ dw rfl).congr_of_eventuallyEq
  exact Eventually.of_forall fun _ => by simp [sail, yr, size, w]

end Sea

variable (b)

lemma yr_cell (hn : rad n = 1) : yr (b.cell d n) = s.e := by
  rw [yr, cell, sp_tx, b.slot_Y hn]

lemma size_cell (hn : rad n = 1) : b.size (b.cell d n) = 2 * m - s.ε * d := by
  rw [size, b.yr_cell hn, mul_sub, b.aim.scale]; rfl

lemma sail_cell (hn : rad n = 1) : b.sail (b.cell d n) = b.frame d n := by
  rw [sail, b.size_cell hn, b.yr_cell hn, Shot.high_e, cell, sp_tx, b.slot_dir hn, Turn.rev_act]
  rfl

lemma sea_cell (hn : rad n = 1) (hd : 1 / 2 < 2 * m - s.ε * d) : b.Sea (b.cell d n) :=
  ⟨(b.yr_cell hn).symm ▸ s.e_small, (b.yr_cell hn).symm ▸ b.aim.narrow,
    (b.size_cell hn).symm ▸ hd⟩

variable {b}

lemma Wide.sea (h : b.Wide d n) : b.Sea (b.cell d n) :=
  b.sea_cell h.unit h.low

/-!
## Pasting static and affine flights

Now give the actual maps to the canvas: this is `χ`, built
piecewise from the static (`inlet`) and affine (`upper`) inverses.
Similarly paste the metric (`μ`) with the lower (W small)
sheet given by the exact model.

The lower sheet metric also serves for the early part of the AP
chart; on that part we don't care about `χ` but instead use
the separate transition constructed in Past.
-/

variable (b)
open Side

def inlet (_ : Stage a r m δ s) := a.bent ∘ s.land future
def upper := a.Q ∘ b.reach

/-- Affine patch of the AP metric. -/
def σ (z) := (s.ε * W z) ^ 2 • pullback b.upper a.c.physical z

def χ (z) := if W z ≤ (2 * m)⁻¹ then b.inlet z else b.upper z
def μ (z) := if W z ≤ (2 * m)⁻¹ then model s.ε z else b.σ z

structure StaticHere (z : V 4) : Prop where
  χ : b.χ =ᶠ[𝓝 z] b.inlet
  μ : b.μ =ᶠ[𝓝 z] model s.ε

structure UpperHere (z : V 4) : Prop where
  χ : b.χ =ᶠ[𝓝 z] b.upper
  μ : b.μ =ᶠ[𝓝 z] b.σ

/-- Index point for local AP verification. Besides exact metric
agreement after the prescribed scale change, note exact tag calibration
(essential for identifying sides of the face). -/
structure Contact (z) : Prop where
  chart : Chart a.n b.χ z
  tag : b.tag (b.χ z) = z 0
  atlas : b.μ z = (s.ε * W z) ^ 2 • pullback b.χ a.u.physical z
  valid : ValidAt a.k b.μ z

lemma static_lt (hz : W z < (2 * m)⁻¹) : b.StaticHere z :=
  let g := continuous_W.continuousAt.eventually (gt_mem_nhds hz)
  ⟨g.mono (fun _ h => ite_eq_left (le_of_lt h)), g.mono (fun _ h => ite_eq_left (le_of_lt h))⟩

lemma upper_gt (hz : (2 * m)⁻¹ < W z) : b.UpperHere z :=
  let g := continuous_W.continuousAt.eventually (lt_mem_nhds hz)
  ⟨g.mono (fun _ h => ite_eq_right (not_le.mpr h)), g.mono (fun _ h => ite_eq_right (not_le.mpr h))⟩

lemma inlet_fly (hp : s.Dom future p) : b.inlet (s.fly future p) = a.bent p :=
  congrArg a.bent hp.land_fly

variable {b}

lemma Sea.upper_sail (hp : b.Sea p) : b.upper (b.sail p) = a.Q p :=
  congrArg a.Q hp.reach_sail

lemma UpperHere.ev (h : b.UpperHere z) : ∀ᶠ q in 𝓝 z, b.UpperHere q := by
  filter_upwards [h.χ.eventuallyEq_nhds, h.μ.eventuallyEq_nhds]
  exact fun _ => UpperHere.mk

variable (b)
variable [Static.API]

lemma inlet_chart (hp : s.Dom future p) : Chart ∞ b.inlet (s.fly future p) :=
  Chart.comp (by rw [hp.land_fly]; exact a.bent_chart hp.zone.outer) hp.land_chart

lemma scaled {f : V 4 → V 4} {G : V 4 → Mat 4 4} (hp : s.Dom future p)
    (hf : f =ᶠ[𝓝 (s.fly future p)] b.inlet)
    (he : G (a.bent p) = pullback a.bent (Far.phys (Static.h 1)) (a.bent p)) :
    model s.ε (s.fly future p) =
      (s.ε * W (s.fly future p)) ^ 2 • pullback f G (s.fly future p) := by
  rw [hp.pull_phys (hp.sign rfl), (pullback_congr hf G).eq_of_nhds, inlet,
    pullback_comp (by rw [hp.land_fly]; exact (a.bent_chart hp.zone.outer).diff) hp.land_chart.diff]
  refine congrArg _ (pull_eq ?_)
  rw [hp.land_fly, pull_eq he, (a.bent_chart hp.zone.outer).pull_left (g := a.bent)
    (Eventually.of_forall fun _ => a.bent_bent _)]

lemma static_lo (hz : z ∈ b.cut.lo) : b.StaticHere z :=
  b.static_lt (hz.2.trans_lt b.aim.seam_strict)

lemma static_zero (hz : W z = 0) : b.StaticHere z :=
  b.static_lt (hz.trans_lt (s.seam_pos.trans b.aim.seam_strict))

section
variable [CurvatureAPI]

variable {b}

lemma StaticHere.valid {i} (hp : s.Dom i p) (h : b.StaticHere (s.fly i p)) :
    ∀ᶠ z in 𝓝 (s.fly i p), ValidAt ∞ b.μ z ∧ SchwarzAt s.ε b.μ z := by
  filter_upwards [hp.valid_near, h.μ.eventuallyEq_nhds] with z hv he
  exact ⟨hv.congr he, fun _ _ => by rw [he.eq_of_nhds, model_schwarz]⟩

variable (b)

lemma model_lo (hz : z ∈ b.cut.lo) :
    ∀ᶠ q in 𝓝 z, ValidAt ∞ b.μ q ∧ SchwarzAt s.ε b.μ q := by
  obtain ⟨p, hp, rfl⟩ := Shot.lower_cover b.aim.seam_lt (b.lo ▸ hz)
  exact (b.static_lo hz).valid (hp.dom b.aim.seam_lt)

end

/-! ### Validity on the affine patch

This metric piece is given directly in terms of the box metric,
so vacuum follows from the box field equations. For AP gauge,
`cross` applies the null transport calculation using the key
derivative formulas.
-/

variable {b}

lemma Sea.upper_cd (hp : b.Sea p) (hr : a.Runs p) : ContDiffAt ℝ a.n b.upper (b.sail p) :=
  ContDiffAt.comp _ (by rw [hp.reach_sail]; exact hr.cd) (hp.chart.inverse hp.left).cd

lemma Sea.upper_germ (hp : b.Sea p) : b.upper ∘ b.sail =ᶠ[𝓝 p] a.Q :=
  hp.ev.mono fun _ h => h.upper_sail

namespace Sea
variable (h : b.Sea p)
include h

/-- Scaled metric on the affine parameter space. -/
lemma pull_σ (hr : a.Runs p) :
    pullback b.sail b.σ p =
      (s.ε * W (b.sail p)) ^ 2 • pullback a.Q a.c.physical p := by
  rw [pull_scaled (H := pullback b.upper a.c.physical)
    (c := (s.ε * W (b.sail p)) ^ 2) rfl,
    ← pullback_comp ((h.upper_cd hr).differentiableAt h.chart.nz) h.chart.diff,
    (pullback_congr h.upper_germ _).eq_of_nhds]

variable [CurvatureAPI]

lemma pull_scaled_σ (hr : a.Runs p) :
    pullback b.sail b.σ p =
      (s.ε * W (b.sail p) / yr p * a.M p) ^ 2 • pullback a.Q a.c.g p := by
  rw [h.pull_σ hr, pull_scaled (H := a.c.g) (c := (a.c.Ω (a.Q p))⁻¹ ^ 2) rfl,
    smul_smul, ← mul_pow, yr, ← hr.scale, mul_comm (a.M p), ← div_div, div_mul_cancel₀ _ hr.pos.ne']
  rfl

lemma cross (hr : a.Runs p) (ξ) :
    bil (b.σ (b.sail p)) (inward (b.sail p)) ξ = -ξ 0 := by
  obtain ⟨v, rfl⟩ := h.chart.invertible.surjective ξ
  apply mul_left_cancel₀ (mul_ne_zero s.pos.ne' (pow_ne_zero 2 h.w_pos.ne'))
  rw [← bil_smul_left, ← h.d_inward, ← Ideal.bil_pull, h.pull_scaled_σ hr, smul_bil,
    Ideal.bil_pull, ← pd, hr.pdQ, mul_pow, mul_assoc, hr.cross, h.d_time, div_pow]
  ring

lemma cap_flat (hr : a.Runs p) : RicFlat a.k a.c.physical (a.Q p) := by
  have f := hr.field.reg.self_of_nhds
  have ho : a.c.Ω (a.Q p) ≠ 0 := by
    exact right_ne_zero_of_mul (hr.scale.trans_gt h.ypos).ne'
  exact ⟨(f.phys ho).of_le a.kj, f.ricci ho⟩

lemma contact (ht : a.GoodTube p) (hu : b.UpperHere (b.sail p)) :
    b.Contact (b.sail p) := by
  have c : Chart a.n b.upper (b.sail p) :=
    Chart.comp (by rw [h.reach_sail]; exact ht.chart) (h.chart.inverse h.left)
  refine ⟨c.congr hu.χ, ?_, ?_, ValidAt.congr ?_ hu.μ⟩
  · rw [hu.χ.eq_of_nhds, h.upper_sail, tag, ht.tint, ← yr, ite_eq_left h.small]; rfl
  · rw [hu.μ.eq_of_nhds, (pullback_congr hu.χ a.u.physical).eq_of_nhds,
      pull_eq (H := a.c.physical) (by rw [h.upper_sail, NP.Leg.physical, ht.Ω, ht.g]; rfl)]
    rfl
  · have f : RicFlat a.k a.c.physical (b.upper (b.sail p)) := by
      rw [h.upper_sail]; exact h.cap_flat ht.runs
    exact valid_scaled ⟨h.w_pos, h.w_lt⟩ s.pos.ne' (f.pull a.ktwo c)
      (Eventually.of_forall fun _ => rfl) (h.cross ht.runs)

end Sea

/-! ### The overlap

`align` is the crucial compatibility: the static and affine
formulas really agree near launch. This is from analyzing the
ODE where the box metric is itself static. `Joint` is the region
where this calculation applies, containing, in particular, the
required transition sphere (`joint_rim`).
-/

structure Joint (b : Stage a r m δ s) (p : V 4) : Prop where
  sea : b.Sea p
  straight : a.Straight (p 0) (sp p)

variable (b)

lemma joint_rim (hn : rad n = 1) : b.Joint (b.cell 0 n) :=
  let h := b.rim_top hn
  ⟨h.wide.sea, a.straight_zero h.good.runs.launch⟩

variable {b}

namespace Joint
variable (h : b.Joint p)
include h

lemma ev : ∀ᶠ q in 𝓝 p, b.Joint q := by
  filter_upwards [h.sea.ev, a.straight_near h.straight]
  exact fun _ => Joint.mk

variable [CurvatureAPI] [BianchiAPI]

lemma align : s.Dom future (a.bent (a.Q p)) ∧ s.fly future (a.bent (a.Q p)) = b.sail p := by
  have e : s.w (a.place (p 0) (sp p)) = (b.size p)⁻¹ := by
    rw [Shot.w_r, h.straight.areal h.sea.ypos]; rfl
  rw [show a.bent (a.Q p) = a.place (p 0) (sp p) from by rw [place, tx_sp]]
  refine ⟨s.dom_future h.straight.zone (by rw [h.straight.label]; exact h.sea.ypos)
    (e.trans_lt h.sea.lt), ?_⟩
  rw [Shot.fly, h.straight.bearing, e, Shot.v, h.straight.label]
  rfl

lemma atlas : b.upper =ᶠ[𝓝 (b.sail p)] b.inlet := by
  refine h.sea.chart.transfer (h.ev.mono fun q g => ?_)
  rw [g.sea.upper_sail, ← g.align.2, b.inlet_fly g.align.1, a.bent_bent]

variable [Quiet.EdgeAPI]

lemma metric : b.σ (b.sail p) = model s.ε (b.sail p) := by
  rw [← h.align.2]
  symm; refine b.scaled h.align.1 (by rw [h.align.2]; exact h.atlas) ?_
  have c : a.Clear (a.Q p) := by simpa using h.straight.clear
  rw [bent_bent, bent, ← Quiet.EdgeAPI.physical _ a.R_pos, Cartan.Cap.physical,
    c.g.eq_of_nhds, c.Ω.eq_of_nhds]
  rfl

lemma germ : b.σ =ᶠ[𝓝 (b.sail p)] model s.ε :=
  h.sea.chart.transfer (h.ev.mono fun _ h => h.metric)

lemma staticHere : b.StaticHere (b.sail p) :=
  ⟨h.atlas.mono (fun _ e => by rw [χ, e, ite_self]), h.germ.mono (fun _ e => by rw [μ, e, ite_self])⟩

lemma upperHere : b.UpperHere (b.sail p) :=
  ⟨h.staticHere.χ.trans h.atlas.symm, h.staticHere.μ.trans h.germ.symm⟩

end Joint

/-! ## Coverage and validity in the pasted chart

Having the two constructions agree near launch ensures validity
as germs even at the W value for pasting.
-/

variable (b)
variable [CurvatureAPI] [BianchiAPI] [Quiet.EdgeAPI]

lemma static (hz : z 0 = 0) (hw : W z ≤ (2 * m)⁻¹) : b.StaticHere z := by
  rcases hw.lt_or_eq with h | h
  · exact b.static_lt h
  obtain ⟨n, hn, rfl⟩ := b.rim_frame hz h
  rw [← b.sail_cell hn]; exact (b.joint_rim hn).staticHere

lemma static_mid (hp : s.Middle a.R p) : b.StaticHere (s.fly future p) :=
  b.static (hp.fly_mem b.aim).1 (hp.fly_mem b.aim).2.2

lemma χ_fly (hp : s.Middle a.R p) : b.χ (s.fly future p) = a.bent p :=
  (b.static_mid hp).χ.eq_of_nhds.trans (b.inlet_fly (hp.dom b.aim))

variable {b}

lemma Wide.upperHere (h : b.Wide d n) : b.UpperHere (b.frame d n) := by
  rcases h.range.1.lt_or_eq with hd | hd
  · exact b.upper_gt (by rw [h.frame_W]; exact h.strict hd)
  subst d
  rw [← b.sail_cell h.unit]; exact (b.joint_rim h.unit).upperHere

lemma Wide.χ_frame (h : b.Wide d n) : b.χ (b.frame d n) = a.Q (b.cell d n) := by
  rw [h.upperHere.χ.eq_of_nhds, ← b.sail_cell h.unit, h.sea.upper_sail]

lemma Wide.contact (h : b.Wide d n) : ∀ᶠ z in 𝓝 (b.frame d n), b.Contact z := by
  have hu := h.upperHere
  rw [← b.sail_cell h.unit] at hu ⊢
  apply h.sea.chart.transfer
  filter_upwards [h.sea.ev, h.tube, h.sea.chart.cont.eventually hu.ev]
  exact fun _ g => g.contact

variable (b)

lemma model_static (hn : rad n = 1) (hw : w ∈ Icc 0 ((2 * m)⁻¹)) :
    ∀ᶠ q in 𝓝 (ap 0 w n), ValidAt ∞ b.μ q ∧ SchwarzAt s.ε b.μ q := by
  rcases le_total w s.seam with h | h
  · exact b.model_lo (b.regular.ap_lo hn ⟨hw.1, h⟩)
  · have hm : ap 0 w n ∈ s.middle m :=
      ⟨rfl, by rw [W_ap _ (hw.2.trans_lt b.aim.last_lt) hn]; exact ⟨h, hw.2⟩⟩
    obtain ⟨p, hp, e⟩ := b.aim.middle_cover hm
    rw [← e]; exact (b.static_mid hp).valid (hp.dom b.aim)

lemma buffered : Buffered a.k m s.ε 0 b.μ b.nominal δ where
  large := b.aim.target
  pos := s.pos
  roof hn := (b.roof_wide hn).levels
  static := b.model_static
  valid {n w} hn hw := by
    rcases le_total w ((2 * m)⁻¹) with h | h
    · exact (b.model_static hn ⟨hw.1, h⟩).mono fun _ g => g.1.mono a.k_top
    · obtain ⟨d, hd, rfl⟩ := (b.roof_wide hn).cover ⟨h, hw.2⟩
      exact (show b.Wide d n from ⟨hn, hd⟩).contact.mono fun _ g => g.valid

variable [Box.NewsAPI]

lemma contact_mid (hp : s.Middle a.R p) : ∀ᶠ z in 𝓝 (s.fly future p), b.Contact z := by
  have d := hp.dom b.aim
  have h := b.static_mid hp
  have c := d.chart.cont
  have g := a.G_add (a.add_bent.mpr hp.toApron)
  apply d.chart.transfer
  filter_upwards [d.ev, b.tag_mid hp, (a.bent_chart d.zone.outer).cont.eventually g,
    c.eventually h.χ.eventuallyEq_nhds, c.eventually h.μ, c.eventually (h.valid d)]
    with q dq ht hg e m v
  refine ⟨((b.inlet_chart dq).congr e).mono a.n_one a.n_top, ?_, m.trans (b.scaled dq e hg),
    v.1.mono a.k_top⟩
  rw [e.eq_of_nhds, b.inlet_fly dq]
  exact ht

lemma contact (hz : z ∈ b.cut.hi) : ∀ᶠ p in 𝓝 z, b.Contact p := by
  rcases b.hi_cover hz with ⟨p, h, rfl⟩ | ⟨d, n, h, rfl⟩
  · exact b.contact_mid h
  · exact h.wide.contact

end Stage

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Ideal
