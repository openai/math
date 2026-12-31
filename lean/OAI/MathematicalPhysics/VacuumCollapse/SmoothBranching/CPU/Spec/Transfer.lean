module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.Presentation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CkRouteAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.SoftAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.Average
import Mathlib.Tactic.ScopedNS

/-!
# Transferring the solver

See Cm6, Ve.

We want a fixed point of the live logic on the chamber. Keep two unknowns:
a small *forcing* for the spectral-model solution and a small *error*
(adder to that solution) on the chamber.

* Given the forcing, solve the model equations.
* Add the error field. On going once around the loop, the new errors
  from this perturbation can be largely converted to array signals
  by one-pass extraction. Take these signals as new forcing, and leave
  just a small residue as new error.
* With the right prices this fixed point problem is strictly improving
  and can again be solved exactly in chamber cost spaces.
* Thus the model solve plus chamber error gives the needed chamber
  solution, with enough control to dedicate a precise write on top.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec

set_option autoImplicit false

noncomputable section
open scoped Ultra.UPar

/-!
# One-pass spectral extraction

See Cm2/Cm6, Ve. An output on the schedule, even with some arbitrary
ambient inputs, can be represented by lifting a band array. We require
one lit input per send. We need this for outputs of sufficiently faint
inputs; the representation error is smaller still.

* Demodulate: narrow wavefront control gives all jet bounds in time
  with the band frequency width.
* Sample on a transverse grid and project to spectra. This gives a
  permanent-band representative, with regular dependence in families.
* Journey bounds provide transverse smoothness: interpolation really
  recovers the output to high accuracy. Also, we can afford to insert
  temporal and spot cutoffs again.
-/

section
namespace Extraction
open scoped FilterAll Ultra.Grow Ultra.ShowStd
open Ultra Param Cal Code MeasureTheory
open Ribbons (mark)
open Micro (cis)
open scoped ContDiff Topology FastInstances FastInstances.Normed

/-! ## Projection of bandlimited functions of time -/

def demod (h : ℝ) (z : Spec1) : Spec1 := fun u => cis (-u/h) * z u

lemma cis_smooth : ContDiff ℝ ∞ cis :=
  (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp

structure Windowed (z : Spec1) : Prop where
  smooth : ContDiff ℝ ∞ z
  supp : ∀ u, 1 < |u| → z u = 0

namespace Windowed
variable {z : Spec1}

lemma compact (hz : Windowed z) : HasCompactSupport z := compact_of_supp hz.supp

lemma int (hz : Windowed z) : Integrable z :=
  hz.smooth.continuous.integrable_of_hasCompactSupport hz.compact

lemma de (hz : Windowed z) (h : ℝ) : Windowed (demod h z) :=
  ⟨ContDiff.mul (cis_smooth.comp (contDiff_id.neg.div_const _)) hz.smooth,
   fun u hu => by rw [demod, hz.supp u hu, mul_zero]⟩

lemma iter (hz : Windowed z) (j : ℕ) :
    Integrable (iteratedDeriv j z) :=
  (hz.smooth.continuous_iteratedDeriv j (WithTop.coe_le_coe.mpr le_top)).integrable_of_hasCompactSupport
    (compact_iteratedDeriv hz.compact j)

lemma off (hz : Windowed z) {u : ℝ} (hu : 1 < |u|) (j : ℕ) :
    iteratedDeriv j z u = 0 := by
  have e : z =ᶠ[𝓝 u] 0 :=
    (continuous_abs.continuousAt.eventually (lt_mem_nhds hu)).mono (hz.supp ·)
  rw [e.iteratedDeriv_eq j, iteratedDeriv_const_zero]

lemma shift (hz : Windowed z) (h q : ℝ) :
    proj h z q = proj h (demod h z) (q-1) := by
  rw [proj_apply _ hz.int, proj_apply _ (hz.de h).int]
  simp_rw [demod, ← mul_assoc, Micro.cis, ← Complex.exp_add]
  congr 2
  funext
  push_cast
  ring_nf

lemma scale (hz : Windowed z) (j : ℕ) (h q : ℝ) :
    ‖proj h z q‖ * |(q-1)/h|^j =
      ‖(2 * (Real.pi:ℂ) * h)⁻¹‖ * ‖syn (-h) (iteratedDeriv j (demod h z)) (q-1)‖ := by
  rw [hz.shift, proj_eq, Pi.smul_apply, norm_smul,
    syn_iteratedDeriv (hz.de h).smooth (fun n _ => (hz.de h).iter n) le_top,
    norm_mul, norm_pow, norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul,
    Complex.norm_real, Complex.norm_real, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs,
    ← abs_div, mul_assoc]
  rw [mul_comm ‖syn _ _ _‖]

end Windowed

section
variable [Scale] [Fact Scale.Ok] {h d : Hy ℝ} {z : Hy Spec1}

omit [Fact Scale.Ok] in
lemma syn_iter (hz : Ev (Windowed z))
    (ty : ∀ u : Hy ℝ, Typed (1-e) d z u) {j : Hy ℕ} (sj : Std YY j)
    (q : Hy ℝ) :
    ‖syn h (iteratedDeriv j z) q‖ ≲[sub] hh ^ (d - j * (1-e)) := by
  obtain ⟨u, hu⟩ := int_test (fun u => ‖iteratedDeriv j z u‖)
  simp only [Real.norm_eq_abs, abs_norm] at hu
  refine Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _))
    (hz.mono fun z => norm_syn_le (z.iter j) _ _)) ?_
  by_cases t : Ev (1 < |u|)
  · have eq : Ev (‖iteratedDeriv j z u‖ = 0) :=
      filter_all _ => by rw [(¡hz).off ¡t, norm_zero]
    ugrow [eq, hu]
  · have b := (ty u _ sj).iter  (.of_forall le_rfl)
    simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv] at b
    ugrow [b, hu, Ev.mono (ev_not.mpr t) not_lt.mp]

lemma band_proj (hw : WaveOK h) (hz : Ev (Windowed z)) (sd : Std YY d)
    (ty : ∀ u : Hy ℝ, Typed (1-e) d (demod h z) u) :
    Band (d-1) (proj h z) := by
  refine Band.of_moment (sd.map (·-1))
    (filter_all _ => rapid_proj_compact (¡hw.pos).ne' (¡hz).smooth (¡hz).compact)
    fun j sj q => ?_
  have t (j : Hy ℕ) (sj : Std YY j) :
      ‖proj h z q‖ * |(q-1)/hh^e|^j ≲[sub] hh^(d-1) := by
    have b : |(q-1)/hh^e| ≲[sub] |(q-1)/h| * hh^(1-e) := by
      have eq : Ev (hh^(1-e) = hh / hh^e) :=
        filter_all _ => by rw [Real.rpow_sub ¡scaleOk.pos, Real.rpow_one]
      ugrow [eq, hw.pos, hw.size, scaleOk.pos]
    refine Budget.Bound.trans (.mul .rfl (pow_bound sj b)) ?_
    simp only [mul_pow, ← mul_assoc]
    refine Budget.Bound.trans (.mul (.of_ev_eq (hz.mono fun z => z.scale ..)) .rfl) ?_
    have cn : ‖(2 * (Real.pi:ℂ) * h)⁻¹‖ ≲[sub] hh⁻¹ := by
      simp
      ugrow [hw.pos, hw.size, Real.pi_pos]
    refine Budget.Bound.trans (.mul (.mul cn
      (syn_iter (hz.mono fun z => z.de h) ty sj _)) .rfl) (.of_ev_eq ?_)
    filter_upwards [scaleOk.pos] with _ p
    rw [← Real.rpow_mul_natCast p.le, mul_comm (1-e), Real.rpow_sub p, Real.rpow_sub p  d 1, Real.rpow_one]
    field_simp
  by_cases v : 1 ≲[sub] |(q-1)/hh^e|
  · exact Budget.Bound.trans (.mul .rfl (pow_bound sj (v.add .rfl))) (t j sj)
  · have z : |(q-1)/hh^e| ≲[sub] 1 := Budget.StrictBound.bound v
    refine Budget.Bound.trans (.mul .rfl (pow_bound sj (.add .rfl z))) ?_
    simpa using t 0 (.const _)

end

/-! ## Returning to the label on an actual arm -/

open Stab (Bench Stock)
section Carrier
variable [Device] [Built] [Annual] [Ribbons]
variable [Program] [AnnualOK] [Bench] [Stock] [Colors] [RibbonsOK] [StampOK]

variable [Scale] {g : Hy Gate} {i : Hy ℤ} {x : Hy (V 4)} {d : Hy ℝ}

def undo (f : Face) (h : ℝ) (x : V 4) : ℂ := cis (-1 * f.phase x / h)

lemma undo_typed (h : Stamp g i) (hx : Mic 0 (mark g i) x) (j : Fin 4) :
    Typed 1 0 (undo (inFace g i j) (gateH g i)) x := by
  have := h.ok.fact
  let c : Hy ℝ := -(gateH g i)⁻¹
  let f : Hy Face := inFace g i j
  let v : Hy (V 4 → ℝ) := fun y => c * (f.phase y - f.phase x)
  have tv : Typed 1 0 v x := by
    have z := phase_centered (in_soft h j) (center_mic h hx j) (p := 1) (by upar)
    refine (z.const_smul_cost (b := -1) ?_).congr_cost (by upar)
    simp only [Real.rpow_neg_one, c]
    ugrow [(gate_wave h).size]
  have lim : Lim ‖v x‖ := by unfold Lim; simp [v]; ugrow []
  have mul : ‖undo f (gateH g i) x‖ ≲[sub] hh ^ (0 : ℝ) := by
    simp [undo, Micro.cis, Complex.norm_exp]; ugrow []
  have t := ((Warm.of_lim lim).typed (.const _) (.of_forall (fun _ _ => cis_smooth.contDiffAt))).comp tv
  refine (((Typed.const mul).mul t).congr_cost (by upar)).congr (.of_forall ?_)
  intro _
  refine Filter.Eventually.of_forall fun y => ?_
  simp only [f, v, c, undo, Micro.cis, ← Complex.exp_add]
  push_cast
  ring_nf

variable [Drum] [BoxChartAPI] [NarrowAPI] [FocusTheory] [DeviceOK]

lemma slow (h : Stamp g i) (hx : Mic σ0 (mark g i) x) (j : Fin 4)
    {F : Hy CFld} (sd : Std YY d) (t : Ch 1 d F) (l : Lit g i j F) :
    Typed (1-e) d (fun y => undo (inFace g i j) (gateH g i) y • F y) x := by
  have := h.ok.fact
  have ch := h.ch.mic hx
  let u : Hy (V 4 → ℂ) := undo (inFace g i j) (gateH g i)
  have both (y : Hy (V 4)) (hy : Mic (1/3) x y) :
      Typed 1 0 u y ∧ Typed 1 d F y ∧ Typed 1 d (fun z => u z • F z) y := by
    have r := undo_typed h (hx.zero.trans hy.zero) j
    have s := t.typed (ch.mic hy)
    exact ⟨r, s, Typed.pi fun p => (r.mul (s.apply p)).congr_cost (.of_forall (zero_add _))⟩
  have mt : MicTyped (1/3) 1 F x := ⟨_, sd, fun y hy => (both y hy).2.1⟩
  refine typed_of_narrowK ℂ ch sd (.const _) (by upar) (by upar) (by upar)
    ⟨_, sd, fun y hy => (both y hy).2.2⟩ (fun y hy => (both y hy).2.2.val) ?_
  intro k b sb n
  obtain ⟨r, c, sc, nr, nk⟩ := NarrowK.of_bilinear (f := u) (g := F)
    (B := ContinuousLinearMap.lsmul ℂ ℂ) n ch sb (.const _) (by upar)
    ⟨_, .const _, fun y hy => (both y hy).1⟩ (mt.mod scaleOk) (.const _)
  have w := gate_wave h
  have vr := trace_carrier (b := ⟨x, r⟩) (in_soft h j) w ch (center_mic h hx j) (.const (-1)) sc nr
  have vk := (l ⟨x, k-r⟩ (hx.mono (by upar)) _ (by show_std [sb, sc]) nk).2.1
  have le : ‖gateH g i • k‖ ≲[sub] hh^e := by
    refine Budget.Bound.trans ?_ (vk.add (vr.trans (scaleOk.rpow_le (by upar))))
    refine .of_le (.of_forall (norm_nonneg _)) (.of_forall ?_)
    intro _
    dsimp only
    rw [neg_one_smul, sub_neg_eq_add]
    apply le_trans _ (norm_add_le ..)
    rw [add_comm (gateH g i • r) _, ← add_assoc, sub_add_cancel, ← smul_add, sub_add_cancel]
  have eq : Ev (hh ^ (-(1-e)) = hh^e / hh) :=
    scaleOk.pos.mono fun p => by rw [neg_sub, Real.rpow_sub p, Real.rpow_one]
  simp only [norm_smul, Real.norm_eq_abs] at le
  ugrow [eq, w.pos, w.size, scaleOk.pos, le]

end Carrier

/-! ## Sampling grid -/

private abbrev Ind := Multiset (Fin 3)
local notation "ix" => Taylor.through (Fin 3) order
local notation "yc" => Budget.level YY

def divr (h : ℝ) := Real.log h⁻¹
def radius [UIdx] (h : ℝ) := h^σ0 / divr h
def node [UIdx] (h : ℝ) (s : Ind) := radius h • Taylor.node s

section
variable [Scale] [Fact Scale.Ok] {h : Hy ℝ}

lemma div_huge (w : WaveOK h) : Huge YY (divr h) :=
  ((huge_iff (k:=YY) (H:=h⁻¹)).mpr ⟨w.pos.mono (fun p => inv_pos.mpr p), by
    ugrow [w.size, w.pos, scaleOk.strict, level_le_sub]⟩).log

lemma div_fee (w : WaveOK h) : divr h ≲[sub] 1 := by
  have z := (scaleOk.rpow_lt_rpow (.const 2) (.const 1)).mpr (by upar)
  norm_num at z
  have t : Ev (hh^2 ≤ h) := by ugrow [z, w.pos, w.size]
  refine Budget.Bound.trans (.of_le ((div_huge w).pos.mono le_of_lt) ?_)
    (show 2*L ≲[sub] 1 from by ugrow [scaleOk.L_sub])
  filter_upwards [scaleOk.pos, t] with _ p t
  have b := Real.log_le_log (sq_pos_of_pos p) t
  rw [Real.log_pow] at b
  simp only [L, divr, Real.log_inv]
  push_cast at b
  linarith only [b]

lemma node_tiny (w : WaveOK h) {s : Hy Ind} (hs : Ev (s ∈ ix)) :
    ‖node h s‖ ≺[yc] h^σ0 := by
  have p : Ev (0 < h^σ0) := w.pos.mono fun t => Real.rpow_pos_of_pos t _
  simp only [node, radius, norm_smul, Real.norm_eq_abs]
  ugrow [p, ((ix_std.of_mem_fs hs).map (fun s => ‖Taylor.node s‖)).level_bound,
    (div_huge w).one_strict_level]

end

structure Site where
  h : ℝ
  ap : Aperture
  face : Face

structure SiteOK [Scale] (s : Hy Site) : Prop where
  wave : WaveOK s.h
  soft : SoftFace s.face
  zero : Ev (s.face.phase s.face.center = 0)

def Site.width [UIdx] (s : Site) := s.h ^ liftσ s.ap
def pin (y : V 3) (u : ℝ) : V 4 := tx (y 0) (tx u (sp y))
def Site.point [UIdx] (s : Site) (n : Ind) (u : ℝ) : V 4 :=
  s.face.loc (pin (node s.h n) u)
def Site.lip [UIdx] (s : Site) (u : ℝ) := win (u / s.width)

namespace SiteOK

variable [Scale] [Fact Scale.Ok] {s : Hy Site} (ok : SiteOK s)
include ok

omit [Fact Scale.Ok] in
lemma width_pos : Ev (0 < s.width) :=
  ok.wave.pos.mono fun p => Real.rpow_pos_of_pos p _

omit [Fact Scale.Ok] in
lemma lam_pos : Ev (0 < s.h ^ σ0) :=
  ok.wave.pos.mono fun p => Real.rpow_pos_of_pos p _

lemma lam_size : s.h ^ σ0 ≐[sub] hh ^ σ0 := ok.wave.rpow_size (by upar)

lemma lam_tiny : s.h ^ σ0 ≺[yc] 1 := by
  ugrow [scaleOk.strict_rpow (a := σ0) (by upar) (by upar), ok.lam_size, level_le_sub]

lemma width_tiny : s.width ≺[yc] s.h ^ σ0 := by
  unfold Site.width
  have st := std_liftσ s.ap
  ugrow [(scaleOk.rpow_lt_rpow st (b := σ0) (hb := by upar)).mpr
    (lift_window s.ap).left, ok.lam_size, ok.wave.rpow_size st, level_le_sub]

omit [Fact Scale.Ok] in
lemma loc_zero : Ev (s.face.loc 0 = s.face.center) := by
  have z : Ev (s.face.chart s.face.center = 0) := by
    filter_upwards [ok.zero, ok.soft.sharp.side_center] with _ z y
    simp only [Face.chart, Face.uv, z, y, tx_zero_zero, sub_self]
  filter_upwards [z, ok.soft.sharp.left.halo ((Mic.refl (p := 0) _).tiny)] with _ z e
  rwa [← z]

variable {n : Hy Ind} (hn : Ev (n ∈ ix)) {u : Hy ℝ} (hu : Ev (|u| ≤ 2*s.width))
include hn hu

lemma pin_tiny : ‖pin (node s.h n) u‖ ≺[yc] s.h ^ σ0 := by
  have b : Ev (‖pin (node s.h n) u‖ ≤ ‖node s.h n‖ + |u|) := by
    refine .of_forall ?_
    intro _
    rw [pin, norm_tx, norm_tx]
    exact max_le ((norm_le_pi_norm _ _).trans (le_add_of_nonneg_right (abs_nonneg _)))
      (max_le (le_add_of_nonneg_left (norm_nonneg _))
        ((norm_sp_le _).trans (le_add_of_nonneg_right (abs_nonneg _))))
  ugrow [b, node_tiny ok.wave hn, hu, ok.width_tiny]

lemma pin_mic : Mic 0 0 (pin (node s.h n) u) := by
  apply Mic.of_zero
  simp only [sub_zero]
  ugrow [ok.pin_tiny hn hu, ok.lam_tiny]

lemma point_tiny : ‖s.point n u - s.face.center‖ ≺[yc] s.h ^ σ0 := by
  have px := (ok.pin_mic hn hu).tiny
  have z := (Mic.refl (p := 0) (0 : Hy (V 4))).tiny
  simp only [sub_zero] at px z
  have b := ok.soft.sharp.loc_lip px z
  have e : Ev (‖s.point n u - s.face.loc 0‖ = ‖s.point n u - s.face.center‖) :=
    ok.loc_zero.mono fun t => by rw [t]
  simp only [sub_zero] at b
  unfold Site.point at *
  ugrow [e, b, ok.pin_tiny hn hu]

lemma point_mic : Mic σ0 s.face.center (s.point n u) :=
  Mic.of_pos (by upar) (by upar)
    (((ok.point_tiny hn hu).bound.mono level_le_sub).trans ok.lam_size.1)

lemma point_coord :
    Ev (s.face.phase (s.point n u) = u ∧ sideCoord s.face (s.point n u) = node s.h n) := by
  filter_upwards [ok.soft.sharp.right.halo (ok.pin_mic hn hu).tiny] with _ e
  let y := node s.h n
  let x := s.point n u
  change s.face.chart x = tx (y 0) (tx u (sp y)) at e
  have a := congrFun e 0
  rw [Face.time_chart, tx_zero] at a
  have b := congrArg sp e
  rw [Face.sp_chart, sp_tx] at b
  have c := congrArg sp b
  rw [Face.uv, sp_tx, sp_tx] at c
  exact ⟨(by simpa only [Face.fst_uv, tx_zero] using congrFun b 0),
    show sideCoord s.face x = y by rw [sideCoord, a, c, tx_sp]⟩

lemma point_cd : Ev (ContDiffAt ℝ ∞ (s.point n) u) :=
  (ok.soft.loc_cd.halo (ok.pin_mic hn hu).tiny).mono fun cd =>
    cd.comp u ((txCLE 3).contDiff.contDiffAt.comp u
      (contDiffAt_const.prodMk ((txCLE 2).contDiff.contDiffAt.comp u
        (contDiffAt_id.prodMk contDiffAt_const))))

lemma point_typed : Typed (1-e) (1-e) (fun v => s.point n v - s.point n u) u := by
  have p : Typed (1-e) (1-e) (fun v => pin (node s.h n) v - pin (node s.h n) u) u := by
    have t : Typed (1-e) (1-e) (fun v => tx 0 (tx (v-u) 0) : Hy (ℝ → V 4)) u :=
      (Typed.zero.prodMk ((Typed.id_sub.prodMk Typed.zero).map
        (txCLE 2).toContinuousLinearMap)).map (txCLE 3).toContinuousLinearMap
    exact t.congr (.of_forall (.of_forall fun v => by simp [pin, ← tx_sub]))
  have m := (ok.pin_mic hn hu).tiny
  have lo : Jet 1 0 0 s.face.shift (pin (node s.h n) u) := by
    rw [Jet.zero_iff]
    simp only [Real.rpow_zero]
    exact ((ok.soft.sharp.shift.halo m).of_le (by upar)).mono_budget level_le_sub
  have t := (boost (ok.soft.shift.halo m).2 lo (by upar)).comp_centered p
  exact t.congr (.of_forall (.of_forall fun v => by
    simp only [Site.point, Face.shift, sub_sub_sub_cancel_right]))

end SiteOK

/-! ## Cost of each sample -/

def sample [UIdx] (s : Site) (n : Ind) (F : CFld) (p : EAlg.SymIx) (u : ℝ) :=
  s.lip u * F (s.point n u) p

lemma lip_off [UIdx] {s : Site} (p : 0 < s.width)
    {u : ℝ} (hu : 2*s.width < |u|) : s.lip =ᶠ[𝓝 u] fun _ => 0 := by
  filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds hu)] with v hv
  exact win_zero (by rw [abs_div, abs_of_pos p, le_div_iff₀ p]; exact hv.le)

namespace SiteOK

variable [Scale] [Fact Scale.Ok] {s : Hy Site} (ok : SiteOK s)
include ok

lemma width_mul : Ev (2*s.width ≤ 1) := by
  ugrow [ok.width_tiny, ok.lam_tiny]

omit [Fact Scale.Ok] in
lemma lip_far {u : Hy ℝ} (h : ¬ Ev (|u| ≤ 2*s.width)) :
    Ev (s.lip =ᶠ[𝓝 u] fun _ => 0) :=
  filter_all _ => lip_off ¡ok.width_pos (not_le.mp ¡(ev_not.mpr h))

lemma lip_typed (u : Hy ℝ) : Typed (1-e) 0 s.lip u :=
  (lip_temporal ok.wave _ _).mono_p (by upar)

variable {n : Hy Ind} (hn : Ev (n ∈ ix)) {F : Hy CFld} (p : EAlg.SymIx)
include hn

lemma sample_win (cd : Ev (ContDiff ℝ ∞ F)) : Ev (Windowed (sample s n F p)) := by
  have smooth : Ev (ContDiff ℝ ∞ (sample s n F p)) := by
    simp only [contDiff_iff_contDiffAt]
    refine ev_forall.mpr fun u => ?_
    by_cases h : Ev (|u| ≤ 2*s.width)
    · filter_upwards [ok.point_cd hn h, cd] with _ cx cf
      exact (win_smooth.comp (contDiff_id.div_const _)).contDiffAt.mul
        (contDiffAt_pi.mp (cf.contDiffAt.comp u cx) p)
    · exact (ok.lip_far h).mono fun z => contDiffAt_const.congr_of_eventuallyEq
        (z.mono fun v e => by rw [sample, e, zero_mul])
  filter_upwards [smooth, ok.width_pos, ok.width_mul] with _ c w m
  refine ⟨c, fun u hu => ?_⟩
  rw [sample, (lip_off w (m.trans_lt hu)).self_of_nhds, zero_mul]

lemma sample_de :
    Ev (demod s.h (sample s n F p) = fun u =>
      s.lip u * (undo s.face s.h (s.point n u) • F (s.point n u)) p) := by
  simp only [funext_iff]
  refine ev_forall.mpr fun u => ?_
  by_cases h : Ev (|u| ≤ 2*s.width)
  · filter_upwards [(ok.point_coord hn h).left] with _ e
    rw [demod, sample, undo, e, neg_one_mul, Pi.smul_apply, smul_eq_mul, mul_left_comm]
  · filter_upwards [ok.lip_far h] with _ z
    rw [demod, sample, z.self_of_nhds, zero_mul, mul_zero, zero_mul]

lemma sample_band {d : Hy ℝ} (sd : Std YY d) (cd : Ev (ContDiff ℝ ∞ F))
    (slow : ∀ x : Hy (V 4), Mic σ0 s.face.center x →
      Typed (1-e) d (fun y => undo s.face s.h y • F y) x) :
    Band (d-1) (proj s.h (sample s n F p)) := by
  refine band_proj ok.wave (ok.sample_win hn p cd) sd fun u => ?_
  by_cases h : Ev (|u| ≤ 2*s.width)
  · have t := ((slow _ (ok.point_mic hn h)).apply p).comp_centered (ok.point_typed hn h)
    refine (((ok.lip_typed _).mul t).congr_cost (.of_forall (zero_add _))).congr ?_
    exact (ok.sample_de hn p).mono fun e => by rw [e]
  · exact Typed.zero.congr ((ok.lip_far h).mono fun z => z.mono fun v e => by
      rw [demod, sample, e, zero_mul, mul_zero])

variable {d : Hy ℝ} {G : Hy (ℝ → CFld)}

lemma sample_path
    (cd : ∀ t : Hy ℝ, Lim t → Ev (ContDiff ℝ ∞ (G t)))
    (path : ∀ x : Hy (V 4), Mic σ0 s.face.center x → RegularAt d (fun t => G t x))
    (q : Hy ℝ) :
    RegularAt (-1 + d) (fun t => proj s.h (sample s n (G t) p) q) := by
  refine proj_path ok.wave
    (fun t ht => (ok.sample_win hn p (cd t ht)).mono Windowed.int)
    (fun u => ?_) q
  simp only [sample, ← smul_mul_assoc]
  by_cases h : Ev (|u| ≤ 2*s.width)
  · have c : ‖(1+|u|)^2 • s.lip u‖ ≲[sub] hh ^ (0:ℝ) := by
      have t := (ok.lip_typed u).val
      simp only [norm_smul, Real.norm_eq_abs, Real.rpow_zero] at *
      ugrow [t, h, ok.width_mul]
    exact ((RegularAt.const c).mul ((path _ (ok.point_mic hn h)).apply p)).congr_cost
      (.of_forall (zero_add _))
  · exact RegularAt.zero.congr (fun _ _ => (ok.lip_far h).mono fun z => by
      rw [z.self_of_nhds, smul_zero, zero_mul])

end SiteOK

/-! ## Interpolating transverse Taylor coefficients -/

def weight [UIdx] (h : ℝ) (k n : Ind) :=
  ((Taylor.fact k : ℝ)⁻¹ * (divr h)^k.card) * Taylor.dual order k n

def interp [UIdx] (h : ℝ) (z : Ind → ℂ) (y : V 3) :=
  ∑ k ∈ ix, Taylor.powMon k ((h^σ0)⁻¹ • y) •
    ∑ n ∈ ix, weight h k n • z n

lemma interp_cut [UIdx] {h : ℝ} (p : 0 < h^σ0) (d : 0 < divr h)
    (F : V 3 → ℂ) (y : V 3) :
    interp h (fun n => Taylor.cut order F (node h n)) y = Taylor.cut order F y := by
  unfold interp
  conv_rhs => rw [Taylor.cut_apply]
  refine Finset.sum_congr rfl fun k hk => ?_
  simp only [weight, mul_smul, ← Finset.smul_sum, node]
  rw [Taylor.sum_dual_cut F _ (Taylor.mem_through.mp hk)]
  simp only [Taylor.mon, Taylor.powMon_smul, radius, ← mul_smul]
  congr 1
  rw [inv_pow, div_pow]
  field_simp

section
variable [Scale] [Fact Scale.Ok] {h : Hy ℝ}

lemma weight_fee (w : WaveOK h) {k n : Hy Ind} (hk : Ev (k ∈ ix)) (hn : Ev (n ∈ ix)) :
    weight h k n ≲[sub] 1 := by
  have sk := ix_std.of_mem_fs hk
  have c := pow_bound (sk.map Multiset.card) (div_fee w)
  simp only [one_pow] at c
  have d : Std YY (Taylor.dual order k n) := by show_std [sk, std_order, ix_std.of_mem_fs hn]
  unfold weight
  ugrow [d.level_bound, c, (sk.map (fun k => (Taylor.fact k : ℝ)⁻¹)).level_bound, level_le_sub]

lemma remainder {F : Hy (V 3 → ℂ)}
    (jet : ∀ x : Hy (V 3), Jet (order+1) 0 1 F x)
    {y : Hy (V 3)} (hy : ‖y‖ ≲[sub] hh^σ0) :
    ‖F y - Taylor.cut order F y‖ ≲[sub] hh^(2*(A : ℝ)) := by
  have c : Ev (∀ x, ContDiffAt ℝ (order+1 : ℕ) F x ∧
      ‖iteratedFDeriv ℝ (order+1) F x‖ ≤ 1) := by
    refine ev_forall.mpr fun x => (jet x).cd.and ?_
    have b := (jet x).iter (.of_forall le_rfl)
    simp only [mul_zero, sub_zero, Real.rpow_one] at b
    ugrow [b, scaleOk.strict]
  refine Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) ?_)
    ((pow_bound (std_order.map (·+1)) hy).trans ?_)
  · filter_upwards [c] with _ t
    apply (Taylor.norm_sub_cut_le (fun _ _ => (t _).1) (fun _ _ => (t _).2)).trans
    rw [one_mul]
    exact div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos _)
  · refine Budget.Bound.trans (.of_ev_eq (scaleOk.pos.mono fun p =>
      (Real.rpow_mul_natCast p.le _ _).symm)) (scaleOk.rpow_le (by upar))

lemma approx (w : WaveOK h) {F : Hy (V 3 → ℂ)} {z : Hy (Ind → ℂ)}
    (jet : ∀ x : Hy (V 3), Jet (order+1) 0 1 F x)
    (near : ∀ n : Hy Ind, Ev (n ∈ ix) →
      ‖F (node h n) - z n‖ ≲[sub] hh^(2*(A : ℝ)))
    {y : Hy (V 3)} (hy : ‖y‖ ≲[sub] hh^σ0) :
    ‖F y - interp h z y‖ ≲[sub] hh^(2*(A : ℝ)) := by
  have p : Ev (0 < h^σ0) := w.pos.mono fun z => Real.rpow_pos_of_pos z _
  have s := w.rpow_size (a := σ0) (by upar)
  have fee : ‖(h^σ0)⁻¹ • y‖ ≲[sub] 1 := by
    simp only [norm_smul, Real.norm_eq_abs]; ugrow [p, s, hy]
  refine charge_add (remainder jet hy) ?_
  refine Budget.Bound.trans (.of_ev_eq (filter_all _ => congrArg
    (fun c => ‖c - interp h z y‖) (interp_cut ¡p ¡(div_huge w).pos F y).symm)) ?_
  simp only [interp, ← Finset.sum_sub_distrib, ← smul_sub]
  refine .norm_sum_of_card ix_fee fun k hk => ?_
  simp only [norm_smul]
  refine (mon_bound fee (ix_std.of_mem_fs hk)).mul_left
    (.norm_sum_of_card ix_fee fun n hn => ?_)
  simp only [norm_smul, Real.norm_eq_abs]
  have b := remainder jet (((node_tiny w hn).bound.mono level_le_sub).trans s.1)
  refine (weight_fee w hk hn).abs.mul_left (charge_add ?_ (near n hn))
  simpa only [norm_sub_rev] using b

end

/-! ## Extraction per arm -/

def encode [UIdx] (s : Site) (F : CFld) : Signal :=
  fun c => ∑ n ∈ ix, (weight s.h c.2 n : ℂ) • proj s.h (sample s n F c.1)

lemma fixed {I : Type} [Finite I] (p : Hy I) : ∃ q : I, Ev (p = q) := by
  by_contra! h
  have : Ev (∀ q, p ≠ q) := Filter.eventually_all.mpr fun q => ev_not.mpr (h q)
  obtain ⟨_, e⟩ := this.exists
  exact e _ rfl

namespace SiteOK

variable [Scale] [Fact Scale.Ok] {s : Hy Site} (ok : SiteOK s) {d : Hy ℝ}
include ok

lemma weight_norm {k n : Hy Ind} (hk : Ev (k ∈ ix)) (hn : Ev (n ∈ ix)) :
    ‖(weight s.h k n : ℂ)‖ ≲[sub] hh^(0:ℝ) := by
  simp only [Real.rpow_zero, Complex.norm_real, Real.norm_eq_abs]
  exact (weight_fee ok.wave hk hn).abs

lemma encode_ok [SpecTheory] {F : Hy CFld} (sd : Std YY d) (cd : Ev (ContDiff ℝ ∞ F))
    (slow : ∀ x : Hy (V 4), Mic σ0 s.face.center x →
      Typed (1-e) d (fun y => undo s.face s.h y • F y) x) :
    SignalOK (d-1) (encode s F) := by
  intro c hc
  obtain ⟨p, hp⟩ := fixed c.1
  refine Band.sum ix_fee fun n hn => ?_
  have hk := hc.mono (fun t => (Finset.mem_product.mp t).2)
  have b := (ok.sample_band hn p sd cd slow).smul (.const _) (ok.weight_norm hk hn)
  simp only [add_zero] at b
  exact b.congr (hp.mono fun e => by rw [e])

lemma encode_path {G : Hy (ℝ → CFld)} (sd : Std YY d)
    (cd : ∀ t : Hy ℝ, Lim t → Ev (ContDiff ℝ ∞ (G t)))
    (path : ∀ x : Hy (V 4), Mic σ0 s.face.center x → RegularAt d (fun t => G t x)) :
    SignalReg (fun t => encode s (G t)) := by
  intro c hc q
  obtain ⟨p, hp⟩ := fixed c.1
  simp only [encode, Finset.sum_apply, Pi.smul_apply]
  refine ⟨_, sd.map (fun d => 0+(-1+d)+0), .sum (fun n hn => ?_)
    (by simp only [Real.rpow_zero]; exact ix_fee)⟩
  have hk := hc.mono (fun t => (Finset.mem_product.mp t).2)
  exact ((RegularAt.const (ok.weight_norm hk hn)).smul (ok.sample_path hn p cd path q)).congr
    (fun _ _ => hp.mono fun e => by rw [e])

lemma decode {F : Hy CFld} (cd : Ev (ContDiff ℝ ∞ F)) (p : EAlg.SymIx)
    (y : Hy (V 3)) (u : Hy ℝ) :
    Ev ((∑ k ∈ ix, Taylor.powMon k ((s.h^σ0)⁻¹ • y) •
          syn s.h (encode s F (p, k)) u) =
      interp s.h (fun n => sample s n F p u) y) := by
  have wf : Ev (∀ n ∈ ix, syn s.h (proj s.h (sample s n F p)) = sample s n F p) :=
    ev_forall.mpr fun n => ev_imp.mpr fun hn =>
      filter_all _ =>
        let w := ¡(ok.sample_win hn p cd)
        syn_proj_compact ¡ok.wave.pos w.smooth w.compact
  filter_upwards [wf] with _ wf
  simp +contextual only [encode, map_sum, map_smul, wf, Finset.sum_apply, Pi.smul_apply,
    interp, Complex.real_smul]
  rfl

end SiteOK

/-! ## Recovery under transverse control -/

open Paths

structure Transverse [Scale] (W : Hy ℝ) (F : Hy Msg) : Prop where
  jet (u : Hy ℝ) (y : Hy (V 3)) : Jet (order+1) 0 1 (F u) y
  tail (u : Hy ℝ) (y : Hy (V 3)) : W ≲[sub] |u| → ‖F u y‖ ≲[sub] hh^(2*(A : ℝ))

namespace SiteOK
variable [Scale] [Fact Scale.Ok] {s : Hy Site} (ok : SiteOK s)
variable {G : Hy Msg} (t : Transverse s.width G) (p : EAlg.SymIx) (u : Hy ℝ)
local notation "τ" => hh^(2*(A : ℝ))
include ok

lemma lip_cost : ‖s.lip u‖ ≲[sub] 1 := by simpa using (ok.lip_typed u).val

lemma mul_lip {x y : Hy ℂ} (b : ‖x-y‖ ≲[sub] τ) :
    ‖s.lip u * x - s.lip u * y‖ ≲[sub] τ := by
  simp only [← mul_sub, norm_mul]
  exact (ok.lip_cost u).mul_left b

include t

lemma tail_lip (y : Hy (V 3)) : ‖G u y p - s.lip u * G u y p‖ ≲[sub] τ := by
  by_cases e : Ev (|u| ≤ s.width)
  · exact .of_abs_le (filter_all _ => by
      rw [Site.lip, win_one (by rw [abs_div, abs_of_pos ¡ok.width_pos,
        div_le_one ¡ok.width_pos]; exact ¡e), one_mul, sub_self]; simp)
  have b := t.tail u y (by ugrow [ok.width_pos, Ev.mono (ev_not.mpr e) not_le.mp])
  have v : ‖G u y p‖ ≲[sub] τ :=
    Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _))
      (.of_forall (norm_le_pi_norm _ _))) b
  refine Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_sub_le ..)))
    (v.add ?_)
  simp only [norm_mul]
  exact (ok.lip_cost u).mul_left v

lemma at_interp {F : Hy CFld} {y : Hy (V 3)} (hy : ‖y‖ ≲[sub] hh^σ0)
    (core : ∀ n : Hy Ind, Ev (n ∈ ix) → Ev (|u| ≤ 2*s.width) →
      ‖G u (node s.h n) p - F (s.point n u) p‖ ≲[sub] τ) :
    ‖G u y p - s.lip u * interp s.h (fun n => sample s n F p u) y‖ ≲[sub] τ := by
  refine charge_add (ok.tail_lip t p u y) (ok.mul_lip u (approx ok.wave
    (fun x => (t.jet u x).apply p) (fun n hn => ?_) hy))
  refine charge_add (ok.tail_lip t p u _) ?_
  by_cases h : Ev (|u| ≤ 2*s.width)
  · exact ok.mul_lip u (core n hn h)
  · exact .of_abs_le ((ok.lip_far h).mono fun z => by rw [sample, z.self_of_nhds]; simp)

end SiteOK

lemma pi_charge [Scale] {E I : Type} [NormedAddCommGroup E] [Fintype I] [Nonempty I]
    {f : Hy (I → E)} {v : Hy ℝ} (small : ∀ i : I, ‖f i‖ ≲[sub] v) :
    ‖f‖ ≲[sub] v := by
  have e : Ev (∃ i, ‖f‖ ≤ ‖f i‖) := by
    refine .of_forall ?_
    intro _
    obtain ⟨i, -, b⟩ := Finset.univ.exists_max_image (fun j => ‖f j‖) Finset.univ_nonempty
    exact ⟨i, (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => b j (Finset.mem_univ _)⟩
  obtain ⟨i, hi⟩ := ev_exists.mp e
  obtain ⟨p, hp⟩ := fixed i
  exact Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _))
    (filter_all _ => by rw [← ¡hp]; exact ¡hi)) (small p)

section
variable [Device] [Built] [Annual] [Ribbons]

def sit : Hy (Gate → ℤ → Fin 4 → Site) :=
  fun g i j => ⟨gateH g i, layout.aperture ⟨g, j⟩, inFace g i j⟩

/-- Logic re-entry array. -/
public def reenter : Hy (Terms → Arr) := fun Y i t =>
  if t.gate.shelf = .logic then encode (sit t.gate i t.slot) (Y t.slot) else 0

section
variable [Program] [AnnualOK] [Bench] [Stock] [Colors] [RibbonsOK] [StampOK]

section
variable [Scale] {g : Hy Gate} {i : Hy ℤ}

omit [StampOK] in
lemma sit_ok (h : Stamp g i) (j : Fin 4) : SiteOK (sit g i j) := by
  refine ⟨gate_wave h, in_soft h j, ?_⟩
  filter_upwards [(RibbonsOK.sharp h.alive).phase_arm, h.mem] with _ e m
  exact e _ (by simpa [circuit, layout.mem_terms] using m)

lemma at_render (h : StampOn .logic g i) (j : Fin 4)
    {Y : Hy Terms} (cd : Ev (ContDiff ℝ ∞ (Y j)))
    (G : Hy Msg) (t : Transverse (sit g i j).width G)
    (model : ∀ x : Hy (V 4), Mic σ0 (mark g i) x →
      ‖Y j x - stampCut σ0 g i x • deliver (inFace g i j) G x‖ ≺[powb] 1)
    {x : Hy (V 4)} (hx : Mic σ0 (mark g i) x) :
    ‖Y j x - render g i (reenter Y) j x‖ ≲[sub] hh ^ (2 * (A : ℝ)) := by
  have := h.ok.fact
  let s : Hy Site := sit g i j
  let u : Hy ℝ := s.face.phase x
  let y : Hy (V 3) := sideCoord s.face x
  have ok : SiteOK s := sit_ok h.toStamp j
  have val [UIdx] (z : V 4) : deliver (inFace g i j) G z =
      G (s.face.phase z) (sideCoord s.face z) := by
    change G (label (s.face.chart z)) (transverse (s.face.chart z)) = _
    rw [transverse, label, Face.time_chart, Face.sp_chart, Face.uv, tx_zero, sp_tx]
    rfl
  refine charge_add (scaleOk.negl_iff.mp (model x hx) _ (by upar)) ?_
  simp only [render_apply, port_apply, val, ← smul_sub, norm_smul]
  refine (cut_bound _ _).mul_left (pi_charge fun p => ?_)
  have c : Ev (s.face.center = mark g i) := h.inCenter j
  have m := side_mic ok.soft.sharp ((Mic.of_eq c).trans hx)
  refine Budget.Bound.trans (.of_ev_eq ?_)
    (ok.at_interp t p u (F := Y j) (y := y) (by simpa only [sub_zero] using m.bound) ?_)
  · filter_upwards [h.shelf, ok.decode cd p y u] with _ hg e
    simp only [Pi.sub_apply, corePort_apply, reenter, lip, hg, ↓reduceIte]
    rw [← e]
    rfl
  · intro n hn hu
    have one : Ev (stampCut σ0 g i (s.point n u) = 1) := by
      have b : Ev (‖s.point n u - s.face.center‖ ≤ s.h ^ σ0) := by
        ugrow [ok.lam_pos, ok.point_tiny hn hu]
      filter_upwards [ok.wave.pos, b, c] with _ p b c
      exact chi_one p (by rw [← c]; exact b)
    have b := model _ ((Mic.of_eq c).symm.trans (ok.point_mic hn hu))
    refine Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) ?_)
      (scaleOk.negl_iff.mp b _ (by upar))
    filter_upwards [one, ok.point_coord hn hu] with _ one e
    rw [one, one_smul, val, e.1, e.2, norm_sub_rev]
    exact norm_le_pi_norm (Y j (s.point n u) - G u _) p

end

variable [DeviceOK]

public lemma reenter_path [Scale] {d c : Hy ℝ} (sd : Std YY d)
    {Y : Hy (ℝ → Terms)} (ball : ∀ r : Hy ℝ, Lim r → SignalBall d (Y r))
    (path : SignalPath c Y) :
    ArrPath c (fun r => reenter (Y r)) := by
  intro i hi hz t ht
  have := hi.ok.fact
  have h : Stamp t.gate i := ⟨ht.mono (fun e => layout.mem_terms.mp e), hi⟩
  by_cases e : Ev (t.gate.shelf = .logic)
  · obtain ⟨j, hj⟩ := fixed t.slot
    refine ((sit_ok h j).encode_path (G := fun r => Y r j) sd (fun r hr => (ball r hr j).cd) ?_).congr ?_
    · intro x hx
      have m := (Mic.of_eq (h.inCenter j)).symm.trans hx
      have ch := h.ch.mic m
      have r := path j x ch ((zone_iff h m.zero _).mpr hz)
      exact r.sharpen sd fun z dz => ((ball z dz j).typed ch).val
    · filter_upwards [e, hj] with _ e hj
      funext
      rw [reenter, ite_eq_left e, hj]
  · exact SignalReg.congr (f := fun _ => 0) (fun _ _ _ => Regular.zero)
      ((ev_not.mpr e).mono fun e => funext fun _ => (ite_eq_right e).symm)

variable [Drum] [BoxChartAPI] [NarrowAPI] [FocusTheory] [SpecTheory]

lemma reenter_ok {d : Hy ℝ} (sd : Std YY d)
    {Y : Hy Terms} (ball : SignalBall d Y)
    (lit : ∀ [Scale] (g : Hy Gate) (i : Hy ℤ), StampOn .logic g i →
      ∀ j : Fin 4, Lit g i j (Y j)) :
    ArrBall (d-1) (reenter Y) := by
  refine ArrBall.mk ?_
  intro _ i hi t ht
  have := hi.ok.fact
  have h : Stamp t.gate i := ⟨ht.mono (fun e => layout.mem_terms.mp e), hi⟩
  by_cases e : Ev (t.gate.shelf = .logic)
  · obtain ⟨j, hj⟩ := fixed t.slot
    refine ((sit_ok h j).encode_ok sd (ball j).cd ?_).congr ?_
    · intro x hx
      exact slow h ((Mic.of_eq (h.inCenter j)).symm.trans hx) j sd (ball j) (lit _ _ ⟨h, e⟩ j)
    · filter_upwards [e, hj] with _ e hj
      rw [reenter, ite_eq_left e, hj]
  · exact SignalOK.zero.congr ((ev_not.mpr e).mono fun e => (ite_eq_right e).symm)

end

/-! ## Cutting the error -/

public lemma logic_error [Program] [AnnualOK] [Bench] [Stock] [Colors] [RibbonsOK] [StampOK]
    [DeviceOK] [SpecTheory] [Drum] [LiftAPI]
    {Y : Hy Terms} {d p b : Hy ℝ} {f : Hy Arr}
    (recp : Receipt .logic d Y) (sd : Std YY d)
    (hf : ArrBall p f) (sp : Std YY p) (sb : Std YY b)
    (agree : ∀ [Scale] (g : Hy Gate) (i : Hy ℤ), StampOn .logic g i →
      ∀ (j : Fin 4) (x : Hy (V 4)), Mic σ0 (mark g i) x →
      ‖Y j x - render g i f j x‖ ≲[sub] hh ^ b) :
    SignalBall b (Y - lift f) := by
  intro j
  refine (((recp.ball j).mono_cost (.of_forall (min_le_left ..))).sub
    ((LiftAPI.lift_ball sp hf j).mono_cost (.of_forall (min_le_right ..)))).sharpen
    (sd.map₂ sp _) sb (by upar) ?_
  intro _ x hx
  change ‖Y j x - lift f j x‖ ≲[sub] hh ^ b
  by_cases e : ∃ (g : Hy Gate) (i : Hy ℤ), StampOn .logic g i ∧ Mic σ0 (mark g i) x
  · obtain ⟨g, i, h, m⟩ := e
    refine Budget.Bound.trans (.of_ev_eq ?_) (agree g i h j x m)
    exact (LiftAPI.lift_eq sp hf h m.zero j).mono fun z => by rw [z]
  · have z : Ev (Y j x = 0) := by
      by_contra n
      exact e (recp.support j hx (ev_not.mpr n))
    have z' : Ev (lift f j x = 0) := by
      by_contra n
      exact e (lift_support sp hf hx (ev_not.mpr n))
    exact .of_abs_le (filter_all _ => by rw [¡z, ¡z']; simp)

end

/-! ## Transverse control from journeys -/

namespace Transverse

variable [Scale] {W : Hy ℝ}

lemma congr {F G : Hy Msg} (t : Transverse W F) (eq : Ev (G = F)) :
    Transverse W G :=
  ⟨fun u y => (t.jet u y).congr (eq.mono fun e => by rw [e]),
   fun u y hu => Budget.Bound.trans (.of_ev_eq (eq.mono fun e => by rw [e])) (t.tail u y hu)⟩

lemma zero [Fact Scale.Ok] : Transverse W 0 :=
  ⟨fun _ _ => Jet.zero, fun _ _ _ => .of_abs_le (.of_forall (by simp))⟩

variable [Fact Scale.Ok]

lemma sum {I : Type} [Nonempty I] {s : Hy (Finset I)} (hs : s.card ≲[CPU.sub] 1)
    {F : Hy (I → Msg)} (t : ∀ i : Hy I, Ev (i ∈ s) → Transverse W (F i)) :
    Transverse W (∑ i ∈ s, F i) := by
  constructor
  · intro u y
    simp only [Finset.sum_apply]
    exact ((Jet.sum (b := 0) (fun i hi => (t i hi).jet u y)
      (by simp only [Real.rpow_zero]; exact hs)).congr_cost (by upar)).congr
        (.of_forall (.of_forall fun _ => Finset.sum_apply ..))
  · intro u y hu
    simp only [Finset.sum_apply]
    exact .norm_sum_of_card hs fun i hi => (t i hi).tail u y hu

end Transverse

variable [Device] [Built] [Annual] [Ribbons] [Drum] [Quartic] [Pass.Ink]

local notation "pay" => 1.96 * (A : ℝ)

section
variable [Scale] [Fact Scale.Ok] {E : Hy Terms} {n : Hy Fld}

lemma transverse_route {p : Hy Route} {i : Hy ℤ} {y : Hy ℕ}
    {J : Hy Journey} (ok : JourneyOK n i y p J)
    {F : Hy CFld} (src : SentFold pay n E p.wire.src i F)
    (logic : Ev (p.wire.dst.gate.kind ≠ .write))
    {W : Hy ℝ} (w : hh ^ (liftσ (layout.aperture p.wire.dst)) ≲[sub] W) :
    Transverse W (J.last p F) := by
  have c := src.smooth.mono fun z => z.continuous
  have val (x : Hy (V 4)) : ‖F x‖ ≲[sub] hh ^ (4*a+3) :=
    (src.cost x).val.trans (scaleOk.rpow_le (by upar))
  exact ⟨fun u z => ((ok.last_cost c (.const _) val u z).of_le (by upar)).congr_cost (by upar),
    fun u z hu => (ok.tail logic c (.const _) val (w.trans hu) z).val.trans
      (scaleOk.rpow_le (by upar))⟩

variable [Schedule] [WriterMap] [DeviceOK] [BuiltOK] [ScheduleOK]

lemma transverse_manifest {t : Hy Terminal} {j : Hy ℤ} (h : StampOn .logic t.gate j)
    {F : Hy (Gate → ℤ → CFld)} {J : Hy (Route → Journey)}
    (src : ∀ (g : Hy Gate) (i : Hy ℤ), StampOn .logic g i → Ev (emit g i ≠ none) →
      SentFold pay n E g i (F g i))
    (ok : ∀ (p : Hy Route) (i : Hy ℤ) (y : Hy ℕ), Ev (p.wire.dst = t) →
      Recv p.wire j i y → JourneyOK n i y p (J p))
    {W : Hy ℝ} (wth : hh ^ (liftσ (layout.aperture t)) ≲[sub] W) :
    Transverse W (manifest t j F J) := by
  have st := std_incoming (t := t) (term h.toStamp t.slot)
  refine Transverse.sum
    ((st.map (fun s => (s.card:ℝ))).level_bound.mono level_le_sub) (fun w hw => ?_)
  have hd := (hw.mono (fun e => Finset.mem_filter.mp e)).right
  rcases recv_cases (hw.mono fun e => (Finset.mem_filter.mp e).1) h.alive with z|⟨i, y, r⟩
  · exact Transverse.zero.congr (z.mono fun e => by rw [parcel, e])
  have a := r.sends.emits
  have m := a.mem.mono fun q => layout.mem_emitters.mp q
  have b := src w.src i ⟨⟨m.left, a.alive⟩, m.right.mono fun z => ite_eq_right z⟩
    (a.2.mono fun e => by rw [e]; exact Option.some_ne_none _)
  have logic : Ev (w.dst.gate.kind ≠ .write) := by
    filter_upwards [hd, h.shelf] with _ e l
    rw [e]; intro v
    rw [Gate.shelf, ite_eq_left v] at l
    contradiction
  refine Transverse.congr (F := ∑ alt : Fin 2 → Bool, (J ⟨w, alt⟩).last ⟨w, alt⟩ (F w.src i))
    (Transverse.sum (.const _) (fun alt _ => ?_)) (r.eq.mono fun e => by rw [parcel, e])
  exact transverse_route (ok ⟨w, alt⟩ i y hd r) b logic
    (Budget.Bound.trans (.of_ev_eq (hd.mono fun e =>
      congrArg (fun t => hh ^ (liftσ (layout.aperture t))) e)) wth)

end

variable [Schedule] [WriterMap] [DeviceOK] [BuiltOK] [ScheduleOK]
variable [Program] [AnnualOK] [Bench] [Stock] [Colors] [RibbonsOK] [StampOK]
variable [Signals] [BoxChartAPI] [NarrowAPI] [FocusTheory] [SpecTheory] [LiftAPI]
variable [MapAPI] [RouteAPI]

/-- The one-pass extraction estimate. -/
public theorem extract {n : Hy Fld} {E : Hy Terms} (hn : ValidN n) (ball : SignalBall 0 E)
    (feed : ∀ [Scale] (g : Hy Gate) (i : Hy ℤ), StampOn .logic g i →
      Grant pay E g i ∧ ∃ k : Fin 4, Lit g i k (E k)) :
    let Y : Hy Terms := qSched n .logic E
    ArrBall (1.957 * (A : ℝ)) (reenter Y) ∧ SignalBall (2 * (A : ℝ)) (Y - lift (reenter Y)) := by
  intro Y
  have r := MapAPI.sched .logic hn (.const _) ball (by upar) (fun g i h _ => (feed g i h).1)
  have a := reenter_ok (by upar) r.ball (fun g i h =>
    MapAPI.lit .logic hn (.const _) ball (fun g i h _ => (feed g i h).2) g i h)
  refine ⟨a.mono (by upar), logic_error r (by upar) a (by upar) (by upar) ?_⟩
  intro _ g i h j x hx
  have := h.ok.fact
  obtain ⟨F, J, s, o, b⟩ := RouteAPI.arrives .logic ⟨g, j⟩ i h hn (.const _) ball (by upar)
    (fun g i h _ => feed g i h)
  exact at_render h j (r.ball j).cd _ (transverse_manifest h s o
    ((gate_wave h.toStamp).rpow_size (std_liftσ _)).2) b hx

attribute [irreducible] reenter

end Extraction
end

/-!
# Solver

The rest of the file proves `Transfer`.
-/

section
namespace TransferProof

open Ultra Param Code Cal Extraction
open Stab (Bench Stock)
open Ribbons (mark)
open scoped FastInstances FastInstances.Normed

/-! ## Signal algebra -/

section
variable [Clock]

lemma sound [ClockOK] : Sound SignalBall SignalPath :=
  Sound.pi (C := fun _ => Ch 1) (Q := fun _ => ChPath)
    (fun _ => Ch.sound (by upar))

lemma lower {d d' : Hy ℝ} {Y : Hy Terms}
    (h : SignalBall d Y) (le : Ev (d' ≤ d)) : SignalBall d' Y :=
  fun j => (h j).mono_cost le

variable {E : Type} [AddCommGroup E] [Module ℝ E]
  {Ball : Hy ℝ → Hy E → Prop} {Path : [Scale] → Hy ℝ → Hy (ℝ → E) → Prop}
  {I : Type} {s : Finset I}

lemma ball_sum {d : Hy ℝ} (ok : Sound Ball Path) (sd : Std YY d)
    {F : Hy (I → E)} (h : ∀ i : I, i ∈ s → Ball d (F i)) :
    Ball d (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using ok.zero sd
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using ok.add sd (h i (Finset.mem_insert_self ..))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

lemma path_sum [Scale] {c : Hy ℝ} (ok : Sound Ball Path) (hc : Alive c)
    {F : Hy (ℝ → I → E)} (h : ∀ i : I, i ∈ s → Path c (fun t => F t i)) :
    Path c (fun t => ∑ i ∈ s, F t i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using ok.const hc (.const 0) (ok.zero (.const _))
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using ok.path_add hc (h i (Finset.mem_insert_self ..))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

end

abbrev Part := Finset (Fin 4)

/-- Ambient error in slots in the set, model lift in the rest. -/
def mix (s : Part) (Y v : Terms) : Terms := s.piecewise v Y

def changes : Finset Part := Finset.univ.erase ∅
def someChanges : Finset Part := changes.erase Finset.univ

lemma expansion {Q : Terms → Terms}
    (h : ∃ m : MultilinearMap ℝ (fun _ : Fin 4 => CFld) Terms, Q = m)
    (Y v : Terms) :
    Q (Y + v) - Q Y = ∑ s ∈ changes, Q (mix s Y v) := by
  obtain ⟨m, rfl⟩ := h
  rw [add_comm, m.map_add_univ, ← Finset.sum_erase_add _ _ (Finset.mem_univ ∅),
    show (∅ : Part).piecewise v Y = Y by simp, add_sub_cancel_right]
  rfl

lemma expansion' {Q : Terms → Terms}
    (h : ∃ m : MultilinearMap ℝ (fun _ : Fin 4 => CFld) Terms, Q = m)
    (Y v : Terms) :
    Q (Y + v) = Q Y + (∑ s ∈ someChanges, Q (mix s Y v)) + Q v := by
  rw [← sub_add_cancel (Q (Y + v)) (Q Y), expansion h,
    ← Finset.sum_erase_add _ _ (show Finset.univ ∈ changes from
      Finset.mem_erase.mpr ⟨Finset.univ_nonempty.ne_empty, Finset.mem_univ _⟩),
    show mix Finset.univ Y v = v by simp [mix]]
  rw [add_comm _ (Q Y), ← add_assoc]
  rfl

section
variable [Clock] (s : Part)

lemma mix_ball {Y v : Hy Terms} (h : SignalBall 0 Y) (hv : SignalBall 0 v) :
    SignalBall 0 (mix s Y v) := by
  intro j
  by_cases e : j ∈ s
  · simpa [mix, e] using hv j
  · simpa [mix, e] using h j

lemma mix_path [Scale] {c : Hy ℝ} {Y v : Hy (ℝ → Terms)}
    (h : SignalPath c Y) (hv : SignalPath c v) :
    SignalPath c (fun t => mix s (Y t) (v t)) := by
  intro j
  by_cases e : j ∈ s
  · simpa [mix, e] using hv j
  · simpa [mix, e] using h j

end

variable [Device] [Ribbons]

lemma mix_grant [Scale] {s : Part} (hs : s ∈ changes) {Y v : Hy Terms} {d : Hy ℝ}
    (h : SignalBall 0 Y) (hv : SignalBall d v) (sd : Std YY d)
    (nn : Ev (0 ≤ d)) (g : Hy Gate) (i : Hy ℤ) :
    Grant d (mix s Y v) g i := by
  obtain ⟨k, hk⟩ := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hs).1
  refine Grant.mk (fun j => if j = k then d else 0)
    (fun j => sd.map (fun z => if j = k then z else 0)) (.of_forall (by simp)) ?_
  intro j x hx _
  by_cases e : j = k
  · subst j; simpa [mix, hk] using ((hv k).typed hx).val
  · simpa [e] using ((mix_ball s h (lower hv nn) j).typed hx).val

/-! ## Splitting the unknown -/

variable [Built] [Schedule] [Annual] [Drum] [Cabinet] [RunsModel]
variable [Servo] [LiveGate] [Signals]

abbrev Pair := Arr × Terms
abbrev Forcing := Fld × Fld

@[upar_def] def chest : Hy ℝ := 1.95 * A
@[upar_def] def cash : Hy ℝ := 1.96 * A
@[upar_def] def reserve : Hy ℝ := 1.94 * A

def good (r : Hy Forcing) := Force A r.1 ∧ Ch 1 (10 * (S : ℝ)) r.2

def ball (p : Hy ℝ) (x : Hy Pair) :=
  ArrBall (p + chest) x.1 ∧ SignalBall (p + cash) x.2
def path [Scale] (c : Hy ℝ) (x : Hy (ℝ → Pair)) :=
  ArrPath c (fun t => (x t).1) ∧ SignalPath c (fun t => (x t).2)

def model : Hy (Forcing → Pair → Arr) := fun r x => RunsModel.solve (softN r.1) x.1
def field : Hy (Forcing → Pair → Terms) := fun r x => lift (model r x) + x.2

def advance : Hy (Forcing → Pair → Arr) := fun r x => update (softN r.1) (model r x)

def recover : Hy (Fld → Arr → Terms → Arr) :=
  fun n f v => ∑ s ∈ someChanges, reenter (qSched n .logic (mix s (lift f) v))

def step : Hy (Forcing → Pair → Pair) :=
  fun r x =>
    let d := recover (softN r.1) (model r x) x.2
    (d, live r.1 r.2 (field r x) - (lift (advance r x) + lift d))

/- The following is all one proof; carry the full ambient configuration
in these internal lemmas. -/

section
set_option linter.unusedSectionVars false

variable [Program] [Bench] [Stock] [Colors] [WriterMap] [Quartic] [Pass.Ink]
variable [Pilot] [Shapes]
variable [DeviceOK] [BuiltOK] [WireOK] [AnnualOK] [ScheduleOK]
variable [BoxChartAPI] [FocusTheory] [NarrowAPI] [RibbonsOK] [StampOK]
variable [CabinetOK] [SpecTheory] [ScanAPI] [RuntimeAPI] [RunsModelOK]
variable [LiftAPI] [MapAPI] [RouteAPI] [Intertwine] [Soft] [LiveOK]

lemma pair_sound : Sound ball path :=
  (arr_sound.offset (e := chest) (by upar)).prod (sound.offset (e := cash) (by upar))

variable {r : Hy Forcing} {x : Hy Pair}

lemma valid (h : good r) : ValidN (softN r.1) := (Soft.law h.1).valid

lemma small (hx : ball 0 x) : ArrBall ι x.1 := hx.1.mono (by upar)

lemma ready (h : good r) (hx : ball 0 x) : ArrBall 0 (model r x) :=
  RunsModelOK.ball (valid h) (small hx)

lemma advanced (h : good r) (hx : ball 0 x) : ArrBall 0 (advance r x) :=
  update_ok (valid h) (ready h hx)

lemma baseline (h : good r) : ArrBall 0 (model r 0) :=
  RunsModelOK.ball (valid h) ArrBall.zero

lemma base (h : good r) : SignalBall 0 (lift (model r 0)) :=
  LiftAPI.lift_ball (.const _) (baseline h)

lemma field_ball (h : good r) (hx : ball 0 x) : SignalBall 0 (field r x) :=
  sound.add (.const _) (LiftAPI.lift_ball (.const _) (ready h hx))
    (lower hx.2 (by upar))

/-! ## Clearance -/

lemma change_model (h : good r) (hx : ball 0 x) :
    ArrBall reserve (model r x - model r 0) := by
  have z := arr_sound.schwarz arr_sound (RunsModel.solve (softN r.1))
    (by upar) (.const _) (fun d hd => RunsModelOK.ball (valid h) hd)
    (fun c hc _ bz pz => RunsModelOK.path hc (fun _ _ => valid h)
      ((Ch.sound (by upar)).const hc (by upar) (valid h).1) bz pz)
    (d := reserve) (by upar) (small hx) ArrBall.zero (by
      simp only [sub_zero]
      exact hx.1.mono (by upar))
  simp only [zero_add] at z
  exact z

lemma change_field (h : good r) (hx : ball 0 x) :
    SignalBall reserve (field r x - lift (model r 0)) :=
  sound.b_congr (sound.add (by upar)
    (LiftAPI.lift_ball (by upar) (change_model h hx))
    (lower hx.2 (by upar)))
    (.of_forall (by intro; simp only [field, map_sub]; abel))

lemma off (h : good r) (hx : ball 0 x) (s : Shelf) :
    Receipt s (3*reserve-mapFee)
      (qOut (softN r.1) s (field r x) - qSched (softN r.1) s (field r x)) := by
  refine MapAPI.off s (valid h) (.const _) (field_ball h hx) (by upar) ?_
  intro _ g i stamp muted
  refine Grant.mk (fun j => if j = 0 then 0 else reserve)
    (fun j => (show Std YY reserve from by upar).map _) (.of_forall ?_) ?_
  · intro _
    simp [Fin.sum_univ_four]
    exact le_of_eq (by ring)
  have mem : Ev (g ∈ layout.emitters) := by
    filter_upwards [stamp.shelf, stamp.mem] with _ e m
    exact layout.mem_emitters.mpr ⟨m, fun z => by rw [Gate.shelf, ite_eq_left z] at e; contradiction⟩
  intro j y hy m
  by_cases e : j = 0
  · simpa [e] using ((field_ball h hx j).typed hy).val
  simp only [ite_eq_right e]
  have := stamp.ok.fact
  have b := RunsModelOK.clearance (valid h) stamp.alive mem muted (.of_forall e)
  have t : ‖lift (model r 0) j y‖ ≲[sub] hh^reserve :=
    lift_slot (.const _) (baseline h) stamp m.zero (by upar) (b.mono (by upar))
  have d : ‖field r x j y - lift (model r 0) j y‖ ≲[sub] hh^reserve :=
    ((change_field h hx j).typed hy).val
  exact Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _))
    (.of_forall (norm_le_norm_sub_add _ _))) (d.add t)

/-! ## Re-entry terms -/

section
variable {n : Hy Fld} {f : Hy Arr} {v : Hy Terms}

lemma mix_extract (hn : ValidN n) (hf : ArrBall 0 f) (hv : SignalBall cash v)
    {s : Part} (hs : s ∈ someChanges) :
    let Y : Hy Terms := qSched n .logic (mix s (lift f) v)
    ArrBall (1.957 * (A : ℝ)) (reenter Y) ∧ SignalBall (2 * (A : ℝ)) (Y - lift (reenter Y)) := by
  obtain ⟨ne, nz⟩ := Finset.mem_erase.mp hs
  obtain ⟨k, hk⟩ := not_forall.mp (mt Finset.eq_univ_of_forall ne)
  have u := LiftAPI.lift_ball (.const _) hf
  refine extract hn (mix_ball _ u (lower hv (by upar))) ?_
  intro _ g i stamp
  refine ⟨mix_grant nz u hv (by upar) (by upar) g i, k, ?_⟩
  simpa [mix, hk] using LiftAPI.lit (.const _) hf stamp.toStamp k

lemma recover_ball (hn : ValidN n) (hf : ArrBall 0 f) (hv : SignalBall cash v) :
    ArrBall (1.957*(A : ℝ)) (recover n f v) :=
  ball_sum arr_sound (by upar) (fun _ hs => (mix_extract hn hf hv hs).1)

lemma scheduled (hn : ValidN n) (hf : ArrBall 0 f) (hv : SignalBall cash v) :
    SignalBall (1.97*(A : ℝ))
      (qSched n .logic (lift f + v) - (lift (update n f) + lift (recover n f v))) := by
  have base : SignalBall (1.97*(A : ℝ)) (qSched n .logic (lift f) - lift (update n f)) := by
    refine logic_error
      (MapAPI.sched_ball _ hn (.const _) (LiftAPI.lift_ball (.const _) hf)) (by upar)
      (update_ok hn hf) (.const _) (by upar) ?_
    intro _ g i stamp j x m
    have e := Intertwine.agree hn hf stamp m j (b := 0) (.inl (.of_forall rfl))
    simp only [add_zero] at e
    exact e
  let Y : Hy (Part → Terms) := fun s => qSched n .logic (mix s (lift f) v)
  have mid := ball_sum (F := fun s => Y s - lift (reenter (Y s))) sound (by upar)
    (fun s hs => (mix_extract hn hf hv hs).2)
  have last := (MapAPI.sched_ball .logic hn (by upar) hv).ball
  refine sound.b_congr (sound.add (by upar) (sound.add (by upar) base
    (lower mid (by upar))) (lower last (by upar))) ?_
  filter_upwards [MapAPI.sched_linear] with _ ht
  dsimp only [recover, Y]
  rw [expansion' (ht n _), map_sum, Finset.sum_sub_distrib]
  abel

end

lemma pocket (hx : ball 0 x) : SignalBall cash x.2 :=
  lower hx.2 (.of_forall (le_of_eq (zero_add _).symm))

lemma improves (h : good r) (hx : ball 0 x) : ball 1 (step r x) := by
  have hv := pocket hx
  exact ⟨(recover_ball (valid h) (ready h hx) hv).mono (by upar),
    sound.trans (by upar)
      (lower (LiveOK.error h.1 h.2 (field_ball h hx)) (by upar))
      (sound.trans (by upar) (lower (off h hx .logic).ball (by upar))
        (lower (scheduled (valid h) (ready h hx) hv) (by upar)))⟩

section
variable [Scale] {c : Hy ℝ}

lemma recover_path {n : Hy (ℝ → Fld)} {f : Hy (ℝ → Arr)} {v : Hy (ℝ → Terms)}
    (hc : Alive c)
    (hn : ∀ t : Hy ℝ, Lim t → ValidN (n t)) (pn : ChPath c n)
    (hf : ∀ t : Hy ℝ, Lim t → ArrBall 0 (f t)) (pf : ArrPath c f)
    (hv : ∀ t : Hy ℝ, Lim t → SignalBall cash (v t)) (pv : SignalPath c v) :
    ArrPath c (fun t => recover (n t) (f t) (v t)) := by
  unfold recover
  refine path_sum arr_sound hc (fun s _ => ?_)
  have b t ht := mix_ball s (LiftAPI.lift_ball (.const _) (hf t ht))
    (lower (hv t ht) (by upar))
  exact reenter_path (by upar)
    (fun t ht => (MapAPI.sched_ball _ (hn t ht) (.const _) (b t ht)).ball)
    (MapAPI.sched_path _ hc (.const _) (fun t ht => ⟨hn t ht, b t ht⟩)
      pn (mix_path s (lift_path (.const _) hf pf) pv))

lemma step_path {R : Hy (ℝ → Forcing)} {X : Hy (ℝ → Pair)} (hc : Alive c)
    (h : ∀ t : Hy ℝ, Lim t → good (R t))
    (p : ChPath c (fun t => (R t).1)) (q : ChPath c (fun t => (R t).2))
    (hx : ∀ t : Hy ℝ, Lim t → ball 0 (X t)) (px : path c X) :
    SignalPath c (fun t => field (R t) (X t)) ∧ path c (fun t => step (R t) (X t)) := by
  have hn t ht := valid (h t ht)
  have pn := (Soft.path hc (fun t ht => (h t ht).1) p).1
  have hf t ht := ready (h t ht) (hx t ht)
  have pf : ArrPath c (fun t => model (R t) (X t)) :=
    RunsModelOK.path hc hn pn (fun t ht => small (hx t ht)) px.1
  have pa := lift_path (.const _) (fun t ht => advanced (h t ht) (hx t ht))
    (update_path hc hn pn hf pf)
  have hv t ht := pocket (hx t ht)
  have pr := recover_path hc hn pn hf pf hv px.2
  have pr' := lift_path (by upar)
    (fun t ht => recover_ball (hn t ht) (hf t ht) (hv t ht)) pr
  have pw : SignalPath c (fun t => field (R t) (X t)) :=
    sound.path_add hc (lift_path (.const _) hf pf) px.2
  exact ⟨pw, pr, sound.path_sub hc (LiveOK.path hc
    (fun t ht => ⟨(h t ht).1, (h t ht).2, field_ball (h t ht) (hx t ht)⟩) p q pw)
    (sound.path_add hc pa pr')⟩

end

/-! ## Writing precision -/

lemma sched_diff [Scale] {n : Hy Fld} {u v : Hy Terms}
    (hn : ValidN n) (hu : SignalBall 0 u) (hv : SignalBall reserve (v-u))
    {g : Hy Gate} {i : Hy ℤ} (stamp : StampOn .write g i) {y : Hy (V 4)}
    (m : Mic σ0 (mark g i) y) (j : Fin 4) {b : Hy ℝ}
    (env : EnvTag j ((inFace g i j).phase y) b) :
    ‖qSched n .write v j y - qSched n .write u j y‖ ≲[sub] hh ^ (reserve-mapFee+b) := by
  have e : Ev (qSched n .write v j y - qSched n .write u j y =
      ∑ s ∈ changes, qSched n .write (mix s u (v-u)) j y) := by
    filter_upwards [MapAPI.sched_linear] with _ l
    have z := expansion (l n .write) u (v-u)
    rw [add_sub_cancel] at z
    simpa only [Pi.sub_apply, Finset.sum_apply] using congrFun (congrFun z j) y
  refine Budget.Bound.trans (.of_ev_eq (e.mono fun e => congrArg _ e))
    (.norm_sum_of_card (.const _) fun s hs => ?_)
  obtain ⟨t, et⟩ := Extraction.fixed s
  have ht : t ∈ changes :=
    ((et.mp (hs.mono fun h e => e ▸ h) : Ev (t ∈ changes)).exists).choose_spec
  refine Budget.Bound.trans (.of_ev_eq ?_) ((MapAPI.sched .write hn (.const _)
    (mix_ball t hu (lower hv (by upar))) (by upar)
    (fun g i _ _ => mix_grant ht hu hv (by upar) (by upar) g i)).env j rfl stamp m.zero env)
  filter_upwards [et] with _ e
  rw [e]

lemma write [Scale] (h : good r) (hx : ball 0 x)
    {g : Hy Gate} {i : Hy ℤ} (stamp : StampOn .write g i) {y : Hy (V 4)}
    (m : Mic σ0 (mark g i) y) (j : Fin 4) {b : Hy ℝ}
    (env : EnvTag j ((inFace g i j).phase y) b) :
    ‖qOut (softN r.1) .write (field r x) j y - mid g i (softN r.1) j y‖
      ≲[sub] hh ^ (1.92 * (A : ℝ) + b) := by
  have u := (off h hx .write).env j rfl stamp m.zero env
  simp only [Pi.sub_apply] at u
  have d := sched_diff (valid h) (base h) (change_field h hx) stamp m j env
  have a := Intertwine.agree (valid h) (baseline h) stamp m j (.inr ⟨rfl, env⟩)
  exact charge_add (u.trans (stamp.ok.rpow_le (by upar))) (charge_add
    (d.trans (stamp.ok.rpow_le (by upar)))
    (a.trans (stamp.ok.rpow_le (by upar))))

/-! ## Solving -/

lemma feedback (h : good r) (hx : ball 0 x)
    {p : Hy ℝ} (sp : Std YY p) (fixed : ball p (step r x - x)) :
    SignalBall p (live r.1 r.2 (field r x) - field r x) := by
  have yd : ArrBall p ((step r x).1 - x.1) := fixed.1.mono (by upar)
  have yn : ArrBall p (model r x - (x.1 + advance r x)) :=
    RunsModelOK.fixed (valid h) (small hx) p sp
  have e : SignalBall p
      (live r.1 r.2 (field r x) - (lift (advance r x) + lift (step r x).1) - x.2) :=
    lower fixed.2 (by upar)
  refine sound.b_congr (sound.add sp e (LiftAPI.lift_ball sp (yd.sub yn))) (.of_forall ?_)
  intro _
  conv_rhs => arg 2; change lift (model r x) + x.2
  simp only [map_sub, map_add]
  abel

lemma solved : ∃ e : Hy (Fld → Fld → Terms), TransferOK e := by
  have map (r : Hy Forcing) (h : good r) (x : Hy Pair) (hx : ball 0 x) : ball 0 (step r x) :=
    pair_sound.mono (.const _) (.const _) (by upar) (improves h hx)
  obtain ⟨sol, ball_, fixed, path_⟩ := pair_sound.solve good step 1 (.const _) (.const 1)
    (by upar) map (by
      intro r h _ c hc _ hx px
      exact (step_path hc (R := fun _ => r) (fun _ _ => h)
        ((Ch.sound (by upar)).const hc (by upar) h.1.1)
        ((Ch.sound (by upar)).const hc (by upar) h.2) hx px).2)
    (by
      intro r h x hx
      simp only [Function.iterate_one, zero_add]
      exact pair_sound.sub (.const _) (improves h hx) (improves h (pair_sound.zero (.const _))))
  refine ⟨fun R f => field (R, f) (sol (R, f)), ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩
  · intro R f hr hf
    have h : good (R, f) := ⟨hr, hf⟩
    exact field_ball h (ball_ _ h)
  · intro R f hr hf d sd
    have h : good (R, f) := ⟨hr, hf⟩
    exact feedback h (ball_ _ h) sd (fixed _ h d sd)
  · intro _ c R f hc h p q
    let r : Hy (ℝ → Forcing) := fun t => (R t, f t)
    have h' : ∀ t : Hy ℝ, Lim t → good (r t) := h
    have z := path_ c hc r h' (fun _ b bz => (step_path hc h' p q b bz).2)
    exact (step_path hc h' p q (fun t ht => ball_ _ (h' t ht)) z).1
  · intro _ R f hr hf _ _ stamp _ m j _ env
    have h : good (R, f) := ⟨hr, hf⟩
    exact write h (ball_ _ h) stamp m j env

set_option linter.unusedSectionVars true in
public theorem makeTransfer : Transfer where
  mid_zero := mid_off
  settle := solved

end

end TransferProof
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Spec.TransferProof.makeTransfer

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec
