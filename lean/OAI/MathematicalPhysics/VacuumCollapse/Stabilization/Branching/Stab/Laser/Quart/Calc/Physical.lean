module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Quart.Calc.Time
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Quart.Calc.Volume
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Quart.Calc

/-!
# Physical matching and quartic response

Completes the calculation ([V, K5/K6]) in the conventions of `API`, up to
the design problem. In particular the physically read intensity gain
has weak form given exactly by `form4`.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Quart SmoothBranching.Stab.Laser.Quart.Calc

open Filter MeasureTheory Branching.EAlg SmoothBranching.EAlg SmoothBranching.EAlg.Palatini Branching.Stab.Laser.Quart.Calc.Sm SmoothBranching.Stab.Laser.Quart.Calc.Sm
open SmoothBranching.Stab.Laser.Quart.Calc.Channel hiding volume
open scoped SmoothBranching.FastInstances Real Topology ContDiff

attribute [local irreducible] Sm.toFun md

/-! ## Plane normalization and radiation -/

def coeff : ℂ := Complex.I / (2 * π)

variable {y z : V 3 → ℝ}

def farPhase (x : V 3) : ℂ := branch x * radOsc (branch x) x

lemma rad_label (x : V 3) (hx : x ≠ 0) : rad (label x) = 1 := by
  by_cases h : 0 ≤ x 2 <;> simp [label, branch, h, rad_dir hx]

lemma dir_ge {x : V 3} (h : 0 ≤ x 2) : 0 ≤ dir x 2 :=
  mul_nonneg (inv_nonneg_of_nonneg (rad_nonneg _)) h

lemma dir_le {x : V 3} (h : ¬0 ≤ x 2) : dir x 2 ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos (inv_nonneg_of_nonneg (rad_nonneg _)) (not_le.mp h).le

lemma norm_farPhase (x : V 3) : ‖farPhase x‖ = (rad x)⁻¹ := by
  simp only [farPhase, radOsc, norm_mul, norm_div, norm_oscK, Complex.norm_real,
    Real.norm_of_nonneg (rad_nonneg _), one_div]
  unfold branch; split <;> simp

lemma farPhase_sq (x : V 3) :
    star (farPhase x) * farPhase x = (((rad x)⁻¹ ^ 2 : ℝ) : ℂ) := by
  rw [← norm_farPhase, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]

lemma farPhase_decay : Decay (-1) farPhase :=
  Decay.inv_rad.of_le (Eventually.of_forall fun x ↦ by
    rw [norm_farPhase]; exact le_abs_self _)

lemma synth_eq (f : V 3 → ℂ) : synth (roundArea 3) id f = Polar.planeWave 1 f := by
  funext x
  simp [synth, osc, Polar.planeWave, oscK]

structure North {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : V 3 → E) : Prop where
  smooth : RoundSm a
  south {d} : rad d = 1 → d 2 ≤ 0 → a d = 0

namespace North

variable {a : V 3 → ℂ}

lemma mul (ha : North a) {b : V 3 → ℂ} (hb : RoundSm b) :
    North (fun d ↦ b d * a d) where
  smooth d h := (hb d h).mul (ha.smooth d h)
  south h he := by rw [ha.south h he, mul_zero]

variable [Polar.Radiation]

lemma error (ha : North a) {w : Wave}
    (hw : Made (roundArea 3) id w (fun d ↦ coeff * a d)) :
    Decay (-2) (fun x ↦ w x - farPhase x * a (label x)) := by
  have hx : RoundSm (fun d ↦ coeff * a d) := fun d h ↦ contDiffAt_const.mul (ha.smooth d h)
  have h := Polar.Radiation.planeWave_rad one_ne_zero hx
  have e : ∀ d, (-2 * π * Complex.I / ((1:ℤ):ℂ)) * (coeff * a d) = a d := by
    intro d
    simp only [coeff, Int.cast_one, div_one]
    field_simp
    simp
  simp only [e, neg_neg] at h
  have hd : Decay (-2) (fun x : V 3 ↦ (rad x ^ 2)⁻¹) := by
    refine (Decay.rpow (-2)).eq fun x ↦ ?_
    rw [Real.rpow_neg (rad_nonneg _), Real.rpow_two]
  refine (hd.of_big h).congr ?_
  filter_upwards [isCompact_singleton (x := (0 : V 3)) |>.compl_mem_cocompact] with x hx
  rw [hw.eq, synth_eq, Polar.radWave]
  congr 1
  have du := rad_dir (show x ≠ 0 from hx)
  by_cases he : 0 ≤ x 2
  · rw [ha.south (by simpa) (neg_nonpos.mpr (dir_ge he))]
    simp [farPhase,label,branch,he,radOsc]; ring
  · rw [ha.south du (dir_le he)]
    simp [farPhase, label, branch, he, radOsc]; ring

lemma decay (ha : North a) {w : Wave}
    (hw : Made (roundArea 3) id w (fun d ↦ coeff * a d)) : Decay (-1) w := by
  have hx := farPhase_decay.mul (ha.smooth.decay rad_label)
  rw [add_zero] at hx
  exact (((ha.error hw).mono (by norm_num)).add hx).eq (fun x ↦ sub_add_cancel ..)

lemma read (ha : North a) (hy : RoundSm y) {w : DW}
    (hw : Plane y w (fun d ↦ coeff * a d)) :
    (incident (y ∘ label) 1).rel w (fun x ↦ farPhase x * a (label x)) := by
  have hn := ha.mul (b := phase ∘ y) (fun d h ↦ contDiffAt_const.mul
    (Complex.ofRealCLM.contDiff.contDiffAt.comp d (hy d h)))
  have hm : Made (roundArea 3) id (part true w) (fun d ↦ coeff * (phase (y d) * a d)) :=
    hw.var.congr (ae_of_all _ (fun d ↦ mul_left_comm ..))
  refine ⟨⟨?_, ?_⟩, ha.error hw.base⟩
  · rintro (_|_)
    · exact ha.decay hw.base
    · exact hn.decay hm
  · have e := (hy.decay rad_label).complex.const_smul Complex.I |>.mul (ha.error hw.base)
    rw [zero_add] at e
    refine (((hn.error hm).sub e).mono (by norm_num)).eq fun x ↦ ?_
    simp only [Function.comp_apply, phase, shift_def, ev_def, Int.cast_one, smul_eq_mul]
    ring

lemma read_dx (ha : North a) (hy : RoundSm y) {w : DW}
    (hw : Plane y w (fun d ↦ coeff * a d)) (i : Fin 3) :
    (incident (y ∘ label) 1).rel (dx i w)
      (fun x ↦ farPhase x * (-(Complex.I * label x i) * a (label x))) := by
  have hn := ha.mul (b := fun d ↦ -(Complex.I * d i)) (fun d _ ↦ (contDiffAt_const.mul
    (Complex.ofRealCLM.contDiff.contDiffAt.comp d (show ContDiffAt ℝ ∞ (fun v ↦ v i) d by fun_prop))).neg)
  rw [← kd_succ 1]
  apply hn.read hy
  refine (MadeVar.kd bnd_id_round hw 1 i.succ).congr (ae_of_all _ fun d ↦ ?_)
  dsimp only; rw [mul_left_comm _ coeff]
  simp [iq, qvec]

lemma covJet (ha : North a) (hy : RoundSm y) {w : DW}
    (hw : Plane y w (fun d ↦ coeff * a d)) : CovJet (y ∘ label) 1 (-1) w :=
  ⟨(ha.read hy hw).1, fun i ↦ (ha.read_dx hy hw i).1⟩

end North

lemma North.coord {A : ProfileFn} (ha : North A) (i) : North (fun d ↦ A d i) where
  smooth := ha.smooth.coord i
  south h he := by rw [ha.south h he]; rfl

/-! ## Column one -/

variable {F : Frame} {A L : ProfileFn} {d : V 3}

def adjust (F : Frame) (A : ProfileFn) (d : V 3) := coeff • send F (A d)

lemma north (h : Profile F A) : North A :=
  ⟨h.smooth, fun {_} hd he ↦ h.cap _ hd (he.trans_lt (by norm_num))⟩

lemma north_send (h : Profile F A) : North (fun d ↦ send F (A d)) where
  smooth d hd := ((send F).restrictScalars ℝ).contDiff.contDiffAt.comp d (h.smooth d hd)
  south hd he := by rw [(north h).south hd he, map_zero]

lemma lor_iff (hv : Valid F) (d : V 3) (a : Ten ℂ) :
    lorOK F.1 (cov F d) a ↔ Transverse (qvec 1 d) (send F a) := by
  rw [send_lor hv]
  unfold qvec; rw [Int.cast_one]
  rfl

lemma hel_send (hv : Valid F) (h : Profile F A) : Helical (fun d ↦ send F (A d)) where
  smooth := (north_send h).smooth
  transverse d hd := (lor_iff hv d _).mp (h.circ d hd).1
  null d hd := by rw [send_pair hv]; exact (h.circ d hd).2

lemma helix (hv : Valid F) (h : Profile F A) : Helical (adjust F A) :=
  (hel_send hv h).scale (fun _ _ ↦ contDiffAt_const)

variable {m : ℕ} {U : Probe} {u h : Raw.Stress} {w : Ten DW}

structure Stage (m : ℕ) (F : Frame) (A : ProfileFn) (y : V 3 → ℝ) (U : Probe)
    (u h : Raw.Stress) (w : Ten DW) : Prop extends Matched m F A y U u h w where
  plane : PlaneField y w (fun d ↦ coeff • A d)

lemma stage [CurvatureAPI] [PDE.Ein.Reduction] [Reduced.ReducedAPI]
    (hm : Match m F A y U) (hd : 2 ≤ m) :
    ∃ u h w, Stage m F A y U u h w := by
  have ha : RoundSm (fun d ↦ coeff • A d) :=
    fun d h ↦ (contDiffAt_const (c := coeff)).smul (hm.profile.smooth d h)
  obtain ⟨w,hw⟩ := Plane.exists_field hm.sm_y ha
  have e j i x : part j (w i) x = first A y j x i := by
    have hp : Plane y (w i) (fun d ↦ coeff * A d i) := hw i
    cases j
    · rw [hp.base.eq, synth_eq]; rfl
    · rw [hp.var.eq, synth_eq]
      unfold first
      congr 2
      funext d
      exact mul_left_comm ..
  obtain ⟨u,h,H⟩ := matched hm hd e
  exact ⟨_,_,_,H,hw⟩

namespace Stage

variable (g : Stage m F A y U u h w)
include g

lemma beam : PlaneField y (lin (push F) w) (adjust F A) := by
  unfold adjust
  simpa only [ send_eq, lin_smul] using g.plane.lin (push F)

lemma helic : Helical (adjust F A) := helix g.hm.valid g.hm.profile

lemma transverse : hdiv (kd 1) (lin (push F) w) = 0 :=
  Plane.hdiv g.beam g.helic.transverse

lemma spec : Spectra m h (lin (push F) w) := g.spectra g.transverse

variable [Polar.Radiation]

lemma jet (i) : CovJet (y ∘ label) 1 (-1) (w i) :=
  ((north g.hm.profile).coord i).covJet g.hm.sm_y (g.plane i)

lemma jet' (i) : CovJet (y ∘ label) 1 (-1) (lin (push F) w i) :=
  ((north_send g.hm.profile).coord i).covJet g.hm.sm_y (g.beam i)

end Stage

/-! ## Column two; absence of radiation -/

def cj (y : V 3 → ℝ) (k : ℤ) (a : ℝ) : Submodule ℝ DW where
  carrier := {f | CovJet y k a f}
  zero_mem' := CovJet.zero
  add_mem' := CovJet.add
  smul_mem' r _ h := CovJet.smul h r

variable {k : ℤ}

namespace Stage

variable (g : Stage m F A y U u h w)
include g

lemma sent (n : ℕ) (k : ℤ) (j : Bool) (i) (x : V 3) :
    part j (lin (push F) (field u n k) i) x = send F (mode U j n k x) i := by
  rw [send_eq, ← ev_def, map_lin]
  simp only [Function.comp_def, ev_def, g.mode_eq]

variable [Polar.Radiation]

lemma err2 (hk : 0 ≤ k) (i) :
    CovJet (y ∘ label) k (-2) (field h 2 k i - lin (push F) (field u 2 k) i) := by
  refine g.rem2 hk (cj _ _ _) (fun p q ↦ ?_) i
  change CovJet _ _ _ _
  split
  · subst k
    exact (((g.jet p).mul (g.jet q).star).add ((g.jet p).star.mul (g.jet q))).mono (by norm_num)
  split
  · subst k
    exact ((g.jet p).mul (g.jet q)).mono (by norm_num)
  · exact .zero

omit [Polar.Radiation] in
lemma driven (hk : 0 < k) (j : Bool) (i) :
    ∃ v b, same.Joint v b ∧ box (md k) (part j (field h 2 k i) - v) = 0 ∧ (k ≠ 2 → v = 0) := by
  by_cases he : k = 2
  · subst k
    obtain ⟨v,b,hv,e⟩ := particular g.beam g.helic g.hm.sm_y (g.spec.two same) i j
    exact ⟨_,_,hv,e,fun h ↦ (h rfl).elim⟩
  · have e := g.spec.other hk he
    rw [P, neg_eq_zero, smul_eq_zero_iff_right (by norm_num)] at e
    replace e := congrArg flipTen e
    rw [flipTen_flipTen, flipTen, lin_zero] at e
    refine ⟨0,0,Made.zero, ?_, fun _ ↦ rfl⟩
    rw [sub_zero, ← part_box_kd]
    simpa using congrArg (part j) (congrFun e i)

end Stage

lemma outgoing [Polar.Radiation] (hk : k ≠ 0) {w : Wave} {b : V 3 → ℂ}
    (hw : box (md k) w = 0) (hb : ContinuousOn b {d | rad d = 1})
    (e : V 3 → ℂ) (he : MemLp e 2)
    (hr : Decay (-2) (fun x ↦ w x - radOsc (-k) x * b (dir x) - e x)) :
    (∀ d, rad d = 1 → b d = 0) ∧ w = 0 := by
  suffices (∀ d, rad d = 1 → b d = 0) ∧ ∀ x, w x = 0 from
    ⟨this.1, Sm.ext fun x ↦ by rw [this.2, Sm.zero_apply]⟩
  refine Polar.Radiation.outgoing_zero hk w.smooth
    (fun x ↦ by rw [← box_helm, hw, Sm.zero_apply]) hb he ?_
  have hd : Decay 1 (fun x : V 3 ↦ rad x) := by simpa using Decay.rpow 1
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.tendsto_nhds.mp ((hd.smul hr).tends (by norm_num)) c hc,
    rad_far.eventually (eventually_gt_atTop 0)] with x hx hx0
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (rad_nonneg _), mul_comm] at hx
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (rad_nonneg _)), ← div_eq_mul_inv,
    le_div_iff₀ hx0, mul_div_right_comm, ← radOsc]
  exact hx.le

namespace Stage

variable [Polar.Radiation] (g : Stage m F A y U u h w)
include g

lemma no_outgoing (hk : 0 < k) (j : Bool) {W : ProfileFn}
    (hc : ContinuousOn W {d | rad d = 1})
    (hw : Decay (-2) (fun x ↦ mode U j 2 k x - radOsc (-k) x • W (dir x))) (i) :
    (∀ d, rad d = 1 → send F (W d) i = 0) ∧
    (∃ b, same.Joint (part j (field h 2 k i)) b) ∧
    (k ≠ 2 → part j (field h 2 k i) = 0) := by
  have hb : ContinuousOn (fun d ↦ send F (W d) i) {d | rad d = 1} :=
    (continuous_apply i).comp_continuousOn ((send F).continuous.comp_continuousOn hc)
  obtain ⟨v,b,hv,e,hz⟩ := g.driven hk j i
  have hv' := (joint_l2 hv).neg
  have hn := outgoing hk.ne' e hb _ hv' <| by
    refine (((g.err2 hk.le i).val.far j).add
      ((hw.clm ((send F).restrictScalars ℝ)).coord i)).eq fun x ↦ ?_
    simp only [ev_def, map_sub, Sm.sub_apply, g.sent, ContinuousLinearMap.coe_restrictScalars', map_smul,
      Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    abel
  refine ⟨hn.1, ?_⟩
  rw [sub_eq_zero.mp hn.2]
  exact ⟨⟨_,hv⟩, hz⟩

end Stage

theorem vanish [CurvatureAPI] [PDE.Ein.Reduction] [Reduced.ReducedAPI] [Polar.Radiation]
    (hm : Match 2 F A y U) (j : Bool) (hk : 0 < k) {W : ProfileFn}
    (hc : ContinuousOn W {d | rad d = 1})
    (hw : Decay (-2) (fun x ↦ mode U j 2 k x - radOsc (-k) x • W (dir x))) :
    (∀ d, rad d = 1 → W d = 0) ∧ (k ≠ 2 → mode U j 2 k = 0) := by
  obtain ⟨u,h,w,g⟩ := stage hm le_rfl
  have e := g.no_outgoing hk j hc hw
  constructor
  · intro d hd
    apply send_inj hm.valid; rw [map_zero]
    exact funext fun i ↦ (e i).1 d hd
  · intro he
    funext x
    apply send_inj hm.valid; rw [Pi.zero_apply, map_zero]
    funext i
    rw [← g.sent, ← g.rem2_zero hk he, (e i).2.2 he, Sm.zero_apply]; rfl

/-! ## Full column two -/

def layer (y : V 3 → ℝ) (k : ℤ) : Submodule ℝ DW where
  carrier := {p | Cov y k 0 p ∧ ∀ i, Far (-1) (dx i p)}
  zero_mem' := ⟨.zero, fun _ ↦ by rw [map_zero]; exact .zero⟩
  add_mem' := fun h h' ↦ ⟨h.1.add h'.1, fun i ↦ by rw [map_add]; exact (h.2 i).add (h'.2 i)⟩
  smul_mem' := fun c _ h ↦ ⟨h.1.smul c, fun i ↦ by rw [map_smul]; exact (h.2 i).smul c⟩

lemma layer_cov {p : DW} (hy : Decay 0 y) (hp : p ∈ layer y k) : CovJet y k 0 p :=
  ⟨hp.1, fun i ↦ (hp.2 i).cov hy (by norm_num)⟩

lemma ev_dx {p : Ten DW} {j : Bool} {r : V 3 → Ten ℂ}
    (he : ∀ l x, ev j x (p l) = r x l) (l) (i : Fin 3) (x : V 3) :
    ev j x (dx i (p l)) = pd i r x l := by
  have h : r = fun x l ↦ part j (p l) x := funext fun x ↦ funext fun l ↦ (he l x).symm
  rw [h, pd, fderiv_pi, ev_def, part_dx]
  · rw [diffOp_apply]; rfl
  · exact fun _ ↦ (smooth _).differentiable (by simp) x

namespace Stage

variable (g : Stage m F A y U u h w) (h2 : FarTwo U)
include g

lemma bounded : Decay 0 (y ∘ label) := g.hm.sm_y.decay rad_label

include h2

lemma u_layer (s : Channel) (l) : field u 2 s.k l ∈ layer (y ∘ label) s.k := by
  constructor
  · cases s
    case mixed =>
      have hm j : Decay (if j = true then -1 else 0) (fun x ↦ ev j x (field u 2 0 l)) :=
        ((h2.mean j).coord l).eq (fun x ↦ (g.mode_eq ..).symm)
      refine ⟨fun j ↦ (hm j).mono (by split <;> norm_num), ?_⟩
      simpa only [show mixed.k = 0 by rfl, shift_zero, zero_sub, ite_true] using hm true
    case same =>
      have hf : Far (-2) (field u 2 2 l) :=
        fun j ↦ ((h2.two j).coord l).eq (fun x ↦ (g.mode_eq ..).symm)
      exact hf.cov g.bounded (by norm_num)
  · intro i j
    have hd : Decay (-1) (pd i (mode U j 2 s.k)) := by
      cases s
      case mixed => exact (h2.mean_pd j i).mono (by split <;> norm_num)
      case same => exact h2.two_pd j i
    exact (hd.coord l).eq fun x ↦ (ev_dx (j := j) (p := field u 2 s.k) (g.mode_eq 2 s.k j) l i x).symm

variable [Polar.Radiation]

lemma h_layer (s : Channel) (l) : field h 2 s.k l ∈ layer (y ∘ label) s.k := by
  have e := g.err2 (k := s.k) (by cases s <;> decide) l
  rw [← sub_add_cancel (field h 2 s.k l) (lin (push F) (field u 2 s.k) l)]
  exact Submodule.add_mem _
    ⟨e.val.mono (by norm_num), fun i ↦ (e.grad i).far.mono (by norm_num)⟩
    (lin_mem _ (g.u_layer h2 s) _ _)

lemma two (s : Channel) : Two (y ∘ label) s (lin (push F) w) (field h 2 s.k) where
  eqn := g.spec.two s
  cov i := layer_cov g.bounded (g.h_layer h2 s i)
  grad i := (g.h_layer h2 s i).2
  real := by rintro rfl; exact g.spec.real_mean

lemma joint (j : Bool) (i) : ∃ b, same.Joint (part j (field h 2 2 i)) b :=
  (g.no_outgoing (k := 2) (by decide) j (W := 0) continuousOn_const
    (by simpa using h2.two j) i).2.1

lemma div0 : hdiv (kd 0) (field h 2 0) = 0 := by
  funext l
  apply var_ext
  intro j
  rw [Pi.zero_apply, map_zero]
  refine lap_unique ?_ ?_ (by rw [← part_box_kd, g.spec.wave_two, map_zero, map_zero])
  · change Decay _ (fun x ↦ ev j x _)
    simp only [hdiv, vdiv, map_sum]
    refine Decay.sum (fun i ↦ ?_)
    cases i using Fin.cases with
    | zero =>
      simp only [kd_zero, ev_rest, konst_apply, Int.cast_zero, mul_zero, zero_mul]
      exact Decay.zero
    | succ i => simp only [kd_succ]; exact (g.two h2 mixed).grad (ix i.succ l) i j
  · change MemLp (fun x ↦ (0 : Wave) x) _ _
    simp only [Sm.zero_apply]; exact MemLp.zero

lemma div2 : hdiv (kd 2) (field h 2 2) = 0 := by
  funext l
  apply var_ext
  intro j
  rw [Pi.zero_apply, map_zero]
  refine (outgoing (k := 2) (by decide) (b := fun _ ↦ 0)
    (by rw [← part_box_kd, g.spec.wave_two, map_zero]) continuousOn_const
    (part j (hdiv (kd 2) (field h 2 2) l)).toFun ?_ (by simpa using Decay.zero)).2
  change MemLp (fun x ↦ ev j x _) _ _
  simp only [hdiv, vdiv, map_sum]
  refine memLp_finsetSum _ (fun i _ ↦ ?_)
  simp only [ev_def, part_varDiff]
  obtain ⟨b,hb⟩ := g.joint h2 j (ix i l)
  exact joint_l2 (Made.md same.bnd_freq hb 2 i)

lemma prior : Raw.Prior h 3 := g.spec.prior_full (g.band_h h2) (g.div0 h2) (g.div2 h2)

lemma err3 (i) : CovJet (y ∘ label) 1 (-1) (field h 3 1 i - lin (push F) (field u 3 1) i) := by
  refine g.rem3 (cj _ _ _) (fun i j ↦ ?_) (fun i j k ↦ ?_) _
  · have hz := layer_cov g.bounded (g.u_layer h2 mixed j)
    have ht := layer_cov g.bounded (g.u_layer h2 same j)
    exact (((g.jet i).mul hz).add ((g.jet i).star.mul ht)).mono (by norm_num)
  · exact (((g.jet i).mul (((g.jet j).mul (g.jet k).star).add
      ((g.jet j).star.mul (g.jet k)))).add
      ((g.jet i).star.mul ((g.jet j).mul (g.jet k)))).mono (by norm_num)

end Stage

/-! ## Secular phase, radiation of column three -/

variable {S γ : V 3 → ℝ}

structure Played (F : Frame) (A : ProfileFn) (y : V 3 → ℝ) (U : Probe)
    (u h : Raw.Stress) (w : Ten DW) (L : ProfileFn) (S γ : V 3 → ℝ) : Prop
    extends Stage 3 F A y U u h w where
  full : Full F A y L U
  far : FarThree U A y L S γ

namespace Played
open SmoothBranching.Extensions

variable (g : Played F A y U u h w L S γ)
include g

def iCLM : ℝ →L[ℝ] ℂ := Complex.I • Complex.ofRealCLM

def secular : Wave := make _ (iCLM.contDiff.comp g.far.cd)

lemma sec_eq : g.secular.toFun = fun x ↦ iCLM (S x) := funext fun _ ↦ make_apply ..

lemma sec_app (x) : g.secular x = Complex.I * S x := by rw [g.sec_eq]; rfl

lemma sec_d (i) :
    (diffOp i g.secular).toFun = fun x ↦ iCLM (pd i S x) := by
  funext x
  rw [diffOp_apply, g.sec_eq, pd_clm_comp _ (g.far.cd.differentiable (by simp) x)]

lemma secular_ok : Secular g.secular where
  imag := Sm.ext fun x ↦ by rw [Sm.star_apply, Sm.neg_apply, g.sec_app]; simp
  rate := by rw [g.sec_eq]; exact g.far.order.clm _
  d i := by rw [g.sec_d]; exact (g.far.pd1 i).clm _
  dd i := by
    refine ((g.far.pd2 i i).clm iCLM).eq fun x ↦ ?_
    rw [diffOp_apply, g.sec_d, pd_clm_comp]
    exact (g.far.cd.pd i (show ∞ + 1 ≤ ∞ by simp)).differentiable (by simp) x

def rawRem : Ten DW := field u 3 1 - rest g.secular • w

lemma raw_eq (j : Bool) (i) (x) :
    ev j x (g.rawRem i) = remainder U A y S j x i := by
  rw [rawRem, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, ev_rest, g.sec_app,
    ev_def, g.mode_eq, ev_def, g.first_eq]; rfl

lemma raw_response : (response (y ∘ label) 1).Arr g.rawRem (signal A L γ) := by
  intro i
  refine ⟨fun j ↦ ((g.far.rem j).coord i).eq (fun x ↦ (g.raw_eq ..).symm), ?_⟩
  norm_num [shift_def, g.raw_eq]
  exact g.far.read.coord i

lemma raw_dx (i) :
    (response (y ∘ label) 1).Arr (dx i ∘ g.rawRem)
      (fun x ↦ (-Complex.I * label x i) • signal A L γ x) := by
  intro l
  refine ⟨fun j ↦ ((g.far.rem_pd j i).coord l).eq (fun x ↦ (ev_dx (g.raw_eq j) ..).symm), ?_⟩
  norm_num only [shift_def, Function.comp_apply, ev_dx (g.raw_eq true), ev_dx (g.raw_eq false),
    Int.cast_one, mul_one]
  exact (g.far.read_pd i).coord l

def rem : Ten DW := field h 3 1 - rest g.secular • lin (push F) w

variable [Polar.Radiation]

lemma rem_err (i) : CovJet (y ∘ label) 1 (-1) (g.rem i - lin (push F) g.rawRem i) := by
  unfold rawRem rem
  rw [sub_eq_add_neg (field u _ _) _, lin_add, lin_neg, lin_smul, ← sub_eq_add_neg,
    Pi.sub_apply, Pi.sub_apply, sub_sub_sub_cancel_right]
  exact g.err3 g.full.two i

lemma rem_response :
    (response (y ∘ label) 1).Arr g.rem (fun x ↦ send F (signal A L γ x)) := by
  intro i
  simpa only [sub_add_cancel, zero_add, send_eq] using
    (response _ _).add (g.rem_err i).val.response_zero (g.raw_response.lin (push F) i)

lemma grad_response (i) (l) : (response (y ∘ label) 1).rel
    (kd 1 i (field h 3 1 l) - rest g.secular * kd 1 i (lin (push F) w l))
    (fun x ↦ iq 1 (label x) i * send F (signal A L γ x) l) := by
  cases i using Fin.cases with
  | zero =>
    simp only [kd_zero, mul_left_comm (rest g.secular), ← mul_sub, iq, qvec, Pi.smul_apply,
      tx_zero, smul_eq_mul, Int.cast_one, Complex.ofReal_one, mul_one]
    exact response_scale (g.rem_response l) Complex.I
  | succ i =>
    have h₁ := (response _ _).add ((g.rem_err l).grad i).response_zero
      ((g.raw_dx i).lin (push F) l)
    simp only [zero_add, lin_smul, map_sub, map_lin, sub_add_cancel] at h₁
    have hc : Cov (y ∘ label) 1 (-1) (rest (diffOp i g.secular) * lin (push F) w l) :=
      ((Cov.fromRest (g.secular_ok.d i)).mul (g.jet' l).val).mono (by norm_num)
    have h₂ := (response _ _).add h₁ hc.response_zero
    rw [rem, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, dx_mul, dx_rest,
      add_comm (_ * _) (_ * _), ← sub_sub, sub_add_cancel] at h₂
    simpa [kd_succ, iq, qvec, send_eq] using h₂

lemma div_response (l) : (response (y ∘ label) 1).rel
    (hdiv (kd 1) (field h 3 1) l)
    (fun x ↦ ∑ i, iq 1 (label x) i * send F (signal A L γ x) (ix i l)) := by
  have h' : hdiv (kd 1) (lin (push F) w) l = 0 := congrFun g.transverse l
  rw [← sub_zero (hdiv _ _ _), ← mul_zero (rest g.secular), ← h']
  simp only [hdiv, vdiv, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact (response _ _).sum _ (fun i ↦ g.grad_response ..)

end Played

/-! ## Leading flux algebra -/

lemma signal_eq (hf : Full F A y L U) {x : V 3} (hx : x ≠ 0) (γ : V 3 → ℝ) :
    send F (signal A L γ x) = farPhase x • (-(send F (L (dir x))) +
      phase (γ x) • send F (A (label x))) := by
  by_cases he : 0 ≤ x 2
  · simp [signal, phase, farPhase, label, branch, he]
  · rw [hf.cap _ (rad_dir hx) ((dir_le he).trans_lt (by norm_num))]
    simp [signal, phase, farPhase, branch, he]

def charge (F : Frame) (L : ProfileFn) (l : Ix) (d : V 3) :=
  -(∑ i, iq 1 d i * send F (L d) (ix i l))

lemma div_signal (hf : Full F A y L U) (l) {x : V 3} (hx : x ≠ 0) (γ : V 3 → ℝ) :
    (∑ i, iq 1 (label x) i * send F (signal A L γ x) (ix i l)) =
      farPhase x * charge F L l (dir x) := by
  have he := (hel_send hf.valid hf.profile).transverse _ (rad_label x hx) l
  have hz : (∑ i, iq 1 (label x) i * send F (A (label x)) (ix i l)) = 0 := by
    simp only [iq, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, he, mul_zero]
  rw [signal_eq hf hx]
  simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul,
    mul_left_comm _ (farPhase x), ← Finset.mul_sum]
  congr 1
  simp only [mul_add, mul_left_comm _ (phase (γ x)), Finset.sum_add_distrib, ← Finset.mul_sum,
    hz, mul_zero, add_zero, mul_neg, Finset.sum_neg_distrib, charge]
  by_cases h : 0 ≤ x 2
  · simp [label, branch, h]
  · rw [hf.cap _ (rad_dir hx) ((dir_le h).trans_lt (by norm_num))]
    simp

def incTest (F : Frame) (A : ProfileFn) (z : V 3 → ℝ) (i : Fin 3) (x : V 3) :=
  (farPhase x * ↑(label x i * z (label x))) • send F (A (label x))

def power (F : Frame) (A L : ProfileFn) (d : V 3) :=
  intensity F.1 (-A d) (L d)

lemma current_eq (hf : Full F A y L U) (z : V 3 → ℝ) (γ : V 3 → ℝ)
    (i) {x : V 3} (hx : x ≠ 0) :
    (pair (star (incTest F A z i x)) (flipTen (send F (signal A L γ x)))).re =
      (rad x)⁻¹ ^ 2 * dir x i * (z (dir x) * power F A L (dir x)) := by
  have hz : intensity F.1 (A (label x)) (phase (γ x) • A (label x)) = 0 := by
    rw [intensity_sym hf.valid.good, phase, mul_comm, mul_smul, Complex.coe_smul,
      intensity_smul_left, intensity_I_self hf.valid.good, mul_zero]
  rw [incTest, signal_eq hf hx, ← map_smul, ← map_neg, ← map_smul, ← map_add, ← map_smul,
    send_intensity hf.valid, mul_smul, intensity_scale, norm_farPhase,
    Complex.coe_smul, intensity_smul_left, intensity_add_right, hz, add_zero, power]
  by_cases he : 0 ≤ x 2
  · rw [show label x = dir x by simp [label,branch,he],
      ← neg_one_smul ℝ (A _), ← neg_one_smul ℝ (L _),
      intensity_smul_right, intensity_smul_left]; ring
  · rw [hf.cap _ (rad_dir hx) ((dir_le he).trans_lt (by norm_num))]
    simp only [neg_zero, intensity_zero_right, mul_zero]

lemma power_cont (hf : Full F A y L U) : ContinuousOn (power F A L) {d | rad d = 1} := by
  have hc : Continuous (fun p : Ten ℂ × Ten ℂ ↦ intensity F.1 (-p.1) p.2) :=
    continuous_iff_continuousAt.mpr fun p ↦
      (intensity_cd (x := p) (u := fun _ ↦ F.1) (n := ∞)
        contDiffAt_const hf.valid.good contDiff_fst.contDiffAt.neg contDiff_snd.contDiffAt).continuousAt
  have dd := hc.comp_continuousOn (hf.profile.smooth.continuousOn.prodMk hf.cont)
  unfold power; simpa only [Function.comp_def] using dd

lemma extend {q : V 3 → ℝ} (hc : ContinuousOn q {d | rad d = 1}) (d : V 3) (hd : rad d = 1) :
    ContinuousAt (fun x ↦ q (dir x)) d := by
  have hn : d ≠ 0 := by rintro rfl; simp at hd
  refine (hc (dir d) (rad_dir hn)).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨?_, (eventually_ne_nhds hn).mono (fun _ hx ↦ rad_dir hx)⟩)
  exact ((continuous_rad.continuousAt.inv₀ (by rw [hd]; exact one_ne_zero)).smul
    continuousAt_id)

lemma integral_dir (q : V 3 → ℝ) :
    ∫ d, q (dir d) ∂roundArea 3 = ∫ d, q d ∂roundArea 3 :=
  integral_congr_ae (Round.ae_unit.mono (fun _ hd ↦ congrArg q (dir_eq hd)))

/-! ## Full flux identity -/

lemma smooth_phase (hz : RoundSm z) : RoundSm (phase ∘ z) :=
  fun d hd ↦ contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp d (hz d hd))

lemma Played.output [Polar.Radiation] (g : Played F A y U u h w L S γ) (hz : RoundSm z) :
    ∫ d, z d * power F A L d ∂roundArea 3 = form4 (adjust F A) y z := by
  have hy := g.hm.sm_y
  have ht : Helical (phaseDir z (adjust F A)) := g.helic.scale (smooth_phase hz)
  obtain ⟨p,hp⟩ := Plane.exists_field hy ht.smooth
  have hn i : North (fun d ↦ phase (z d) * send F (A d) i) :=
    ((north_send g.hm.profile).coord i).mul (smooth_phase hz)
  have he i : Plane y (p i) (fun d ↦ coeff * (phase (z d) * send F (A d) i)) :=
    MadeVar.congr (hp i) (ae_of_all _ (fun d ↦ mul_left_comm ..))
  have cj i := (hn i).covJet hy (he i)
  have hd i : (incident (y ∘ label) 1).Arr (dx i ∘ p) (incTest F A z i) := by
    intro l
    have e (x) : incTest F A z i x l = farPhase x * (-(Complex.I * label x i) *
        (phase (z (label x)) * send F (A (label x)) l)) := by
      rw [incTest, Pi.smul_apply, smul_eq_mul, phase, Complex.ofReal_mul]
      linear_combination
        farPhase x * label x i * z (label x) * send F (A (label x)) l * Complex.I_sq
    simp only [e]
    exact (hn l).read_dx hy (he l) i
  have hf := flux g.beam hp hy hz g.secular_ok g.bounded g.jet' cj
    (u := field h 3 1) g.rem_response hd
    (extend (hz.continuousOn.mul (power_cont g.full))) (fun i x hx ↦ by
      rw [dir_dir]; exact current_eq g.full z _ i hx)
  have hv := volume_tot g.beam hp g.helic hy hz g.jet' cj
    (g.two g.full.two mixed) (g.two g.full.two same)
    (g.spec.three le_rfl (g.prior g.full.two))
  rw [← integral_dir]
  exact tendsto_nhds_unique hf hv

/-! ## Vanishing from testing -/

lemma weak_zero (bad : V 3 → Prop) {q : V 3 → ℝ} (hc : ContinuousOn q {x | rad x = 1})
    (ht : ∀ p : V 3 → ℝ, ContDiff ℝ ∞ p → (∀ x, bad x → p x = 0) →
      ∫ d, p d * q d ∂roundArea 3 = 0)
    (hd : rad d = 1) (hy : ∀ᶠ x in 𝓝 d, ¬ bad x) : q d = 0 := by
  by_contra hn
  have he : ∀ᶠ x in 𝓝 d, (¬ bad x) ∧ 0 < q d * q (dir x) :=
    hy.and
      ((continuousAt_const.mul (extend hc d hd)).eventually (lt_mem_nhds (by
        change 0 < q d * q (dir d); rw [dir_eq hd]; exact mul_self_pos.mpr hn)))
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp he
  let b (x) := Real.smoothTransition (r ^ 2 - rad (x - d) ^ 2)
  have cb : ContDiff ℝ ∞ b := Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_sq_rad.comp (contDiff_id.sub contDiff_const)))
  have hb {x} (hx : b x ≠ 0) : (¬ bad x) ∧ 0 < q d * q (dir x) := by
    apply h
    rw [dist_eq_norm]
    apply (norm_le_rad _).trans_lt
    by_contra! hz
    exact hx (Real.smoothTransition.zero_of_nonpos (by nlinarith))
  have hb' {x} (hx : rad x = 1) (hx' : b x ≠ 0) : 0 < b x * q d * q x := by
    rw [mul_assoc]
    exact mul_pos (lt_of_le_of_ne (Real.smoothTransition.nonneg _) (Ne.symm hx'))
      (by simpa only [dir_eq hx] using (hb hx').2)
  have cp : ContDiff ℝ ∞ (fun x ↦ b x * q d) := cb.mul contDiff_const
  have e := ht _ cp (fun x hx ↦ by
    have hz : b x = 0 := by_contra fun h' ↦ (hb h').1 hx
    rw [hz, zero_mul])
  apply (not_lt_of_ge e.le)
  have hh : 0 ≤ᵐ[roundArea 3] (fun x ↦ b x * q d * q x) := by
    filter_upwards [Round.ae_unit] with x hx
    by_cases hz : b x = 0
    · simp [hz]
    · exact (hb' hx hz).le
  rw [integral_pos_iff_support_of_nonneg_ae hh
    (Round.integrable (cp.continuous.continuousOn.mul hc))]
  have hbd : 0 < b d := Real.smoothTransition.pos_of_pos (by simpa using sq_pos_of_pos hr)
  refine (Round.area_nhds_pos hd (cb.continuous.continuousAt.eventually
    (lt_mem_nhds hbd))).trans_le (measure_mono_ae ?_)
  exact Round.ae_unit.mono (fun x hx he ↦ (hb' hx (ne_of_gt he)).ne')

/-! ## Lorenz condition by flux testing -/

lemma flux_zero {y : V 3 → ℝ} (hy : Decay 0 y) {p v : DW}
    (hp : box (kd 1) p = 0) (hv : box (kd 1) v = 0)
    (cp : Cov y (-1) (-1) p)
    {G : Fin 3 → V 3 → ℂ} {R : V 3 → ℂ} {H : V 3 → ℝ}
    (hd : ∀ i, (incident y (-1)).rel (dx i p) (G i))
    (hr : (response y 1).rel v R)
    (hc : ContinuousOn H {d | rad d = 1})
    (he : ∀ i x, x ≠ 0 →
      (G i x * R x).re = (rad x)⁻¹ ^ 2 * dir x i * H (dir x)) :
    ∫ d, H d ∂roundArea 3 = 0 := by
  have h := response_flux (fun _ : Unit × Unit ↦ 1) 1 hy (fun _ ↦ p) (fun _ ↦ v) 0
    (G := fun i x _ ↦ G i x) (R := fun x _ ↦ R x) _
    (fun _ ↦ hp) (fun _ ↦ cp) (fun i _ ↦ hd i) (by rw [sub_zero]; exact fun _ ↦ hr)
    (fun _ ↦ .zero) (by intro; simp [bil₀, lin₀]) (extend hc)
    (by intro i x hx; simpa [bil₀, lin₀] using he i x hx)
  simpa [bil₀, lin₀, hv, integral_dir] using h

lemma homogeneous_test [Polar.Radiation] (hy : RoundSm y) {v : DW}
    (hv : box (kd 1) v = 0)
    {R q : V 3 → ℂ} (hr : (response (y ∘ label) 1).rel v R)
    (hc : ContinuousOn q {d | rad d = 1})
    (hs : ∀ d, rad d = 1 → d 2 ≤ 0 → q d = 0)
    (he : ∀ x, x ≠ 0 → R x = farPhase x * q (dir x))
    {a : V 3 → ℂ} (ha : North a) :
    ∫ d, (star (a d) * q d).re ∂roundArea 3 = 0 := by
  have hb := ha.mul (b := fun _ ↦ Complex.I) (fun _ _ ↦ contDiffAt_const)
  obtain ⟨p,hp⟩ := MadeVar.exists_wave bnd_id_round (Bnd.round hy.continuousOn)
    ((Bnd.const coeff).mul (Bnd.round hb.smooth.continuousOn))
  have hd i := incident_star (hb.read_dx hy hp i)
  simp only [← dx_star] at hd
  refine flux_zero (hy.decay rad_label) ?_ hv ((hb.read hy hp).1.star) hd hr
    (Complex.continuous_re.comp_continuousOn (ha.smooth.continuousOn.star.mul hc)) ?_
  · apply var_ext
    intro j
    rw [part_box_kd, part_star, box_star, ← part_box_kd, Plane.box hp, map_zero, star_zero]
  · intro i x hx
    rw [he x hx]
    by_cases h : 0 ≤ x 2
    · rw [show label x = dir x by simp [label,branch,h], neg_mul, mul_mul_mul_comm Complex.I,
        Complex.I_mul_I, neg_one_mul, neg_neg, star_mul', mul_mul_mul_comm, farPhase_sq, star_mul',
        Complex.star_def, Complex.conj_ofReal, mul_assoc (dir x i : ℂ),
        ← mul_assoc, ← Complex.ofReal_mul]
      exact Complex.re_ofReal_mul _ _
    · rw [hs _ (rad_dir hx) (dir_le h)]
      simp

lemma north_zero {q : V 3 → ℂ}
    (hc : ContinuousOn q {d | rad d = 1})
    (hs : ∀ d, rad d = 1 → d 2 ≤ 0 → q d = 0)
    (ht : ∀ a, North a → ∫ d, (star (a d) * q d).re ∂roundArea 3 = 0)
    (hd : rad d = 1) : q d = 0 := by
  by_cases hp : 0 < d 2
  · have h (z : ℂ) : (star z * q d).re = 0 := by
      refine weak_zero (fun x ↦ x 2 ≤ 0) (q := fun x ↦ (star z * q x).re)
        (Complex.continuous_re.comp_continuousOn (continuousOn_const.mul hc)) ?_ hd
        ((continuous_apply 2).continuousAt.eventually
          ((lt_mem_nhds hp).mono (fun _ h ↦ not_le_of_gt h)))
      intro p hm he
      have hn : North (fun x ↦ p x • z) :=
        ⟨fun x _ ↦ hm.contDiffAt.smul contDiffAt_const, fun _ h ↦ by rw [he _ h, zero_smul]⟩
      simpa only [star_smul, star_trivial, smul_mul_assoc, Complex.smul_re, smul_eq_mul]
        using ht _ hn
    exact Complex.ext (by simpa using h 1) (by simpa using h Complex.I)
  · exact hs _ hd (not_lt.mp hp)

lemma Played.lorenz [Polar.Radiation] (g : Played F A y U u h w L S γ)
    (hd : rad d = 1) : lorOK F.1 (cov F d) (L d) := by
  rw [lor_iff g.hm.valid]
  intro l
  have hc : ContinuousOn (charge F L l) {d | rad d = 1} := by
    unfold charge
    refine (continuousOn_finsetSum _ (fun i _ ↦ ?_)).neg
    exact ((contDiff_pi.mp (iq_cd 1) i).continuous.continuousOn).mul
      ((continuous_apply _).comp_continuousOn ((send F).continuous.comp_continuousOn g.full.cont))
  have hs (x) (hx : rad x = 1) (hs : x 2 ≤ 0) : charge F L l x = 0 := by
    simp [charge, g.full.cap _ hx (hs.trans_lt (by norm_num))]
  have hz := north_zero hc hs (fun a ↦ homogeneous_test g.hm.sm_y
    (g.spec.wave_three le_rfl (g.prior g.full.two) l) (g.div_response l) hc hs
    (fun x hx ↦ div_signal g.full _ hx _)) hd
  simpa [charge, iq, mul_assoc, ← Finset.mul_sum] using hz

/-! ## Conclusions -/

section
variable [CurvatureAPI] [PDE.Ein.Reduction] [Reduced.ReducedAPI]

lemma played (hf : Full F A y L U) : ∃ u h w S γ, Played F A y U u h w L S γ := by
  obtain ⟨u,h,w,hg⟩ := stage hf.toMatch (by decide)
  obtain ⟨S,γ,hs⟩ := hf.three
  exact ⟨_,_,_,_,_,hg, hf,hs⟩

variable [Polar.Radiation]

theorem lorenz (hf : Full F A y L U) (d) (hd : rad d = 1) : lorOK F.1 (cov F d) (L d) := by
  obtain ⟨_,_,_,_,_,g⟩ := played hf
  exact g.lorenz hd

theorem output (hf : Full F A y L U) (hz : RoundSm z) :
    ∫ d, z d * power F A L d ∂roundArea 3 = form4 (adjust F A) y z := by
  obtain ⟨_,_,_,_,_,g⟩ := played hf
  exact g.output hz

end

/-! ## Continuous output densities -/

structure Respond (b : ProfileFn) (y p : V 3 → ℝ) : Prop where
  cont : ContinuousOn p {x | rad x = 1}
  weak {z : V 3 → ℝ} (hz : ContDiff ℝ ∞ z) :
    ∫ d, z d * p d ∂roundArea 3 = form4 b y z

namespace Respond

variable {b c : ProfileFn} {y' p p' : V 3 → ℝ}

lemma test (h : Respond b y p) (hz : ContDiff ℝ ∞ z) :
    Integrable (fun d ↦ z d * p d) (roundArea 3) :=
  Round.integrable (hz.continuous.continuousOn.mul h.cont)

lemma unique (h : Respond b y p) (h' : Respond b y p') (hd : rad d = 1) : p d = p' d := by
  apply sub_eq_zero.mp
  refine weak_zero (fun _ ↦ False) (q := fun d ↦ p d - p' d) (h.cont.sub h'.cont) ?_ hd (by simp)
  intro t ht _
  simp only [mul_sub, integral_sub (h.test ht) (h'.test ht), h.weak ht, h'.weak ht, sub_self]

lemma support (h : Respond b y p) (hd : rad d = 1)
    (he : ∀ᶠ x in 𝓝 d, rad x = 1 → b x = 0) : p d = 0 := by
  refine weak_zero (fun x ↦ rad x = 1 ∧ b x ≠ 0) h.cont ?_ hd
    (he.mono (fun x he h ↦ h.2 (he h.1)))
  intro t ht ht'
  rw [h.weak ht, form4_symm, form4_congr (y' := 0), form4_zero]
  exact fun x hx hb ↦ ht' x ⟨hx,hb⟩

lemma congr (h : Respond b y p)
    (he : ∀ d, rad d = 1 → b d ≠ 0 → y d = y' d) : Respond b y' p where
  cont := h.cont
  weak hz := by rw [h.weak hz, form4_congr he]

lemma smul (h : Respond b y p) (r : ℝ) : Respond b (r • y) (r • p) where
  cont := continuousOn_const.smul h.cont
  weak hz := by simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ r, integral_const_mul,
    h.weak hz, form4_smul]

lemma scale (h : Respond b y p) (r : ℝ) (he : ∀ d, rad d = 1 → c d = r • b d) :
    Respond c y (r^4 • p) where
  cont := continuousOn_const.smul h.cont
  weak hz := by
    rw [form4_scale r he]
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ (r^4), integral_const_mul, h.weak hz]

lemma add (h : Respond b y p) (h' : Respond b y' p')
    (hb : Helical b) (hy : RoundSm y) (hy' : RoundSm y') :
    Respond b (y+y') (p+p') where
  cont := h.cont.add h'.cont
  weak hz := by
    simp only [Pi.add_apply, mul_add, integral_add (h.test hz) (h'.test hz), h.weak hz, h'.weak hz]
    exact (form4_add hb hy hy' (fun _ _ ↦ hz.contDiffAt)).symm

variable [CurvatureAPI] [PDE.Ein.Reduction] [Reduced.ReducedAPI] [Polar.Radiation]

lemma physical (hf : Full F A y L U) : Respond (adjust F A) y (power F A L) where
  cont := power_cont hf
  weak hz := output hf (fun _ _ ↦ hz.contDiffAt)

open SmoothBranching.Stab.Port.Control

theorem links {δ s : ℝ} {D : Device}
    (ha : Profile F A)
    (he : ∀ z : Desk → ℝ, ContDiff ℝ ∞ z →
      ∃ p, Respond (adjust F A) (fun d ↦ z (s, skyDrop d)) p ∧
        ∀ d, rad d = 1 → 0 < d 2 → δ * p d = d 2 * D z (s, skyDrop d)) :
    Links D δ s F A where
  profile := ha
  law h y z L U hf hz heq d hd hp := by
    obtain ⟨p,hr,e⟩ := he z hz
    have hc (x) (hx : rad x = 1) (hn : adjust F A x ≠ 0) : z (s,skyDrop x) = y x :=
      (heq x hx (fun h ↦ hn (by simp [adjust,h]))).symm
    have he' : Respond (adjust F (h • A)) y (h^4 • p) := by
      refine (hr.congr hc).scale h (fun x _ ↦ ?_)
      simp only [adjust, Pi.smul_apply, ← Complex.coe_smul, map_smul]
      exact smul_comm ..
    change δ * power F (h • A) L d = _
    rw [(physical hf).unique he' hd, Pi.smul_apply, smul_eq_mul, mul_left_comm, e d hd hp]
    ring

end Respond

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Quart.Calc
