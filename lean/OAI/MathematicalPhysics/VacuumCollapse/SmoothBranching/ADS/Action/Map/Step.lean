module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Map.Picard
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIAdapterRecovery
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyFrameESU
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIAlgebraSymmetry
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral

/-!
# Vertical gauge step

For a candidate change `y=(σ,c)`, replace it by `z=(σ',c')`:

* recover `c'` from `y` by homotopy;
* use **mixed** `(σ,c')` in the connection homotopy;
* prescribe the temporal connection component; this gives ∂ₜσ'.

This file: defines that iteration, checks all the side conditions,
proves solutions = fixed points. Compare ADS `xlocal`,
"Changing representatives with the past held fixed".
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Map

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open Adapter CEFE RM _root_.Set
open scoped _root_.ContDiff FastInstances FastInstances.Normed

/-! ## Through a time -/

def through (t : ℝ) := iSlab (Iic t)

lemma through_mono : Monotone through := fun _ _ h _ hp => ⟨le_trans hp.1 h, hp.2⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma integral_cm {g : ESU → E} (hg : Cm ESU ∞ g) :
    Cm ESU ∞ (fun p => ∫ t in 0..p.1, g (t, p.2)) := by
  intro p
  apply (cmAt_iff (ESU.isDFrame.reg.isChart p) (ESU.mem p)).mpr
  have h := cdAt_chart_symm (k := ∞) (ESU.isDFrame.reg p) (ESU.mem p)
  refine ContDiffAt.integral (r₀ := fun x => g (x.2, ((ESU.chart p).symm x.1).2))
    contDiffAt_const (cmAt_flat_iff.mp h.fst.cmAt) ?_ (by decide)
  intro t _
  apply (cmAt_iff_contDiffAt (flat 4 ×ᵐ line)).mp
  refine CmAt.comp _ (hg _) (CdAt.prodMk (cdAt_snd ?_) (CdAt.comp _ ?_ (cdAt_fst ?_)).snd)
  · exact (cdAt_iff_contDiffAt _ _).mpr contDiffAt_id
  · exact h
  · exact (cdAt_iff_contDiffAt _ _).mpr contDiffAt_id

lemma timeExt_cm [HalfTheory] (b : ℝ) {g : ESU → E}
    (hg : ∀ p : ESU, p.1 ≤ b → CmAt ESU ∞ g p) :
    Cm ESU ∞ (timeExt b g) := by
  intro p
  have h : min p.1 (b-1) + 1/4 ≤ b := by linarith only [min_le_right p.1 (b-1)]
  exact (timeExtension h).cmAt le_rfl (fun _ h => hg _ h.2) _ (min_le_left p.1 (b-1))

lemma smooth_extend [HalfTheory] {b : ℝ} {g : ESU → E}
    (hg : ∀ p ∈ through b, CmAt ESU ∞ g p) :
    ∃ f, Cm ESU ∞ f ∧ EqOn f g (through b) := by
  refine ⟨timeExt b (halfExt g), timeExt_cm b ?_, ?_⟩
  · intro p hp
    have h : p.1 - 1 < b := by linarith
    exact (halfExtension h).cmAt le_rfl (fun q h => hg q ⟨h.1.2, h.2⟩) _ ⟨by linarith, hp⟩
  · exact fun _ hp => (timeExt_le hp.1).trans (halfExt_half hp.2)

lemma primitive [HalfTheory] [CompleteSpace E] {b : ℝ} (hb : 0 ≤ b) {g : ESU → E}
    (hg : ∀ p ∈ through b, CmAt ESU ∞ g p) :
    ∃ f, Cm ESU ∞ f ∧ EqOn (Ederiv 0 f) g (through b) ∧
      ∀ p ∈ through b, f p = ∫ t in 0..p.1, g (t, p.2) := by
  obtain ⟨r, hr, e⟩ := smooth_extend hg
  refine ⟨_, integral_cm hr, ?_, ?_⟩
  · rintro ⟨t, q⟩ hp
    have hc : Continuous fun x => r (x, q) :=
      hr.continuous.comp (continuous_id.prodMk continuous_const)
    rw [← e hp, Ederiv_time (((integral_cm hr) _).of_le (by decide))]
    exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).deriv
  · exact fun _ hp => intervalIntegral.integral_congr
      (fun _ h => e ⟨h.2.trans (max_le hb hp.1), hp.2⟩)

lemma through_der [SplitAPI] {u v : ESU → E} (hu : Cm ESU ∞ u) (hv : Cm ESU ∞ v)
    {t} (e : EqOn u v (through t)) (i) :
    EqOn (Ederiv i u) (Ederiv i v) (through t) := by
  have h : EqOn (Ederiv i u) (Ederiv i v) (interior (through t)) :=
    fun _ hp => frD_congr _ _ (Filter.eventually_of_mem (mem_interior_iff_mem_nhds.mp hp) e)
  exact (h.closure (hu.Ederiv _).continuous (hv.Ederiv _).continuous).mono (slab_thick t)

/-! ## One step -/

abbrev Duo := TAlg × Frm LorAlg
abbrev Path := ESU → Duo

def Path.s (y : Path) (p : ESU) := (y p).1
def Path.c (y : Path) (p : ESU) := (y p).2

section
variable [Kinematics]

structure Input (R t : ℝ) (y : Path) : Prop
    extends Change t y.s y.c, Admissible R t y.s

variable [Primitive] [StagePt]

def capNext (f : ESU → Phase) (y : Path) :=
  halfC₂ (high (gauging y.s y.c f - pump))

def conn (f : ESU → Phase) (p : ESU) := (f p).a

def verticalTarget (u : ESU → Phase) :=
  conn pump + halfA₂ (connDiff (conn (u - pump)))

/-- Instantaneous right hand side for the vertical derivative of σ, computed
on whatever mixed input is provided. Only needs that input up to the current
time; the source `f` is fixed through a strictly later time. -/
def velocity (f : ESU → Phase) (y : Path) :=
  let B := verticalTarget (gauging y.s y.c f)
  fun p => drive (y.s p) (diff (toRaw f (moved y.s p)))
    (B p 0 + insertJ (ESU.I₀ p) (y.c p 0))

def pair (σ : ESU → TAlg) (c : ESU → Frm LorAlg) : Path := fun p => (σ p, c p)

/-- Step relation through `t`. -/
structure Step (R : ℝ) (f : ESU → Phase) (t : ℝ) (y z : Path) : Prop where
  input : Input R t y
  output : Change t z.s z.c
  cap : EqOn z.c (capNext f y) (through t)
  dt : EqOn (Ederiv 0 z.s) (velocity f (pair y.s z.c)) (through t)

end

variable {R t s : ℝ} {f : ESU → Phase} {y z : Path} {p : ESU}
  {σ : ESU → TAlg} {c : ESU → Frm LorAlg}

lemma pair_s : (pair σ c).s = σ := rfl
lemma pair_c : (pair σ c).c = c := rfl

lemma cm_conn (hf : Cm ESU ∞ f) : Cm ESU ∞ (conn f) := hf.fst

lemma Change.mono (h : Change t σ c) (hs : s ≤ t) : Change s σ c :=
  { h with
    fixes := fun _ hp => h.fixes _ (through_mono hs hp)
    wall := fun _ hp => h.wall _ (hp.trans hs)
    trace := fun _ hp => h.trace _ (hp.trans hs) }

lemma cm_insert [SplitAPI] :
    ContDiff ℝ ∞ (fun x : Raw × Frm LorAlg => insertJ x.1.I (x.2 0)) := by
  have e (u : Raw) (v : Frm LorAlg) :
      insertJ u.I (v 0) = (diff u - splitConn v u) 0 := by
    unfold splitConn
    rw [sub_sub_cancel]
    rfl
  simp_rw [e]
  exact (contDiff_pi.mp (((smooth_diff.comp contDiff_fst).sub
    (smooth_splitConn.comp (contDiff_snd.prodMk contDiff_fst))))) _

section
variable [Kinematics]

lemma Admissible.mono (h : Admissible R t σ) (hs : s ≤ t) : Admissible R s σ :=
  ⟨fun _ hp => h.small _ (through_mono hs hp), fun _ hp => h.early _ (through_mono hs hp)⟩

lemma Input.mono (h : Input R t y) (hs : s ≤ t) : Input R s y :=
  ⟨h.toChange.mono hs, h.toAdmissible.mono hs⟩

lemma Input.replace (h : Input R t y) (hc : Cm ESU ∞ c) (hz : EqOn c 0 (through 0))
    (hw : ∀ p : ESU, p.1 ≤ t → ESU.z p = 0 → traceOne p (c p)) :
    Input R t (pair y.s c) :=
  ⟨⟨h.cm, hc, h.zero, hz, h.fixes, h.wall, hw⟩, h.toAdmissible⟩

lemma Input.mem [ChangeAPI] (h : Input R t y) (hp : p ∈ through t) :
    moved y.s p ∈ through R := by
  refine ⟨(h.early _ hp).le, nonneg_of_mul_nonneg_right ?_ (factor_pos (y.s p))⟩
  rw [moved, z_via (h.fixes _ hp)]
  exact hp.2

lemma Input.dense [SplitAPI] (h : Input R t y) (hp : p ∈ through t) :
    p ∈ closure (interior {x | Fixes x (y.s x)}) :=
  closure_mono (interior_mono (fun _ hx => h.fixes _ hx)) (slab_thick t hp)

section
variable [Primitive] [StagePt]

lemma Solution.mono (h : Solution R f t σ c) (hs : s ≤ t) : Solution R f s σ c :=
  ⟨h.toChange.mono hs, h.toAdmissible.mono hs,
    fun _ hp => h.gauged.conn _ (hp.trans hs), fun _ hp => h.gauged.potential _ (hp.trans hs)⟩

lemma Step.mono (h : Step R f t y z) (hs : s ≤ t) : Step R f s y z :=
  ⟨h.input.mono hs, h.output.mono hs, h.cap.mono (through_mono hs), h.dt.mono (through_mono hs)⟩

end

/-! ## The mixed state -/

variable [StagePt]

/-- Setup for a step starting with `y`, or a mixed state `y`. -/
structure Case (R : ℝ) (f : ESU → Phase) (t : ℝ) (y : Path) : Prop where
  bg : Ambient
  src : Source R f
  time : t ∈ Ico 0 R
  arg : Input R t y

variable [RawAPI] [SplitAPI] [ChangeAPI]

lemma Case.book (h : Case R f t y) {a}
    (ha : ∀ p ∈ iSlab (Icc a t), residual f (moved y.s p) = 0) :
    Book a t (gauging y.s y.c f) := by
  have hR : 0 ≤ R := h.time.1.trans h.time.2.le
  have hc : EqOn y.c (fun p => (f p).c) (through 0) := by
    intro p hp
    dsimp only
    rw [h.src.before hp, h.bg.zero]
    exact h.arg.zero_c hp
  refine ⟨cm_gauging h.arg.cm h.arg.cm_c h.src.smooth, ?_, ?_, ?_, ?_⟩
  · intro p hp
    exact (gauging_id h.arg.cm h.arg.cm_c h.src.smooth (slab_thick _)
      h.arg.zero hc hp (h.src.good _ (through_mono hR hp))).trans (h.src.before hp)
  · exact fun _ hp => good_gauging h.arg.cm (h.arg.dense hp) (h.src.good _ (h.arg.mem hp)) _
  · intro p hp hz
    have hp' : p ∈ through t := ⟨hp, hz.ge⟩
    exact edge_gauging h.arg.cm h.arg.cm_c h.src.smooth h.bg.zero h.arg.wall h.arg.trace
      (fun _ hx => h.src.wall _ (hx.trans h.time.2.le)) (h.arg.dense hp') hp hz
      (h.src.good _ (through_mono h.time.2.le hp'))
  · intro p hp
    have hp' : p ∈ through t := ⟨hp.1.2, hp.2⟩
    rw [residual_gauging h.arg.cm h.arg.cm_c h.src.smooth (h.arg.small _ hp') (h.arg.dense hp'),
      ha _ hp, (linear_toRawError _).map_zero, (linear_errorWarp ..).map_zero,
      (linear_toPhaseError _).map_zero]

lemma Case.empty (h : Case R f t y) : Book R t (gauging y.s y.c f) :=
  h.book (fun _ hp => (h.time.2.not_ge (hp.1.1.trans hp.1.2)).elim)

end

/-! ## Connection homotopy -/

section

variable [SplitAPI]

lemma high_congr {g : ESU → Phase} (hf : Cm ESU ∞ f) (hg : Cm ESU ∞ g)
    (e : EqOn f g (through t)) : EqOn (high f) (high g) (through t) := by
  intro p hp
  have hd := highDiff_eqOn (cm_phase_c hf) (cm_phase_c hg) (slab_thick t)
    (fun _ h => congrArg Phase.c (e h)) hp
  unfold high
  rw [hd, e hp]

lemma high_before {g : ESU → Phase} (hf : Cm ESU ∞ f) (hg : Cm ESU ∞ g)
    (e : EqOn f g (through t)) : EqOn (high (f - g)) 0 (through t) := by
  rw [high_sub hf hg]
  exact fun _ hp => sub_eq_zero.mpr (high_congr hf hg e hp)

variable [Primitive] [Recovery]

def recovered (a : ESU → Frm TAlg) := halfA₂ (connDiff a)

lemma recovered_zero {a : ESU → Frm TAlg} (ha : ConnVariation t a)
    (hs : s ≤ t) (hz : EqOn a 0 (through s)) :
    EqOn (recovered a) 0 (through s) := by
  intro p hp
  have h := conn_exact ha (through_mono hs hp)
  rw [Pi.add_apply, connDiff₀_zero_on (gain_halfA₁.cm ha.smooth) (slab_thick s)
    (gain_halfA₁.through_zero hz) hp, Pi.zero_apply, zero_add] at h
  exact h.trans (hz hp)

lemma recovered_congr {a b : ESU → Frm TAlg} (ha : ConnVariation t a)
    (hb : ConnVariation t b) (e : EqOn a b (through t)) :
    EqOn (recovered a) (recovered b) (through t) := by
  intro p hp
  have ha' := gain_halfA₁.cm ha.smooth
  have hb' := gain_halfA₁.cm hb.smooth
  have he := connDiff₀_zero_on (ha'.sub hb') (slab_thick t)
    (fun _ h => sub_eq_zero.mpr (gain_halfA₁.through e h)) hp
  change connDiff₀ (_ - _) p = 0 at he
  rw [connDiff₀_sub ((ha' p).of_le (by decide)) ((hb' p).of_le (by decide)), sub_eq_zero] at he
  have h := (conn_exact ha hp).trans ((e hp).trans (conn_exact hb hp).symm)
  rw [Pi.add_apply, Pi.add_apply, he] at h
  exact add_left_cancel h

end

section
variable [StagePt] {a : ℝ}

lemma conn_before (hf : Book a t f) : EqOn (conn (f - pump)) 0 (through 0) := by
  intro p hp
  unfold conn
  rw [Pi.sub_apply, hf.before hp, sub_self]
  rfl

variable [SplitAPI]

lemma phaseVar (bg : Ambient) (hf : Book a t f) : PhaseVariation t (f - pump) where
  smooth := hf.smooth.sub bg.smooth
  wall := hf.wall
  fixes := fun _ hp i => fixes_sub ((hf.good _ hp).fixes i) ((bg.good _).fixes i)

variable [Primitive] [Recovery]

lemma connVar (bg : Ambient) (hf : Book a t f) : ConnVariation t (conn (f - pump)) :=
  conn_variation (phaseVar bg hf)

lemma vertical (bg : Ambient) (hf : Book a t f) :
    Gauged t f ↔
      EqOn (fun p => (f p).c) (halfC₂ (high (f - pump))) (through t) ∧
      ∀ p ∈ through t, (f p).a 0 = verticalTarget f p 0 := by
  have e (p) : ((f - pump) p).c = (f p).c :=
    show (f p).c - (pump p).c = _ by rw [bg.zero, sub_zero]
  have b (p) : (f p).a 0 = verticalTarget f p 0 ↔
      conn (f - pump) p 0 = recovered (conn (f - pump)) p 0 :=
    (sub_eq_iff_eq_add'.symm)
  rw [gauged_iff (phaseVar bg hf).smooth]
  have h := conn_vertical (connVar bg hf) (conn_before hf)
  exact ⟨fun g => ⟨fun p hp => (e p).symm.trans (g.potential hp),
      fun p hp => (b p).mpr (h.mp g.conn p hp)⟩,
    fun g => ⟨h.mpr (fun p hp => (b p).mp (g.2 p hp)),
      fun p hp => (e p).trans (g.1 hp)⟩⟩

variable [Kinematics] [ChangeAPI] [RawAPI]

/-- Fixed point characterization, no quantitative assumptions.
Uses both `Recovery` (homotopy) and `drive_gauging` (local geometry). -/
lemma fixed_iff (bg : Ambient) (src : Source R f) (ht : t ∈ Ico 0 R) :
    Step R f t y y ↔ Solution R f t y.s y.c := by
  have e (hy : Input R t y) :
      Gauged t (gauging y.s y.c f) ↔
        EqOn y.c (capNext f y) (through t) ∧
        EqOn (Ederiv 0 y.s) (velocity f y) (through t) := by
    rw [vertical bg (Case.empty ⟨bg, src, ht, hy⟩)]
    refine and_congr Iff.rfl ?_
    have e' (p) (hp : p ∈ through t) :=
      drive_gauging (hy.fixes _ hp) (src.det _ (hy.mem hp)) y.c
        (verticalTarget (gauging y.s y.c f) p 0)
    exact ⟨fun h p hp => (e' p hp).mp (h p hp),
      fun h p hp => (e' p hp).mpr (h hp)⟩
  constructor
  · exact fun h => ⟨h.output, h.input.toAdmissible, (e h.input).mpr ⟨h.cap, h.dt⟩⟩
  · intro h
    have hy : Input R t y := ⟨h.toChange, h.toAdmissible⟩
    obtain ⟨h₁, h₂⟩ := (e hy).mp h.gauged
    exact ⟨hy, h.toChange, h₁, h₂⟩

/-! ## Existence of one step -/

namespace Case
variable (h : Case R f t y)
include h

lemma velocity_zero : EqOn (velocity f y) 0 (through 0) := by
  intro p hp
  have hp' := through_mono h.time.1 hp
  have b : (gauging y.s y.c f p).a 0 = verticalTarget (gauging y.s y.c f) p 0 := by
    have v := recovered_zero (connVar h.bg h.empty) h.time.1 (conn_before h.empty) hp
    rw [h.empty.before hp]
    change _ = (conn pump p + recovered _ p) 0
    rw [v, Pi.zero_apply, add_zero]
    rfl
  exact ((drive_gauging (h.arg.fixes _ hp') (h.src.det _ (h.arg.mem hp')) _ _).mp b).symm.trans
    ((through_der h.arg.cm cm_const h.arg.zero 0 hp).trans (congrFun (frD_zero ..) p))

lemma velocity_fixes (hp : p ∈ through t) : Fixes p (velocity f y p) :=
  drive_gauging_fixes (h.arg.fixes _ hp) (h.src.good _ (h.arg.mem hp))
    (fixes_add ((h.bg.good p).fixes 0)
      ((halfA₂_connDiff (connVar h.bg h.empty)).fixes p hp 0)) _

lemma velocity_wall (hp : p.1 ≤ t) (hz : ESU.z p = 0) :
    velocity f y p = 0 := by
  have hp' := hp.trans h.time.2.le
  have hb : verticalTarget (gauging y.s y.c f) p 0 = (f p).a 0 := by
    have e : (f p).a 0 - (pump p).a 0 = 0 :=
      conn_wall_time (connVar h.bg h.src.toBook) _ hp' hz
    rw [verticalTarget, Pi.add_apply, Pi.add_apply,
      conn_wall_time (halfA₂_connDiff (connVar h.bg h.empty)) _ hp hz, add_zero]
    exact (sub_eq_zero.mp e).symm
  have tr : traceOne p ((f p).c - (pump p).c) := (h.src.wall p hp' hz).c
  rw [h.bg.zero, sub_zero] at tr
  exact drive_gauging_wall (h.arg.wall p hp hz) hz (h.arg.trace p hp hz)
    (h.src.det p ⟨hp', hz.ge⟩) tr hb

lemma velocity_cm (hp : p ∈ through t) :
    CmAt ESU ∞ (velocity f y) p := by
  have hb : Cm ESU ∞ (verticalTarget (gauging y.s y.c f)) :=
    (cm_conn h.bg.smooth).add (halfA₂_connDiff (connVar h.bg h.empty)).smooth
  have hd : CmAt ESU ∞ (fun q => diff (toRaw f (moved y.s q))) p :=
    ((cm_toRaw h.src.smooth _).comp p (cdAt_moved le_rfl (h.arg.cm _))).postcomp
      smooth_diff.contDiffAt
  have hj : CmAt ESU ∞ (fun q => insertJ (ESU.I₀ q) (y.c q 0)) p :=
    ((cm_toRaw h.bg.smooth p).prodMk (h.arg.cm_c _)).postcomp cm_insert.contDiffAt
  refine ((h.arg.cm p).prodMk (hd.prodMk (((hb p).apply 0).add hj))).postcomp (smooth_drive ?_)
  dsimp only
  rw [cofr_diff, toRaw_cof]
  exact h.src.det _ (h.arg.mem hp)

private lemma fixes_integral [StabilizerAPI] (hp : p ∈ through t) :
    Fixes p (∫ s in 0..p.1, velocity f y (s, p.2)) := by
  have hs {s} (hs : s ∈ uIcc 0 p.1) : (s, p.2) ∈ through t :=
    ⟨hs.2.trans (max_le h.time.1 hp.1), hp.2⟩
  have hc : ContinuousOn (fun s => velocity f y (s, p.2)) (uIcc 0 p.1) :=
    fun _ hx => ((h.velocity_cm (hs hx)).continuousAt.comp (f := fun s => (s, p.2))
      (continuousAt_id.prodMk_nhds continuousAt_const)).continuousWithinAt
  let L := ((StabilizerAPI.projectAlg_lin p).mk' _).toContinuousLinearMap
  have e : (∫ s in 0..p.1, L (velocity f y (s, p.2))) =
      ∫ s in 0..p.1, velocity f y (s, p.2) :=
    intervalIntegral.integral_congr (fun _ hx =>
      StabilizerAPI.projectAlg_eq (p := p) (h.velocity_fixes (hs hx)))
  rw [← e, L.intervalIntegral_comp_comm hc.intervalIntegrable]
  exact StabilizerAPI.projectAlg_act ..

lemma capInput : Input R t (pair y.s (capNext f y)) := by
  have hc := cm_high (phaseVar h.bg h.empty).smooth
  refine h.arg.replace (gain_halfC₂.cm hc) ?_
    (fun _ _ hz => traceOne_halfC₂ hc _ hz)
  exact gain_halfC₂.through_zero (high_before h.empty.smooth h.bg.smooth h.empty.before)

/-- Can always take a step, integrating in time. Output does not require
admissibility, but satisfies the wall and stabilizer conditions. -/
lemma exists_step [HalfTheory] [StabilizerAPI] : ∃ z, Step R f t y z := by
  have h' : Case R f t (pair y.s (capNext f y)) := { h with arg := h.capInput }
  obtain ⟨σ, hs, hd, he⟩ := primitive h.time.1 (fun _ hp => h'.velocity_cm hp)
  refine ⟨pair σ (capNext f y), h.arg,
    ⟨hs, h'.arg.cm_c, ?_, h'.arg.zero_c, ?_, ?_, h'.arg.trace⟩, fun _ _ => rfl, hd⟩
  · intro p hp
    change σ p = 0
    rw [he _ (through_mono h.time.1 hp)]
    refine Eq.trans (intervalIntegral.integral_congr (g := fun _ => (0 : TAlg)) ?_) (by simp)
    exact fun _ hx => h'.velocity_zero ⟨hx.2.trans (max_le le_rfl hp.1), hp.2⟩
  · intro p hp
    change Fixes p (σ p)
    rw [he _ hp]
    exact h'.fixes_integral hp
  · intro p hp hz
    change σ p = 0
    rw [he _ ⟨hp, hz.ge⟩]
    refine Eq.trans (intervalIntegral.integral_congr (g := fun _ => (0 : TAlg)) ?_) (by simp)
    exact fun _ hx => h'.velocity_wall (hx.2.trans (max_le h.time.1 hp)) hz

end Case

/-- For the fixed point condition it suffices to agree up to the slab end. -/
lemma Step.at_limit (h : Step R f t y z) (bg : Ambient) (src : Source R f)
    (ht : t ∈ Ico 0 R) (e : EqOn y z (through t)) :
    Solution R f t y.s y.c := by
  have hy : Case R f t y := ⟨bg, src, ht, h.input⟩
  have hz : Case R f t (pair y.s z.c) :=
    ⟨bg, src, ht, h.input.replace h.output.cm_c h.output.zero_c h.output.trace⟩
  have es : EqOn y.s z.s (through t) := fun _ hp => congrArg Prod.fst (e hp)
  have ec : EqOn y.c z.c (through t) := fun _ hp => congrArg Prod.snd (e hp)
  refine (fixed_iff (y := y) bg src ht).mp ⟨h.input, h.input.toChange, ec.trans h.cap, ?_⟩
  have hv : EqOn (velocity f y) (velocity f (pair y.s z.c)) (through t) := by
    have ea : EqOn (conn (gauging y.s y.c f - pump)) (conn (gauging y.s z.c f - pump))
        (through t) := by
      intro p hp
      change (gauging y.s y.c f p).a - (pump p).a = (gauging y.s z.c f p).a - (pump p).a
      rw [gauging_a, gauging_a, ec hp]
    intro p hp
    have eb : verticalTarget (gauging y.s y.c f) p = verticalTarget (gauging y.s z.c f) p := by
      have hz' := connVar bg hz.empty
      rw [pair_s, pair_c] at hz'
      have hproj := recovered_congr (connVar bg hy.empty) hz' ea hp
      exact congrArg (conn pump p + ·) hproj
    unfold velocity
    rw [pair_s, pair_c, ec hp, eb]
  exact (through_der h.input.cm h.output.cm es 0).trans (h.dt.trans hv.symm)

end

/-! ## Extending initial changes -/

lemma timeExt_mem {u : ESU → E} (P : E → Prop) (hp : ∀ s ≤ t, P (u (s, p.2)))
    (hz : P 0) (ha : ∀ x y, P x → P y → P (x+y))
    (hm : ∀ r : ℝ, ∀ x, P x → P (r • x)) : P (timeExt t u p) := by
  unfold timeExt Seeley.line
  split
  · exact hp _ (sub_le_self _ ‹_›)
  · exact Finset.sum_induction _ _ ha hz (fun j hj =>
      hm _ _ (hp _ (sub_le_self _ (Seeley.nonneg_of_mem (Seeley.sample_mem hj)))))

lemma timeExt_zero {u : ESU → E} (hp : ∀ s ≤ t, u (s, p.2) = 0) :
    timeExt t u p = 0 :=
  timeExt_mem (· = 0) hp rfl (by rintro _ _ rfl rfl; rw [add_zero])
    (by rintro _ _ rfl; rw [smul_zero])

lemma timeExt_trace [EdgeAPI] (hp : ∀ s ≤ t, traceOne p (c (s, p.2))) :
    traceOne p (timeExt t c p) :=
  timeExt_mem (traceOne p) hp (EdgeAPI.traceOne_zero _) (fun _ _ => EdgeAPI.traceOne_add)
    (fun r _ => EdgeAPI.traceOne_smul r)

section
variable [StabilizerAPI]

lemma fixes_zero (p : ESU) : Fixes p 0 := by
  rw [← (StabilizerAPI.projectAlg_lin p).map_zero]
  exact StabilizerAPI.projectAlg_act p _

lemma timeExt_fixes (hp : ∀ s ≤ t, Fixes p (σ (s, p.2))) :
    Fixes p (timeExt t σ p) := by
  have e : projectAlg p (timeExt t σ p) = timeExt t σ p :=
    timeExt_mem (fun x => projectAlg p x = x) (fun _ hs => StabilizerAPI.projectAlg_eq (hp _ hs))
      (StabilizerAPI.projectAlg_lin p).map_zero
      (fun x y hx hy => by rw [(StabilizerAPI.projectAlg_lin p).map_add, hx, hy])
      (fun r x hx => by rw [(StabilizerAPI.projectAlg_lin p).map_smul, hx])
  rw [← e]
  exact StabilizerAPI.projectAlg_act p _

variable [EdgeAPI]

lemma Change.timeExt [HalfTheory] (h : Change t σ c) (ht : 0 ≤ t) (s : ℝ) :
    Change s (timeExt t σ) (timeExt t c) where
  cm := timeExt_cm t (fun _ _ => h.cm _)
  cm_c := timeExt_cm t (fun _ _ => h.cm_c _)
  zero := fun _ hp => (timeExt_le (le_trans hp.1 ht)).trans (h.zero hp)
  zero_c := fun _ hp => (timeExt_le (le_trans hp.1 ht)).trans (h.zero_c hp)
  fixes := fun p hp => timeExt_fixes (fun s hs => h.fixes (s, p.2) ⟨hs, hp.2⟩)
  wall := fun p _ hz => timeExt_zero (fun s hs => h.wall (s, p.2) hs hz)
  trace := fun p _ hz => timeExt_trace (fun s hs => h.trace (s, p.2) hs hz)

lemma change_zero : Change t 0 0 :=
  ⟨cm_const, cm_const, eqOn_refl .., eqOn_refl .., fun _ _ => fixes_zero _, by simp,
    fun _ _ _ => EdgeAPI.traceOne_zero _⟩

end

/-! ## Congruence and the initial segment -/

lemma wall_mem (hp : p.1 ≤ t) (hz : ESU.z p = 0) : p ∈ through t := ⟨hp, hz.ge⟩

lemma Change.congr (ht : 0 ≤ t) (h : Change t y.s y.c) (hz : Cm ESU ∞ z)
    (e : EqOn y z (through t)) : Change t z.s z.c := by
  have es : EqOn y.s z.s (through t) := fun _ hp => congrArg Prod.fst (e hp)
  have ec : EqOn y.c z.c (through t) := fun _ hp => congrArg Prod.snd (e hp)
  refine ⟨hz.fst, hz.snd, (es.symm.mono (through_mono ht)).trans h.zero,
    (ec.symm.mono (through_mono ht)).trans h.zero_c, ?_, ?_, ?_⟩
  · exact fun _ hp => es hp ▸ h.fixes _ hp
  · exact fun _ hp he => (es.symm (wall_mem hp he)).trans (h.wall _ hp he)
  · exact fun _ hp he => ec (wall_mem hp he) ▸ h.trace _ hp he

lemma Admissible.congr [Kinematics] (h : Admissible R t σ) {τ} (e : EqOn σ τ (through t)) :
    Admissible R t τ := by
  refine ⟨fun _ hp => e hp ▸ h.small _ hp, fun p hp => ?_⟩
  unfold moved
  rw [← e hp]
  exact h.early p hp

lemma admissible_zero [Kinematics] [ChangeAPI] (ht : t < R) : Admissible R t 0 := by
  constructor
  · intro p hp
    rw [Pi.zero_apply, norm_zero]
    exact radius_pos
  · intro p hp
    rw [moved, Pi.zero_apply, via_zero]
    exact lt_of_le_of_lt hp.1 ht

variable [SplitAPI]

lemma gauging_congr [Kinematics] (hy : Change t y.s y.c) (hz : Change t z.s z.c)
    (e : EqOn y z (through t)) :
    EqOn (gauging y.s y.c f) (gauging z.s z.c f) (through t) := by
  have es : EqOn y.s z.s (through t) := fun _ hp => congrArg Prod.fst (e hp)
  have ec : EqOn y.c z.c (through t) := fun _ hp => congrArg Prod.snd (e hp)
  intro p hp
  have ed : connDiff₀ (y.s - z.s) p = 0 :=
    connDiff₀_zero_on (hy.cm.sub hz.cm) (slab_thick t) (fun _ hp => sub_eq_zero.mpr (es hp)) hp
  rw [connDiff₀_sub ((hy.cm p).of_le (by decide)) ((hz.cm p).of_le (by decide)),
    sub_eq_zero] at ed
  unfold gauging resplit changeRaw moved
  rw [ec hp, highDiff_eqOn hy.cm_c hz.cm_c (slab_thick t) ec hp, es hp, ed]

variable [Primitive] [Recovery]

lemma half_congr {g} (hf : Cm ESU ∞ f) (hg : Cm ESU ∞ g)
    (e : EqOn f g (through t)) (h : HalfGauged t f) : HalfGauged t g where
  conn := (gain_halfA₁.through (fun _ hp => congrArg Phase.a (e.symm hp))).trans h.conn
  potential := fun _ hp => (congrArg Phase.c (e.symm hp)).trans ((h.potential hp).trans
      (gain_halfC₂.through (high_congr hf hg e) hp))

lemma half_zero : HalfGauged t 0 := by
  have hz : Cm ESU ∞ (0 : ESU → Phase) := cm_const
  have hi := high_sub hz hz
  rw [sub_self, sub_self] at hi
  constructor
  · exact fun p _ => congrFun gain_halfA₁.zero p
  · rw [hi, gain_halfC₂.zero]
    exact fun _ _ => rfl

variable [StagePt]

lemma gauged_congr (bg : Ambient) {g} (hf : Cm ESU ∞ f) (hg : Cm ESU ∞ g)
    (e : EqOn f g (through t)) (h : Gauged t f) : Gauged t g := by
  rw [gauged_iff (hf.sub bg.smooth)] at h
  rw [gauged_iff (hg.sub bg.smooth)]
  exact half_congr (hf.sub bg.smooth) (hg.sub bg.smooth)
    (fun p hp => congrArg (· - pump p) (e hp)) h

lemma gauged_pump (bg : Ambient) : Gauged t pump := by
  rw [gauged_iff (bg.smooth.sub bg.smooth), sub_self]
  exact half_zero

variable [Kinematics] [ChangeAPI] [RawAPI]

lemma Solution.congr (bg : Ambient) (hf : Cm ESU ∞ f) (ht : 0 ≤ t)
    (h : Solution R f t y.s y.c) (hz : Cm ESU ∞ z)
    (e : EqOn y z (through t)) : Solution R f t z.s z.c := by
  have hc := h.toChange.congr ht hz e
  refine ⟨hc, h.toAdmissible.congr (fun _ hp => congrArg Prod.fst (e hp)), ?_⟩
  exact gauged_congr bg (cm_gauging h.cm h.cm_c hf) (cm_gauging hc.cm hc.cm_c hf)
    (gauging_congr h.toChange hc e) h.gauged

lemma initial [EdgeAPI] [StabilizerAPI] (bg : Ambient) (src : Source R f) (ht : t ∈ Ico 0 R)
    (e : EqOn f pump (through t)) : Solution R f t 0 0 := by
  refine ⟨change_zero, admissible_zero ht.2, ?_⟩
  have h : EqOn (gauging 0 0 f) f (through t) := by
    intro p hp
    refine gauging_id cm_const cm_const src.smooth (slab_thick t) (eqOn_refl ..)
      ?_ hp (src.good _ (through_mono ht.2.le hp))
    exact fun q hq => (bg.zero q).symm.trans (congrArg Phase.c (e hq).symm)
  exact gauged_congr bg bg.smooth (cm_gauging cm_const cm_const src.smooth)
    (h.trans e).symm (gauged_pump bg)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Map
