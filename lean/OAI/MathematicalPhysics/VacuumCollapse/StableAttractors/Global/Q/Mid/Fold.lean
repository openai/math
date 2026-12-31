module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Mid.Stage
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthLocal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSavings
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Drift.CalcSymTransition
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLocalInducedAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorNaturality
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.AFData.GlobalPAFEndEst
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.AFData.GlobalPAFReg
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.MidInverse
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q1Local
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalRFoldAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalRTrackAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EarlySlab.GlobalRTrimAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntCompose
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntEmbedding
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntLocal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobProductsNemy

/-!
# Preparing wave data at the fold

Two exported results:
* `fold`: corrected data through a post margin, in box coordinates
  (produces `Folded` and `Labels`).
* `cap`: taper back to reference data; ready for wave stability
  (produces `Plan`).

Organization:
* Building blocks: raw data (z coordinates); rim geometry;
  radial relabeling needed to pass to x (box coordinates).
* Perturbation with quantitative assumptions (`Kit`), concluding
  with `Kit.fold`.
* Derive `Kit` from the inputs and conclude `fold`.
* Taylor cutoff estimate, tapering, `cap`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Mid

open scoped Accelerate FastAdditive

noncomputable section

set_option autoImplicit false

/-!
# Building blocks at the fold
-/

open Set Filter Topology SmoothStep
open Cyl (rad)

/-! ## Data germs -/

/-- Proper data of level J. -/
structure Fit (J : ℕ) (a : Data) (z : X 3) : Prop where
  shape : ∀ᶠ y in 𝓝 z, GoodDataAt a y
  level : HAt J a.1 z ∧ HAt (J-1) a.2 z

/-- Including constraints. -/
structure FitVac (J : ℕ) (a : Data) (z : X 3) : Prop extends Fit J a z where
  vac : ConstraintsAt 0 a.1 a.2 z

section

variable {J : ℕ} {a b : Data} {z : X 3}

theorem Fit.good (h : Fit J a z) : GoodDataAt a z :=
  h.shape.self_of_nhds

theorem Fit.congr (h : Fit J a z) (he : b.eval =ᶠ[𝓝 z] a.eval) :
    Fit J b z := by
  refine ⟨?_, h.level.1.congr (data_fst he.symm), h.level.2.congr (data_snd he.symm)⟩
  filter_upwards [h.shape, he] with _ hg he using hg.congr he

theorem FitVac.congr (h : FitVac J a z) (he : b.eval =ᶠ[𝓝 z] a.eval) :
    FitVac J b z :=
  ⟨h.toFit.congr he, constraints_germ h.vac he⟩

theorem Fit.reg (h : Fit J a z) {k : ℕ} (hk : k + 3 ≤ J) :
    CAt k a.eval z :=
  (h.level.1.cAt (by omega)).prodMk (h.level.2.cAt (by omega))

variable {F : X 3 → X 3}

theorem GoodDataAt.pull (h : GoodDataAt a (F z)) (hd : (jac F z).det ≠ 0) :
    GoodDataAt (a.pull F) z :=
  ⟨h.1.pull hd, h.2.pull _⟩

theorem FitVac.con (h : FitVac J a (F z)) (hJ : 5 ≤ J)
    (hF : CAt 3 F z) (hd : (jac F z).det ≠ 0) :
    ConstraintsAt 0 (a.pull F).1 (a.pull F).2 z :=
  (constraints_pull
    ⟨h.level.1.cAt (k := 2) (by omega), h.shape.mono (fun _ hg => hg.1.symm), h.good.1.det⟩
    (h.level.2.cAt (k := 1) (by omega)) hF hd).mpr h.vac

private theorem hAt_pull {n : ℕ} {f : X 3 → Mat 3}
    (h : HAt n f (F z)) (hn : 3 ≤ n)
    (hF : CAt ⊤ F z) (hd : (jac F z).det ≠ 0) :
    HAt n (pullMetric F f) z := by
  have hi : Function.Injective (fderiv ℝ F z) := by
    intro v w he
    exact Mat.det_ne_iff.mp hd (by rw [jac_mv, jac_mv]; exact he)
  have hj : CAt n (jac F) z := jac_reg (hF.lower le_top)
  have hc := (h.comp (hF.lower le_top).hAt hi (by omega)).prod hj.hAt
  exact hc.postcomp (by omega) (CAt.lower Mat.smooth_pull.contDiffAt le_top)

theorem FitVac.pull (h : FitVac J a (F z)) (hJ : 5 ≤ J)
    (hF : CAt ⊤ F z) (hd : ∀ᶠ y in 𝓝 z, (jac F y).det ≠ 0) :
    FitVac J (a.pull F) z := by
  have hi := hd.self_of_nhds
  refine ⟨⟨?_, hAt_pull h.level.1 (by omega) hF hi, hAt_pull h.level.2 (by omega) hF hi⟩,
    h.con hJ (hF.lower le_top) hi⟩
  filter_upwards [hd, hF.continuousAt.eventually h.shape] with _ hd hg using hg.pull hd

theorem data_congr {G : X 3 → X 3} (a : Data) (he : F =ᶠ[𝓝 z] G) :
    (a.pull F).eval z = (a.pull G).eval z := by
  simp only [CData.eval, CData.pull, pullMetric, jac_congr he, he.self_of_nhds]

theorem Opp.data {G : X 3 → X 3} (h : Opp 950 F G z) (a : Data) :
    ((a.pull G).pull F).eval =ᶠ[𝓝 z] a.eval := by
  filter_upwards [h.around (by decide)] with x h
  rw [← CData.pull_comp _ (h.reg.diff (by decide)) (h.back.diff (by decide)),
    data_congr a h.left, CData.pull_id]

end

theorem valid_fit {J : ℕ} {v : AFData} (hv : v.Valid J) (x : X 3) :
    FitVac J v.data x :=
  ⟨⟨Eventually.of_forall (fun _ => ⟨hv.pos _, hv.symm _⟩), hv.hAt _⟩, hv.constraints x⟩

/-! ## Raw data

Glue through the tangency at s = .005; both pieces agree also
on an open band following it. Keep the folded data on a margin
through the horizon. We have full regularity there; constraints for
now only hold pre-edge.
-/

structure Offered (J : ℕ) (E : EarlySlab) (v : AFData) : Prop where
  high : 1000 ≤ J
  early : E.Sound 0 J
  valid : v.Valid J
  match_ball : EqOn v.data.eval E.data.eval (Cyl.ball 1)

def raw (E : EarlySlab) (v : AFData) : Data :=
  datum fun z =>
    if Fold.s z < 0.02 then E.foldData.eval z
    else (v.data.pull Fold.launch).eval z

theorem raw_fold {E : EarlySlab} {v : AFData} {z : X 3} (hi : Fold.s z < 0.02) :
    (raw E v).eval z = E.foldData.eval z := by rw [raw, datum_eval, ite_eq_left hi]

theorem fold_germ {E : EarlySlab} {v : AFData} {z : X 3} (hi : Fold.s z < 0.02) :
    (raw E v).eval =ᶠ[𝓝 z] E.foldData.eval := by
  filter_upwards [Fold.continuous_s.continuousAt.eventually (gt_mem_nhds hi)]
    with _ hz using raw_fold hz

namespace Offered

variable {J : ℕ} {E : EarlySlab} {v : AFData} (h : Offered J E v) {z : X 3}
include h

theorem reg : E.Regular := h.early.toRegular

theorem late_mem (hz : Fold.width ≤ Fold.s z) : z ∈ E.face :=
  h.reg.mem_face (le_trans (by norm_num [Fold.width]) hz)

omit h in
theorem late_r (hz : Fold.width ≤ Fold.s z) : -Fold.r0 < Fold.s z :=
  lt_of_lt_of_le (by norm_num [Fold.r0, Fold.width]) hz

theorem joint (lo : Fold.width ≤ Fold.s z) (hi : Fold.s z < 0.02) :
    E.foldData.eval z = (v.data.pull Fold.launch).eval z := by
  rw [h.reg.foldData_eq lo hi]
  symm
  apply CData.pull_congr
  apply h.match_ball
  change len (Fold.launch z) ≤ 1
  rw [Fold.len_launch (late_r lo).le, Fold.r0]
  linarith only [hi]

theorem late (lo : Fold.width ≤ Fold.s z) :
    (raw E v).eval z = (v.data.pull Fold.launch).eval z := by
  rw [raw, datum_eval]
  split
  next hi => exact h.joint lo hi
  · rfl

theorem late_germ (lo : Fold.width < Fold.s z) :
    (raw E v).eval =ᶠ[𝓝 z] (v.data.pull Fold.launch).eval := by
  filter_upwards [Fold.continuous_s.continuousAt.eventually (lt_mem_nhds lo)]
    with y (hy : Fold.width < Fold.s y) using h.late hy.le

theorem late_fit (lo : Fold.width < Fold.s z) : FitVac J (raw E v) z := by
  apply FitVac.congr _ (h.late_germ lo)
  apply (valid_fit h.valid _).pull (le_trans (by decide) h.high)
    (Fold.launch_reg (h.reg.face_pos (h.late_mem lo.le)))
  filter_upwards [Fold.continuous_s.continuousAt.eventually
    (lt_mem_nhds (late_r lo.le))] with _ hz using Fold.det_launch hz

theorem fit (lo : -0.95 < Fold.s z) : Fit J (raw E v) z := by
  rcases lt_or_ge (Fold.s z) 0.02 with hi | hi
  · have hz : Fold.s z ∈ Ioo (-0.95) 0.02 := ⟨lo, hi⟩
    apply Fit.congr _ (fold_germ hi)
    refine ⟨?_, h.early.foldData_hAt (le_trans (by decide) h.high) hz⟩
    filter_upwards [Fold.continuous_s.continuousAt.eventually
      (isOpen_Ioo.mem_nhds hz)] with _ hz using ⟨h.reg.foldData_pos hz, h.reg.foldData_symm hz⟩
  · exact (h.late_fit (lt_of_lt_of_le (by norm_num [Fold.width]) hi)).toFit

theorem low (hz : z ∈ E.face) : -0.95 < Fold.s z :=
  lt_trans (by norm_num) (h.reg.face_bound hz)

theorem vac (hz : z ∈ E.face) : FitVac J (raw E v) z := by
  rcases lt_or_ge (Fold.s z) 0.02 with hi | hi
  · exact ⟨h.fit (h.low hz),
      constraints_germ (h.early.foldData_constraints hz hi) (fold_germ hi)⟩
  · exact h.late_fit (lt_of_lt_of_le (by norm_num [Fold.width]) hi)

end Offered

/-! ## The rim and its defining function -/

def rim (E : EarlySlab) (θ : X 3) := 2 + E.sEdge θ

def cut (E : EarlySlab) (z : X 3) := rim E (ang z) - len z

def onRim (E : EarlySlab) : Set (X 3) := {z | cut E z = 0}

theorem cut_nonpos {E : EarlySlab} {z : X 3} :
    cut E z ≤ 0 ↔ z ∈ E.face := by
  change _ ↔ E.sEdge (ang z) ≤ Fold.s z
  unfold cut rim Fold.s
  rw [sub_nonpos, add_comm, ← le_sub_iff_add_le]

theorem edge_eq {E : EarlySlab} {z : X 3} :
    rim E (ang z) = len z ↔ E.sEdge (ang z) = Fold.s z := by
  unfold rim Fold.s
  rw [add_comm, eq_sub_iff_add_eq]

theorem on_rim {E : EarlySlab} {z : X 3} :
    z ∈ onRim E ↔ rim E (ang z) = len z :=
  sub_eq_zero

theorem rim_face {E : EarlySlab} {z : X 3} (hz : z ∈ onRim E) : z ∈ E.face :=
  (edge_eq.mp (on_rim.mp hz)).le

namespace Offered

variable {J : ℕ} {E : EarlySlab} {v : AFData} (h : Offered J E v) {z : X 3}
include h

theorem size (θ : X 3) : rim E θ ∈ Ioo (1.21 : ℝ) 1.23 := by
  obtain ⟨lo, hi⟩ := h.reg.sEdge_bound θ
  unfold rim; constructor <;> linarith

theorem rim_pos (θ : X 3) : 0 < rim E θ :=
  lt_trans (by norm_num) (h.size θ).1

theorem rim_reg (hz : len z = 1) : CAt 100 (rim E) z :=
  contDiffAt_const.add (h.reg.sEdge_reg (by rw [hz]; exact one_pos))

theorem good_rim : Rim (rim E) :=
  ⟨fun _ => h.rim_pos _, fun hu => (h.rim_reg hu).continuousAt⟩

theorem cut_reg (hz : 0 < len z) : CAt 100 (cut E) z :=
  ((h.rim_reg (unit_ang hz)).comp z
    (contDiffAt_ang (len_pos.mp hz))).sub (reg_len hz)

theorem cut_deriv (hz : 0 < len z) : fderiv ℝ (cut E) z ≠ 0 := by
  have d : HasDerivAt (fun r : ℝ => r • z) z 1 := by
    simpa using (hasDerivAt_id' (1 : ℝ)).smul_const z
  have e : (cut E) ∘ (fun r : ℝ => r • z) =ᶠ[𝓝 1]
      fun r => rim E (ang z) - r * len z := by
    filter_upwards [lt_mem_nhds (one_pos (α := ℝ))] with r (hr : 0 < r)
    rw [Function.comp_apply, cut, ang_smul hr, len_smul, abs_of_pos hr]
  intro he
  have dc : HasFDerivAt (cut E) (0 : X 3 →L[ℝ] ℝ) ((1 : ℝ) • z) := by
    rw [one_smul, ← he]
    exact ((h.cut_reg hz).diff (by decide)).hasFDerivAt
  have hu := (dc.comp_hasDerivAt 1 d).unique
    ((((hasDerivAt_id' (1 : ℝ)).mul_const (len z)).const_sub (rim E (ang z))).congr_of_eventuallyEq e)
  rw [zero_apply, one_mul] at hu
  exact hz.ne (by linarith only [hu])

theorem rim_ray {θ : X 3} (hθ : len θ = 1) : rim E θ • θ ∈ onRim E := by
  rw [on_rim, ang_ray hθ (h.rim_pos _), len_ray hθ (h.rim_pos _)]

theorem compact : IsCompact (onRim E) := by
  have he : onRim E = (fun θ => rim E θ • θ) '' shell 3 := by
    ext z
    constructor
    · intro hz
      exact ⟨ang z, unit_ang (h.reg.face_pos (rim_face hz)), by
        simp only [on_rim.mp hz, len_smul_ang]⟩
    · rintro ⟨θ, hθ, rfl⟩
      exact h.rim_ray hθ
  rw [he]
  exact (isCompact_shell 3).image_of_continuousOn (fun _ hz =>
    ((h.good_rim.cont hz).smul continuousAt_id).continuousWithinAt)

theorem rim_le (hz : z ∈ onRim E) : len z ≤ 2 := by
  rw [← on_rim.mp hz]
  exact (h.size _).2.le.trans (by norm_num)

theorem beyond_face : z ∈ beyond (rim E) ↔ z ∈ E.face := by
  rw [← cut_nonpos, cut, sub_nonpos]
  exact ⟨fun hz => hz.2, fun hz => ⟨(h.rim_pos _).trans_le hz, hz⟩⟩

end Offered

/-! ## Moving the label to match the perturbed edge -/

open RefBox (mark)

/-- Adjust radii by the edge shift, with compact cutoff. -/
def shift (E₀ E : EarlySlab) (z : X 3) :=
  len z + (step 1 1.2 (len z) - step 2 3 (len z)) * (cut E z - cut E₀ z)

/-- x → z and its proposed inverse. In the reference, from z
to x we have `mark w`, so we first use its inverse and then apply
the correction `mark (shift …)`. -/
def labels (w : X 3 → ℝ) (E₀ E : EarlySlab) : Labels where
  label := mark (shift E₀ E) ∘ unmark w
  loc := mark w ∘ unmark (shift E₀ E)

theorem shift_far (E₀ E : EarlySlab) {z : X 3} (hz : 3 < len z) :
    shift E₀ E =ᶠ[𝓝 z] len := by
  filter_upwards [continuous_len.continuousAt.eventually (lt_mem_nhds hz)]
    with y (hy : 3 < len y)
  rw [shift, step_one (by norm_num) (by linarith), step_one (by norm_num) hy.le,
    sub_self, zero_mul, add_zero]

theorem shift_top (E₀ E : EarlySlab) {θ : X 3} (hθ : len θ = 1) :
    Tendsto (fun r : ℝ => shift E₀ E (r • θ)) atTop atTop := by
  apply tendsto_id.congr'
  filter_upwards [eventually_gt_atTop (3 : ℝ)] with r hr
  have h := len_ray hθ (show 0 < r by linarith)
  exact h.symm.trans (shift_far E₀ E (h.symm ▸ hr)).self_of_nhds.symm

theorem shift_one (E₀ E : EarlySlab) {θ : X 3} (hθ : len θ = 1) :
    shift E₀ E ((1 : ℝ) • θ) = 1 := by
  rw [one_smul, shift, hθ, step_zero (by norm_num) le_rfl,
    step_zero (by norm_num) (by norm_num), sub_self, zero_mul, add_zero]

theorem Offered.shift_edge {J : ℕ} {E₀ : EarlySlab} {v₀ : AFData}
    (h : Offered J E₀ v₀) (E : EarlySlab) {θ : X 3} (hθ : len θ = 1) :
    shift E₀ E (rim E₀ θ • θ) = rim E θ := by
  obtain ⟨lo, hi⟩ := h.size θ
  rw [shift, cut, cut, ang_ray hθ (h.rim_pos _), len_ray hθ (h.rim_pos _),
    step_one (by norm_num) (by linarith), step_zero (by norm_num) (by linarith)]
  ring

/-- Transition to x coordinates, pre side. -/
structure Pre (L : Labels) (E : EarlySlab) : Prop where
  opp {x} : 1 ≤ len x → Opp 950 L.label L.loc x
  face : E.face = L.label '' preBand
  edge : ∀ z ∈ E.face, len (L.loc z) = 1 ↔ E.sEdge (ang z) = Fold.s z

theorem Pre.mem {L : Labels} {E : EarlySlab} (h : Pre L E)
    {x : X 3} (hx : 1 ≤ len x) : L.label x ∈ E.face := by
  rw [h.face]
  exact ⟨_, hx, rfl⟩

section

variable {L : Labels} {E : EarlySlab} {c : Data} {v : AFData}

theorem Pre.agree (h : Pre L E) (hc : EqOn c.eval (raw E v).eval E.face)
    {x : X 3} (hx : 1 < len x) :
    (c.pull L.label).eval =ᶠ[𝓝 x] ((raw E v).pull L.label).eval := by
  filter_upwards [continuous_len.continuousAt.eventually (lt_mem_nhds hx)]
    with y (hy : 1 < len y)
  exact CData.pull_congr (hc (h.mem hy.le))

theorem Pre.ok (h : Pre L E) {J : ℕ} (ho : Offered J E v)
    (hc : EqOn c.eval (raw E v).eval E.face) {δ : ℝ}
    (ht : ∀ x ∈ wideBand δ, Opp 950 L.label L.loc x ∧ FitVac J c (L.label x)) :
    L.OK J E v δ (c.pull L.label) := by
  have he : EqOn ((c.pull L.label).pull L.loc).eval (raw E v).eval E.face := by
    intro z hz
    apply Eq.trans _ (hc hz)
    rw [h.face] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    exact ((h.opp hx).symm.data c).self_of_nhds
  refine ⟨ho.early, fun x hx => ho.match_ball (show len x ≤ 1 from hx.trans (by norm_num)),
    fun _ hx => (ht _ hx).1.reg.lower (by decide), ?_, fun _ hx => (ht _ hx).1.eq,
    ?_, h.face, h.edge, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (ht _ hx).1.back.lower (by decide)
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨o, hv⟩ := ht _ hx
    exact (hv.congr (o.symm.data c)).level
  · intro z hz hi
    rw [he hz, raw_fold (lt_of_le_of_lt hi (by norm_num))]
  · intro z lo
    exact ⟨ho.late_mem lo, ((he (ho.late_mem lo)).trans (ho.late lo)).symm⟩

end

/-! ## Helpers, including moving tail errors -/

theorem pull_err {k : ℕ} {ε : ℋ ℝ} {x : ℋ (X 3)}
    {a b : ℋ Data} {F : ℋ (X 3 → X 3)}
    (he : Cv ε 0)
    (h : OB k (a.eval - b.eval) (F x) ε)
    (hf : OB (↑(k+1)) F x 1) :
    OB k ((a.pull F).eval - (b.pull F).eval) x ε := by
  have ht : Twin k ε (a-b).eval (0 : Data).eval (F x) (F x) := by
    change Twin k ε (a.eval - b.eval) (fun _ => 0) (F x) (F x)
    apply Twin.of_error he (Gauge.Sym.fixed 0)
    simpa only [sub_zero]
  apply (ht.pull_data hf.refl).error.congr
  evt []
  refine Eventually.of_forall fun z => ?_
  simp [CData.eval, CData.pull, pullMetric]

theorem rescale_pull_germ {D : ℝ} {a c : Data} {F : X 3 → X 3} {x : X 3}
    (hd : 0 < D) (hF : CAt 1 F (D • x))
    (hc : c.eval =ᶠ[𝓝 (D • x)] (a.pull F).eval) :
    (rescaleData D c).eval =ᶠ[𝓝 x] ((rescaleData D a).pull (dil_chart D F)).eval := by
  apply (rescale_congr hc).trans
  have ht : ContinuousAt (fun x => D • x) x := by fun_prop
  filter_upwards [ht.eventually (hF.ev (by decide))] with _ hz
  exact rescale_pull hd a hz.diff1

theorem rescale_error {k : ℕ} {ε D : ℋ ℝ} {x : ℋ (X 3)}
    {a b c d : ℋ Data} {F : ℋ (X 3 → X 3)}
    (he : Cv ε 0) (hd : Ev (0 < D))
    (h : OB k ((rescaleData D a).eval - (rescaleData D b).eval) (dil_chart D F x) ε)
    (hf : OB (↑(k+1)) (dil_chart D F) x 1)
    (hc : Ev (CAt 1 F (D • x) ∧
      c.eval =ᶠ[𝓝 (D • x)] (a.pull F).eval ∧
      d.eval =ᶠ[𝓝 (D • x)] (b.pull F).eval)) :
    OB k ((rescaleData D c).eval - (rescaleData D d).eval) x ε := by
  apply (pull_err he h hf).congr
  evt [hd, hc]
  exact (rescale_pull_germ hd hc.1 hc.2.1).sub (rescale_pull_germ hd hc.1 hc.2.2)

theorem twin_cv {A F ι : Type}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [Axes A ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} {ε : ℋ ℝ} {f : ℋ (A → F)} {g : A → F} {x : ℋ A} {x₀ : A}
    (h : Twin k ε f g x x) (hx : Cv x x₀) (hg : CAt k g x₀) :
    CvJet k f x g x₀ :=
  ⟨h.ob.uc, hg, fun w hw => (h.jet w (by exact_mod_cast hw)).left
    ((CvJet.fixed hg hx).cv w hw)⟩

theorem pre_mem {x : X 3} (hx : 1 ≤ len x) : x ∈ beyond (fun _ => 1) :=
  ⟨one_pos.trans_le hx, hx⟩

/-! # Perturbing through the rim -/

/-! ## The kit for a sequence of inputs

After extracting estimates from the tracking launch and AF gap,
the local-model and Sobolev norms drop out of the perturbation
problem. We retain full-level regularity.
-/

structure Kit (J : ℕ) (δ : ℋ ℝ) (B : RefBox) (w : X 3 → ℝ)
    (E₀ : EarlySlab) (E : ℋ EarlySlab) (v₀ : AFData) (v : ℋ AFData) : Prop where
  small : Tiny δ
  box : B.Valid
  marking : B.Marked E₀ v₀ w
  model : Offered 1000 E₀ v₀
  now : Ev (Offered J E v)
  edge {θ : ℋ (X 3)} {θ₀ : X 3} : Cv θ θ₀ → Ev (len θ = 1) →
    Twin 950 (δ ^ 1000) (rim E) (rim E₀) θ θ
  compact {z : ℋ (X 3)} {z₀ : X 3} : Cv z z₀ → -0.95 < Fold.s z₀ →
    Twin 950 (δ ^ 1000) (raw E v).eval (raw E₀ v₀).eval z z
  tail {D : ℋ ℝ} {z : ℋ (X 3)} {z₀ : X 3} :
    Follows D atTop → Cv z z₀ → 0 < len z₀ →
    OB 950 ((rescaleData D (raw E v)).eval -
      (rescaleData D (raw E₀ v₀)).eval) z (err (δ ^ 1000) D)

namespace Kit

variable {J : ℕ} {δ : ℋ ℝ} {B : RefBox} {w : X 3 → ℝ}
  {E₀ : EarlySlab} {E : ℋ EarlySlab} {v₀ : AFData} {v : ℋ AFData}
  (k : Kit J δ B w E₀ E v₀ v)
include k

theorem high : 1000 ≤ J := by
  obtain ⟨_, h⟩ := k.now.exists
  exact h.high

/-! ## Box correspondence in the model -/

theorem stamp : Stamp w (rim E₀) (fun _ => 1) where
  source := k.model.good_rim
  target := rim_const one_pos
  rises hz := by
    have hf := k.model.beyond_face.mp hz
    exact ⟨(k.marking.smooth _ hf).lower (by decide), k.marking.incr _ hf⟩
  edge hθ := by
    have hr := k.model.rim_ray hθ
    exact k.marking.edge _ (rim_face hr) (edge_eq.mp (on_rim.mp hr))
  top := mark_top k.marking.toGoodMark

section

variable {x z : X 3}

theorem back_face (hx : 1 ≤ len x) : unmark w x ∈ E₀.face :=
  k.model.beyond_face.mp (k.stamp.back (pre_mem hx))

theorem back_rim (hx : len x = 1) : unmark w x ∈ onRim E₀ :=
  on_rim.mpr ((k.stamp.edge_back (pre_mem hx.ge)).mpr hx.symm)

theorem seed (hz : z ∈ E₀.face) :
    (raw E₀ v₀).eval z = ((slice B.g 0).pull (mark w)).eval z := by
  have hm : (raw E₀ v₀).eval z = (induced (RefBox.seed w) B.g).eval z := by
    rcases le_total (Fold.s z) 0.01 with h | h
    · exact (raw_fold (lt_of_le_of_lt h (by norm_num))).trans (k.marking.fold _ hz h)
    · have hw : Fold.width ≤ Fold.s z := le_trans (by norm_num [Fold.width]) h
      exact (k.model.late hw).trans (k.marking.launch _ hz hw)
  have hb := k.model.beyond_face.mpr hz
  have ho := k.stamp.opp hb
  have hp : X.cons (0 : ℝ) (mark w z) ∈ B.domain := by
    refine ⟨?_, ?_⟩
    · simpa using time_zero k.box
    · rw [Cyl.rad, X.tail_cons]
      exact lt_of_lt_of_le (sub_lt_self _ k.box.small.1) (k.stamp.maps hb).2
  rw [hm]
  exact slice_pre ((ref_temporalAt k.box hp).of_le (by decide))
    (ho.reg.lower (by decide)) (ho.det (by decide))

theorem slice_eq (hx : 1 ≤ len x) :
    (slice B.g 0).eval x = ((raw E₀ v₀).pull (unmark w)).eval x :=
  (((k.stamp.inv (pre_mem hx)).data _).self_of_nhds).symm.trans
    (CData.pull_congr (k.seed (k.back_face hx)).symm)

theorem slice_germ (hx : 1 < len x) :
    (slice B.g 0).eval =ᶠ[𝓝 x] ((raw E₀ v₀).pull (unmark w)).eval := by
  filter_upwards [continuous_len.continuousAt.eventually (lt_mem_nhds hx)]
    with y (hy : 1 < len y) using k.slice_eq hy.le

end

/-! ## Comparing the rims -/

theorem twin_cut {z : ℋ (X 3)} {z₀ : X 3} (hz : Cv z z₀) (hp : 0 < len z₀) :
    Twin 950 (δ ^ 1000) (cut E) (cut E₀) z z := by
  have hp' : Ev (0 < len z) := (cv_len hz).ev (lt_mem_nhds hp)
  have he := k.edge (hz.post (continuousAt_ang (len_pos.mp hp)))
    (hp'.mono fun h => unit_ang h)
  exact (he.comp (Twin.fixed ang (.refl hz) hz (contDiffAt_ang (len_pos.mp hp)))).sub
    (Twin.fixed len (.refl hz) hz (reg_len hp))

theorem cut_cv {z : ℋ (X 3)} {z₀ : X 3} (hz : Cv z z₀) (hp : 0 < len z₀) :
    CvJet 1 (cut E) z (cut E₀) z₀ :=
  twin_cv ((k.twin_cut hz hp).lower (k := 950) (by decide : 1 ≤ 950))
    hz ((k.model.cut_reg hp).lower (by decide))

/-! ## Directed correction -/

/-- Corrected data in z coordinates. -/
structure Cured (J : ℕ) (E₀ : EarlySlab) (E : ℋ EarlySlab) (v : ℋ AFData)
    (c : ℋ Data) : Prop where
  agree : Ev (EqOn c.eval (raw E v).eval E.face)
  around {z : ℋ (X 3)} {z₀ : X 3} :
    Cv z z₀ → z₀ ∈ onRim E₀ → Ev (FitVac J c z) ∧ OB 940 c.eval z 1

theorem cure : ∃ c : ℋ Data, Cured J E₀ E v c := by
  classical
  let W := {z | -0.95 < Fold.s z}
  have hp {z} (hz : z ∈ W) : 0 < len z := Fold.len_pos_of_s (lt_trans (by norm_num) hz)
  have hi : onRim E₀ ⊆ W := fun _ h => k.model.low (rim_face h)
  have hj : 940 + 4 ≤ J := le_trans (by decide) k.high
  obtain ⟨U, ho, hU, _, a, he, hb⟩ := directed hj 0 k.model.compact
    (fun z hz => ((norm_le_len z).trans (k.model.rim_le hz)).trans_lt (by norm_num))
    (isOpen_lt continuous_const Fold.continuous_s) hi
    (c₀ := cut E₀) (c := cut E) (d₀ := raw E₀ v₀) (d := raw E v)
    (fun z z₀ hw hz =>
      let hc := twin_cv (k.compact hz hw) hz ((k.model.fit hw).reg (by decide))
      ⟨k.cut_cv hz (hp hw), hc.fst.lower (by decide), hc.snd.lower (by decide)⟩)
    (fun _ h => ⟨h, k.model.cut_deriv (hp (hi h))⟩)
    (fun _ h => (k.model.fit h).good.1)
    (k.now.mono fun h _ hw =>
      let f := h.fit hw
      ⟨f.good.1, f.good.2, f.level.1, f.level.2, fun h' => (h.vac (cut_nonpos.mp h')).vac⟩)
  -- Arbitrary splice with raw data: will give the desired germs
  -- where we need them, since agreement holds throughout pre and
  -- U contains a fixed collar.
  let c : ℋ Data := datum fun z => if z ∈ U then a.eval z else (raw E v).eval z
  refine ⟨c, ?_, ?_⟩
  · evt [he]
    intro z hz
    simp only [c, datum_eval]
    split
    next hu =>
      obtain ⟨h1, h2⟩ := (he z hu).2.2.2.2.2 (cut_nonpos.mpr hz)
      exact Prod.ext h1 h2
    · rfl
  intro z z₀ hz hr
  have hu : Ev (z ∈ U) := hz.ev (ho.mem_nhds (hU hr))
  have hc : Ev (c.eval =ᶠ[𝓝 z] a.eval) := by
    evt [hu]
    filter_upwards [ho.mem_nhds hu] with y hy
    simp only [c, datum_eval, ite_eq_left hy]
  obtain ⟨h1, h2⟩ := hb z hu
  refine ⟨?_, (h1.prodMk h2).congr hc⟩
  evt [hu, he, hc]
  obtain ⟨_, _, hh, hh', con, _⟩ := he _ hu
  apply FitVac.congr _ hc
  refine ⟨⟨?_, hh, hh'⟩, con⟩
  filter_upwards [ho.mem_nhds hu] with _ hy using ⟨(he _ hy).1, (he _ hy).2.1⟩

/-! ## Relabeling, including post margin

Prove that:
* The shift works as a radial diffeomorphism, on two ranges:
  from the reference face to the actual one (fine matching);
  and from the exterior of the unit ball to itself (fixed region
  larger than either face).
* Consequently `labels` works on pre.
* At and a little past the rim we can use the fixed-region statement
  to get coordinate changes, and are still within the corrected zone.
-/

theorem twin_shift {z : ℋ (X 3)} {z₀ : X 3} (hz : Cv z z₀) (hp : 0 < len z₀) :
    Twin 950 (δ ^ 1000) (shift E₀ E) len z z := by
  have ha : Twin 950 (δ ^ 1000) len len z z :=
    Twin.fixed len (.refl hz) hz (reg_len hp)
  have hc := k.twin_cut hz hp
  apply (ha.add (((ha.post _ (step_contDiff 1 1.2)).sub
    (ha.post _ (step_contDiff 2 3))).mul (hc.sub (hc.symm.trans hc)))).congr_right
  simp

omit k in
private theorem len_deriv {z : X 3} (hz : 0 < len z) :
    0 < fderiv ℝ len z (ang z) := by
  rw [fderiv_len_ang (len_pos.mp hz), dot_of_mem_shell (unit_ang hz)]
  exact one_pos

theorem shift_rises :
    Ev (∀ z : X 3, 1 ≤ len z → Rises (shift E₀ E) z) := by
  refine Ev.forall_iff.mpr fun z => Ev.imp_iff.mpr fun hz => ?_
  by_cases h : Ev (3 < len z)
  · evt [h, hz]
    have hp := one_pos.trans_le hz
    have he := shift_far E₀ E h
    exact ⟨(reg_len hp).congr he, by rw [he.fderiv_eq]; exact len_deriv hp⟩
  obtain ⟨z₀, _, cv⟩ := exists_cv_mem (x := z) (isCompact_len_le 3 3)
    ((Ev.not_iff.mpr h).mono fun h => le_of_not_gt h)
  have hp := one_pos.trans_le (cv_le cv_const (cv_len cv) hz)
  have ht := k.twin_shift cv hp
  have hc := twin_cv ht cv (reg_len hp)
  have hd := (hc.fderiv_cv (by decide)).clm_apply
    (cv.post (continuousAt_ang (len_pos.mp hp)))
  evt [ht.reg, hd.ev (lt_mem_nhds (len_deriv hp))] with hr hp
  exact ⟨hr, hp⟩

theorem shift_stamp_wide :
    Ev (Stamp (shift E₀ E) (fun _ => 1) (fun _ => 1)) := by
  evt [k.shift_rises] with hr
  exact ⟨rim_const one_pos, rim_const one_pos, fun hz => hr _ hz.2,
    shift_one E₀ E, shift_top E₀ E⟩

theorem shift_stamp :
    Ev (Stamp (shift E₀ E) (rim E₀) (rim E)) := by
  evt [k.shift_rises, k.now] with hr h
  exact ⟨k.model.good_rim, h.good_rim,
    fun hz => hr _ ((le_trans (by norm_num) (k.model.size _).1.le).trans hz.2),
    k.model.shift_edge E, shift_top E₀ E⟩

theorem twin_label {x : ℋ (X 3)} {x₀ : X 3} (hx : Cv x x₀) (h₀ : 1 ≤ len x₀) :
    Twin 950 (δ ^ 1000) (labels w E₀ E).label (unmark w) x x := by
  have hu := (k.stamp.inv (pre_mem h₀)).reg
  have hz := hx.post hu.continuousAt
  have hp := (k.stamp.back (pre_mem h₀)).1
  have hs := (k.twin_shift hz hp).smul (Twin.fixed ang (.refl hz) hz
    (contDiffAt_ang (len_pos.mp hp)))
  have ho : OB 950 (unmark w) x 1 := ob_fixed (k := 950) hx hu
  apply (hs.comp ho.refl).congr_right
  simp [len_smul_ang]

theorem cv_label {x : ℋ (X 3)} {x₀ : X 3} (hx : Cv x x₀) (h₀ : 1 ≤ len x₀) :
    Cv ((labels w E₀ E).label x) (unmark w x₀) :=
  (k.twin_label hx h₀).val.left (hx.post (k.stamp.inv (pre_mem h₀)).reg.continuousAt)

theorem pre : Ev (Pre (labels w E₀ E) E) := by
  have s := k.stamp
  evt [k.now, k.shift_stamp] with h t
  constructor
  · intro x hx
    exact (t.opp (s.back (pre_mem hx))).comp (s.inv (pre_mem hx))
  · apply Subset.antisymm
    · intro z hz
      have he := h.beyond_face.mpr hz
      have hu := t.back he
      exact ⟨_, (s.maps hu).2, by
        simp only [labels, Function.comp_apply, (s.opp hu).eq, (t.inv he).eq]⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact h.beyond_face.mp (t.maps (s.back (pre_mem hx)))
  · intro z hz
    have he := h.beyond_face.mpr hz
    exact eq_comm.trans ((s.edge_to (t.back he)).trans ((t.edge_back he).trans edge_eq))

theorem opp_near {x : ℋ (X 3)} {x₀ : X 3} (hx : Cv x x₀) (h₀ : 1 ≤ len x₀) :
    Ev (Opp 950 (labels w E₀ E).label (labels w E₀ E).loc x) := by
  have h := k.stamp.inv (pre_mem h₀)
  have hi : 1 < len (unmark w x₀) :=
    lt_of_lt_of_le (lt_trans (by norm_num) (k.model.size _).1)
      (k.stamp.back (pre_mem h₀)).2
  have cv := cv_len (hx.post h.reg.continuousAt)
  evt [k.shift_stamp_wide, hx.ev (h.around (by decide)), cv.ev (lt_mem_nhds hi)]
    with t ho hm
  exact (t.opp (pre_mem (le_of_lt hm))).comp ho

theorem through {c : ℋ Data} (hc : Cured J E₀ E v c) :
    Ev (∀ x, 1 - 5 * δ < len x →
      Opp 950 (labels w E₀ E).label (labels w E₀ E).loc x ∧
      FitVac J c ((labels w E₀ E).label x)) := by
  refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => ?_
  by_cases hp : Ev (1 < len x)
  · evt [hp, k.pre, hc.agree, k.now] with hp h hc ho
    have op := h.opp hp.le
    refine ⟨op, (ho.vac (h.mem hp.le)).congr ?_⟩
    -- By the local inverse, the image stays in the face.
    have ht := op.back.continuousAt.tendsto
    rw [op.eq] at ht
    filter_upwards [op.right, ht.eventually
      (continuous_len.continuousAt.eventually (lt_mem_nhds hp))] with z e hz
    apply hc
    rw [id_eq] at e
    rw [← e]
    exact h.mem hz.le
  obtain ⟨x₀, hb, cv⟩ := exists_cv_mem (x := x) (isCompact_len_le 3 1)
    ((Ev.not_iff.mpr hp).mono fun h => le_of_not_gt h)
  have hl : Cv (1 - 5 * δ) 1 := by
    simpa using (tendsto_const_nhds (x := 1)).sub (k.small.cv.const_mul 5)
  have h₀ : 1 ≤ len x₀ := cv_le hl (cv_len cv) (hx.mono fun h => h.le)
  exact Ev.and_iff.mpr ⟨k.opp_near cv h₀,
    (hc.around (k.cv_label cv h₀) (k.back_rim (le_antisymm hb h₀))).1⟩

/-! ## Estimates in x coordinates, conclusion from kit -/

variable {c : ℋ Data} {x : ℋ (X 3)} {x₀ : X 3}

theorem collar (hc : Cured J E₀ E v c) (hx : Cv (len x) 1) :
    OB 940 (c.pull (labels w E₀ E).label).eval x 1 := by
  obtain ⟨x₀, h⟩ := limit_space hx.dom
  have he := tendsto_nhds_unique (cv_len h) hx
  have ha := (hc.around (k.cv_label h he.ge) (k.back_rim he)).2
  have hl := (k.twin_label h he.ge).ob
  exact (Twin.pull_data (k := 940) (ha.refl (ε := 1))
    ((hl.refl (k := 950)).lower (by decide))).ob

theorem near (hc : Cured J E₀ E v c) (hx : Cv x x₀) (hp : Ev (1 < len x)) :
    Twin 940 (δ ^ 1000) (c.pull (labels w E₀ E).label).eval (slice B.g 0).eval x x := by
  have h₀ : 1 ≤ len x₀ := cv_le cv_const (cv_len hx) (hp.mono fun h => h.le)
  have cv := hx.post (k.stamp.inv (pre_mem h₀)).reg.continuousAt
  have lo := k.model.low (k.back_face h₀)
  have ht := k.twin_label hx h₀
  have ha := (k.compact (k.cv_label hx h₀) lo).trans
    (Twin.fixed _ ht.val cv ((k.model.fit lo).reg (k := 951) (by decide)))
  apply (Twin.pull_data (ha.lower (by decide)) (ht.lower (by decide))).congr
  · evt [k.pre, hc.agree, hp] with h he hp
    exact h.agree he hp
  · evt [hp]
    exact k.slice_germ hp

variable {D : ℋ ℝ}

theorem ref_bound (hd : Wide D (len x₀)) (hx : Cv x x₀)
    (hp : Ev (1 < len (D • x))) :
    OB 940 (rescaleData D (slice B.g 0)).eval x 1 := by
  obtain ⟨β, hb⟩ := exists_base k.box
  have hw : Wide D (rad (X.cons 0 x₀)) := by simpa [Cyl.rad]
  obtain ⟨h, hs⟩ := hb.bound hw (cv_cons cv_const hx) (time_zero k.box)
  have ha := Twin.on_slice (k := 999) (h.refl (ε := 1)) hs (Close.refl hx)
  apply ((ha.lower (by decide : 940 ≤ 999)).ob).congr
  evt [hp, hd.pos] with hp hd
  rw [hb.slice_zoom k.box hd]
  exact rescale_congr (hb.slice_agree k.box hp).symm

-- On the tail the transition itself doesn't change.

theorem far_label {E' : EarlySlab} {y : X 3} (hy : 1 < len y)
    (hz : 3 < len (unmark w y)) :
    (labels w E₀ E').label =ᶠ[𝓝 y] unmark w := by
  filter_upwards [(k.stamp.inv (pre_mem hy.le)).reg.continuousAt.eventually
    (shift_far E₀ E' hz)] with _ he
  simp only [labels, Function.comp_apply, mark, he, len_smul_ang]

theorem close (hc : Cured J E₀ E v c) (hd : Wide D (len x₀)) (hx : Cv x x₀)
    (hp : Ev (1 < len (D • x))) :
    Twin 940 (err (δ ^ 1000) D)
      (rescaleData D (c.pull (labels w E₀ E).label)).eval
      (rescaleData D (slice B.g 0)).eval x x := by
  have he := ((k.small.pow (by decide : 0 < 1000)).err hd).cv
  have hb := k.ref_bound hd hx hp
  have pos := hd.pos
  cases hd with
  | compact cv hp' =>
    exact (twin_rescale cv (.refl hx) (k.near hc (cv.smul hx) hp)).mono (dom_err cv hp')
  | tail top h₀ =>
    obtain ⟨cv, ho⟩ := k.stamp.tail k.marking.toGoodMark top hx h₀
    apply Twin.of_error he hb
    refine rescale_error he pos ((k.tail top cv h₀).lower (by decide)) (ho.lower (by decide)) ?_
    evt [pos, hp, k.pre, hc.agree, (unscale_tail top cv h₀).ev (eventually_gt_atTop 3)]
      with pos hp p hc hz
    rw [dil_chart, smul_inv_smul₀ pos.ne'] at hz
    refine ⟨(k.stamp.inv (pre_mem hp.le)).reg.lower (by decide),
      (p.agree hc hp).trans ?_, k.slice_germ hp⟩
    filter_upwards [(k.far_label (E' := E) hp hz).eventuallyEq_nhds] with _ he using data_congr _ he

/-- Data at the fold, with map to intrinsic coordinates. -/
theorem fold :
    ∃ d : ℋ Data, Folded B δ d ∧ Ev (∃ L : Labels, L.OK J E v δ d) := by
  obtain ⟨c, hc⟩ := k.cure
  have ht := k.through hc
  refine ⟨c.pull (labels w E₀ E).label,
    ⟨?_, k.collar hc, k.close hc⟩, ?_⟩
  · evt [ht]
    intro x hx
    obtain ⟨o, h⟩ := ht x hx
    have hd := o.det (by decide)
    exact ⟨h.good.pull hd, h.con (le_trans (by decide) k.high) (o.reg.lower (by decide)) hd⟩
  · evt [k.pre, k.now, hc.agree, k.small.pos, ht] with p h hc hp ht
    exact ⟨_, p.ok h hc fun x (hx : 1 - δ < len x) => ht x (by linarith only [hx, hp])⟩

end Kit

/-!
# Extracting the fold kit from the tracking inputs
-/

section

open Cyl (Model Orbit LocalModel Launch Tracks Side slab early)
open EarlySlab (ofModel ofLaunch)

variable {J M : ℕ} {ε : ℋ ℝ} {z : ℋ (X 3)} {z₀ : X 3} {s : ℝ}

/-! ## Two cylinders -/

theorem twin_direct {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} {f : ℋ (X 4 → F)} {g : X 4 → F} {x : ℋ (X 4)} {x₀ : X 4}
    (he : Cv ε 0) (hx : Cv x x₀) (hg : CAt k g x₀)
    (hf : Ev (CAt k f x ∧ ∀ w : List (Fin 4), w.length ≤ k →
      ‖pds w f x - pds w g x‖ ≤ ε)) :
    Twin k ε f g x x := by
  have hc := CvJet.fixed hg hx
  refine ⟨hf.mono fun h => h.1, hc.uc k le_rfl, fun w hw => ?_⟩
  apply Close.of_error (hc.cv w (by exact_mod_cast hw)) he
  exact .of_le (hf.mono fun h => (h.2 w hw).trans (le_abs_self _))

variable {m : Model} {p : Orbit} {κ η : ℝ}

section
variable {l : ℋ Launch}
  (hm : LocalModel m p M J κ η) (hM : 201000 ≤ M) (hJ : 10 * M ≤ J)
  (he : Cv ε 0) (hl : Ev (Tracks m l M J 0 ε))
include hm hM he hl

theorem rim_twin (hz : Cv z z₀) (hu : Ev (len z = 1)) :
    Twin 950 ε (rim (ofLaunch l s)) (rim (ofModel m s)) z z := by
  have ht : Fold.r0 ≤ 0.49 := by norm_num [Fold.r0]
  have h₀ : len z₀ = 1 := tendsto_nhds_unique (cv_len hz) (cv_const.congr_ev
    (hu.mono fun h => h.symm))
  have hp : 0 < rad (X.cons Fold.r0 z₀) := by simp [Cyl.rad, h₀]
  have h : Twin 950 ε l.H m.H (X.cons Fold.r0 z) (X.cons Fold.r0 z) := by
    refine twin_direct he (cv_cons cv_const hz)
      ((hm.null.reg _ (mem_univ _) hp).lower (by exact_mod_cast (by omega : 950 ≤ M))) ?_
    evt [hl, hu]
    have hrad : rad (X.cons Fold.r0 z) = 1 := by simpa [Cyl.rad]
    have hi : 950 ≤ M-20 := by omega
    have hh := hl.null.reg (X.cons Fold.r0 z) ht (by rw [hrad]; exact one_pos)
    exact ⟨hh.lower (by exact_mod_cast hi), fun w hw => hl.horNear _ ht hrad w (hw.trans hi)⟩
  have hv : Twin 950 ε (X.cons Fold.r0) (X.cons Fold.r0) z z :=
    (Twin.fixed_const _).cons (Twin.id (.refl hz))
  exact (Twin.fixed_const 2).add
    ((Twin.fixed_const Fold.r0).sub ((Twin.fixed_const 1.5).sub (h.comp hv)))

include hJ

theorem pair_twin {x : ℋ (X 4)} {x₀ : X 4} {i : Side}
    (hx : Cv x x₀) (h₀ : x₀ ∈ slab (early i)) (h : Ev (x ∈ slab (early i))) :
    Twin 951 ε ((ofLaunch l s).pair i) ((ofModel m s).pair i) x x := by
  have hg : Twin 951 ε (l.g i) (m.g i) x x := by
    refine twin_direct he hx ((hm.good.good i _ h₀.1).smooth.lower
      (by exact_mod_cast (by omega : 951 ≤ J))) ?_
    evt [hl, h]
    exact ⟨(hl.good.good i _ h).smooth.lower (by exact_mod_cast (by omega : 951 ≤ J-3)),
      fun w hw => hl.near i _ h w (by omega)⟩
  let a := fun y => Real.exp (2 * m.scl i y)
  have hr : CAt ⊤ a x₀ := (contDiffAt_const.mul (hm.scale.reg i _ h₀.1)).exp
  have ha : Twin 951 ε a a x x := Twin.fixed a (.refl hx) hx (hr.lower le_top)
  apply ((Twin.fixed_const (s ^ 2)).smul (ha.smul hg)).congr_left
  evt [hl]
  change (fun y => (s ^ 2) • (Real.exp (2 * l.scl i y) • l.g i y)) =ᶠ[_] _
  rw [hl.converges.scale]

end

variable {E₀ : EarlySlab} {E : ℋ EarlySlab}

/-- Compact comparison of the early part. Use a single cylinder near
each point, uniformly across the sequence, via fold_model. -/
theorem arc_twin (h₀ : E₀.Regular) (h : Ev E.Regular)
    (hg : ∀ {x : ℋ (X 4)} {x₀ : X 4} {i : Side},
      Cv x x₀ → x₀ ∈ slab (early i) → Ev (x ∈ slab (early i)) →
      Twin 951 ε (E.pair i) (E₀.pair i) x x)
    (hz : Cv z z₀) (hi : Fold.s z₀ ∈ Ioo (-0.95) 0.02) :
    Twin 950 ε E.foldData.eval E₀.foldData.eval z z := by
  obtain ⟨i, F, _, ha⟩ := EarlySlab.Regular.fold_model hi
  obtain ⟨hf, hi₀, he⟩ := ha.self_of_nhds
  have hm := h₀.good.good i _ hi₀
  have hx := hz.post hf.continuousAt
  have hp : (pullMetric F (E₀.pair i) z₀).PosDef := by
    change ((induced F (E₀.pair i)).eval z₀).1.PosDef
    rw [← he E₀ h₀]
    exact h₀.foldData_pos hi
  have hi' : Ev (F z ∈ slab (early i)) := (hz.ev ha).mono fun h => h.2.1
  have hj : CAt 1 (jac F) z₀ := jac_reg (hf.lower le_top)
  have ht : Twin 950 ε (induced F (E.pair i)).eval (induced F (E₀.pair i)).eval z z :=
    Twin.induce (hg hx hi₀ hi')
      (Twin.fixed F (.refl hz) hz (hf.lower le_top)) (Twin.fixed_const dtCov)
      (hx.post hm.smooth.continuousAt) (hz.post hj.continuousAt) cv_const hm.temporal hp
  have ha' := hz.ev (eventually_eventually_nhds.mpr ha)
  apply ht.congr
  · evt [h, ha']
    filter_upwards [ha'] with _ hy using hy.2.2 E h
  · evt [ha']
    filter_upwards [ha'] with _ hy using hy.2.2 E₀ h₀

/-! ## AF data and the tail -/

variable {v₀ : AFData} {v : ℋ AFData} {D : ℋ ℝ}

structure LaunchGap (ε : ℋ ℝ) (v : ℋ AFData) (v₀ : AFData) : Prop where
  tiny : Tiny ε
  valid₀ : v₀.Valid 1000
  valid : Ev (v.Valid 1000)
  mass : Ev (v.mass = v₀.mass)
  gap : Ev (AFData.gap 1000 v v₀ ≤ ε)

theorem LaunchGap.ob (h : LaunchGap ε v v₀)
    (hd : Wide D (len z₀)) (hz : Cv z z₀) :
    OB 950 ((rescaleData D v.data).eval - (rescaleData D v₀.data).eval) z (err ε D) := by
  obtain ⟨h1, h2⟩ := AFData.ob_of_gap (i := 950) (by decide)
    h.valid (Ev.all h.valid₀) h.mass h.gap hd.pos (y := z)
    (by cases hd with
        | compact hc _ => exact Or.inl hc.dom
        | tail _ hp => exact Or.inr ((cv_len hz).lower_dom hp.ne'))
  have hu := (Gauge.Sym.const (Gauge.Dom.refl (a := D))).smul h2
  have hd' : ordinary.Dom (D * (D ^ (-5 / 2 : ℝ) * ε)) (D ^ (-3 / 2 : ℝ) * ε) := by
    apply Gauge.Dom.of_le
    evt [hd.pos] with hp
    rw [← mul_assoc, show (-3 / 2 : ℝ) = 1 + (-5 / 2) by norm_num, Real.rpow_add hp, Real.rpow_one]
    exact le_rfl
  simp only [show ∀ a b, err a b = b ^ (-3/2 : ℝ) * a from fun _ _ => mul_comm ..]
  apply (h1.prodMk (hu.mono hd')).congr
  evt []
  exact Eventually.of_forall fun y => by
    simp only [Pi.sub_apply, rescale_eval, shrinkData, smul_sub]; rfl

theorem LaunchGap.twin (h : LaunchGap ε v v₀) (hz : Cv z z₀) :
    Twin 950 ε v.data.eval v₀.data.eval z z := by
  apply Twin.of_error h.tiny.cv (ob_fixed hz ((valid_fit h.valid₀ _).reg (by decide)))
  simpa only [rescale_one, err_one] using! h.ob Wide.one hz

theorem dil_launch {d : ℝ} (hd : 0 < d) (z : X 3) :
    dil_chart d Fold.launch z = z + (d⁻¹ * (Fold.r0 - 2)) • ang z := by
  rw [dil_chart, Fold.launch, Fold.s, len_smul, abs_of_pos hd, ang_smul hd, smul_smul]
  have he : d⁻¹ * (Fold.r0 + (d * len z - 2)) = len z + d⁻¹ * (Fold.r0 - 2) := by
    field_simp; ring
  rw [he, add_smul, len_smul_ang]

theorem launch_limit (hd : Follows D atTop) (hz : Cv z z₀) (hp : 0 < len z₀) :
    CvJet 951 (dil_chart D Fold.launch) z id z₀ := by
  have hc : Cv (D⁻¹ * (Fold.r0 - 2)) 0 := by
    simpa using (tendsto_inv_atTop_zero.comp hd).mul_const (Fold.r0 - 2)
  apply ((CvJet.fixed contDiffAt_id hz).add ((CvJet.const hc).smul
    (CvJet.fixed (contDiffAt_ang (len_pos.mp hp)) hz))).congr
  · evt [hd.ev (eventually_gt_atTop 0)] with hd
    exact Eventually.of_forall (dil_launch hd)
  · exact Eventually.of_forall fun _ => by simp

theorem raw_tail (h₀ : Offered 1000 E₀ v₀) (h : Ev (Offered J E v))
    (hg : LaunchGap ε v v₀) (hd : Follows D atTop) (hz : Cv z z₀) (hp : 0 < len z₀) :
    OB 950 ((rescaleData D (raw E v)).eval -
      (rescaleData D (raw E₀ v₀)).eval) z (err ε D) := by
  have hw := Wide.tail hd hp
  have hc := launch_limit hd hz hp
  refine rescale_error (k := 950) (hg.tiny.err hw).cv hw.pos (hg.ob hw hc.val)
    hc.sym ?_
  evt [h, (unscale_tail hd hz hp).ev (eventually_gt_atTop 3)] with h hp
  have lo : Fold.width < Fold.s (D • z) := by
    unfold Fold.width Fold.s
    linarith only [hp]
  exact ⟨(Fold.launch_reg (lt_trans (by norm_num) hp)).lower le_top,
    h.late_germ lo, h₀.late_germ lo⟩

theorem raw_twin (h₀ : Offered 1000 E₀ v₀) (h : Ev (Offered J E v))
    (hg : LaunchGap ε v v₀)
    (hp : ∀ {x : ℋ (X 4)} {x₀ : X 4} {i : Side},
      Cv x x₀ → x₀ ∈ slab (early i) → Ev (x ∈ slab (early i)) →
      Twin 951 ε (E.pair i) (E₀.pair i) x x)
    (hz : Cv z z₀) (lo : -0.95 < Fold.s z₀) :
    Twin 950 ε (raw E v).eval (raw E₀ v₀).eval z z := by
  have cv := hz.post Fold.continuous_s.continuousAt
  rcases lt_or_ge (Fold.s z₀) 0.02 with hi | hi
  · apply (arc_twin h₀.reg (h.mono fun h => h.reg) hp hz ⟨lo, hi⟩).congr
    all_goals exact (cv.ev (gt_mem_nhds hi)).mono fun hi => fold_germ hi
  · have late := cv.ev (lt_mem_nhds
      (lt_of_lt_of_le (by norm_num [Fold.width] : Fold.width < 0.02) hi))
    have hf := Fold.launch_reg (Fold.len_pos_of_s (lt_trans (by norm_num) lo))
    apply ((hg.twin (hz.post hf.continuousAt)).pull_data
      (Twin.fixed Fold.launch (.refl hz) hz (hf.lower le_top))).congr
    · evt [h, late]
      exact h.late_germ late
    · exact late.mono fun h => h₀.late_germ h

/-! ## Conclusion for the fold -/

theorem sound_lower {E : EarlySlab} {i : ℕ} (h : E.Sound 0 J) (hi : i ≤ J) :
    E.Sound 0 i where
  toRegular := h.toRegular
  shield := h.shield
  vac := h.vac
  regular a x hx := (h.regular a x hx).of_le hi
  trace a f x hf hp he :=
    let ht := h.trace a f x hf hp he
    ⟨ht.1.of_le hi, fun j => (ht.2 j).of_le (by omega)⟩

variable {B : RefBox} {w : X 3 → ℝ} {δ : ℋ ℝ}

/-- Fold data from launch, with constraints corrected through a margin.
Input error δ^1000. Output includes labels for matching and the estimates
needed for putting the data on a wave problem at accuracy δ³. -/
public theorem fold {l : ℋ Launch}
    (hm : LocalModel m p M J κ η) (hM : 201000 ≤ M) (hJ : 10 * M ≤ J)
    (hs : 0 < s) (hv₀ : v₀.IsRef J)
    (hm₀ : EqOn v₀.data.eval (EarlySlab.ofModel m s).data.eval (Cyl.ball 1))
    (hb : B.Valid) (hw : B.Marked (EarlySlab.ofModel m s) v₀ w)
    (hδ : Tiny δ)
    (hv : Ev (v.Valid J ∧ v.mass = v₀.mass ∧ AFData.gap 1000 v v₀ < δ ^ 1000))
    (hl : Ev (Tracks m l M J 0 (δ ^ 1000)))
    (hv' : Ev (EqOn v.data.eval (EarlySlab.ofLaunch l s).data.eval (Cyl.ball 1))) :
    ∃ d : ℋ Data, Folded B δ d ∧
      Ev (∃ L : Labels, L.OK J (EarlySlab.ofLaunch l s) v δ d) := by
  have hi : 1000 ≤ J := by omega
  have h₀ : Offered 1000 (ofModel m s) v₀ :=
    ⟨le_rfl, sound_lower (hm.sound_early (by omega) (by omega) hs) hi,
      hv₀.valid.mono (by decide), hm₀⟩
  have h : Ev (Offered J (ofLaunch l s) v) := by
    evt [hl, hv, hv']
    refine ⟨hi, ?_, hv.1, hv'⟩
    simpa using hl.sound_early (by omega) (by omega) hs
  have hg : LaunchGap (δ ^ 1000) v v₀ :=
    ⟨hδ.pow (by decide), h₀.valid, hv.mono (fun h => h.1.mono hi),
      hv.mono (fun h => h.2.1), hv.mono (fun h => h.2.2.le)⟩
  exact Kit.fold
    ⟨hδ, hb, hw, h₀, h,
      rim_twin hm hM hg.tiny.cv hl,
      raw_twin h₀ h hg (pair_twin hm hM hJ hg.tiny.cv hl),
      raw_tail h₀ h hg⟩

end

/-!
# Across the post-horizon collar
-/

variable {δ : ℋ ℝ}

/-! ## Taylor-cutoff estimate -/

def mask (δ : ℝ) := step (1 - 3*δ) (1 - 2*δ)

section
variable {δ t : ℝ}

theorem mask_zero (h : 0 < δ) (ht : t ≤ 1 - 3*δ) : mask δ t = 0 :=
  step_zero (by linarith only [h]) ht

theorem mask_one (h : 0 < δ) (ht : 1 - 2*δ ≤ t) : mask δ t = 1 :=
  step_one (by linarith only [h]) ht

end

section
open scoped EO
variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [Axes E ι] {N : ℕ} {x y : ℋ E}

/-- Write symbol cost for constant cap δ⁻¹. -/
theorem pay (hp : Ev (0 < δ)) (w : List ι) (hw : w.length ≤ N) :
    Ev (δ^N * (w.map fun _ => δ⁻¹).prod = δ^(N-w.length)) := by
  evt [hp]
  simp only [List.map_const', List.prod_replicate, inv_pow]
  exact (pow_sub₀ _ hp.ne' hw).symm

/-- Small to order N at y ⇒ still small to lower orders near y.
Every spare derivative buys a δ by iterated mean value. -/
theorem flat_sym [Fintype ι] {f : ℋ (E → F)} (hδ : Tiny δ)
    (hb : ∀ z : ℋ E, ordinary.Dom (z - y) δ → OB N f z 1)
    (hy : OB N f y (δ ^ N))
    (hx : ordinary.Dom (x - y) δ) :
    ordinary.Sym N f x (fun _ => δ⁻¹) (δ^N) := by
  have start : ordinary.Savings N f y 1 δ := by
    intro j l hj
    simp only [one_mul]
    have hj' : (j : ℕ∞) ≤ N := by enat_omega
    exact (hy.lower (by enat_omega)).mono (hδ.dom (by exact_mod_cast hj'))
  have gain := start.move hx fun z hz => hb z (hx.mono_left (hz.mono norm_sub_le_of_mem_segment))
  refine ⟨(hb x hx).uc, fun w hw _ => ?_⟩
  have hw' : w.length ≤ N := by exact_mod_cast hw
  have step := gain (N-w.length) w.length (by enat_omega)
  simp only [one_mul] at step
  exact (OB.jet step w le_rfl).congr_right ((pay hδ.pos w hw').mono fun h => h.symm)

theorem mask_sym {r : ℋ (E → ℝ)} (hδ : Tiny δ) (hr : OB N r x 1) :
    ordinary.Sym N (fun z => mask δ (r z)) x (fun _ => δ⁻¹) 1 := by
  have s := hr.mul (Gauge.Sym.const (Gauge.Dom.refl (a := δ⁻¹)))
  simp only [one_mul] at s
  have width (d : ℝ) : 1 - 2*d - (1 - 3*d) = d := by ring
  simp only [mask, step, width, div_eq_mul_inv, sub_mul]
  refine Gauge.Drift.smoothTransition (Gauge.Drift.sub ?_ (.const _))
  refine ⟨s.uc, fun w hw hi _ => (OB.jet s _ hi).mono ?_⟩
  evt [hδ.pos, hδ.lt one_pos] with hp h
  simp only [one_mul, List.map_const', List.prod_replicate, abs_of_pos (inv_pos.mpr hp)]
  exact (le_self_pow₀ ((one_lt_inv₀ hp).mpr h).le (List.length_pos_iff.mpr hw).ne').trans
    (le_abs_self _)

theorem cutoff [Fintype ι] {f : ℋ (E → F)} {r : ℋ (E → ℝ)}
    (hδ : Tiny δ)
    {a : E} (cv : Cv x a)
    (hr : OB 940 r x 1)
    (hb : ∀ z : ℋ E, Cv z a → OB 940 f z 1)
    (hy : OB 940 f y (δ ^ 1000))
    (near : ordinary.Dom (x - y) δ) :
    OB 920 (fun z => mask δ (r z) • f z) x (δ ^ 3) := by
  have high (z : ℋ E) (hz : ordinary.Dom (z - y) δ) : OB 940 f z 1 := by
    apply hb
    simpa using ((hz.sub near).cv_zero hδ.cv).add cv
  have sym := (mask_sym hδ hr).smul
    (flat_sym (N := 940) hδ high (hy.mono (hδ.dom (by decide))) near)
  simp only [one_mul] at sym
  apply OB.intro (k := 920) (sym.uc _ (by decide))
  intro w hw
  have h : w.length ≤ 940 := by omega
  exact ((sym.bound w (by exact_mod_cast h)).congr_right (pay hδ.pos w h)).trans
    (hδ.dom (by omega))

/-- Keep a field only from the pre side to a small post collar.
Its jets are very small on the pre side; bounded in a fixed collar.
After cutoff it stays small, to a lesser order. -/
theorem keep [Fintype ι] {f : ℋ (E → F)} {a : E} (cv : Cv x a) (hδ : Tiny δ)
    (r : E → ℝ) (hr : Continuous r) (rhom : ∀ (t : ℝ) (z : E), r (t • z) = |t| * r z)
    (reg : r a = 1 → CAt 940 r a)
    (collar : r a = 1 → ∀ z : ℋ E, Cv z a → OB 940 f z 1)
    (pre : ∀ z : ℋ E, Cv z a → Ev (1 < r z) → OB 940 f z (δ ^ 1000)) :
    OB 920 (fun z => mask δ (r z) • f z) x (δ ^ 3) := by
  by_cases h : Ev (1 < r x)
  · refine (((pre x cv h).lower (by decide)).mono (hδ.dom (by decide))).congr ?_
    evt [hδ.pos, h] with hp h
    filter_upwards [hr.continuousAt.eventually (lt_mem_nhds h)] with z hz
    rw [mask_one hp ((sub_le_self _ (by positivity)).trans hz.le), one_smul]
  by_cases h' : Ev (r x < 1 - 3*δ)
  · refine Gauge.Sym.zero.congr ?_
    evt [hδ.pos, h'] with hp h'
    filter_upwards [hr.continuousAt.eventually (gt_mem_nhds h')] with z hz
    rw [mask_zero hp hz.le, zero_smul]
  have hi := (Ev.not_iff.mpr h).mono fun hn => le_of_not_gt hn
  have lo := (Ev.not_iff.mpr h').mono fun hn => le_of_not_gt hn
  have cvr := cv.post hr.continuousAt
  have cl : Cv (1-3*δ) 1 := by
    simpa using (tendsto_const_nhds (x := 1)).sub (hδ.cv.const_mul 3)
  have ha : r a = 1 := le_antisymm (cv_le cvr cv_const hi) (cv_le cl cvr lo)

  -- A nearby point in pre.
  let y : ℋ E := (1 + 8*δ) • x
  have cy : Cv y a := by
    simpa only [mul_zero, add_zero, one_smul] using
      ((tendsto_const_nhds (x := (1 : ℝ))).add (hδ.cv.const_mul 8)).smul cv
  have hy : Ev (1 < r y) := by
    evt [lo, hδ.pos, cv_lt cv_const cvr (show 1/2 < r a by rw [ha]; norm_num)]
      with lo hp hhalf
    rw [show y = (1+8*δ) • x from rfl, rhom, abs_of_pos (by positivity)]
    linarith only [lo, mul_lt_mul_of_pos_left hhalf hp, hp]
  refine cutoff hδ cv (ob_fixed (k := 940) cv (reg ha))
    (collar ha) (pre y cy hy) ?_
  simpa only [mul_one, y, add_smul, one_smul, sub_add_eq_sub_sub, sub_self, zero_sub]
    using (((Gauge.Dom.refl (a := δ)).const_mul 8).smul cv.dom).neg

end

/-! ## Blending data and forcing -/

def blend (β : Ten) (δ : ℝ) (d : Data) : Data :=
  datum fun x => (slice β 0).eval x + mask δ (len x) • (d.eval x - (slice β 0).eval x)

def force (β : Ten) (δ : ℝ) (p : X 4) : Mat 4 :=
  ein β p - mask δ (rad p) • ein β p

variable {β : Ten} {B : RefBox}

section
variable {δ : ℝ} {d : Data} {x : X 3}

theorem blend_agree (hp : 0 < δ) (hr : 1 - 2*δ < len x) :
    (blend β δ d).eval =ᶠ[𝓝 x] d.eval := by
  filter_upwards [continuous_len.continuousAt.eventually (lt_mem_nhds hr)] with y hy
  simp [blend, datum_eval, mask_one hp hy.le]

theorem blend_good (hb : B.Valid) (hβ : Base B β) (hp : 0 < δ)
    (hd : 1 - 5*δ < len x → GoodDataAt d x) :
    GoodDataAt (blend β δ d) x := by
  have h : GoodDataAt (slice β 0) x :=
    slice_good ((hβ.metric _ (time_zero hb)).of_le (by decide))
  rcases le_or_gt (len x) (1 - 3*δ) with hr | hr
  · exact h.congr (by simp [blend, datum_eval, mask_zero hp hr])
  · exact (hd (by linarith only [hr, hp])).mix (step_mem ..) h rfl

end

variable {d : ℋ Data}

theorem blend_core (hb : B.Valid) (hβ : Base B β) (hδ : Tiny δ)
    (hd : Folded B δ d)
    {x : ℋ (X 3)} {x₀ : X 3} (hx : Cv x x₀) :
    Twin 920 (δ^3) (blend β δ d).eval (slice β 0).eval x x := by
  apply Twin.of_error (hδ.pow (by decide)).cv
    ((hβ.slice_ob hb hx).lower (by decide))
  simp only [blend, datum_eval, add_sub_cancel_left]
  let f : ℋ (X 3 → Mat 3 × Mat 3) := fun z => d.eval z - (slice β 0).eval z
  refine keep (f := f) hx hδ len continuous_len len_smul
    (fun he => reg_len (by rw [he]; exact one_pos)) ?_ ?_
  · intro he z hz
    have hz1 := cv_len hz
    rw [he] at hz1
    exact (hd.collar hz1).sub ((hβ.slice_ob hb hz).lower (by decide))
  · intro z hz hr
    have h := hd.close Wide.one hz (by simpa)
    simp only [rescale_one, err_one] at h
    exact (h.congr_right (hr.mono fun hh => hβ.slice_agree hb hh)).error

theorem force_core (hb : B.Valid) (hβ : Base B β) (hδ : Tiny δ)
    {p : ℋ (X 4)} {p₀ : X 4} (hp : Cv p p₀) (ht : p₀ 0 ∈ B.time) :
    Twin 920 (δ^3) (force β δ) (ein β) p p := by
  apply Twin.of_error (hδ.pow (by decide)).cv
    ((hβ.stress_ob hp ht).lower (by decide))
  simp only [force, sub_right_comm (ein β _), sub_self, zero_sub]
  refine Gauge.Sym.neg (keep (f := ein β) hp hδ rad cont_rad ?_
    (fun he => reg_rad (by rw [he]; exact one_pos))
    (fun _ _ cv => (hβ.stress_ob cv ht).lower (by decide)) ?_)
  · exact fun t z => len_smul t (X.tail z)
  · intro z hz hr
    refine Gauge.Sym.zero.congr ?_
    evt [hz.ev (time_nhds ht), hr] with ht hr
    exact hβ.zero hb ht hr

theorem prepare (hb : B.Valid) (hβ : Base B β) (hδ : Tiny δ) (hd : Folded B δ d) :
    Plan B β δ d (blend β δ d) (force β δ) where
  good := by
    evt [hd.vac, hδ.pos] with h hp
    intro x
    refine ⟨blend_good hb hβ hp (fun hr => (h x hr).1), fun hr =>
      ⟨(blend_agree hp hr).self_of_nhds, constraints_germ ?_ (blend_agree hp hr)⟩⟩
    exact (h x (by linarith only [hp, hr])).2
  stress := by
    evt [hδ.pos] with hp
    intro p _
    unfold force
    exact ⟨⟨1 - mask δ (rad p), by rw [sub_smul, one_smul]⟩,
      fun hr => by rw [mask_one hp hr.le, one_smul, sub_self]⟩
  initial := by
    intro D x x₀ hD hx
    suffices tw : Twin 920 (err (δ ^ 3) D) (rescaleData D (blend β δ d)).eval
        (rescaleData D (slice β 0)).eval x x from
      tw.congr_right (hD.pos.mono fun hp => (hβ.slice_zoom hb hp).eventuallyEq)
    cases hD with
    | compact cv pos =>
      exact (twin_rescale cv (Close.refl hx)
        (blend_core hb hβ hδ hd (cv.smul hx))).mono (dom_err cv pos)
    | tail top pos =>
      have hr : Ev (1 < len (D • x)) :=
        (unscale_tail top hx pos).ev (eventually_gt_atTop _)
      have h := hd.close (.tail top pos) hx hr
      refine ((h.lower (by decide)).mono (err_mono (hδ.dom (by decide)))).congr ?_ ?_
      · evt [hr, hδ.pos] with hr hp
        exact rescale_congr (blend_agree hp (by linarith only [hr, hp]))
      · evt [hr]
        exact rescale_congr (hβ.slice_agree hb hr)
  forcing := by
    intro D p p₀ hD hp ht
    cases hD with
    | compact cv pos =>
      exact ((force_core hb hβ hδ (cv_zoom cv hp) ht).pull_metric
        (Twin.zoom_const cv (Close.refl hp))).mono (dom_err cv pos)
    | tail top pos =>
      have hz : Ev (ein β =ᶠ[𝓝 (zoom D p)] fun _ => 0) := by
        evt [hp.ev (time_nhds ht), (unzoom_tail top hp pos).ev (eventually_gt_atTop 1)]
          with ht hr
        exact hβ.zero hb ht hr
      refine (Twin.fixed_const 0).congr ?_ ?_
      all_goals
        evt [hz]
        filter_upwards [diff_zoom.continuousAt.eventually hz] with q hq
        simp [pullMetric, force, hq]

/-- Cap the reference solution; also produce wave data and artificial
source, agreeing with actual data and vacuum where needed. -/
public theorem cap (hb : B.Valid) (hδ : Tiny δ) (hd : Folded B δ d) :
    ∃ β : Ten, Base B β ∧
      ∃ (u : ℋ Data) (f : ℋ Ten), Plan B β δ d u f := by
  obtain ⟨β, hβ⟩ := exists_base hb
  exact ⟨β, hβ, _, _, prepare hb hβ hδ hd⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Mid
