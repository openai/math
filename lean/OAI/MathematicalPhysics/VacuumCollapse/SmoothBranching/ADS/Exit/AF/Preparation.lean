module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.APIPre
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align.Warp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.AF.Catch
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.AF.Fold
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.CoastFoot
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# AF prelude to propagation

Providers for calibration of AF boxes and preparation to use them
for propagation. (ADc1, ADd and ray markers.)

From a trial and its AF box, produce a compact model with:

* bend convention through the joint,
* calibration and identification of news,
* radiation window with margins,
* strict top even for folded box,
* quiet or folded ray features when required.

Everything here is standard, before actual perturbation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.AF

set_option autoImplicit false

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Cartan
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open SmoothBranching.Extensions

/-! ## Calibration provider -/

public theorem newsAPI [Quiet.EdgeAPI] [Static.API] [Align.WarpAPI] [Align.EndAPI]
    [CEFE.BridgeAPI] [CoastAPI] [FrameAPI] [GeometryAPI] [Lor.GeoAPI] :
    Box.NewsAPI where
  past_calibration h := (quiet_portrait h).past_calibration
  window_calibration h := (startWindow h).portrait.window_calibration le_rfl
  fold_calibration {_ k n} _ _ h cost high := by
    have hi : k + 32 ≤ ∞ := add_le_add_left high _
    have c : k + 32 + 2 ≤ n := by
      rw [add_assoc]
      exact (add_le_add_right (by decide : (32:ℕ∞ω)+2 ≤ 100) _).trans cost
    exact (fold_portrait h le_add_self hi c).fold_calibration (add_le_add_right (by decide) _)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Exit.AF.newsAPI

open Direct

/-! ## Choosing radiation windows -/

variable {T : Trial} {b : Box} {k : ℕ∞ω}

lemma smooth_cut (f : V 3 → ℝ) (hc : ∀ x, x ≠ 0 → ContinuousAt f x)
    (hd : ∀ x, x ≠ 0 → f (dir x) = f x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : V 3 → ℝ, (∀ x, g (dir x) = g x) ∧
      (∀ x, x ≠ 0 → ContDiffAt ℝ ∞ g x) ∧
      ∀ x, x ≠ 0 → f x - 12*ε ≤ g x ∧ g x ≤ f x - 10*ε := by
  classical
  let t := fun y : V 3 => if rad y = 1 then Icc (f y - 12*ε) (f y - 10*ε) else univ
  have ht (y) : Convex ℝ (t y) := by unfold t; split; exact convex_Icc _ _; exact convex_univ
  have loc (x : V 3) : ∃ c, ∀ᶠ y in 𝓝 x, c ∈ t y := by
    refine ⟨f x - 11*ε, ?_⟩
    by_cases hu : rad x = 1
    · filter_upwards [(hc x (ne_of_unit hu)).eventually
        (show ∀ᶠ r in 𝓝 (f x), r ∈ Icc (f x - ε) (f x + ε) from
          Icc_mem_nhds (sub_lt_self _ hε) (lt_add_of_pos_right _ hε))] with y h
      unfold t
      split
      · constructor
        · linarith only [h.2]
        · linarith only [h.1]
      · trivial
    · filter_upwards [continuous_rad.continuousAt.eventually_ne hu] with y h
      simp only [t, ite_eq_right h, mem_univ]
  obtain ⟨G,hG⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const (n := ⊤)
    (modelWithCornersSelf ℝ (V 3)) ht loc
  refine ⟨fun x => G (dir x), fun x => congrArg G (dir_dir x),
    fun _ hx => G.contMDiff.contDiff.contDiffAt.comp _ (contDiffAt_dir hx), fun x hx => ?_⟩
  have hy := hG (dir x)
  rwa [show t (dir x) = _ from ite_eq_left (rad_dir hx), hd x hx] at hy

lemma uniform_gap {X : Type*} [TopologicalSpace X] {S : Set X} (hs : IsCompact S)
    (lo hi : X → ℝ) (cl : ∀ x ∈ S, ContinuousAt lo x) (ch : ∀ x ∈ S, ContinuousAt hi x)
    (lt : ∀ x ∈ S, lo x < hi x) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ x ∈ S, lo x + 13*ε ≤ hi x := by
  refine hs.eventually_forall_of_forall_eventually fun x hx => ?_
  have a : ContinuousAt (fun z : ℝ × X => lo z.2 + 13*z.1) (0,x) :=
    ((cl x hx).comp continuousAt_snd).add (continuousAt_const.mul continuousAt_fst)
  exact (a.eventually_lt ((ch x hx).comp continuousAt_snd)
    (by rw [mul_zero, add_zero]; exact lt x hx)).mono fun _ h => h.le

lemma finite_aim [CoastAPI] [FrameAPI] [GeometryAPI] [CEFE.BridgeAPI] {q}
    (hv : T.Valid q) (h : Portrait T.b false k)
    (mode : T.mode ≠ .quiet) (fold : T.mode = .fold → FoldPortrait T.b T.sec k) :
    ∃ a : Band, Aims T a ∧ a.full = false ∧
      ∀ x, x ≠ 0 → a.hi x + 9*a.gap < (full T.b false).late x := by
  let f := T.b.final
  let lo := if T.mode = .fold then T.b.last else fun _ => T.b.early
  have cf (x) (hx : x ≠ 0) : ContinuousAt f x := (h.final_cd hx).continuousAt
  have df (x) (hx : x ≠ 0) : f (dir x) = f x := by
    unfold f
    rw [h.final_eq (ne_of_unit (rad_dir hx)), h.final_eq hx, Model.late_dir]
  have lc (x) (hx : x ≠ 0) : ContinuousAt lo x ∧ lo (dir x) = lo x ∧
      T.b.early ≤ lo x ∧ lo x < f x := by
    unfold lo
    split
    · rename_i e
      have p := fold e
      have hu := (p.down hx).1
      exact ⟨(p.last_cd hx).continuousAt, p.last_dir hx, hu.1.le, hu.2⟩
    · exact ⟨continuousAt_const, rfl, le_rfl, h.early_lt_final hx⟩
  have eg := uniform_gap (isCompact_rad_eq 1) lo f
    (fun x hx => (lc x (ne_of_unit hx)).1)
    (fun x hx => cf x (ne_of_unit hx))
    (fun x hx => (lc x (ne_of_unit hx)).2.2.2)
  have pol : T.mode.pol = .future := by cases e : T.mode; exact (mode e).elim; rfl; rfl
  have sub := hv.subset
  rw [pol] at sub
  have et := uniform_gap hv.compact (fun q => q.1) (fun q => f (sph.incl q.2))
    (fun _ _ => continuousAt_fst)
    (fun q _ => (cf _ (sph.incl_ne_zero q.2)).comp
      (x := q) (f := fun y : cyl => sph.incl y.2)
      (sph.isometry_incl.continuous.comp continuous_snd).continuousAt)
    (fun _ hq => sub hq)
  obtain ⟨ε, ⟨hp,hs⟩, gap, tgt⟩ :=
    ((show ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ∈ Ioo 0 1 from Ioo_mem_nhdsGT zero_lt_one).and
      ((eg.and et).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨g,dg,cg,gap'⟩ := smooth_cut f cf df hp
  have lg (x) (hx : x ≠ 0) : lo x + ε ≤ g x := by
    have e := gap (dir x) (rad_dir hx)
    rw [(lc x hx).2.1, df x hx] at e
    linarith only [e, (gap' x hx).1]
  have high (x) (hx : x ≠ 0) : T.b.early + ε ≤ g x :=
    (add_le_add_left (lc x hx).2.2.1 _).trans (lg x hx)
  have cheap (x) (hx : x ≠ 0) : g x + 9*ε < f x := by
    linarith only [hp, (gap' x hx).2]
  refine ⟨⟨false, T.b.early-100, g, ε⟩, ?_, rfl,
    fun x hx => (cheap x hx).trans_eq (h.final_eq hx)⟩
  refine ⟨⟨hp, hs.le, cg, dg, fun x hx => ?_⟩, iff_of_false (by simp) mode,
    (sub_add_cancel _ _).le, high, ?_, fun _ x hx => (cheap x hx).le, ?_,
    fun e => (mode e).elim, fun e => (mode e).elim⟩
  · change T.b.early-100+10 ≤ g x
    linarith only [hp, high x hx]
  · intro q hq
    change q.1 ≤ g (sph.incl q.2)
    linarith only [tgt q hq, hp, (gap' _ (sph.incl_ne_zero q.2)).1]
  · intro e x hx
    have hr := lg x hx
    rw [show lo = T.b.last from ite_eq_left e] at hr
    exact hr

lemma quiet_aim {q} (hv : T.Valid q) (mode : T.mode = .quiet) :
    ∃ a : Band, Aims T a ∧ a.full = true := by
  obtain ⟨B,hB⟩ := hv.compact.bddAbove_image (f := fun q => q.1) continuous_fst.continuousOn
  let L := min T.b.early (-T.b.catchBound)
  let H := max B (max (T.b.early + 1) (T.b.catchBound + 100))
  have low : L - 100 + 100 ≤ T.b.early :=
    (sub_add_cancel _ _).le.trans (min_le_left _ _)
  have high : T.b.early + 1 ≤ H :=
    (le_max_left _ _).trans (le_max_right _ _)
  have before : L - 100 + 10 ≤ H := by linarith only [low, high]
  refine ⟨⟨true,L-100,fun _ => H,1⟩, ?_, rfl⟩
  refine ⟨⟨zero_lt_one, le_rfl, fun _ _ => contDiffAt_const, fun _ => rfl, fun _ _ => before⟩,
    iff_of_true rfl mode, low, fun _ _ => high,
    fun q hq => (hB ⟨q,hq,rfl⟩).trans (le_max_left _ _),
    fun e => (e mode).elim, ?_,
    fun _ => (sub_add_cancel _ _).le.trans (min_le_right _ _),
    fun _ _ _ => (le_max_right _ _).trans (le_max_right _ _)⟩
  intro e
  cases mode.symm.trans e

/-! ## Identification of the radiation in the window -/

variable {Q : Bool} {m : Model} {a : Band} {p : V 4}

lemma window_day [CoastAPI] [FrameAPI] [GeometryAPI] [CEFE.BridgeAPI]
    (h : Portrait T.b Q k) (aim : Aims T a) (kind : Q = a.full)
    (hp : sp p ≠ 0) (he : T.b.early ≤ slip p) (test : a.test (8 * a.gap) p) :
    Day (full T.b Q) (slip p) (angle p) := by
  have ne : angle p ≠ 0 := ne_of_unit (rad_dir hp)
  refine ⟨ne, he, fun hw => ?_⟩
  change Q = false at hw
  rw [hw] at h kind ⊢
  have mode : T.mode ≠ .quiet := fun eq => by cases kind.trans (aim.full.mpr eq)
  calc
    _ ≤ a.hi (angle p) + 8*a.gap := test
    _ ≤ _ + 9*a.gap := add_le_add_right (by linarith only [aim.ok.pos]) _
    _ ≤ _ := (aim.final mode _ ne).trans (h.final_eq ne).le

lemma window_news [CoastAPI] [FrameAPI] [GeometryAPI] [CEFE.BridgeAPI]
    (h : Portrait T.b Q k) (aim : Aims T a) (kind : Q = a.full)
    (hp : sp p ≠ 0) (he : T.b.early ≤ slip p) (test : a.test (8 * a.gap) p) :
    let m := full T.b Q
    ∀ᶠ q in 𝓝 p, T.b.news (tx (slip q) (angle q)) =
      (2 : ℝ) • m.line.P m.f (m.sl.view q) := by
  have ct : ContinuousAt (fun q => tx (slip q) (angle q)) p := by
    exact ((continuous_apply 0).continuousAt.sub
      (continuous_rad.comp continuous_sp).continuousAt).tx
        ((contDiffAt_dir (k := 0) hp).continuousAt.comp continuous_sp.continuousAt)
  dsimp only
  filter_upwards [ct.eventually (h.news (window_day h aim kind hp he test))] with q eq
  rw [eq, Pi.smul_apply, signal, dial_tx]
  rfl

lemma old_news [CoastAPI] [FrameAPI] [GeometryAPI] [CEFE.BridgeAPI]
    (h : Portrait b Q k) (hp : sp p ≠ 0) (he : p 0 ≤ b.early) :
    b.news =ᶠ[𝓝 p] 0 := by
  rw [← tx_sp p]
  exact h.news_zero hp he

variable [Quiet.EdgeAPI] [Static.API] [Align.WarpAPI] [Align.BlendAPI]

lemma bend_ok (h : Portrait b Q k) (m : Model)
    (radius : m.R = 10*b.R) (sl : m.sl = sleeve b)
    (ann : ∀ x, rad x ∈ Icc b.R m.R → tx 0 x ∈ m.K ∧ 0 < m.w (tx 0 x)) :
    (seamBend b).Ok m := by
  refine h.large.ok m radius sl ann fun h => ?_
  exact ((show ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ from self_mem_nhdsWithin).and
    ((Sleeve.eventually_collar h).filter_mono nhdsWithin_le_nhds)).exists

lemma play (h : Portrait T.b Q k)
    (sub : m.K ⊆ T.b.K)
    (rig : m.f = (full T.b Q).f) (sl : m.sl = sleeve T.b) (radius : m.R = 10*T.b.R) :
    Playground T m (seamBend T.b) where
  sub := sub
  rig := rig
  radius := radius
  anchor := rfl
  index := h.large.index_anchor
  horizontal _ _ := h.large.horizontal
  rim := by
    rw [sl]
    exact ⟨toEnd T.b, fun _ => h.large.rim_play h.aligned⟩
  outer x hx hr ho := by
    have le : T.b.R ≤ rad x := by linarith only [hr, h.large.pos]
    refine h.large.outer_metric h.aligned le
      ((h.model.bottom (sub hx)).lt_of_ne fun e => ?_)
    rw [← full_Ω T.b Q] at ho
    exact ho.ne' ((h.model.rim x).mpr e).2

/-! ## Preparation provider -/

variable [Align.EndAPI] [CoastAPI] [FrameAPI] [GeometryAPI] [CEFE.BridgeAPI]
variable {t q : ℕ}

lemma prepare_quiet [Lor.GeoAPI] (hv : T.Valid q) (mode : T.mode = .quiet) :
    ∃ m d a, Portfolio T ∞ m d a := by
  have f := quiet_portrait (hv.past mode)
  have h := f.toPortrait
  obtain ⟨a,aim,kind⟩ := quiet_aim hv mode
  have nf : T.mode ≠ .fold := by rw [mode]; decide
  exact ⟨full T.b true, seamBend T.b, a, {
    model := h.model
    strict := fun _ _ e => (one_ne_zero (α := ℝ) e).elim
    bend := bend_ok h _ rfl rfl (fun _ => h.annulus)
    play := play h (fun _ hx => hx) rfl rfl rfl
    aim := aim
    quiet := kind.symm
    early := rfl
    origin := rfl
    seat := fun _ => h.large.seat_close
    late := fun e => by cases e
    disk := fun _ => f.disk
    miss := fun e => (nf e).elim
    bottom := fun e => (nf e).elim
    quietLens := fun _ => f.quietLens
    foldLens := fun e => (nf e).elim
    news := fun _ => window_news h aim kind.symm
    news_zero := fun _ => old_news h
  }⟩

lemma prepare_future (hv : T.Valid q) (mode : T.mode = .future) :
    ∃ m d a, Portfolio T ∞ m d a := by
  have h := (startWindow (hv.future mode)).portrait
  have f := (hv.future mode).2.2
  have nq : T.mode ≠ .quiet := by rw [mode]; decide
  have nf : T.mode ≠ .fold := by rw [mode]; decide
  obtain ⟨a,aim,kind,lt⟩ := finite_aim hv h nq (fun e => (nf e).elim)
  exact ⟨full T.b false, seamBend T.b, a, {
    model := h.model
    strict := by
      intro p hp he
      rw [Model.topGrad, Coord.gradUp, (h.metric hp).self_of_nhds]
      exact (f.top hp he).2.2
    bend := bend_ok h _ rfl rfl (fun _ => h.annulus)
    play := play h (fun _ hx => hx) rfl rfl rfl
    aim := aim
    quiet := kind.symm
    early := rfl
    origin := rfl
    seat := fun _ => h.large.seat_close
    late := fun _ x hx => (lt x hx).le
    disk := fun _ _ => f.bottom.mpr
    miss := fun e => (nf e).elim
    bottom := fun e => (nf e).elim
    quietLens := fun e => (nq e).elim
    foldLens := fun e => (nf e).elim
    news := fun _ => window_news h aim kind.symm
    news_zero := fun _ => old_news h
  }⟩

lemma prepare_fold (hv : T.Valid q) (cost : t + 100 ≤ q) (high : 32 ≤ t)
    (mode : T.mode = .fold) :
    ∃ m d a, Portfolio T t m d a := by
  have f : FoldPortrait T.b T.sec t :=
    fold_portrait (hv.fold mode) (by exact_mod_cast high)
      (WithTop.coe_le_coe.mpr le_top) (by exact_mod_cast (by omega : t+2 ≤ q))
  have h := f.toPortrait
  have nq : T.mode ≠ .quiet := by rw [mode]; decide
  obtain ⟨a,aim,kind,lt⟩ := finite_aim hv h nq (fun _ => f)
  obtain ⟨δ,s,late⟩ := f.through (fun x => a.hi x + 9*a.gap)
    (fun x _ => congrArg (· + 9*a.gap) (aim.ok.dir_eq x))
    (fun x hx => (aim.ok.cd x hx).continuousAt.add continuousAt_const)
    (fun x hx => ⟨by linarith only [aim.high x hx, aim.ok.pos], lt x hx⟩)
  exact ⟨trim T.b δ, seamBend T.b, a, {
    model := f.trim_valid s
    strict := f.trim_strict s
    bend := bend_ok h _ rfl rfl (fun _ => f.trim_annulus s)
    play := play h (fun _ hx => hx.1) rfl rfl rfl
    aim := aim
    quiet := kind.symm
    early := rfl
    origin := rfl
    seat := fun _ => h.large.seat_close
    late := fun _ x hx => (late x hx).le
    disk := fun e => (e mode).elim
    miss := by
      intro _ hx
      have hu := hv.margin mode 0 hx.1
      rw [rad_zero] at hu
      exact (not_lt_of_ge (by norm_num)) ((hv.lower mode _).trans hu)
    bottom := fun _ => f.trim_bottom s
    quietLens := fun e => (nq e).elim
    foldLens := fun _ => f.foldLens s
    news := fun _ => window_news h aim kind.symm
    news_zero := fun _ => old_news h
  }⟩

public theorem preAPI [Lor.GeoAPI] : PreAPI where
  prepare {T _ _} hv cost high := by
    cases mode : T.mode with
    | quiet => exact prepare_quiet hv mode
    | future => exact prepare_future hv mode
    | fold => exact prepare_fold hv cost high mode

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Exit.AF.preAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.AF
