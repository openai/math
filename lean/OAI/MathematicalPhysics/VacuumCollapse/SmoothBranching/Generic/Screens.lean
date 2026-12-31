module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabDeskLatch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabSeamUpper
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.KeyAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Screen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Entrance
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Wardrobe
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabRegAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.MR.Field
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeBoxCube
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.CubeJet

/-!
# The generic chart, as ambient metric data

Record the decoded metric in the ambient norm and apply the cube criterion.
Surjectivity of the ambient detuning derivative follows already from the
station calibration rank.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix

open Ultra Stab Cal
open Filter Topology
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Normed

open Set Bichar
sb_fix_matrix

section Decode

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem box_smooth {n : ℕ} {b : Hy Box} {x : HC E} {f : E → F}
    (hf : ContDiff ℝ n f) (d : Ev (b.dim ≤ n))
    (h : x ≲g[Gauge.ofNorm.box b] 1) :
    (f x) ≲g[Gauge.ofNorm.box b] 1 := by
  have m := h.box_N (.of_le (.const n) d)
  obtain ⟨C,hC⟩ := bound_one_iff.mp (Budget.bound_base.mp m)
  refine gbound_box_of_N (cube_of_contDiffAt (isCompact_closedBall 0 C)
    (fun _ _ => hf.contDiffAt) d ?_ (Budget.Bound.trans (.of_le (.of_forall (b.osc_nonneg _))
      (.of_forall (b.osc_le_N _))) m))
  filter_upwards [hC] with i r
  intro j hj
  change x ∈ Metric.closedBall 0 C
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (b.vertex_le hj x).trans ((le_abs_self _).trans r)

private abbrev full (k : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Gauge (V 4 → E) :=
  Gauge.ofNorm.cube k univ

private theorem box_post {f : E → F} {k d : ℕ} {b : Hy Box}
    {x : HC (V 4 → E)} (hf : ContDiff ℝ (d+k : ℕ) f) (hd : Ev (b.dim ≤ d))
    (h : x ≲g[(full k E).box b] 1) :
    (f ∘ x) ≲g[(full k F).box b] 1 := by
  apply (EvValid.flatten_iff (.of_forall Gauge.ofNorm_valid)).mpr
  intro c hc hk y hy hs
  refine box_smooth hf ?_ (h.flatten (.of_forall Gauge.ofNorm_valid) hc hk hy hs)
  filter_upwards [hd,hc,hk] with _ hd hc hk
  rw [Box.dim_merge hc]
  exact Nat.add_le_add hd hk

private theorem once {M : ℕ} {P : ℝ} {g : Met} (shape : Shape P g)
    (h : (full (M+1) Ten).mem g) :
    (capture P M g).met = g := by
  obtain ⟨_,r⟩ := h
  exact (shape.capture (contDiffOn_univ.mp (Ground.cube_contDiffOn r isOpen_univ))
      (fun _ => Ground.cube_jnorm r isOpen_univ (mem_univ _))).1

private theorem box_capture {b : Hy Box} {M : ℕ} {P : ℝ} {g : HC Met}
    (h : g ≲g[(full (M+1) Ten).box b] 1)
    (c : Ev (b.At ((capture P M g).met = g))) :
    (capture P M g) ≲g[Gauge.ofNorm.box b] 1 := by
  apply h.map
  filter_upwards [c] with _ hc
  intro r hr
  let X : Cu (Tensor P M) := capture P M g
  have hr' : (((full (M+1) Ten).pull Tensor.metₗ).box b) X r :=
    (Gauge.box_pull_iff _).mpr (Gauge.box_congr hr
      (fun _ i => ((Tensor.metₗ_apply _).trans (hc i)).symm))
  intro f hf
  apply Tensor.norm_le.mpr
  intro y
  rw [← Tensor.metₗ_apply]
  exact Ground.cube_jnorm (hr' f hf) isOpen_univ (mem_univ _)

omit [FiniteDimensional ℝ E] in
private theorem box_uncurry {k m : ℕ} (hle : k ≤ m) {b : Hy Box} {u : HC (Ground E)}
    (h : u ≲g[(Ground.Iso m univ).box b] 1) :
    u.uncurry ≲g[(full k E).box b] 1 := by
  let L : Ground E →ₗ[ℝ] V 4 → E := ⟨⟨Ground.uncurry,fun _ _ => rfl⟩, fun _ _ => rfl⟩
  exact h.map (.of_forall (fun _ hu =>
    Gauge.box_map hu L (fun _ h => Gauge.cube_of_le h hle)))

private theorem post {k : ℕ} {u : V 4 → E} (h : (full k E).mem u)
    {f : E → F} (hf : ContDiff ℝ k f) : (full k F).mem (f ∘ u) := by
  let b := Box.unit ∅
  have v : (full k E).Valid := Gauge.ofNorm_valid.cube _ _
  have p : ((full k E).box b).mem u := h.imp (fun _ r => v.box_const r b)
  obtain ⟨_, q,-⟩ := box_post (d := 0) (b := b) (k := k) (f := f)
    (by rwa [zero_add]) (.of_forall le_rfl) ((v.box b).bound_const p)
  obtain ⟨_, r⟩ := q.exists_point
  exact ⟨_,Gauge.of_const_box r⟩

omit [FiniteDimensional ℝ E] in
private theorem pair {k : ℕ} {u : V 4 → E} (h : (full k E).mem u)
    {v : V 4 → F} (d : (full k F).mem v) :
    (full k (E × F)).mem (fun y => (u y,v y)) := by
  have ep : (Gauge.ofNorm : Gauge (E × F)) = .prod .ofNorm .ofNorm := by
    ext
    exact max_le_iff
  obtain ⟨a,l⟩ := h
  obtain ⟨b,r⟩ := d
  use max a b
  rw [full,ep,Gauge.cube_prod_iff]
  exact ⟨(Gauge.ofNorm_valid.cube _ _).mono l (le_max_left ..),
    (Gauge.ofNorm_valid.cube _ _).mono r (le_max_right ..)⟩

end Decode

open Stab.MR

section
variable {θ : Turf} [Cusp.Engine]

private theorem capture_I {s : Console θ} (h : s.OnAir)
    {M : ℕ} (le : M+1 ≤ θ.S - 100) :
    (capture s.P M s.I).met = s.I := by
  apply once ⟨symm_met _, funext (periodic_met h.on.period)⟩
  refine post ?_ decode_smooth
  exact h.high.imp (fun _ hu => Gauge.cube_of_le hu le)

private theorem capture_dI {s : Console θ} (h : s.OnAir)
    {M : ℕ} (le : M+1 ≤ θ.S - 100)
    {v : Ground (EAlg.Ten ℝ)} (hv : (Ground.Iso (M+1) univ).mem v)
    (hp : Function.Periodic v s.P) :
    (capture s.P M (s.dI v)).met = s.dI v := by
  apply once ⟨symm_dmet _ _, funext (periodic_dmet h.on.period hp)⟩
  have u : (full (M+1) _).mem s.u.uncurry :=
    h.high.imp fun _ hu => Gauge.cube_of_le hu le
  refine post (pair (v := v.uncurry) u hv)
    (f := fun x => fderiv ℝ EAlg.Reduced.decode x.1 x.2) ?_
  exact (((decode_smooth (n := _+1)).fderiv_right le_rfl).comp contDiff_fst).clm_apply contDiff_snd

end

private theorem Cue.boxed {B : Finset Meter} {p : Params B} {b : Hy Box} {q}
    (h : Cue p b q) : View.Boxed .base b q where
  fst i := (Page.gauge_valid i).evValid.box_of_coeff (.of_le (.const _) h.dim)
    fun t ht => ⟨_,.of_forall le_rfl,Budget.bound_base.mpr (h.page i t ht)⟩
  snd := gbound_box_of_N (Budget.bound_base.mpr h.r)

open Hb

private theorem ddiff [MarkAPI] {h : Panel} {x : h.Space} {U : Set (V 4)} {s : Hb.Program}
    (hw : h.kit.Works h.j 20)
    (hy : ∀ y ∈ U, Sliced (h.metric x y))
    (hm : h.kit.Mounted h.j U (h.metric x) (h.z x) s) :
    DifferentiableAt ℝ h.d x := by
  have path : MetricPath h.j h.M U h.metric x := {
    cd := fun _ _ => h.metric_cd.contDiffAt
    sliced := fun y h' => (((h.metric_cd.continuous.tendsto (x,y)).eventually
      (hy y h').eventually_symm)).mono fun v d => d (v.1.1.shape.symm _)
    periodic := .of_forall fun v => congrFun v.1.shape.period }
  have r := MarkAPI.execute_path (z := fun _ => h.z x) hw hm.accepts
    ((path.mono interior_subset).of_le (by unfold Panel.M; omega))
    (fun _ _ => contDiffAt_const)
  apply differentiableAt_pi.mpr
  intro n
  exact (r.detunePlot.detune n n.2).contDiffAt.differentiableAt (by simp)

private theorem knobs_cd {u : Arena} (i : Knob) :
    ContDiff ℝ u.panel.M (fun y => u.panel.knobs y i) := by
  let L : Entry →ₗ[ℝ] ℝ :=
    { toFun := fun x => x.2.2 i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact contDiff_const (c := u.a.recipe.seed.2.2 i) |>.add
    (L.comp (u.a.recipe.blade u.B)).toContinuousLinearMap.contDiff

/-- Rank on chamber fields at a primed station. -/
private lemma primed_rank [SiteCore] [SiteData] [Cusp.Engine] [Tracks] [Costumer]
    [Stage] [PrimedAPI] [StoryAPI] [LatchAPI] [PaletteAPI] [StateAPI]
    {e : Env} {s} (h : Primed e s) (a : Code.Node → ℝ) :
    ∃ v : Ground (EAlg.Ten ℝ), (Ground.Iso e.θ.display univ).mem v ∧
      Function.Periodic v s.P ∧
      ∀ n ∈ s.cmd.job.c.nodes,
        deriv (fun r : ℝ => s.cmd.kit.detune s.cmd.job (s.I + r • s.dI v) n) 0 = a n := by
  have l := (h.rendered.bare.fitted h.keyed).latch
  obtain ⟨i, g, _, hit, eq, _⟩ := l.playable.joint (fun n => a n) 0
  obtain ⟨M, iso, _⟩ := hit.loop.volume l.ready hit.tape.wrap
  refine ⟨g.body.u, ⟨M, Ground.Iso_of_le iso ?_⟩, ?_, fun n hn => congrFun eq ⟨n,hn⟩⟩
  · unfold Turf.display Turf.xt; omega
  · intro t
    have f := congrArg (fun r => r.body.u t) hit.loop.2.1
    simpa only [Song.body_shift,Body.u_shift,Int.cast_one,one_mul] using! f

private theorem line_eq
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type} [Fintype ι]
    {f : E → ι → ℝ} {x : E} (d : DifferentiableAt ℝ f x) (v : E) (i : ι) :
    fderiv ℝ f x v i = deriv (fun t : ℝ => f (x + t • v) i) 0 := by
  have path : HasDerivAt (fun r : ℝ => x + r • v) v 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)
  have q : HasFDerivAt f (fderiv ℝ f x) (x + (0:ℝ) • v) := by
    rw [zero_smul,add_zero]; exact d.hasFDerivAt
  have t : HasDerivAt (f ∘ fun r : ℝ => x + r • v) (fderiv ℝ f x v) 0 :=
    q.comp_hasDerivAt _ path
  exact (hasDerivAt_pi.mp t i).deriv.symm

variable [Cusp.Engine] [Tracks] [Costumer] [Gear.Climate] [SiteCore] [SiteData]
  [Stadium] [Entrance] [Wardrobe]

namespace Arena.Good
open scoped Ultra.UPar
variable {u : Arena} (h : u.Good)
include h

private lemma panel_job : u.panel.j = u.env.job u.s.P := by
  have hz : u.Has 0 := h.dress.chart.zero
  rw [← (h.cast hz).period, (h.story hz).period]
  exact (h.cast hz).job.symm.trans (h.keyed hz).job

private theorem depth : u.panel.M+2 ≤ u.env.θ.display ∧
    u.env.θ.display ≤ u.env.θ.S-100 := by
  unfold Panel.M
  rw [h.panel_job]
  have hz : u.Has 0 := h.dress.chart.zero
  simp only [Hb.Job.loss,Hb.Job.depth,Env.job,Hb.depth,↓reduceIte,(h.story hz).legit.depth,
    Turf.display,Turf.xt]
  upar at (h.dress.chart.air hz).on.valid.tower

variable {x : View u.B} {p : Page}

private lemma cp_I (hx : x ∈ u.U) {m : ℕ} (le : m ≤ u.panel.M + 1) :
    (capture u.panel.j.P m (u.a.play x).I).met = (u.a.play x).I := by
  rw [show u.panel.j.P = _ from (congrArg Hb.Job.P h.panel_job).trans
    (h.dress.chart.cast _ hx).period.symm]
  exact capture_I (h.dress.chart.air hx)
    ((Nat.add_le_add_right le _).trans (h.depth.1.trans h.depth.2))

private lemma screen_metric (hx : x ∈ u.U) :
    u.panel.metric (u.G x) = (u.a.play x).I :=
  h.cp_I hx (Nat.le_succ _)

private lemma cp_fine (hp : u.Has p) {m : ℕ} (le : m ≤ u.panel.M+1) :
    Fine (p,0) (fun x => capture u.panel.j.P m (u.a.play x).I) := by
  intro b q c
  have g := c.eventually (h.dress.chart.open_u.mem_nhds hp)
  have w := h.dress.chart.play_box (c.dim.mono fun d => d.trans (by decide)) g c.boxed
  refine Budget.bound_base.mp (GBound.box_N ?_ (.of_le (.const _) c.dim))
  exact box_capture (box_post decode_smooth c.dim
    (box_uncurry ((Nat.add_le_add_right le _).trans (h.depth.1.trans h.depth.2)) w.u))
    (g.mono fun hs _ i => h.cp_I (hs i) le)

private lemma screen_fine (hp : u.Has p) : Fine (p,0) u.G := by
  have r : Fine (p,0) (fun x => (u.a.play x).z) := by
    intro b q c
    have g := c.eventually (h.dress.chart.open_u.mem_nhds hp)
    have w := h.dress.chart.play_box (c.dim.mono fun d => d.trans (by decide)) g c.boxed
    exact Budget.bound_base.mp (w.z.box_N (.of_le (.const _) c.dim))
  exact (h.cp_fine hp (Nat.le_succ _)).pair r

private lemma screen_tame (hp : u.Has p) {q : HC (View u.B)} (c : Path (p,0) q)
    (t : Finset ℕ) (ht : t ⊆ duo) :
    Tame u.panel.j.P (u.panel.M+1) (coef t (u.a.play q).I) := by
  have a := c.regular (h.cp_fine hp le_rfl) t ht
  let v := fun x => capture u.panel.j.P (u.panel.M+1) (u.a.play x).I
  have e : Ev ((coef t (v q)).met = coef t (u.a.play q).I) := by
    filter_upwards [c.eventually (h.dress.chart.open_u.mem_nhds hp)] with _ g
    rw [← coef_met]
    exact coef_congr fun _ i => h.cp_I (g (i.trans ht)) le_rfl
  refine ⟨?_, ?_,fun x => Budget.Bound.trans (.of_le (.of_forall (jnorm_nonneg ..)) ?_) a⟩
  · filter_upwards [e] with _ eq; rw [← eq]; exact Tensor.shape _
  · filter_upwards [e] with _ eq; rw [← eq]; exact Tensor.cd _
  · filter_upwards [e] with _ eq; rw [← eq]; exact Tensor.bound _ _

omit [SiteCore] [SiteData] [Entrance] in
private theorem screen_knobs (hx : x ∈ u.U) :
    u.panel.z (u.G x) = (u.a.play x).cmd.knobs := by
  have c := h.dress.chart.cast _ hx
  exact c.knobs.symm

private theorem pay (hx : x ∈ u.U) (r) (hr : .row r ∈ u.B) :
    u.panel.eval (u.G x) r = x.2 ⟨_,hr⟩ := by
  have c := h.dress.chart.cast _ hx
  have cold := h.dress.chart.play_cold hx
  have e := congrFun (h.dress.chart.read hx) ⟨_,hr⟩
  change (u.a.play x).cmd.row (u.a.play x).I r = _ at e
  rw [Cmd.row,c.job,c.kit,cold.2.1,cold.2.2] at e
  rw [Panel.eval, h.screen_metric hx,h.screen_knobs hx]
  exact e

private theorem pin (hx : x ∈ u.U) :
    u.panel.d (u.G x) = 0 := by
  funext n
  have c := h.dress.chart.cast _ hx
  have hn : n.1 ∈ (u.a.play x).cmd.job.c.nodes := by rw [c.job]; exact n.2
  have d := c.zero _ hn
  simp only [Console.detune,Run.detune,Cmd.detune,c.job,c.kit] at d
  rw [Panel.d,h.screen_metric hx]
  simp [Cmd.opening,(h.dress.chart.play_cold hx).2.1] at d
  exact d

variable [Stage] [PrimedAPI] [StoryAPI] [LatchAPI] [PaletteAPI] [StateAPI]

private theorem onto (hp : u.Has p)
    (d : DifferentiableAt ℝ u.panel.d (u.G (p,0))) :
    Function.Surjective (fderiv ℝ u.panel.d (u.G (p,0))) := by
  classical
  intro a
  let av (n : Code.Node) := if h : n ∈ u.panel.j.c.nodes then a ⟨n,h⟩ else 0
  obtain ⟨v,hv,hper,m⟩ := primed_rank (h.dress.primed hp) av
  let k := u.a.play (p,0)
  have c := h.cast hp
  let f : u.panel.Fields := capture _ _ (k.dI v)
  have fm : f.met = k.dI v := by
    unfold f
    have pe : u.panel.j.P = k.P :=
      (congrArg Job.P h.panel_job).trans c.period.symm
    have le : u.panel.M + 1 ≤ _ := (Nat.le_succ _).trans h.depth.1
    rw [pe]
    exact capture_dI (h.dress.chart.air hp) (le.trans h.depth.2)
      (hv.imp fun _ t => Gauge.cube_of_le t le) hper
  let V : u.panel.Space := (f,0)
  refine ⟨V, funext fun n => (line_eq d V n).trans ?_⟩
  have g (r : ℝ) : u.panel.d (u.G (p,0) + r • V) n =
      (u.a.play (p,0)).cmd.kit.detune (u.a.play (p,0)).cmd.job (k.I + r • k.dI v) n := by
    have cm : u.panel.metric (u.G (p,0) + r • V) = k.I + r • k.dI v := by
      rw [Panel.metric, Prod.fst_add, Prod.smul_fst,Tensor.met_add,Tensor.met_smul]
      change (u.panel.metric (u.G (p,0)) + r • f.met) = _
      rw [h.screen_metric hp, fm]
    have c := h.dress.chart.cast _ hp
    rw [Panel.d,cm,c.job,c.kit]; rfl
  simp only [g]
  rw [m]
  · simp [av, n.2]
  · rw [(h.dress.chart.cast _ hp).job]; exact n.2

variable [KeyAPI] [SiteAssets] [MarkAPI]

private theorem screen_both (hp : u.Has p) :
    u.panel.Screen u.G p keyhole (u.star p).site.program ∧
      u.panel.kit.Matches u.panel.j (u.star p).site.i (u.panel.metric (u.G (p,0)))
        (u.star p).cmd.knobs (u.panel.z (u.G (p,0))) 0 0 := by
  have air := h.dress.chart.air hp
  obtain ⟨s,m⟩ := KeyAPI.stereo (s := (u.star p).toConsole)
    (h.story hp) (h.site hp).marks (h.keyed hp) (periodic_met air.on.period)
  have cp := h.cast hp
  have hw := s.works.of_le (show 20 ≤ u.env.θ.S by have := h.depth; omega)
  have hm := m.mounted
  rw [cp.kit,cp.job] at hw hm
  have cm : u.panel.metric (u.G (p,0)) = (u.star p).I := h.screen_metric hp
  have ck : u.panel.z (u.G (p,0)) = (u.star p).cmd.knobs := h.screen_knobs hp
  rw [← cm, ← ck] at hm
  have hy : ∀ y ∈ keyhole, Sliced (u.panel.metric (u.G (p,0)) y) := by
    rw [cm]
    exact fun y hy => ((h.story hp).cover.metricI y hy).1.2.self_of_nhds
  constructor
  · have mem : ∀ᶠ x in 𝓝 (p,0), x ∈ u.U := h.dress.chart.open_u.mem_nhds hp
    exact {
      sliced := hy
      works := hw
      mounted := hm
      knobs := knobs_cd
      top := by rw [h.panel_job]; rfl
      onto := h.onto hp (ddiff hw hy hm)
      board := fun r => by rw [show u.panel.B = _ from h.basic.board.symm]; exact row_mem_board ..
      fine := h.screen_fine hp
      pin := mem.mono fun _ => h.pin
      pay := mem.mono fun _ => h.pay
    }
  · have a := s.agrees
    rw [cp.kit,cp.job,(h.keyed hp).slip] at a
    rw [cm,ck]
    exact a

end Arena.Good

public theorem screens [Stage] [PrimedAPI] [StoryAPI] [LatchAPI] [PaletteAPI] [StateAPI]
    [KeyAPI] [SiteAssets] [MarkAPI] : ScreenAPI where
  metric h := h.screen_metric
  knobs h := h.screen_knobs
  screen h hp := (h.screen_both hp).1
  matchesKit h hp := (h.screen_both hp).2
  tame h hp := h.screen_tame hp

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Generic.screens

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic
