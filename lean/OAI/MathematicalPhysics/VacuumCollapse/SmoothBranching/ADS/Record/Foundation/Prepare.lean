module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Foundation.Console
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryMaps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchSliceDataAPI

/-!
# Preparing the background

Make a gauge change by scaling (before PEC lift). This ensures access to
all initial control sites in physical gauge. There build the periodic seed.

Regularity layers:
* high finite baseline on both sides of the wall
* smooth on clear
* smooth wall gauge everywhere on the band (smoothness of face jets).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Foundation

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Topology
open CEFE Sweep Constraint
open scoped ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open Sweep.Gauge CEFE.Gauge Bichar

variable {L : Lens} {p : V 4}

structure Rig (L : Lens) where
  s : ℝ
  f : V 4 → ℝ
  focus : L.Focus
  margin : Margin L.B s
  cd : ContDiff ℝ ∞ f
  pos (p : V 4) : 0 < f p
  edge {p : V 4} : depth p ≤ 0 → ∀ᶠ q in 𝓝 p, f q = 1
  shell {p : V 4} : s ≤ depth p → f p * depth p = 1

lemma rig (h : L.Focus) : Nonempty (Rig L) := by
  obtain ⟨s,hs⟩ := Margin.exists_margin h.safe.toLayout
  have hd : Disjoint (Ici s) (Iic 0) :=
    disjoint_left.mpr fun _ ha hb => hs.pos.not_ge (le_trans ha hb)
  obtain ⟨χ,hχ,hb,h1,h0⟩ := PDE.exists_contDiff_cutoff_of_isClosed
    isClosed_Ici isClosed_Iic hd
  let r x := (χ x * x) + (1 - χ x)
  have pos x : 0 < r x := by
    rcases le_or_gt x 0 with hx|hx
    · have hh := (h0.filter_mono (nhds_le_nhdsSet (mem_Iic.mpr hx))).self_of_nhds
      simp [r, hh]
    dsimp [r]
    rcases (hb x).1.eq_or_lt with hx'|hx'
    · simp [← hx']
    exact add_pos_of_pos_of_nonneg (mul_pos hx' hx) (sub_nonneg.mpr (hb x).2)
  have rc : ContDiff ℝ ∞ r :=
    (hχ.mul contDiff_id).add (contDiff_const.sub hχ)
  refine ⟨s,fun p => (r (depth p))⁻¹,h,hs,
    (rc.comp contDiff_depth).inv fun _ => (pos _).ne', fun _ => inv_pos.mpr (pos _),?_,?_⟩
  · intro p hp
    filter_upwards [(continuous_depth.tendsto p).eventually
      (h0.filter_mono (nhds_le_nhdsSet (mem_Iic.mpr hp)))] with q hq
    simp [r, hq]
  · intro p hp
    have hh := (h1.filter_mono (nhds_le_nhdsSet (mem_Ici.mpr hp))).self_of_nhds
    simp [r, hh, (hs.pos.trans_le hp).ne']

namespace Rig
open SmoothBranching.Extensions
open scoped PayGrade

variable (r : Rig L)

def wall : Wall (flat 4) where
  h := rescale L.mother.h (fun p => r.f p ^ 2)
  Ω p := r.f p * depth p
  mark := L.mark

lemma cd_Ω : ContDiff ℝ ∞ r.wall.Ω := r.cd.mul contDiff_depth

lemma level (hp : depth p = 0) : r.wall.h.mat =ᶠ[𝓝 p] L.B.g₀ := by
  filter_upwards [r.edge hp.le] with q hq
  change r.f q ^ 2 • L.B.g₀ q = _
  rw [hq, one_pow, one_smul]

abbrev region (L : Lens) := band L.B.R ∩ drum.tube

lemma relOpen : RelOpen (region L) drum.tube :=
  ⟨inter_subset_right, fun _ hp => inter_mem
    (mem_nhdsWithin_of_mem_nhds (open_band.mem_nhds hp.1)) self_mem_nhdsWithin⟩

lemma local_wall [CurvatureAPI] : r.wall.Local L.mode.order (region L) := by
  have h : L.mother.Local L.mode.order (region L) := by
    rw [region, show drum.tube = half from Set.ext fun _ => mem_tube]
    exact r.focus.good.toLocal
  have cn {g : V 4 → ℝ} (hg : ContDiff ℝ ∞ g) :
      CdNear (flat 4) line L.mode.order g (region L) :=
    ⟨univ,isOpen_univ,subset_univ _,fun _ _ =>
      ((cdAt_iff_contDiffAt (flat 4) line).mpr
        ((hg.of_le (by paygrade)).contDiffAt)).cdWithinAt⟩
  refine Wall.GaugeChange.isLocal ?_ h
  exact ⟨ADS.RegNear.scale h.regularNear (cn (r.cd.pow 2)) (fun p _ => pow_pos (r.pos p) _),
    cn r.cd_Ω, fun p _ => ⟨_,r.pos p,rfl,rfl⟩, fun _ _ => rfl⟩

include r in
lemma angles (hp : p ∈ band L.B.R) : Box.Angles L.B.ell L.B.g₀ p :=
  r.focus.safe.angles r.margin.agrees.three.toFits _ hp

lemma sliced (hp : p ∈ band L.B.R) : Sliced (r.wall.h.mat p) :=
  (r.angles hp).sliced.smul (pow_pos (r.pos p) _)

lemma sheet [CurvatureAPI] {k : ℕ∞ω} (h : 2 ≤ k) (h' : k ≤ L.mode.order) :
    Gauge.Sheet drum r.wall k (region L) where
  dirichlet := (r.local_wall.of_le h h').toDirichlet
  tube := relOpen
  time _ hp := (Cone.scale_time ..).mpr (r.angles hp.1).time
  sliced _ hp := r.sliced hp.1

lemma do_lift {k : ℕ∞ω} (hk : k ≤ ∞) (hp : p ∈ band L.B.R)
    (hg : ContDiffAt ℝ k L.B.g₀ p) :
    LiftAt k r.wall.h.mat r.wall.Ω 0 p where
  cd_g := ((r.cd.pow 2).of_le hk).contDiffAt.smul hg
  cd_Ω := (r.cd_Ω.of_le hk).contDiffAt
  cd_s := contDiffAt_const
  sliced := (open_band.eventually_mem hp).mono fun _ h => r.sliced h

lemma able (hp : p ∈ band L.B.R) :
    LiftAt L.mode.order r.wall.h.mat r.wall.Ω 0 p :=
  r.do_lift (by paygrade) hp (r.focus.cd _ hp)

abbrev raw := wallLift false r.wall 0

def proto : Foundation ℝ where
  plate := liftPlate drum false r.wall 0
  mother := writeState r.raw
  scale := r.f
  U := univ
  bottom _ := 0
  vent := L.clear
  σ := r.s
  directions _ := ⊥

lemma tag_wall (hp : p ∈ drum.wall) :
    r.proto.plate.z p = cylMap (L.mark p) := by
  change cylMap (L.mark (drum.retract p)) = _
  rw [Drum.retract_eq hp]

lemma success [CurvatureAPI] [SheetAPI] (hp : p ∈ region L) :
    r.proto.plate.Sat drum (order L) r.raw p :=
  sat_lift false (r.sheet (by paygrade) (by paygrade))
    (r.local_wall.of_le (by paygrade) (by paygrade)) hp

lemma result [LiftAPI] (hp : p ∈ band L.B.R) :
    Lifted r.wall.h.mat r.wall.Ω r.raw p :=
  lifted false ((r.able hp).of_le (by paygrade))

lemma metric [LiftAPI] (hp : p ∈ band L.B.R) :
    r.proto.P.metric r.proto.mother p = r.wall.h.mat p := by
  rw [← (r.result hp).metric]
  simp only [Problem.metric, Problem.raw, Raw.metric]
  exact congrArg _ (stateOf_spatial_cof (r.raw p))

/-! ### Smooth wall gauge -/

private lemma twoJets {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : V 4 → E} {f : V 4 → V 4}
    (hg : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ 2 g (f y))
    (hs : ∀ l : List (Fin 4), l.length ≤ 2 → ContDiffAt ℝ ∞ (pds l g ∘ f) p) :
    ContDiffAt ℝ ∞ (jetTwo g ∘ f) p := by
  have h₁ (i) : ContDiffAt ℝ ∞ (pd i g ∘ f) p := hs [i] (by simp)
  refine ((hs [] (by simp)).prodMk (contDiffAt_pi.mpr h₁)).prodMk
    (contDiffAt_pi.mpr fun i => ?_)
  have h₂ (j) : ContDiffAt ℝ ∞ (pd i (pd j g) ∘ f) p := hs [i,j] (by simp)
  refine ((h₁ i).prodMk (contDiffAt_pi.mpr h₂)).congr_of_eventuallyEq ?_
  filter_upwards [hg] with y hy
  have hd := (Gauge.cd_parts (k := 1) hy).differentiableAt one_ne_zero
  change pd i (fun x => (g x, parts g x)) _ = _
  rw [pd_prodMk (hy.differentiableAt (by decide)) hd]
  exact Prod.ext rfl (funext fun j => (pd_apply hd j).symm)

lemma ret (hp : p ∈ band L.B.R) (hw : p ∈ drum.wall) :
    ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ drum.retract q ∧ drum.retract q ∈ band L.B.R ∧
      depth (drum.retract q) = 0 := by
  filter_upwards [Drum.eventually_depth_wall hw,
    Drum.tendsto_retract hw
      (mem_nhdsWithin_of_mem_nhds (open_band.mem_nhds hp))] with q hq h
  exact ⟨Drum.contDiffAt_retract' hq,h,mem_wall.mp (Drum.retract_mem hq)⟩

lemma smooth_tag (hp : p ∈ band L.B.R) (hw : p ∈ drum.wall) :
    SmoothNear r.proto.plate.z p :=
  (ret hp hw).mono fun q hq =>
    (cdAt_flat_iff.mp ((cd_cylMap _).comp _
      (r.focus.mark_cd.cdAt (open_band.mem_nhds hq.2.1)))).comp q hq.1

lemma smooth_H [CurvatureAPI] [SheetAPI] (hp : p ∈ band L.B.R) (hw : p ∈ drum.wall) :
    SmoothNear (r.proto.plate.H ∘ drum.retract) p := by
  have he := ret hp hw
  refine smoothNick false (r.sheet (by paygrade) (by paygrade))
    (r.local_wall.of_le (by paygrade) (by paygrade))
    ⟨⟨hp, drum.wall_subset_tube hw⟩,hw⟩ ?_ ?_ (r.smooth_tag hp hw)
  · filter_upwards [he.eventually_nhds] with q hq
    have h := twoJets
      (hq.mono fun _ hy => (r.focus.cd _ hy.2.1).of_le (by paygrade)) (r.focus.face_jets hq)
    exact h.congr_of_eventuallyEq (hq.mono fun _ hy => jetTwo_congr (r.level hy.2.2))
  · exact he.mono fun q hq => (cd_jetTwo r.cd_Ω.contDiffAt).comp q hq.1

lemma nice [CurvatureAPI] [SheetAPI] [PlateAPI] (hp : p ∈ region L) :
    r.proto.P.Nice drum p where
  toValid := valid_problem (by paygrade) (r.success hp).valid
  smooth_force _ := .of_forall fun _ => contDiffAt_const
  smooth_wall hw := (r.smooth_H hp.1 hw).mono fun _ h => cd_shadow h

lemma regular [CurvatureAPI] [SheetAPI] [LiftAPI] [PlateAPI]
    {k : ℕ∞ω} (hk : k ≤ ∞) (hp : p ∈ band L.B.R)
    (hg : Gauge.RegNear (k+3) L.B.g₀ p) :
    Gauge.RegNear k r.proto.mother p ∧ r.proto.plate.Valid drum k p := by
  have k' : k + 3 ≤ ∞ := (add_le_add_left hk _).trans le_rfl
  have hr : Gauge.RegNear k r.raw p := (hg.and (open_band.eventually_mem hp)).mono
    fun _ h => cd_lift false hk (r.do_lift k' h.2 h.1)
  have hz (hw : p ∈ drum.wall) : SmoothNear (r.proto.plate.z ∘ drum.retract) p :=
    .comp (f := drum.retract) (g := r.proto.plate.z)
      (by rw [Drum.retract_eq hw]; exact r.smooth_tag hp hw)
      ((ret hp hw).mono fun _ h => h.1)
  refine ⟨reg_writeState hr (r.result hp).frame, ⟨?_,
    fun hw => (hz hw).mono fun _ h => h.of_le hk,
    fun hw => (r.smooth_H hp hw).mono fun _ h => h.of_le hk,
    fun hw => (r.success ⟨hp,drum.wall_subset_tube hw⟩).valid.nick hw,
    fun hw => (r.success ⟨hp,drum.wall_subset_tube hw⟩).valid.sync hw⟩⟩
  exact hr.mono fun _ h => contDiffAt_pi.mp h.snd.fst 0

lemma solution [CurvatureAPI] [SheetAPI] [PlateAPI] (hp : p ∈ region L) :
    r.proto.P.Sol drum r.proto.mother p ∧ r.proto.P.Full r.proto.mother 1 p :=
  sol_writeState (by paygrade) hp.2
    ((eventually_mem_set.mpr (relOpen.mem _ hp)).mono fun _ h => r.success h)

lemma baseline [CurvatureAPI] [SheetAPI] [LiftAPI] [PlateAPI] :
    r.proto.Baseline L where
  scale_cd := r.cd
  scale_pos := r.pos
  tag _ _ hw := r.tag_wall hw
  metric _ hp := r.metric hp
  factor _ hp := (r.result hp).scale
  regular _ hp :=
    have h := r.regular (k := order L) (by paygrade) hp
      ((open_band.eventually_mem hp).mono fun _ h => (r.focus.cd _ h).of_le (by paygrade))
    ⟨h.1.self_of_nhds,h.2⟩
  exact _ hp := ⟨(r.solution hp).1,r.nice hp⟩
  smooth _ hp := r.regular le_rfl (r.focus.subset hp)
    ((r.focus.isOpen.eventually_mem hp).mono fun _ h => r.focus.clear_cd _ h)

/-! ### Producing seed data -/

def patch : Set (V 4) :=
  {p ∈ band L.B.R | r.s < depth p}

lemma patch_open : IsOpen r.patch :=
  open_band.inter (isOpen_lt continuous_const continuous_depth)

lemma patch_here (hp : p ∈ r.patch) : p ∈ region L :=
  ⟨hp.1, mem_tube.mpr (r.margin.pos.trans hp.2).le⟩

lemma patch_level (hp : p ∈ r.patch) : r.wall.Ω p = 1 :=
  r.shell hp.2.le

lemma patch_phys (hp : p ∈ r.patch) : r.wall.g.mat p = r.wall.h.mat p := by
  change (if 0 < r.wall.Ω p then (r.wall.Ω p ^ 2)⁻¹ else 1) • _ = _
  rw [r.patch_level hp, one_pow, inv_one, ite_self, one_smul]

lemma patch_sliced (hp : p ∈ r.patch) : Sliced (r.wall.g.mat p) := by
  rw [r.patch_phys hp]; exact r.sliced hp.1

lemma patch_metric {k : ℕ∞ω} (hk : k ≤ ∞) (hp : p ∈ r.patch)
    (hg : ContDiffAt ℝ k L.B.g₀ p) :
    Coord.IsMetricAt k r.wall.g.mat p where
  contDiffAt := (r.do_lift hk hp.1 hg).cd_g.congr_of_eventuallyEq
    ((r.patch_open.eventually_mem hp).mono fun _ h => r.patch_phys h)
  eventually_isSymm := (r.patch_open.eventually_mem hp).mono fun _ h =>
    (r.patch_sliced h).isSymm
  det_ne := (r.patch_sliced hp).det_ne

variable {x : V 3}

def slice : Data := Coord.sliceData r.wall.g.mat 0

lemma patch_vac [CurvatureAPI] [SecondAPI] (hx : tx 0 x ∈ r.patch) :
    r.slice.VacAtΛ (-3) x := by
  refine Coord.vacAtΛ_sliceData (r.patch_metric (by decide) hx
    ((r.focus.cd _ hx.1).of_le (by paygrade))) (r.patch_sliced hx) ?_
  rw [← Mfd.ricci_flat]
  exact r.local_wall.einstein.ricci _
    (interior_maximal (fun _ => r.patch_here) r.patch_open hx)

lemma patch_data [CurvatureAPI] [SheetAPI] [LiftSliceAPI] (hx : tx 0 x ∈ r.patch) :
    stateOf (adm 1 r.slice x) = r.proto.mother (tx 0 x) := by
  have e := r.patch_open.eventually_mem hx
  have h := cut_wallLift_one ((r.able hx.1).of_le (by paygrade))
    (e.mono fun _ h => r.patch_level h) (by
      filter_upwards [((continuous_const.tx continuous_id').tendsto x).eventually e] with y hy
      exact ⟨0,(r.success (r.patch_here hy)).exact_eq⟩)
  exact congrArg stateOf h.1.symm

def core : Set (V 3) :=
  base L.B ∩ {x | 4 * r.s ≤ rho x}

lemma closed_core : IsClosed r.core :=
  (isClosed_Icc.preimage continuous_rho).inter
    (isClosed_le continuous_const continuous_rho)

lemma core_patch (hx : x ∈ r.core) : tx 0 x ∈ r.patch :=
  ⟨r.margin.K_band (r.margin.bottom_iff.mpr hx.1),
    by rw [depth_tx]; exact lt_of_lt_of_le (by linarith [r.margin.pos]) hx.2⟩

lemma shell_small (hx : tx 0 x ∈ r.patch) : 0 ≤ rho x := by
  have h := r.margin.pos.trans hx.2
  rw [depth_tx] at h
  exact h.le

def mix (χ : V 3 → ℝ) : Pair := fun x =>
  χ x • r.slice x + (1 - χ x) • ((1,0) : Color)

lemma mix_zero {χ : V 3 → ℝ} (hz : χ x = 0) : r.mix χ x = (1,0) := by
  simp [mix, hz]

lemma mix_ok [CurvatureAPI] [SecondAPI] (χ : V 3 → ℝ)
    (hb : ∀ x, χ x ∈ Icc 0 1)
    (hz : ∀ x, tx 0 x ∉ r.patch → χ x = 0) :
    OK (r.mix χ) := by
  suffices h : ∀ x, (r.mix χ x).1.PosDef ∧ (r.mix χ x).2.IsSymm from
    ⟨fun x => ⟨(h x).1.isSymm,(h x).2⟩,fun x => (h x).1⟩
  intro y
  rcases (hb y).1.eq_or_lt with e|hp
  · rw [r.mix_zero e.symm]
    exact ⟨Matrix.PosDef.one, Matrix.isSymm_zero⟩
  have h : tx 0 y ∈ r.patch := by_contra fun hn => hp.ne' (hz _ hn)
  have hv := r.patch_vac h
  exact ⟨(hv.pos.smul hp).add_posSemidef
      (Matrix.PosSemidef.one.smul (sub_nonneg.mpr (hb y).2)),
    (hv.symm.smul _).add (Matrix.isSymm_zero.smul _)⟩

lemma mix_cd [SecondAPI] {χ : V 3 → ℝ} (hc : ContDiff ℝ ∞ χ)
    {k : ℕ∞ω} (hk : k + 1 ≤ ∞) (hx : tx 0 x ∈ r.patch)
    (hg : ContDiffAt ℝ (k+1) L.B.g₀ (tx 0 x)) :
    ContDiffAt ℝ k (r.mix χ) x := by
  have hd : ContDiffAt ℝ k r.slice x :=
    Coord.contDiffAt_sliceData (r.patch_metric hk hx hg) (r.patch_sliced hx)
  have h := (hc.of_le (le_self_add.trans hk)).contDiffAt (x := x)
  exact (h.smul hd).add ((contDiffAt_const.sub h).smul contDiffAt_const)

open PDE

private lemma singular_periodize {d : Pair} {a : Color}
    (hout : ∀ x, radius < ‖x‖ → d x = a)
    (hx : ¬ SmoothNear (periodize d) x) :
    ∃ n, ¬ SmoothNear d (x + latt n) := by
  rcases lt_or_ge radius ‖reduce x‖ with hf|hf
  · have he : (fun _ => a) =ᶠ[𝓝 x] periodize d :=
      (tendsto_const_nhds.eventually_lt (continuous_norm_reduce.tendsto x) hf).mono
        fun y hy => (hout _ hy).symm
    exact False.elim (hx ((show SmoothNear (fun _ => a) x from
      .of_forall fun _ => contDiffAt_const).congr he))
  obtain ⟨n,e⟩ := exists_reduce x
  rw [e] at hf
  have he : periodize d =ᶠ[𝓝 x] fun y => d (y + latt n) :=
    (reduce_eventuallyEq (hf.trans_lt (by unfold radius; norm_num))).mono
      fun _ hy => congrArg d hy
  have ht : SmoothNear (fun y => y + latt n) x :=
    .of_forall fun _ => contDiffAt_id.add contDiffAt_const
  exact ⟨n,fun hs => hx ((hs.comp (f := fun y => y + latt n) ht).congr he.symm)⟩

lemma seed [CurvatureAPI] [SecondAPI] :
    ∃ d : Pair, IsPeriodic d ∧ OK d ∧ ContDiff ℝ ↑(order L+12 : ℕ) d ∧
      Tidy L d ∧ ∀ x ∈ r.core, d =ᶠ[𝓝 x] r.slice := by
  have tx0 : Continuous (tx (n := 3) 0) := continuous_const.tx continuous_id'
  obtain ⟨χ,hc,hb,h1,h0⟩ := exists_contDiff_cutoff_of_isClosed r.closed_core
    (r.patch_open.preimage tx0).isClosed_compl
    (disjoint_left.mpr fun _ hx hn => hn (r.core_patch hx))
  have hz x (hx : tx 0 x ∉ r.patch) : ∀ᶠ y in 𝓝 x, χ y = 0 :=
    h0.filter_mono (nhds_le_nhdsSet hx)
  have hs x (hx : tx 0 x ∉ r.patch) : SmoothNear (r.mix χ) x :=
    SmoothNear.congr (.of_forall fun _ => contDiffAt_const)
      ((hz x hx).mono fun _ hy => (r.mix_zero hy).symm)
  have ho := r.mix_ok χ hb (fun _ hx => (hz _ hx).self_of_nhds)
  have hout x (hx : radius < ‖x‖) : r.mix χ x = (1,0) :=
    r.mix_zero (hz x (fun h => hx.not_ge
      (norm_of_rho_nonneg (r.shell_small h)))).self_of_nhds
  refine ⟨periodize (r.mix χ), isPeriodic_periodize _, ⟨fun x => ho.1 _, fun x => ho.2 _⟩,
    contDiff_periodize (contDiff_iff_contDiffAt.mpr ?_) (by unfold radius; norm_num) hout,
    ?_,?_⟩
  · intro x
    by_cases hx : tx 0 x ∈ r.patch
    · exact r.mix_cd hc (by paygrade) hx ((r.focus.cd _ hx.1).of_le (by paygrade))
    · exact (hs x hx).self_of_nhds.of_le (by paygrade)
  · intro x hx
    obtain ⟨n,hn⟩ := singular_periodize hout hx
    have hp : tx 0 (x + latt n) ∈ r.patch := by_contra fun h => hn (hs _ h)
    refine ⟨n,r.shell_small hp,fun _ hc' => hn ?_⟩
    filter_upwards [(tx0.tendsto _).eventually (r.patch_open.eventually_mem hp),
      (tx0.tendsto _).eventually (r.focus.isOpen.eventually_mem hc')] with y hy hy'
    exact r.mix_cd hc le_rfl hy (r.focus.clear_cd _ hy')
  · intro x hx
    filter_upwards [h1.filter_mono (nhds_le_nhdsSet hx),
        (continuous_norm.tendsto x).eventually_lt tendsto_const_nhds (half_norm hx.1.1)]
      with y hy hy'
    rw [periodize_eq _ hy', mix, hy, one_smul, sub_self, zero_smul, add_zero]

include r in
lemma ready [CurvatureAPI] [SecondAPI]
    [SheetAPI] [LiftAPI] [LiftSliceAPI] [PlateAPI]
    [Encoded.API] [Change.API] [InitialAPI] :
    Nonempty (Rack L) := by
  obtain ⟨d,hp,hv,hc,ht,he⟩ := r.seed
  let v := Constraint.encode d
  have hec x : ContDiffAt ℝ ∞ enc (d x) := Change.API.enc (hv.2 x).det_pos
  have hc' : ContDiff ℝ ↑(order L+12 : ℕ) v :=
    contDiff_iff_contDiffAt.mpr fun x => ((hec x).of_le (by paygrade)).comp x hc.contDiffAt
  have h₂ := hc'.of_le (m := 2) (by paygrade)
  have hv' := Change.encode_valid hv
  refine rack (v := v) r.focus r.margin r.baseline (fun _ hp => (r.solution hp).2)
    (hp.comp enc) hv' hc' (fun x hx => ht x fun hd => hx (hd.mono fun y hy =>
      (hec y).comp y hy)) ?_
  intro x hx hlt
  have hk : x ∈ r.core := ⟨hx,hlt.le⟩
  filter_upwards [(he x hk).eventuallyEq_nhds,
    ((continuous_const.tx continuous_id').tendsto x).eventually
      (r.patch_open.eventually_mem (r.core_patch hk))]
    with y hy hy'
  rw [data_eq hv' h₂, ← vac_iff hv' h₂, Change.decode_encode hv]
  refine ⟨?_,(r.patch_vac hy').congr hy⟩
  rw [Function.comp_apply, adm_congr hy]
  exact r.patch_data hy'

end Rig

/-- Foundation of the PEC experiment. -/
theorem build [CurvatureAPI] [SecondAPI]
    [SheetAPI] [LiftAPI] [LiftSliceAPI] [PlateAPI]
    [Encoded.API] [Change.API] [InitialAPI] [StateAPI] [PaintAPI] :
    FoundationAPI where
  build h := by
    obtain ⟨r⟩ := rig h
    obtain ⟨R⟩ := r.ready
    exact R.conclusion

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Record.Foundation.build

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Foundation
