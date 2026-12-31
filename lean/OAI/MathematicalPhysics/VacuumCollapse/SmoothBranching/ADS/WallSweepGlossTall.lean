module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.GlossAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryMaps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchSliceDataAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsQuot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceChart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Drum

/-!
# The scales and coordinates of a Pane

In these coordinates both the time vector and the time covector are
timelike. The defining function might be in any gauge. We give
basic geometric lemmas, then use the freedom to choose the defining
function to pass between general regular solutions in these coordinates
and ones better adapted to the initial data formalism of Cartan.
This is also needed in reading off solutions in the gauges required
for spacetime jet comparison.

See ADf.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Sweep Set Filter
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

lemma tall_base : Drum.unit.base = disk := Set.ext fun _ => mem_disk.symm

lemma tall_tube : Drum.unit.tube = tube := by
  ext
  rw [Drum.mem_tube, mem_tube, tall_base]

lemma tall_rim {x : V 3} : x ∈ Drum.unit.rim ↔ x ⬝ᵥ x = 1 := rad_eq_one

lemma tall_wall {p : V 4} : p ∈ Drum.unit.wall ↔ defZ p = 0 := defZ_zero.symm

namespace Wall

variable {W : Wall (flat 4)} {U K : Set (V 4)} {p : V 4} {x : V 3} {k : ℕ∞ω}

/-! ## Slicing and threading -/

/-- Coordinates well-oriented and both slicing and threading. -/
structure Tall (c : Cone 4) : Prop where
  good : c.Good
  temporal : c.temporal (Pi.single 0 1)
  time : c.time (tx 1 0)

namespace Tall
open Cone.Extensions

variable {c : Cone 4}

lemma sliced (h : Tall c) : Sliced c.g := h.good.sliced h.temporal

lemma cone_eq (h : Tall c) : c = Cone.ofSlice c.g := (h.good.slice_eq h.temporal).symm

lemma upright (h : Tall c) : Upright c.g :=
  ⟨h.sliced, by rw [← h.cone_eq]; exact h.time⟩

lemma of_upright {m} (h : Upright m) : Tall (Cone.ofSlice m) :=
  ⟨h.sliced.good, h.sliced.temporal, h.time⟩

lemma eventually (h : Tall c) : ∀ᶠ c' in 𝓝 c, Tall c' := by
  have e : Tendsto id (𝓝 c) (𝓝 c) := tendsto_id
  filter_upwards [e.eventually_good h.good, e.eventually_time_const h.time,
    e.eventually_temporal tendsto_const_nhds h.temporal]
    with _ hg ht hs using ⟨hg, hs, ht⟩

lemma of_sliced (hg : c.Good) (hs : Sliced c.g) (ht : c.time (tx 1 0)) : Tall c := by
  have he := hg.eq_of_time hs.good rfl ht ⟨hg.neg ht, by simp⟩
  exact ⟨hg, he.symm ▸ hs.temporal, ht⟩

lemma of_slice (hg : c.Good) (hs : (sliceMetric c.g).PosDef)
    (ht : c.time (tx 1 0)) : Tall c :=
  of_sliced hg (sliced_iff_sliceMetric.mpr ⟨hg.toLorentz, hs⟩) ht

lemma scale (h : Tall c) {a : ℝ} (ha : 0 < a) : Tall (c.scale a) :=
  ⟨h.good.scale ha, (c.scale_temporal ha).mpr h.temporal, h.time⟩

lemma phys (h : Tall (W.h.cone p)) : Tall (W.g.cone p) :=
  scale h (by split_ifs <;> positivity)

lemma posDef {t : ℝ} {g : Lor (flat 4)} (h : Tall (g.cone (tx t x))) :
    (g.first (flat 3) (tx t) x).PosDef := by
  rw [first_tx]
  exact h.sliced.sliceMetric_posDef

end Tall

lemma pane_iff_tall (h : W.Good k U) (hu : RelOpen U tube) :
    W.Pane k U ↔ ∀ p ∈ U, Tall (W.h.cone p) := by
  constructor
  · intro hw p hp
    refine Tall.of_slice (h.toBasic.good hp) ?_ (hw.time _ hp)
    have hs := hw.spacelike (p 0) (sp p) (by simpa using hp)
    simpa only [first_tx, tx_sp] using hs
  · exact fun ht => ⟨h, hu, fun p hp => (ht p hp).time, fun _ _ hp => (ht _ hp).posDef⟩

lemma Pane.tall (h : W.Pane k U) (hp : p ∈ U) : Tall (W.h.cone p) :=
  (pane_iff_tall h.toGood h.tube).mp h p hp

lemma Basic.tall_region (h : W.Basic k U) :
    RelOpen {p ∈ U | Tall (W.h.cone p)} U :=
  ⟨fun _ hp => hp.1, fun p hp => inter_mem self_mem_nhdsWithin
    ((Lor.goodOn_flat.mp h.goodOn).2 p hp.1 hp.2.eventually)⟩

lemma Good.pane_region (h : W.Good k U) (hu : RelOpen U tube) :
    W.Pane k {p ∈ U | Tall (W.h.cone p)} :=
  (pane_iff_tall (h.mono h.tall_region) (h.tall_region.trans hu)).mpr fun _ hp => hp.2

lemma Basic.ambient_tall (h : W.Basic k U) (hp : p ∈ U) :
    ∀ᶠ q in 𝓝 p, ContDiffAt ℝ k W.h.mat q ∧ ContinuousAt W.h.cone q := by
  obtain ⟨_, hu, hg⟩ := h.regularNear
  obtain ⟨hg, ho, hc⟩ := Lor.regular_flat.mp hg
  filter_upwards [ho.mem_nhds (hu hp)] with q hq
  exact ⟨hc.contDiffAt (ho.mem_nhds hq),
    (Lor.goodOn_flat.mp hg).2.continuousAt (ho.mem_nhds hq)⟩

lemma Pane.ambient (h : W.Pane k U) (hp : p ∈ U) :
    ∀ᶠ q in 𝓝 p, ContDiffAt ℝ k W.h.mat q ∧ Tall (W.h.cone q) := by
  have g := h.toBasic.ambient_tall hp
  exact (g.mono fun _ a => a.1).and (g.self_of_nhds.2.eventually (h.tall hp).eventually)

lemma Pane.plumb (h : W.Pane k U) (sub : K ⊆ U) : Plumb .unit W.h K := by
  intro p hp
  filter_upwards [(h.ambient (sub hp)).filter_mono nhdsWithin_le_nhds]
    with q hq using ⟨hq.2.upright, hq.2.cone_eq, hq.1.continuousAt.continuousWithinAt⟩

lemma Pane.inner (h : W.Pane k U) (hx : x ∈ interior disk) (hm : tx 0 x ∈ U) :
    tx 0 x ∈ interior U :=
  h.tube.interior_eq.symm ▸ ⟨hm, mem_interior_tube.mpr (by simpa using hx)⟩

end Wall

namespace Rep

lemma Adapted.tall {a : Rep} (h : a.Adapted) {k : ℕ∞ω} {U : Set (V 4)}
    (g : a.wall.Basic k U) (sub : sheet ⊆ U) :
    sheet ⊆ {p ∈ U | Wall.Tall (a.wall.h.cone p)} := by
  rintro _ ⟨x, hx, rfl⟩
  have hs : tx 0 x ∈ sheet := ⟨x,hx,rfl⟩
  have hm := sub hs
  exact ⟨hm, Wall.Tall.of_slice (g.good hm) (by simpa only [first_tx] using h.spacelike x hx)
    (h.time _ hs)⟩

end Rep

/-! ## The Pane contract -/

namespace Sweep

theorem paneAPI [SurfaceAPI] [SecondAPI] : PaneAPI where
  restrict hw sub h := ⟨hw.toGood.mono (h.mono sub hw.tube.subset), h,
    fun p hp => hw.time p (sub hp), fun t x hp => hw.spacelike t x (sub hp)⟩
  downgrade hw low high := ⟨hw.toGood.of_le low high, hw.tube, hw.time, hw.spacelike⟩
  temporal hw p hp := Lor.temporalAt_proj_iff.mpr (hw.tall hp).temporal
  sliced hw _ hp := (hw.tall hp).sliced
  cone_eq hw _ hp := (hw.tall hp).cone_eq
  floor_cd hw h _ hx hm :=
    (hw.einstein.toRegular.of_le h).contDiffAt_induced (cd_tx _ _) (hw.inner hx hm)
      (hw.tall hm).phys.posDef
  floor_vac hw _ hx hm :=
    (hw.einstein.toRegular.of_le hw.low).vacAtΛ_induced (cd_tx _ _) (hw.inner hx hm)
      (hw.tall hm).phys.posDef (hw.einstein.ricci _ (hw.inner hx hm))
  pane_near hw sub hU temporal time := by
    refine ⟨_, ?_, ?_, hw.pane_region hU⟩
    · exact fun p hp => ⟨sub hp, hw.toBasic.good (sub hp),
        Lor.temporalAt_proj_iff.mp (temporal p hp), time p hp⟩
    · exact fun _ hp => hp.1
  pane_thread {a} _ _ ht hw := ⟨hw, a.open_iff.mp hw.isOpen, ht.time, ht.spacelike⟩
  pane_germ {a} hg := by
    obtain ⟨_, sub, h⟩ := hg.solution
    exact ⟨_, hg.tall h.toBasic sub, h.pane_region (a.open_iff.mp h.isOpen)⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Sweep.paneAPI

end Sweep

namespace Wall
variable {W W' : Wall (flat 4)} {U K : Set (V 4)} {p : V 4} {x : V 3} {k l : ℕ∞ω}

/-! ## Gauge changes and slice data -/

lemma floor_congr [SurfaceAPI] {g : Lor (flat 4)}
    (e : W.g.cone =ᶠ[𝓝 (tx 0 x)] g.cone) :
    W.floorData x = g.induced (tx 0) x :=
  Prod.ext (Lor.first_congr e .rfl) (Lor.dataK_congr e .rfl)

lemma floor_read [SurfaceAPI] [SecondAPI]
    (h : ∀ᶠ p in 𝓝 (tx 0 x), Tall (W.h.cone p))
    {g : V 4 → Mat 4 4}
    (e : W.g.mat =ᶠ[𝓝 (tx 0 x)] g) :
    W.floorData x = Coord.sliceData g 0 x := by
  rw [Coord.sliceData_eq_induced (e.eq_of_nhds ▸ h.self_of_nhds.phys.sliced)]
  apply floor_congr
  filter_upwards [h, e] with p hp he
  exact hp.phys.cone_eq.trans (congrArg _ he)

lemma Pane.slices [SurfaceAPI] [SecondAPI] (h : W.Pane k U) (hm : tx 0 x ∈ U) :
    W.floorData x = Coord.sliceData W.g.mat 0 x :=
  floor_read ((h.ambient hm).mono fun _ h => h.2) .rfl

lemma tall_data_floor : W.data (tx 0) = W'.data (tx 0) ↔
    EqOn W.floorData W'.floorData (interior disk) := by
  constructor
  · intro e x hx
    have h₁ := congrArg (fun d => d.h x) e
    have h₂ := congrArg (fun d => d.k x) e
    simp only [data, indicator_of_mem hx] at h₁ h₂
    exact Prod.ext h₁ h₂
  · intro e
    apply IData.ext
    · exact indicator_congr fun x hx => congrArg Prod.fst (e hx)
    · exact indicator_congr fun x hx => congrArg Prod.snd (e hx)

namespace GaugeChange

variable (e : W.GaugeChange W' k U)
include e

lemma pane_face : W'.face U = W.face U := by
  ext p
  apply and_congr_right
  intro hp
  obtain ⟨a,ha,he,-⟩ := e.scale p hp
  rw [he, mul_eq_zero, or_iff_right ha.ne']

lemma pane_back (h : W.Basic k U) : W'.GaugeChange W k U := by
  refine ⟨h.regularNear, h.cdNear, fun p hp => ?_, e.pane_face.symm ▸ e.mark.symm⟩
  obtain ⟨a,ha,he,hs⟩ := e.scale p hp
  exact ⟨a⁻¹, by positivity, by rw [he, inv_mul_cancel_left₀ ha.ne'],
    by rw [hs, Cone.scale_scale, inv_pow, inv_mul_cancel₀ (by positivity), Cone.scale_one]⟩

lemma floor [SurfaceAPI] (h : W.Basic k U) (hm : tx 0 x ∈ interior U) :
    W'.floorData x = W.floorData x := by
  apply floor_congr
  filter_upwards [isOpen_interior.mem_nhds hm] with p hp
  obtain ⟨a,ha,he,hs⟩ := e.scale p (interior_subset hp)
  rw [g_cone ((e.basic h).pos hp), g_cone (h.pos hp), hs, he, Cone.scale_scale, mul_pow,
    mul_inv_rev, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]

lemma pane [CurvatureAPI] (h : W.Pane k U) : W'.Pane k U := by
  apply (pane_iff_tall (e.good h.toGood) h.tube).mpr
  intro p hp
  obtain ⟨a,ha,-,hs⟩ := e.scale p hp
  rw [hs]
  exact (h.tall hp).scale (by positivity)

lemma drained (hu : RelOpen U tube) (sub : K ⊆ U) (hd : Drained .unit W.h K) :
    Drained .unit W'.h K := by
  apply hd.change
  intro p hp
  rw [tall_tube]
  filter_upwards [hu.mem p (sub hp)] with q hq
  obtain ⟨a,ha,-,hs⟩ := e.scale q hq
  unfold Lor.causal
  rw [hs]
  exact fun _ => (Cone.scale_causal _ (by positivity)).mp

end GaugeChange

/-! ## Passing between defining functions -/

lemma gloss_defZ (k : ℕ∞ω) : ContDiff ℝ k defZ :=
  (cd_iff_contDiff (flat 4) line).mp (cd_defZ k)

/-- Ratio of a general defining function by the standard one. -/
def ratioZ (Ω : V 4 → ℝ) := Division.quot defZ Ω

def weightZ (W : Wall (flat 4)) := ratioZ W.Ω

/-- `b` can be used as a regular defining-function ratio. -/
structure Ratio (k : ℕ∞ω) (b Ω : V 4 → ℝ) (p : V 4) : Prop where
  reg : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ k b q
  pos : 0 < b p
  link : Ω =ᶠ[𝓝 p] fun q => b q * defZ q

private lemma deriv_det {f : V 4 → ℝ} (h : jac (flat 4) line f p ≠ 0) :
    fderiv ℝ f p ≠ 0 := by
  intro e
  apply h
  ext i j; fin_cases i
  have hj : (jac (flat 4) line f p *ᵥ Pi.single j 1) 0 = 0 := by
    rw [jac_mulVec]
    change fderiv ℝ f p _ = 0
    rw [e]
    rfl
  simpa using hj

lemma deriv_defZ (h : defZ p = 0) : fderiv ℝ defZ p ≠ 0 :=
  deriv_det (jac_defZ_ne h)

lemma ratioZ_defZ : ratioZ defZ = fun _ => 1 := by
  ext p
  by_cases h : defZ p = 0
  · exact Division.quot_eq h (deriv_defZ h) (fun _ => (mul_one _).symm)
  · apply mul_right_cancel₀ h
    rw [one_mul]
    exact Division.quot_mul id

lemma Ratio.unit : Ratio k (fun _ => 1) defZ p :=
  ⟨.of_forall fun _ => contDiffAt_const, one_pos, .of_forall fun _ => (one_mul _).symm⟩

lemma Ratio.of_le {b Ω} (h : Ratio k b Ω p) (hle : l ≤ k) : Ratio l b Ω p :=
  ⟨h.reg.mono fun _ h => h.of_le hle, h.pos, h.link⟩

lemma ratioZ_mul {Ω : V 4 → ℝ} (h : defZ p = 0 → Ω p = 0) :
    Ω p = ratioZ Ω p * defZ p := (Division.quot_mul h).symm

lemma cd_ratioZ {Ω : V 4 → ℝ} (hk : k ≤ ∞)
    (hc : ContDiffAt ℝ (k+1) Ω p)
    (h : ∀ᶠ q in 𝓝 p, defZ q = 0 → Ω q = 0) : ContDiffAt ℝ k (ratioZ Ω) p := by
  by_cases hp : defZ p = 0
  · exact Division.contDiffAt_quot hk (gloss_defZ _).contDiffAt hc (deriv_defZ hp) h
  · exact Division.contDiffAt_quot_of_ne (gloss_defZ _).contDiffAt (hc.of_le le_self_add) hp

lemma Basic.cd_omegaZ (h : W.Basic k U) (hp : p ∈ U) :
    ∀ᶠ q in 𝓝 p, ContDiffAt ℝ k W.Ω q :=
  (h.cdNear.eventually hp).mono fun _ => (cdAt_iff_contDiffAt (flat 4) line).mp

lemma inner_defZ (hu : RelOpen U tube) :
    p ∈ interior U ↔ p ∈ U ∧ 0 < defZ p := by
  rw [hu.interior_eq, mem_inter_iff, mem_interior_tube, defZ_pos]

lemma Basic.defZ_zero (h : W.Basic k U) (hu : RelOpen U tube) (hp : p ∈ U) :
    ∀ᶠ q in 𝓝 p, defZ q = 0 → W.Ω q = 0 := by
  filter_upwards [eventually_nhdsWithin_iff.mp (hu.mem p hp)] with q hq
  intro hz
  have hf : q ∈ W.face U := by
    rw [h.face_eq]
    exact ⟨hq (defZ_nonneg.mp hz.ge), fun hi => hz.not_gt ((inner_defZ hu).mp hi).2⟩
  exact hf.2

lemma Basic.ratio (h : W.Basic (k+1) U) (hu : RelOpen U tube) (hp : p ∈ U) :
    Ratio k W.weightZ W.Ω p := by
  have e := h.defZ_zero hu hp
  have hc := h.cd_omegaZ hp
  have hr : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ k W.weightZ q := by
    filter_upwards [hc, e.eventually_nhds] with q hc e
    exact cd_ratioZ (le_self_add.trans h.high) hc e
  refine ⟨hr, ?_, e.mono fun _ => ratioZ_mul⟩
  have hi {q} (hq : q ∈ interior U) : 0 < W.weightZ q := by
    have hd := ((inner_defZ hu).mp hq).2
    have hp := h.pos hq
    rw [ratioZ_mul (Ω := W.Ω) (fun he => (hd.ne' he).elim)] at hp
    exact pos_of_mul_pos_left hp hd.le
  rcases (defZ_nonneg.mpr (hu.subset hp)).eq_or_lt with hz | hp'
  · have hm := deriv_det (h.transverse p ⟨hp, e.self_of_nhds hz.symm⟩)
    have hn := Division.fderiv_eq_quot_smul (gloss_defZ _).contDiffAt hz.symm
      (deriv_defZ hz.symm) ((hc.self_of_nhds.of_le h.one_le).differentiableAt one_ne_zero) e
    have hn' : W.weightZ p ≠ 0 := left_ne_zero_of_smul (hn ▸ hm)
    by_contra! he
    have he := hr.self_of_nhds.continuousAt.eventually_lt continuousAt_const
      (lt_of_le_of_ne he hn')
    obtain ⟨q, hq, he⟩ := ((mem_closure_iff_frequently.mp (h.closure hp)).and_eventually he).exists
    exact he.asymm (hi hq)
  · exact hi ((inner_defZ hu).mpr ⟨hp,hp'⟩)

/-- Replace defining function and marking function; adjust metric for
same physical metric when β is the new weight. Used both ways in
passing through PEC. In the return trip we must also account for the
fact that PEC doesn't prescribe Ω. -/
def refinish (W : Wall (flat 4)) (β Ω : V 4 → ℝ) (mark : V 4 → cyl) :
    Wall (flat 4) where
  h := Lor.ofSlice fun p => (β p / W.weightZ p)^2 • W.h.mat p
  Ω := Ω
  mark := mark

abbrev stripped (W : Wall (flat 4)) := W.refinish (fun _ => 1) defZ W.mark

/-- Regularity criterion. -/
lemma tall_regular {g : V 4 → Mat 4 4}
    (h : ∀ p ∈ U, ∀ᶠ q in 𝓝 p, ContDiffAt ℝ k g q ∧ Sliced (g q)) :
    RegNear (Lor.ofSlice g) k U := by
  exact ⟨interior {q | ContDiffAt ℝ k g q ∧ Sliced (g q)},
    fun _ hp => mem_interior_iff_mem_nhds.mpr (h _ hp),
    Lor.regular_ofSlice (fun _ hp => (interior_subset hp).2)
      isOpen_interior (fun _ hp => (interior_subset hp).1.contDiffWithinAt)⟩

variable {β Ω : V 4 → ℝ} {mark : V 4 → cyl}

lemma Ratio.cd (h : Ratio k β Ω p) : ContDiffAt ℝ k β p := h.reg.self_of_nhds

lemma Ratio.pos_near (h : Ratio k β Ω p) : ∀ᶠ q in 𝓝 p, 0 < β q :=
  h.cd.continuousAt.eventually (lt_mem_nhds h.pos)

lemma Pane.ratio (h : W.Pane (k+1) U) (hp : p ∈ U) :
    Ratio k W.weightZ W.Ω p := h.toBasic.ratio h.tube hp

lemma Pane.refinish_gauge (h : W.Pane (k+1) U)
    (hr : ∀ p ∈ U, Ratio k β Ω p)
    (hm : EqOn mark W.mark (W.face U)) :
    W.GaugeChange (W.refinish β Ω mark) k U := by
  refine ⟨tall_regular fun p hp => ?_, cdNear_iff.mpr fun p hp => ?_, fun p hp => ?_, hm⟩
  · have ho := h.ratio hp
    have hn := hr p hp
    filter_upwards [h.ambient hp, ho.reg, hn.reg, ho.pos_near, hn.pos_near] with
      q hq hco hcn hpo hpn
    exact ⟨((hcn.div hco hpo.ne').pow 2).smul (hq.1.of_le le_self_add),
      (sliced_smul_iff (by positivity)).mpr hq.2.sliced⟩
  · have hn := hr p hp
    filter_upwards [hn.reg, hn.link.eventuallyEq_nhds] with q hc e
    exact (cdAt_iff_contDiffAt (flat 4) line).mpr
      ((hc.mul (gloss_defZ k).contDiffAt).congr_of_eventuallyEq e)
  · have ho := h.ratio hp
    have hn := hr p hp
    have ha := div_pos hn.pos ho.pos
    refine ⟨_, ha, hn.link.eq_of_nhds.trans ?_, ?_⟩
    · rw [ho.link.eq_of_nhds, ← mul_assoc, div_mul_cancel₀ _ ho.pos.ne']
    · exact (Cone.ofSlice_smul (pow_pos ha 2) _).trans
        (congrArg (fun c => Cone.scale c _) (h.tall hp).cone_eq.symm)

lemma Pane.stripped_gauge (h : W.Pane (k+1) U) :
    W.GaugeChange W.stripped k U :=
  h.refinish_gauge (fun _ _ => Ratio.unit) fun _ _ => rfl

lemma Pane.refinish [CurvatureAPI] [PaneAPI] (h : W.Pane (k+1) U) (low : 2 ≤ k)
    (hr : ∀ p ∈ U, Ratio k β Ω p)
    (hm : EqOn mark W.mark (W.face U)) :
    (W.refinish β Ω mark).Pane k U :=
  (h.refinish_gauge hr hm).pane (h.downgrade low le_self_add)

lemma Pane.stripped [CurvatureAPI] [PaneAPI] (h : W.Pane (k+1) U) (low : 2 ≤ k) :
    W.stripped.Pane k U :=
  h.refinish low (fun _ _ => Ratio.unit) fun _ _ => rfl

end Wall

namespace Sweep
open SmoothBranching.Extensions

open Wall Ultra

/-! ## Division along the initial sheet

In comparing germs we only know the high jets approximate on the
initial sheet. But that's enough even for division and normalization:
choose a section staying on the sheet and through to the wall.
-/

variable {p : V 4} {W : Wall (flat 4)}

lemma gloss_sheet : p ∈ sheet ↔ p 0 = 0 ∧ 0 ≤ defZ p := by
  rw [defZ_nonneg, mem_tube]
  exact ⟨by rintro ⟨x, hx, rfl⟩; exact ⟨rfl, by simpa⟩, fun h => ⟨_, h.2, by rw [← h.1, tx_sp]⟩⟩

lemma Boot.omega_zero (h : Boot W) (hp : p ∈ sheet) :
    ∀ᶠ q in 𝓝 p, defZ q = 0 → W.Ω q = 0 := by
  obtain ⟨_, sub, h⟩ := h
  exact h.defZ_zero h.tube (sub hp)

lemma Boot.positive_weight (h : Boot W) (hp : p ∈ sheet) : 0 < W.weightZ p := by
  obtain ⟨_, sub, h⟩ := h
  exact (Pane.ratio (k := ∞) h (sub hp)).pos

lemma Boot.stripped [PaneAPI] [CurvatureAPI] (h : Boot W) : Boot W.stripped := by
  obtain ⟨_, sub, h⟩ := h
  exact ⟨_, sub, Pane.stripped (k := ∞) h (by decide)⟩

private lemma sheet_section (n : ℕ) (hz : defZ p = 0) :
    ∃ q : V 4 × ℝ → V 4, ContDiffAt ℝ (n+1 : ℕ) q (p,0) ∧
      (∀ᶠ x in 𝓝 p, q (x, defZ x) = x) ∧
      (∀ᶠ x in 𝓝 (p,0), defZ (q x) = x.2) ∧
      (∀ᶠ x in 𝓝 (p,0), x.1 ∈ sheet → 0 ≤ x.2 → q x ∈ sheet) := by
  obtain ⟨q,hq,he,hv⟩ := Division.section_exists (by simp)
    (gloss_defZ (n+1 : ℕ)).contDiffAt (deriv_defZ hz)
  rw [hz] at hq hv
  let q' := fun x : V 4 × ℝ => tx (x.1 0) (sp (q x))
  have hv' : ∀ᶠ x in 𝓝 (p,0), defZ (q' x) = x.2 := by
    simpa only [q', defZ, sp_tx] using hv
  refine ⟨q', (contDiffAt_pi.mp contDiffAt_fst 0).tx hq.sp, ?_, hv', ?_⟩
  · filter_upwards [he] with x he
    dsimp only [q']
    rw [he, tx_sp]
  · filter_upwards [hv'] with x hv'
    rw [gloss_sheet, gloss_sheet, hv']
    exact fun h hp => ⟨h.1, hp⟩

variable {n : ℕ}

/-- Convergence of dividing by the standard defining function along the sheet.
Control the numerator only on the sheet; vanishing is required locally but no
fixed collar is needed. -/
lemma tendsJet_ratioZ {ι : Type*} {l : Filter ι}
    {x : ι → V 4} (hx : Tendsto x l (𝓝[sheet] p))
    {g : ι → V 4 → ℝ} {g₀ : V 4 → ℝ}
    (hc : TendsJet (n+1) (l ×ˢ 𝓝[sheet] p) (fun z => g z.1) Prod.snd g₀ p)
    (hz₀ : ∀ᶠ y in 𝓝 p, defZ y = 0 → g₀ y = 0)
    (hz : ∀ᶠ i in l, ∀ z ∈ sheet, ∀ᶠ y in 𝓝 z, defZ y = 0 → g i y = 0) :
    TendsJet n l (fun i => ratioZ (g i)) x (ratioZ g₀) p := by
  have hx' := hx.mono_right nhdsWithin_le_nhds
  have d := (gloss_defZ (n+1 : ℕ)).contDiffAt.tendsJet hx'
  by_cases h : defZ p = 0
  swap
  · have hi := hc.reindex (tendsto_id.prodMk hx)
    apply (((d.inv h).mul hi).of_le n.le_succ).congr
    · have he := (gloss_defZ 0).continuous.continuousAt.eventually_ne h
      filter_upwards [hx'.eventually he.eventually_nhds] with i h
      exact h.mono fun _ h => (ite_eq_right h).symm
    · exact ((gloss_defZ 0).continuous.continuousAt.eventually_ne h).mono fun _ h => (ite_eq_right h).symm
  obtain ⟨q,hq,he,hv,hs⟩ := sheet_section n h
  have qp : q (p,0) = p := by simpa only [h] using he.self_of_nhds
  have qr {g : V 4 → ℝ} {y}
      (hc : ContinuousAt q (y,0))
      (he : ∀ᶠ x in 𝓝 y, q (x, defZ x) = x)
      (hv : ∀ᶠ x in 𝓝 (y,0), defZ (q x) = x.2)
      (hz : ∀ᶠ z in 𝓝 (q (y,0)), defZ z = 0 → g z = 0) :
      ∀ᶠ x in 𝓝 y, g x = g (q (x, defZ x)) - g (q (x,0)) := by
    filter_upwards [he, (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually
      (hv.and (hc.eventually hz))] with x he hx
    dsimp only [id_eq] at hx
    rw [he, hx.2 hx.1, sub_zero]
  apply d.quot (G := fun i => g i ∘ q) (G₀ := g₀ ∘ q) hx' (deriv_defZ h)
  · intro t _
    rw [h, mul_zero]
    let r := 𝓝[Icc (0:ℝ) 1] t
    let z (w : ι × ℝ) := (x w.1, w.2 * defZ (x w.1))
    have hz : Tendsto z (l ×ˢ r) (𝓝 (p,0)) := by
      simpa [h] using (hx'.comp tendsto_fst).prodMk_nhds
        ((tendsto_snd.mono_right nhdsWithin_le_nhds).mul (d.tendsto.comp tendsto_fst))
    apply (hq.tendsJet hz).andThen
    rw [qp]
    have hq' : Tendsto (q ∘ z) (l ×ˢ r) (𝓝[sheet] p) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨by simpa [qp] using hq.continuousAt.tendsto.comp hz, ?_⟩
      have hm : ∀ᶠ t in r, t ∈ Icc (0:ℝ) 1 := self_mem_nhdsWithin
      filter_upwards [hz.eventually hs, tendsto_fst.eventually
        (hx.eventually eventually_mem_nhdsWithin), tendsto_snd.eventually hm] with w hs hx ht
      exact hs hx (mul_nonneg ht.1 (gloss_sheet.mp hx).2)
    exact hc.reindex (tendsto_fst.prodMk hq')
  · have hp := hx'.prodMk_nhds (tendsto_const_nhds (x := (0:ℝ)))
    filter_upwards [hp.eventually (hq.eventually (by simp)),
      hx'.eventually he.eventually_nhds, hp.eventually hv.eventually_nhds,
      hp.eventually hs, hz, hx.eventually eventually_mem_nhdsWithin] with i hq he hv hs hz hx
    exact qr hq.continuousAt he hv (hz _ (hs hx le_rfl))
  · exact qr hq.continuousAt he hv (by rwa [qp])

lemma gloss_nat_inf (n : ℕ) : (n : ℕ∞ω) ≤ ∞ :=
  WithTop.coe_le_coe.mpr (le_top (a := (n : ℕ∞)))

private lemma sheet_jet {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : V 4 → F} {g : Hy (V 4 → F)} (hp : p ∈ sheet)
    (hf : ∀ p ∈ sheet, ContDiffAt ℝ ∞ f p)
    (hg : Ev (∀ p ∈ sheet, ContDiffAt ℝ ∞ g p))
    (h : ∀ ε : ℝ, 0 < ε → Ev (∀ p ∈ sheet, jnorm n (g - f) p < ε)) :
    TendsJet n (uf ×ˢ 𝓝[sheet] p) (fun z => @g z.1) Prod.snd f p := by
  have hd : TendsJet n (uf ×ˢ 𝓝[sheet] p) (fun z => @g z.1 - f) Prod.snd 0 p := by
    refine ⟨contDiffAt_const, ?_, fun j hj => ?_⟩
    · filter_upwards [tendsto_fst.eventually hg,
        tendsto_snd.eventually eventually_mem_nhdsWithin] with z hg hz
      exact ((hg _ hz).sub (hf _ hz)).of_le (gloss_nat_inf n)
    · refine Metric.tendsto_nhds.mpr fun ε he => ?_
      filter_upwards [tendsto_fst.eventually (h ε he),
        tendsto_snd.eventually eventually_mem_nhdsWithin] with z h hz
      simp only [iteratedFDeriv_zero, Pi.zero_apply, dist_zero_right]
      exact (iteratedFDeriv_le_jnorm hj).trans_lt (h _ hz)
  simpa using hd.add (((hf p hp).of_le (gloss_nat_inf n)).tendsJet
    (tendsto_snd.mono_right nhdsWithin_le_nhds))

lemma Boot.cd_mat (h : Boot W) (hp : p ∈ sheet) :
    ContDiffAt ℝ ∞ W.h.mat p := by
  obtain ⟨_, sub, h⟩ := h
  exact (h.ambient (sub hp)).self_of_nhds.1

lemma Boot.cd_omega (h : Boot W) (hp : p ∈ sheet) :
    ContDiffAt ℝ ∞ W.Ω p := by
  obtain ⟨_, sub, h⟩ := h
  exact (h.cd_omegaZ (sub hp)).self_of_nhds

variable {W' : Hy (Wall (flat 4))}

lemma BootChange.of_le (h : BootChange n W W') {m} (hm : m ≤ n) :
    BootChange m W W' :=
  { h with near := fun ε he => (h.near ε he).mono fun h p hp =>
      ⟨(jnorm_mono hm).trans_lt (h p hp).1, (jnorm_mono hm).trans_lt (h p hp).2⟩ }

lemma BootChange.sheet_metric (h : BootChange n W W') (hp : p ∈ sheet) :
    TendsJet n (uf ×ˢ 𝓝[sheet] p) (fun z => (@W' z.1).h.mat) Prod.snd W.h.mat p :=
  sheet_jet hp (fun _ => h.base.cd_mat) (h.boot.mono fun g _ => g.cd_mat)
    (fun ε he => (h.near ε he).mono fun h p hp => (h p hp).1)

lemma BootChange.sheet_omega (h : BootChange n W W') (hp : p ∈ sheet) :
    TendsJet n (uf ×ˢ 𝓝[sheet] p) (fun z => (@W' z.1).Ω) Prod.snd W.Ω p :=
  sheet_jet hp (fun _ => h.base.cd_omega) (h.boot.mono fun g _ => g.cd_omega)
    (fun ε he => (h.near ε he).mono fun h p hp => (h p hp).2)

lemma BootChange.sheet_weight (h : BootChange (n+1) W W') (hp : p ∈ sheet) :
    TendsJet n (uf ×ˢ 𝓝[sheet] p) (fun z => (@W' z.1).weightZ) Prod.snd W.weightZ p :=
  tendsJet_ratioZ tendsto_snd
    ((h.sheet_omega hp).reindex ((tendsto_fst.comp tendsto_fst).prodMk tendsto_snd))
    (h.base.omega_zero hp) ((tendsto_fst.eventually h.boot).mono fun _ g _ => g.omega_zero)

lemma BootChange.sheet_stripped (h : BootChange (n+1) W W') (hp : p ∈ sheet) :
    TendsJet n (uf ×ˢ 𝓝[sheet] p) (fun z => (@W' z.1).stripped.h.mat)
      Prod.snd W.stripped.h.mat p :=
  ((TendsJet.fixed.div (h.sheet_weight hp) (h.base.positive_weight hp).ne').pow 2).smul
    ((h.sheet_metric hp).of_le n.le_succ)

lemma rep_size_lower {a : Rep} (h : ∀ p ∈ sheet, ContDiffAt ℝ n a p)
    (hp : p ∈ sheet) :
    jnorm n a p ≤ a.size n := by
  have hc : ContinuousOn (jnorm n a) sheet :=
    fun p hp => (h p hp).continuousAt_jnorm.continuousWithinAt
  apply le_ciSup₂ _ p hp
  refine (isCompact_sheet.bddAbove_image hc).mono (iUnion_subset fun p => ?_)
  rintro _ ⟨hp,rfl⟩
  exact ⟨p,hp,rfl⟩

lemma BootChange.rep [PaneAPI] {a : Rep} {b : Hy Rep}
    (ha : a.Germ) (hb : Ev (Rep.Germ b))
    (close : Near (𝓝 (0:ℝ)) (Rep.size (b - a) n)) :
    BootChange n a.wall (Rep.wall b) where
  base := ha.pane
  boot := hb.mono fun h => h.pane
  edge := Ev.of_forall rfl
  near ε he := by
    have hs : Ev (Rep.size (b - a) n < ε) := close.tendsto (gt_mem_nhds he)
    apply (hb.and hs).mono
    rintro i ⟨hb,hs⟩ p hp
    refine ⟨lt_of_le_of_lt (rep_size_lower ?_ hp) hs, ?_⟩
    · exact fun p hp => ((Boot.cd_mat hb.pane hp).sub (Boot.cd_mat ha.pane hp)).of_le
        (gloss_nat_inf n)
    · change jnorm n (defZ - defZ) p < ε
      rw [sub_self, show (0 : V 4 → ℝ) = fun _ => 0 from rfl, jnorm_const, norm_zero]
      exact he

end Sweep

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
