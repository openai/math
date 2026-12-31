module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Evolve.Patch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Gauge.Lift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectWallBoundaryFGTends
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsQuot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.APIRail
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchSliceDataAPI

/-!
# From gated evolution to the evolved compact core

ADd1. Solve the gated problem with the spliced outer patch. Verify
all the properties wanted in ADd2–3, in particular strong convergence
and defect control with margin, recovery condition on retained sets,
and identifications with the seed, seam and early sleeve.
Here we also construct inputs for the gated evolution:

* Lift the outer patch to CEFE fields. Obtain smooth convergence including
  through Ω-zeros, and exact equations off the splicing band.
* Prescribe CEFE initial data. On the inside use ADM data, matching to
  the outer patch where the bend is still horizontal.
* Thus fulfill all hypotheses of the gated evolution.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Evolve

set_option autoImplicit false

noncomputable section
section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix FilterAll

open _root_.Filter _root_.Set Ultra
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open Align Cartan CEFE

/-! ## Divided Weyl -/

/-- Use d = compact Weyl / Ω in lifting to CEFE. -/
def fill (g : V 4 → Mat 4 4) (Ω : V 4 → ℝ) : Cap where
  g := g
  Ω := Ω
  d := Division.quot Ω (Coord.weyl g)

section
variable {g : V 4 → Mat 4 4} {Ω : V 4 → ℝ} {p : V 4} {κ : ℝ}

lemma weyl_defect (hg : Coord.IsMetricAt 2 g p)
    (vac : Coord.ricci g p = (-3*κ) • g p) :
    Coord.weyl g p = defect κ g p := by
  funext i j k l
  rw [Coord.weyl,(hg.schouten_eq_iff _).mpr vac]
  simp only [Pi.sub_apply,kulkarni,Matrix.smul_apply,smul_eq_mul,defect]
  ring

lemma fill_physEq [ConformalAPI] [CEFE.BridgeAPI] (hg : Coord.IsMetricAt 2 g p)
    (ho : ContDiffAt ℝ 2 Ω p) (hne : Ω p ≠ 0)
    (vac : Coord.ricci (fill g Ω).physical p = (-3*κ) • (fill g Ω).physical p) :
    PhysEq (fill g Ω) κ p 0 := by
  let c := fill g Ω
  have hp : Coord.IsMetricAt 2 c.physical p := by
    refine ⟨((ho.inv hne).pow 2).smul hg.contDiffAt,hg.eventually_isSymm.mono
      (fun _ h => h.smul _),?_⟩
    rw [Cap.physical,Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (inv_ne_zero hne))) hg.det_ne
  have e : ∀ᶠ q in 𝓝 p, g q = Ω q ^ 2 • c.physical q := by
    filter_upwards [ho.continuousAt.eventually_ne hne] with q hq
    rw [Cap.physical,inv_pow]
    exact (smul_inv_smul₀ (pow_ne_zero 2 hq) (g q)).symm
  refine (physEq_zero_iff (c := c) hg.isSymm hg.det_ne).mpr ⟨hne,?_,vac⟩
  change Division.quot _ _ _ = _
  rw [Division.quot,ite_eq_right hne,hg.conformal_weyl hp ho hne e,weyl_defect hp vac,
    smul_smul,sq,inv_mul_cancel_left₀ hne]
  rfl

/-- Regular with enough vanishing for division. -/
structure Clear (g : V 4 → Mat 4 4) (Ω : V 4 → ℝ) (p : V 4) : Prop where
  cd : ContDiffAt ℝ ∞ g p
  sliced : Sliced (g p)
  factor : ContDiffAt ℝ ∞ Ω p
  simple : Ω p = 0 → fderiv ℝ Ω p ≠ 0
  weyl : Ω p = 0 → Coord.weyl g p = 0
  dense : p ∈ closure {q | Ω q ≠ 0}

lemma metric_clear (h : ∀ᶠ q in 𝓝 p, Clear g Ω q) : Coord.IsMetricAt ∞ g p :=
  ⟨h.self_of_nhds.cd,h.mono fun _ h => h.sliced.isSymm,h.self_of_nhds.sliced.det_ne⟩

lemma fill_cd (h : ∀ᶠ q in 𝓝 p, Clear g Ω q) :
    ContDiffAt ℝ ∞ (fill g Ω).d p := by
  have hw := (metric_clear h).weyl_contDiffAt (s := ∞) (by decide)
  by_cases z : Ω p = 0
  · exact Division.contDiffAt_quot le_rfl h.self_of_nhds.factor hw
      (h.self_of_nhds.simple z) (h.mono fun _ h => h.weyl)
  exact Division.contDiffAt_quot_of_ne h.self_of_nhds.factor hw z

lemma fill_exact [ConformalAPI] [CEFE.BridgeAPI]
    (h : ∀ᶠ q in 𝓝 p, Clear g Ω q)
    (vac : ∀ᶠ q in 𝓝 p, Ω q ≠ 0 →
      Coord.ricci (fill g Ω).physical q = (-3*κ) • (fill g Ω).physical q) :
    Exact (makeVac (fill g Ω)) κ p 0 := by
  refine (makeVac_exact (c := fill g Ω)
    (h.self_of_nhds.cd.of_le (by decide)) (h.self_of_nhds.factor.of_le (by decide))
    ((fill_cd h).of_le (by decide)) (h.mono fun _ h => h.sliced) ?_).2
  have e : ∀ᶠ q in 𝓝 p, Ω q ≠ 0 → PhysEq (fill g Ω) κ q 0 := by
    filter_upwards [eventually_eventually_nhds.mpr h,vac] with q h v
    exact fun n => fill_physEq ((metric_clear h).of_le (by decide))
      (h.self_of_nhds.factor.of_le (by decide)) n (v n)
  rw [physEqClosure,mem_closure_iff_frequently]
  refine ((mem_closure_iff_frequently.mp h.self_of_nhds.dense).and_eventually
    (h.and (eventually_eventually_nhds.mpr e))).mono ?_
  rintro q ⟨n,h,e⟩
  exact mem_interior_iff_mem_nhds.mpr ((h.factor.continuousAt.eventually_ne n).mp e)

end

lemma makeVac_cof {c : Cap} {p : V 4} (h : Sliced (c.g p)) :
    (makeVac c p).cof = sliceCoframe (c.g p) :=
  make_cof (c := c) (x := p) (m := fun z => sliceCoframe (c.g z))
    h.det_sliceCoframe_pos.ne' 0

lemma makeVac_g {c : Cap} {p : V 4} (h : Sliced (c.g p)) :
    (cap (makeVac c)).g p = c.g p := by
  change pull (eta 4) (makeVac c p).cof = _
  rw [makeVac_cof h]
  exact h.sliceCoframe_pull

namespace Desk
variable [Request] [Design] [Scene] [Arenas]

variable (D : Desk)

/-- Reference CEFE fields. -/
def ref := makeVac D.c

def coat : Hy Cap := fill D.hat D.c.Ω

/-- Spacetime patch. -/
def outer : Hy Fields := makeVac D.coat

lemma outer_Ω [UIdx] : (cap D.outer).Ω = D.c.Ω :=
  cap_makeVac_Ω D.coat

variable {D} {p : V 4}

namespace Spot
variable [Quiet.WeylAPI]

lemma weyl (h : D.Spot p) : Coord.weyl D.c.g p = D.c.Ω p • D.c.d p :=
  Quiet.WeylAPI.divided h.vacuum ((by decide : (2:ℕ∞ω) ≤ 4).trans D.hi_four)

lemma quot (h : ∀ᶠ q in 𝓝 p, D.Spot q) :
    Division.quot D.c.Ω (Coord.weyl D.c.g) p = D.c.d p := by
  have e : Coord.weyl D.c.g =ᶠ[𝓝 p] (fun q => D.c.Ω q • D.c.d q) :=
    h.mono fun _ h => h.weyl
  have h := h.self_of_nhds
  by_cases z : D.c.Ω p = 0
  · refine Division.quot_eq z (h.regular z) (fun v => ?_)
    rw [e.fderiv_eq,fderiv_fun_smul (h.cd.differentiableAt (by decide))
      ((h.vacuum.cd_d.of_le D.hi_four).differentiableAt (by decide)),z,zero_smul,zero_add]
    rfl
  rw [Division.quot,ite_eq_right z,h.weyl,inv_smul_smul₀ z]

end Spot

def Good (D : Desk) (p : V 4) := ∀ᶠ q in 𝓝 p, D.Ready q

namespace Good

variable (h : D.Good p)
include h

lemma ready : D.Ready p := Eventually.self_of_nhds h

lemma spots : ∀ᶠ q in 𝓝 p, D.Spot q := Eventually.mono h (fun _ h => h.spot)

lemma factor : JetTracks ⊤ D.c.Ω D.c.Ω p := .fixed (h.spots.mono fun _ h => h.cd)

variable [EndAPI] [CurvatureAPI] [ConformalAPI]

lemma equations : Throughout p D.Equations := h.ready.equations

lemma sliced : Throughout p (fun z => Sliced (D.coat.g z)) :=
  fun z hz => (h.equations z hz).mono fun h => h.sliced

lemma clear : Throughout p (Clear D.hat D.c.Ω) := by
  intro z hz
  filter_upwards [h.equations z hz,hz.ev h.spots] with _ e s
  exact ⟨e.cd,e.sliced,s.cd,s.regular,e.weyl,s.vacuum.dense.self_of_nhds⟩

lemma outer_g : Throughout p (fun z => (cap D.outer).g z = D.hat z) :=
  fun z hz => (h.sliced z hz).mono fun hs => makeVac_g (c := D.coat) hs

lemma d [Quiet.WeylAPI] : JetTracks ⊤ D.coat.d D.c.d p := by
  have hp := h.ready.spot
  have t := h.ready.tracks.tends.weyl4 (k := ∞) (by decide) hp.vacuum.sliced.self_of_nhds.det_ne
  have q : JetTracks ⊤ D.coat.d (Division.quot D.c.Ω (Coord.weyl D.c.g)) p := by
    refine .of_tends (TendsCAt.quot h.factor.tends t le_rfl hp.regular ?_ ?_) ?_
    · exact (eventually_prod_near (Clear D.hat D.c.Ω)).mpr h.clear |>.mono fun _ h => h.weyl
    · exact h.spots.mono fun _ h hz => by rw [h.weyl,hz,zero_smul]
    · exact fun z hz => (h.clear.germ z hz).mono fun h => fill_cd h
  exact fun z hz => (q z hz).congr_right
    ((eventually_eventually_nhds.mpr h.spots).mono fun _ hs => Spot.quot hs)

variable [CEFE.BridgeAPI]

lemma outer_tracks [Quiet.WeylAPI] [Sweep.Gauge.ManufacturingAPI] :
    JetTracks ⊤ D.outer D.ref p := by
  intro z hz
  have g := h.ready.tracks z hz
  have o := h.factor z hz
  have d := h.d z hz
  have s := h.sliced.germ z hz
  constructor
  · exact filter_all _ => cd_makeVac (c := D.coat) ¡g.cd ¡o.cd ¡d.cd ¡s
  · exact fun n _ => ⟨hz,Sweep.Gauge.tendsJet_makeVac (n := n)
      (c := @D.coat) (c₀ := D.c)
      (g.jet _ le_top).tendsJet (o.jet _ le_top).tendsJet (d.jet _ le_top).tendsJet
      s h.ready.spot.vacuum.sliced⟩

lemma hot : Throughout p (fun z => 2*D.ζ < D.c.Ω z → ExactNear D.outer (m^2) z) := by
  intro z hz
  filter_upwards [h.equations.germ z hz,h.clear.germ z hz] with _ e c
  intro hi
  filter_upwards [eventually_eventually_nhds.mpr c,
    eventually_eventually_nhds.mpr (e.and
      (c.self_of_nhds.factor.continuousAt.eventually (lt_mem_nhds hi)))] with x cx ex
  exact fill_exact cx (ex.mono fun _ he _ => he.1.hot he.2)

lemma cold : Throughout p (fun z => D.c.Ω z < D.ζ → ExactNear D.outer 0 z) := by
  intro z hz
  filter_upwards [h.equations.germ z hz,h.clear.germ z hz] with _ e c
  intro lo
  filter_upwards [eventually_eventually_nhds.mpr c,
    eventually_eventually_nhds.mpr (e.and
      (c.self_of_nhds.factor.continuousAt.eventually (gt_mem_nhds lo)))] with x cx ex
  exact fill_exact cx (ex.mono fun _ he hn => by rw [mul_zero,zero_smul]; exact he.1.cold he.2 hn)

end Good

/-- Move off the thin splicing band using a transverse derivative. -/
lemma move (hp : D.Spot p) {z : Hy (V 4)} (hz : Near (𝓝 p) z) :
    ∃ y : Hy (V 4), Negligible (losses D.β) (dist z y) ∧
      Ev (D.c.Ω y < D.ζ ∨ 2*D.ζ < D.c.Ω y) := by
  by_cases done : Ev (D.c.Ω z < D.ζ ∨ 2*D.ζ < D.c.Ω z)
  · exact ⟨z, Negligible.zero.of_ev_eq (.of_forall (dist_self _)), done⟩
  have band : Ev (D.ζ ≤ D.c.Ω z ∧ D.c.Ω z ≤ 2*D.ζ) :=
    (ev_not.mpr done).mono fun n => ⟨not_lt.mp (not_or.mp n).1, not_lt.mp (not_or.mp n).2⟩
  have zero : D.c.Ω p = 0 := by
    have h := hz.map_nhds hp.cd.continuousAt
    have hl := h.le ((Near.const (2:ℝ)).mul D.rz.near) band.right
    rw [mul_zero] at hl
    exact le_antisymm hl (D.rz.near.le h band.left)
  let L := fderiv ℝ D.c.Ω p
  obtain ⟨v,hv⟩ : ∃ v : V 4, L v = -3 := by
    obtain ⟨w,hw⟩ : ∃ w, L w ≠ 0 :=
      not_forall.mp (fun e => hp.regular zero (ContinuousLinearMap.ext e))
    exact ⟨(-3/L w) • w, by rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hw]⟩
  have hv' : 0 < ‖v‖ := norm_pos_iff.mpr (by intro e; rw [e,map_zero] at hv; norm_num at hv)
  let y : Hy (V 4) := z + D.ζ • v
  refine ⟨y,D.z_gap.of_limited (.of_at ‖v‖ (.of_forall ?_)),?_⟩
  · intro i
    rw [abs_of_nonneg dist_nonneg,dist_comm,dist_eq_norm_sub]
    rw [show y - z = D.ζ • v from add_sub_cancel_left ..,norm_smul,Real.norm_eq_abs,mul_comm]
  have hy : Near (𝓝 p) y := by
    simpa only [zero_smul,add_zero] using hz.add (D.rz.near.smul (Near.const v))
  have e := (hy.prodMk hz).ev ((hp.cd.hasStrictFDerivAt (by decide)).isLittleO.def
    (inv_pos.mpr hv'))
  filter_upwards [e,band.right,D.rz.pos] with _ e h pos
  left
  change ‖D.c.Ω y - D.c.Ω z - L (y - z)‖ ≤ _ * ‖y-z‖ at e
  rw [show y - z = D.ζ • v from add_sub_cancel_left ..,norm_smul,map_smul,hv,
    smul_eq_mul,mul_comm _ ‖v‖,inv_mul_cancel_left₀ hv'.ne',Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos pos] at e
  have ub := (le_abs_self _).trans e
  linarith only [ub,h,pos]

/-! ## Evolution inputs

Bottom seed choices:

* Throughout the patch of interest (radii at least 1.41 R) this must
  be the trace of the outer fields.
* Through radius 1.44 R (say) it must give the desired physical data.
  For this we use the ADM prescription, with some nil gauge adjustment
  for comparison with the reference compact fields. In particular we
  don't require spatial slices of the physical solution off the initial
  slice to remain in a fixed gauge.
* The seam is arranged so both prescriptions agree in an annulus.
  The nominal cut for the seed definition is immaterial in there.
-/

variable (D)

def patch := {x | base x ∈ D.K ∧ 1.41 * D.R ≤ rad x}

def normal (x : V 3) := (D.ref (base x)).I.n 0

def put : Hy (V 3 → RawSp) := nilADM (m^2) D.normal D.s.d

def seed : Hy (V 3 → RawSp) :=
  fun x => if rad x ≤ 1.445 * D.R then D.put x else cutSp D.outer 0 x

def setup : Setup where
  k := D.l
  K := D.K
  patch := D.patch
  ref := D.ref
  seed := D.seed
  outer := D.outer
  β := D.β
  κ := m^2

lemma compact_patch : IsCompact D.patch :=
  (closed_base.isCompact_preimage D.ok.compact).inter_right
    (isClosed_le continuous_const continuous_rad)

lemma gate_gap : Ev (2*D.ζ < D.β) := by
  have t := (D.z_gap.of_limited (.const_mul 2 .rfl)).small D.rb.one_bound
  filter_upwards [t.lt,D.rb.pos] with _ h hp
  exact lt_of_le_of_lt (le_abs_self _) (h.trans_eq (abs_of_pos hp))

variable {D}

lemma Good.outer [EndAPI] [CurvatureAPI] [ConformalAPI] [CEFE.BridgeAPI]
    [Quiet.WeylAPI] [Sweep.Gauge.ManufacturingAPI]
    (h : D.Good p) : D.setup.Outer p where
  tracks := h.outer_tracks
  high z hz := by
    filter_upwards [D.gate_gap, h.hot z hz] with _ gap high
    change D.β ≤ (cap D.outer).Ω z → _
    rw [D.outer_Ω]
    exact fun hz => high (gap.trans_le hz)
  dense z hz := by
    obtain ⟨y,hy,he⟩ := move h.ready.spot hz
    refine ⟨y,hy,?_⟩
    have ny := dist_negligible_near hz hy
    filter_upwards [he,h.cold y ny,h.hot y ny] with _ he lo hi
    exact he.symm.imp hi lo

lemma good [Sparse] [ArenaAPI] [ArenaSeedAPI] [EndAPI] [Canvas.API] [Quiet.EdgeAPI]
    {x : V 3} (hx : x ∈ D.patch) : D.Good (base x) :=
  D.ready hx.1 ((mul_le_mul_of_nonneg_right (by norm_num : (1.34:ℝ) ≤ 1.41) D.pos.le).trans hx.2)

lemma Good.eventually (h : D.Good p) : ∀ᶠ q in 𝓝 p, D.Good q :=
  eventually_eventually_nhds.mpr h

variable (D)

lemma time_nonneg (hp : p ∈ D.K) : 0 ≤ p 0 := by
  by_cases tip : D.P.Tip p
  · rw [tip.2]
    exact (D.ok.cone tip.1).time_pos.le
  exact ((D.ok.local_iff hp tip).self_of_nhds.mp hp).1

lemma rig : D.P.f = Rig.unsplit D.ref := D.play.rig

lemma drained [RailAPI] : Sweep.Drained .space (lor D.ref) D.K where
  compact := D.ok.compact
  sub := fun _ _ => trivial
  pos p hp ht := by
    have h := RailAPI.model_down D.ok p hp ht
    rw [D.rig] at h
    obtain ⟨U,hU,h⟩ := h
    exact ⟨U,mem_nhdsWithin_of_mem_nhds hU,h⟩
  neg _ hp ht := ((D.time_nonneg hp).not_gt ht).elim

lemma bill_plus : ((cost D.l : ℕ∞ω)+1)+2 ≤ (D.hi : ℕ∞ω) :=
  WithTop.coe_le_coe.mpr (show cost D.l + 1 + 2 ≤ D.hi by
    rw [←D.bill,add_assoc]
    exact add_le_add le_rfl (by decide))

lemma reference [CEFE.BridgeAPI] :
    ∀ᶠ p in 𝓝ˢ D.K, ContDiffAt ℝ ((cost D.l : ℕ∞ω)+1) D.ref p ∧
      TimeFrame (D.ref p).cof ∧ Exact D.ref 0 p 0 := by
  refine eventually_nhdsSet_iff_forall.mpr fun p hp => ?_
  have h := D.ok.exact_ hp
  rw [D.rig] at h
  filter_upwards [h,D.vacuum hp] with q h v
  exact ⟨cd_makeVac (v.cd_g.of_le D.bill_plus) (v.cd_Ω.of_le D.bill_plus)
      (v.cd_d.of_le (le_self_add.trans D.bill_plus)) v.sliced,
    makeVac_timeFrame v.sliced.self_of_nhds,h.exact_⟩

end Desk

/-! ### Horizontal data identification -/

lemma pack_mid (a : Fiber) (v : V 6) (d : T4 4) :
    (pack a v d).I.n 0 = v 2 := rfl

lemma build_mid (g m p : Mat 4 4) (u : ℝ) (hess : Mat 4 4) :
    buildISlot g m p u 0 hess 2 = 0 := by
  simp [buildISlot,X,Y₀,Pi.single_eq_of_ne,evalOne]

/-- If the compactification is trivial in a spacetime neighborhood,
the tractor's middle slot vanishes. -/
lemma makeVac_middle {c : Cap} {p : V 4} (ho : ∀ᶠ z in 𝓝 p, c.Ω z = 1) :
    (makeVac c p).I.n 0 = 0 := by
  have e : c.Ω =ᶠ[𝓝 p] fun _ => 1 := ho
  have g : Coord.gradUp c.g c.Ω p = 0 := by
    rw [Coord.gradUp,show (fun i => pd i c.Ω p) = 0 by
      funext; simp [pd,e.fderiv_eq],Matrix.mulVec_zero]
  simp only [makeVac,make,pack_mid,buildI,g,build_mid]

/-- Properties needed along the base to identify the horizontal data. -/
structure Horizontal (κ : ℝ) (c : Cap) (t : V 3 → ℝ) (d : Data) (x : V 3) : Prop where
  cd : ContDiffAt ℝ 1 c.g (base x)
  cd_make : ContDiffAt ℝ 2 (makeVac c) (base x)
  sliced : ∀ᶠ q in 𝓝 (base x), Sliced (c.g q)
  exact_ : Exact (makeVac c) κ (base x) 0
  one : c.Ω (base x) = 1
  normal : (makeVac c (base x)).I.n 0 = t x
  data : Coord.sliceData c.physical 0 x = d x

namespace Horizontal

variable {κ : ℝ} {c : Cap} {t : V 3 → ℝ} {d : Data} {x : V 3}

lemma pos (h : Horizontal κ c t d x) : (d.h x).PosDef := by
  rw [Data.h,←h.data]
  change Matrix.PosDef (sliceMetric (c.physical (base x)))
  rw [Cap.physical,h.one,inv_one,one_pow,one_smul]
  exact h.sliced.self_of_nhds.sliceMetric_posDef

lemma unit (h : Horizontal κ c t d x) : (makeVac c (base x)).I.Ω = 1 :=
  (congrFun (cap_makeVac_Ω c) _).trans h.one

lemma recovered [SecondAPI] (h : Horizontal κ c t d x) :
    Coord.sliceData (cap (makeVac c)).physical 0 x = d x := by
  refine (Coord.sliceData_congr ?_).trans h.data
  filter_upwards [h.sliced] with q hs
  rw [Cap.physical,cap_makeVac_Ω,makeVac_g hs]
  rfl

variable [InitialAPI]

lemma canonical (h : Horizontal κ c t d x) : CanonicalSp (makeVac c (base x)).spatial :=
  canonical_of_cof h.sliced.self_of_nhds (makeVac_cof h.sliced.self_of_nhds)
    (fun _ => make_lam (.slice h.cd h.sliced) _ _)

lemma matches_data [SecondAPI] (h : ∀ᶠ y in 𝓝 x, Horizontal κ c t d y) :
    cutSp (makeVac c) 0 x = nilADM κ t d x := by
  have a := h.self_of_nhds
  have cut : PhysicalCut (makeVac c) κ 0 x :=
    ⟨a.cd_make, makeVac_timeFrame a.sliced.self_of_nhds,
      a.unit.trans_ne one_ne_zero,h.mono fun _ h => ⟨_,h.exact_⟩⟩
  exact (cut.eq_nil_of (h.mono fun _ h => h.canonical) (h.mono fun _ h => h.unit)).trans
    (nilADM_congr (h.mono fun _ h => h.normal) (h.mono fun _ h => h.recovered) κ)

end Horizontal

section

-- ADM with varying κ, following Gauge.Lift.

open Sweep.Gauge

variable [InitialAPI] {ι : Type*} {l : Filter ι} {n : ℕ} {κ : ι → ℝ} {κ₀ : ℝ}
  {x : ι → V 3} {x₀ : V 3} {d : ι → Data} {d₀ : Data}

lemma tendsJet_adm' (hk : Tendsto κ l (𝓝 κ₀))
    (hd : TendsJet (n+2) l d x d₀ x₀) (hp : (d₀.h x₀).PosDef) :
    TendsJet n l (fun i => adm (κ i) (d i)) x (adm κ₀ d₀) x₀ := by
  have h := hd.of_le (n+1).le_succ
  have a : TendsJet (n+1) l (fun i => admA (κ i) (d i)) x (admA κ₀ d₀) x₀ := by
    apply TendsJet.pi; intro i
    have e := (h.fst.post (cd_admLeg hp)).apply i
    exact TendsJet.fixed.prodMk (e.prodMk (((TendsJet.const ((hk.div_const 2).neg)).smul e).prodMk
      (((h.fst.prodMk (h.snd.prodMk (tendsJet_parts3 hd.fst))).post (cd_admGamma hp _ _)).apply i)))
  exact (TendsJet.fixed.prodMk (TendsJet.fixed.prodMk (TendsJet.const (hk.div_const 2)))).prodMk
    ((((a.of_le n.le_succ).prodMk (tendsJet_parts3 a)).post (cd_admFromA 0).contDiffAt).snd)

lemma tendsJet_nilADM (hk : Tendsto κ l (𝓝 κ₀))
    {t : ι → V 3 → ℝ} {t₀} (ht : TendsJet (n+1) l t x t₀ x₀)
    (hd : TendsJet (n+2) l d x d₀ x₀) (hp : (d₀.h x₀).PosDef) :
    TendsJet n l (fun i => nilADM (κ i) (t i) (d i)) x (nilADM κ₀ t₀ d₀) x₀ :=
  tendsJet_gaugeSp (tendsJet_adm' hk hd hp) (ht.post cd_nilGauge.contDiffAt)
    (future_nilGauge _).gauge
end

/-! ### Inner seed -/

namespace Desk
variable [Request] [Design] [Scene] [Arenas] (D : Desk) {x : V 3}

lemma tiny [Sparse] : Negligible (losses D.β) (m^2) := by
  have t := m_tiny.mono (D.b_le_z.trans D.z_le_r)
  exact t.of_le (.of_forall (sq_nonneg _))
    ((t.near.ev (gt_mem_nhds one_pos)).mono fun h => by
      rw [sq]; exact mul_le_of_le_one_left m_pos.le h.le)

lemma tail (hx : D.R ≤ rad x) : D.T.d x = Data.schwarzschild 1 x := by
  rw [Direct.Trial.d]
  split
  · simp only [Data.h,Data.k,D.valid.tail x hx,Data.schwarzschild,neg_zero]
  exact D.valid.tail x hx

lemma inlet (hx : base x ∈ D.K) (hr : rad x < 1.5*D.R) :
    ∀ᶠ y in 𝓝 x, y ∈ D.T.inlet := by
  refine (continuous_rad.continuousAt.eventually (gt_mem_nhds hr)).and ?_
  by_cases h : D.T.mode = .fold
  · have hlt := D.valid.margin h x (D.play.sub hx)
    have hn : x ≠ 0 := rad_pos_iff.mp ((lt_trans (by norm_num) (D.valid.lower h _)).trans hlt)
    exact (((D.valid.fold h).sec_cd.continuous.continuousAt.comp
      (sph.continuousAt_toSph hn)).sub continuousAt_const |>.eventually_lt
      continuous_rad.continuousAt hlt).mono fun _ h _ => h
  exact .of_forall fun _ hh => (h hh).elim

section
variable [Quiet.EdgeAPI]

lemma inner_reference (hx : base x ∈ D.K) (hr : rad x < 2*D.R) :
    ∀ᶠ y in 𝓝 x, D.c.Ω (base y) = 1 ∧ Coord.sliceData D.c.physical 0 y = D.T.d y := by
  rcases le_or_gt (rad x) D.R with le | gt
  · exact D.leg.1.inner (D.play.sub hx) le
  filter_upwards [D.leg.1.outer (D.play.sub hx) gt.le,
    continuous_rad.continuousAt.eventually (Ioo_mem_nhds gt hr)] with y h hy
  obtain ⟨one,data⟩ := Quiet.EdgeAPI.inner D.leg.1.radius (D.outer_radius hy.1.le) hy.2
  have e := h.1.trans one.self_of_nhds
  exact ⟨e,(h.2 (e.trans_ne one_ne_zero)).trans (data.trans (D.tail hy.1.le).symm)⟩

lemma trivial_factor (hx : base x ∈ D.K) (hlo : D.R ≤ rad x) (hr : rad x < 2*D.R) :
    ∀ᶠ p in 𝓝 (base x), D.c.Ω p = 1 := by
  filter_upwards [D.leg.2 hlo (D.max_radius hx),
    (Quiet.EdgeAPI.inner D.leg.1.radius (D.outer_radius hlo) hr).1] with p h hp
  exact h.2.trans hp

end

lemma paid : 2 ≤ ((cost D.l + 1 : ℕ∞) : ℕ∞ω) := by
  have h := (by decide : (2:ℕ∞) ≤ 100).trans D.l_ge
  exact WithTop.coe_le_coe.mpr ((h.trans (le_cost _)).trans le_self_add)

lemma paid_more : cost D.l + 2 ≤ D.hi := by
  rw [←D.bill]
  exact add_le_add le_rfl (by decide)

/-- Properties needed in a neighborhood of an inner seed point. -/
structure Inside (x : V 3) : Prop where
  radius : rad x < 1.445*D.R
  horizontal : Horizontal 0 D.c D.normal D.T.d x
  cd : ContDiffAt ℝ ((cost D.l + 1 : ℕ∞) : ℕ∞ω) D.normal x
  sample : Direct.TracksAt D.hi D.s.d D.T.d x

def Inner (x : V 3) := ∀ᶠ y in 𝓝 x, D.Inside y

lemma inner [Quiet.EdgeAPI] [CEFE.BridgeAPI]
    (hx : base x ∈ D.K) (hr : rad x < 1.445*D.R) : D.Inner x := by
  have ref := D.reference.filter_mono (nhds_le_nhdsSet hx)
  filter_upwards [D.inlet hx (hr.trans (mul_lt_mul_of_pos_right (by norm_num) D.pos)),
    D.inner_reference hx (hr.trans (mul_lt_mul_of_pos_right (by norm_num) D.pos)),
    continuous_base.continuousAt.eventually (ref.and (D.vacuum hx)),
    continuous_rad.continuousAt.eventually (gt_mem_nhds hr)]
    with y hi e ⟨⟨cd,_,ex⟩,v⟩ lt
  refine ⟨lt,⟨v.cd_g.of_le ((by decide : (1:ℕ∞ω) ≤ 4).trans D.hi_four),
      cd.of_le D.paid,v.sliced,ex,e.1,rfl,e.2⟩,?_,D.order_hi ▸ D.ac.data y hi⟩
  exact (contDiff_apply ..).contDiffAt.comp y
    ((cd.comp y (contDiffAt_const.tx contDiffAt_id)).fst.snd.fst)

namespace Inner
variable {D} (h : D.Inner x)
include h

lemma eventually : ∀ᶠ y in 𝓝 x, D.Inner y := eventually_eventually_nhds.mpr h

lemma here : D.Inside x := Eventually.self_of_nhds h

lemma regular : Throughout x (fun y =>
    ContDiffAt ℝ D.hi D.s.d y ∧ D.s.d.VacAtΛ (-3*m^2) y) :=
  (eventually_prod_near (fun y =>
    ContDiffAt ℝ D.hi D.s.d y ∧ D.s.d.VacAtΛ (-3*m^2) y)).mp h.here.sample.regular

lemma put : Throughout x (fun y => D.seed y = D.put y) := fun _ hy =>
  (hy.ev h).mono fun h => ite_eq_left h.radius.le

variable [InitialAPI]

lemma spec : Throughout x (fun y =>
    ExactSp D.seed (m^2) y 0 ∧ selector D.seed y = D.s.d y ∧ (D.seed y).I.Ω = 1) := by
  intro y hy
  filter_upwards [h.regular.germ y hy,h.put.germ y hy,hy.ev h] with _ hy e h
  have data : DataAt 4 D.s.d y :=
    ⟨hy.self_of_nhds.1.of_le D.hi_four, hy.mono fun _ h => h.2.toValidAt⟩
  obtain ⟨ex,sel,_,one,_⟩ := nilADM_spec (h.cd.of_le D.paid) data (m^2)
  rw [(charge_zero_iff data.valid.self_of_nhds _).mpr hy.self_of_nhds.2] at ex
  have eq : D.seed =ᶠ[𝓝 y] D.put := e
  exact ⟨ex.congr eq.symm,(selector_congr eq).trans sel,eq.self_of_nhds.symm ▸ one⟩

lemma tracks [SecondAPI] [Sparse] :
    JetTracks (cost D.l) D.seed (cutSp D.ref 0) x := by
  have data : JetTracks D.hi D.s.d D.T.d x :=
    .of_tends h.here.sample.tends (fun y hy => (h.regular y hy).left)
  intro y hy
  have t := JetClose.fixed (Eventually.mono h (fun _ h => h.cd)) hy
  have p : JetClose (cost D.l) D.put (nilADM 0 D.normal D.T.d) y x := by
    constructor
    · filter_upwards [t.cd,h.regular y hy] with _ ht hd
      exact cd_nilADM ht (hd.1.of_le (WithTop.coe_le_coe.mpr D.paid_more)) hd.2.pos _
    intro n hn
    exact ⟨hy,tendsJet_nilADM D.tiny.near.tendsto
      (t.jet (n+1) (by push_cast; exact add_le_add hn le_rfl)).tendsJet
      ((data y hy).jet (n+2) (by push_cast; exact (add_le_add hn le_rfl).trans D.paid_more)).tendsJet
      h.here.horizontal.pos⟩
  exact p.congr ((h.put.germ y hy).mono fun e => EventuallyEq.symm e)
    (h.eventually.mono fun _ h =>
      (Horizontal.matches_data (Eventually.mono h (fun _ h => h.horizontal))).symm)

end Inner

/-! ### Seed coincidence annulus -/

structure Annulus (x : V 3) : Prop where
  range : rad x ∈ Ico (1.25*D.R) (1.5*D.R)
  factor : ∀ᶠ p in 𝓝 (base x), D.c.Ω p = 1
  horizontal : D.b.esc ∘ base =ᶠ[𝓝 x] base
  future : 0 < jacmat D.b.esc (base x) 0 0

lemma annulus [Quiet.EdgeAPI] (hx : x ∈ D.patch) (hr : rad x ≤ 1.445*D.R) :
    ∀ᶠ y in 𝓝 x, D.Annulus y := by
  have lo := (mul_lt_mul_of_pos_right (by norm_num : (1.34:ℝ) < 1.41) D.pos).trans_le hx.2
  have hi := hr.trans_lt (mul_lt_mul_of_pos_right (by norm_num : (1.445:ℝ) < 1.46) D.pos)
  have fact := D.trivial_factor hx.1
    ((le_mul_of_one_le_left D.pos.le (by norm_num : (1:ℝ) ≤ 1.34)).trans lo.le)
    (hi.trans (mul_lt_mul_of_pos_right (by norm_num) D.pos))
  obtain ⟨fix,t⟩ := D.play.horizontal x hx.1 ⟨lo.le,hi.le⟩
  have cd := (D.play.outer x hx.1 lo.le (fact.self_of_nhds.trans_gt one_pos)).self_of_nhds.1
  have j := ((cd.jacmat (r := ∞) (by decide)).continuousAt.matrix_elem 0 0).eventually
    (lt_mem_nhds (show 0 < jacmat D.b.esc (base x) 0 0 by rw [jacmat_apply]; exact t))
  have r : Ico (1.25*D.R) (1.5*D.R) ∈ 𝓝 (rad x) :=
    Ico_mem_nhds ((mul_lt_mul_of_pos_right (by norm_num) D.pos).trans lo)
      (hi.trans (mul_lt_mul_of_pos_right (by norm_num) D.pos))
  filter_upwards [continuous_rad.continuousAt.eventually r,
    continuous_base.continuousAt.eventually ((eventually_eventually_nhds.mpr fact).and j),
    eventually_eventually_nhds.mpr fix] with y hy e f
  exact ⟨hy,e.1,f,e.2⟩

variable [SecondAPI] [EndAPI] [CurvatureAPI] [ConformalAPI] [CEFE.BridgeAPI]
  [Quiet.WeylAPI] [Sweep.Gauge.ManufacturingAPI]

lemma outer_horizontal (hg : D.Good (base x)) (ha : ∀ᶠ y in 𝓝 x, D.Annulus y) :
    Throughout x (Horizontal (m^2) D.coat D.normal D.s.d) := by
  intro y hy
  have n := near_base hy
  filter_upwards [hy.ev ha,hg.ready.options _ n,hg.equations _ n,
    (hg.outer_tracks _ n).cd,hg.sliced.germ _ n,hg.hot _ n,
    D.ac.agree,D.rz.pos,D.gate_gap,D.rb.lt_one] with _ ha opt e cd hs vac ac pos gap small
  have hi : ∀ᶠ p in 𝓝 (base y), 2*D.ζ < D.c.Ω p :=
    ha.factor.mono fun _ h => h.symm ▸ gap.trans small
  have ho : ∀ᶠ p in 𝓝 (base y), D.coat.Ω p = 1 := ha.factor
  have ex : ∀ᶠ p in 𝓝 (base y), Exact D.outer (m^2) p 0 := vac hi.self_of_nhds
  refine ⟨e.cd.of_le (by decide),cd.of_le (by decide),hs,
    ex.self_of_nhds,ho.self_of_nhds,
    (makeVac_middle ho).trans (makeVac_middle ha.factor).symm,?_⟩
  have metric : D.coat.physical =ᶠ[𝓝 (base y)] Coord.pullback D.b.esc D.ext :=
    hi.mono fun _ h => D.phys_hot pos h
  obtain ⟨f,_,ext⟩ := opt.high hi.self_of_nhds
  have fix : D.b.esc (base y) = base y := ha.horizontal.eq_of_nhds
  rw [fix] at ext
  rw [Coord.sliceData_congr metric,Coord.sliceData_pullback (ext.regular.of_le (by decide))
    ext.sliced (f.of_le (by decide)) ha.horizontal ha.future]
  exact (ac y ha.range).symm

variable [Sparse] [ArenaAPI] [ArenaSeedAPI] [Canvas.API] [Quiet.EdgeAPI] [InitialAPI]

lemma seed_patch (hx : x ∈ D.patch) :
    Throughout x (fun y => cutSp D.outer 0 y = D.seed y) := by
  intro y hy
  rcases le_or_gt (rad x) (1.445*D.R) with le | gt
  · filter_upwards [(D.outer_horizontal (good hx) (D.annulus hx le)).germ y hy] with _ h
    rw [seed]
    split
    · exact Horizontal.matches_data h
    · rfl
  · exact (hy.ev (continuous_rad.continuousAt.eventually (lt_mem_nhds gt))).mono
      fun lt => (ite_eq_right lt.not_ge).symm

lemma seed_tracks :
    ∀ᶠ x in 𝓝ˢ D.setup.feet, JetTracks (cost D.l) D.seed (cutSp D.ref 0) x := by
  refine eventually_nhdsSet_iff_forall.mpr fun x hx => ?_
  rcases lt_or_ge (rad x) (1.445*D.R) with lt | ge
  · exact (D.inner hx lt).eventually.mono fun _ h => h.tracks
  have patch : x ∈ D.patch :=
    ⟨hx,(mul_le_mul_of_nonneg_right (by norm_num) D.pos.le).trans ge⟩
  filter_upwards [continuous_base.continuousAt.eventually (good patch).eventually,
    (D.seed_patch patch).eventually] with x g h
  intro y hy
  have j : JetClose ⊤ base base y x :=
    .fixed (.of_forall fun _ => smooth_base.contDiffAt) hy
  have c : JetClose ⊤ (cutSp D.outer 0) (cutSp D.ref 0) y x :=
    (j.andThen (g.outer_tracks _ (near_base hy))).map rawSpCL.contDiff
  exact (c.of_le le_top).congr_left (h.germ y hy)

theorem inputs [RailAPI] : D.setup.Valid where
  low := (by decide : (4:ℕ∞) ≤ 100).trans D.l_ge
  rate := D.rb
  tiny := D.tiny
  drained := D.drained
  reference := D.reference.mono fun _ h => ⟨h.1.of_le le_self_add,h.2⟩
  compact_patch := D.compact_patch
  sub := fun _ hx => hx.1
  outer := eventually_nhdsSet_iff_forall.mpr (by
    rintro _ ⟨x,hx,rfl⟩
    exact (good (D := D) hx).eventually.mono fun _ h => h.outer)
  seed := D.seed_tracks
  patch_match _ hx := D.seed_patch hx
  exact_sp x hx y hy := by
    have lt : rad x < 1.41*D.R := lt_of_not_ge (fun h => hx.2 ⟨hx.1,h⟩)
    exact ((D.inner hx.1 (lt.trans (mul_lt_mul_of_pos_right (by norm_num) D.pos))).spec y hy).left

end Desk

/-! ## Estimates on a fixed thickening -/

namespace JetClose
open Ultra.NearJet.Extensions

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {f : Hy (V 4 → F)} {f₀ : V 4 → F} {k : ℕ∞} {x : Hy (V 4)} {p : V 4}

lemma closeJet (h : JetClose k f f₀ x p) : CloseJet k f f₀ x := by
  intro n hn
  have e := h.jet n (cast_enat_le.mp hn)
  have delta := (e.sub (e.cd₀.nearJet h.point)).jnorm
  rw [show (fun y => f₀ y - f₀ y) = 0 from funext fun _ => sub_self _,jnorm_zero_fun] at delta
  exact near_zero_iff.mp delta

lemma delta (h : JetClose k f f₀ x p) : ‖f x - f₀ x‖ ≺ 1 :=
  by simpa only [jnorm_zero] using h.closeJet 0 (by simp)

lemma affords (h : JetClose k f f₀ x p) (z : Depth) : z.Affords k f x :=
  ⟨h.cd,fun n hn => z.cheap.of_bound (h.jnorm_limited n (cast_enat_le.mp hn))⟩

variable {u : Hy Fields} {u₀ : Fields}

lemma B (h : JetClose k u u₀ x p) :
    JetClose k (Rig.unsplit u).B (Rig.unsplit u₀).B x p :=
  h.map (g := Raw.conn) (contDiff_iff_contDiffAt.mpr fun _ => cd_rawconn contDiffAt_id)

lemma I (h : JetClose k u u₀ x p) :
    JetClose k (Rig.unsplit u).I (Rig.unsplit u₀).I x p :=
  h.map (g := fun a => a.I.vec) (contDiff_iff_contDiffAt.mpr fun _ => Tcr.cd_vec contDiffAt_fst)

end JetClose

/-- Shrink a margin, measured by metric thickening. -/
lemma shrink {E : Type*} [MetricSpace E] {K : Set E} (hK : IsCompact K)
    {U : Set E} (hU : U ∈ 𝓝ˢ K) :
    ∀ᶠ ρ in 𝓝 (0:ℝ), Metric.cthickening ρ K ⊆ U := by
  obtain ⟨δ,hδ,h⟩ := (Metric.hasBasis_nhdsSet_cthickening hK).mem_iff.mp hU
  exact (ge_mem_nhds hδ).mono fun _ le => (Metric.cthickening_mono le K).trans h

namespace Desk
open Ultra.Extensions
variable [Request] [Design] [Scene] [Arenas] (D : Desk)

def z : Depth where
  h := h
  R := D.a⁻¹
  h_pos := rate_h.pos
  tiny := rate_h.tiny
  positive := D.ra.pos.mono fun pos => inv_pos.mpr pos
  gap := D.a_gap.large_inv (D.ra.pos.mono fun pos => pos.ne')

lemma goodR : GoodR D.z.R :=
  ⟨D.z.positive,D.z.gap,D.r_gap.mono (D.a_le_b.trans D.b_le_z)⟩

lemma l100 : 100 ≤ (D.l : ℕ∞ω) := WithTop.coe_le_coe.mpr D.l_ge
lemma l3 : 3 ≤ (D.l : ℕ∞ω) := (by decide : (3:ℕ∞ω) ≤ 100).trans D.l100

abbrev Solved (u : Hy Fields) := D.setup.Solution u

structure Fine (u : Fields) (p : V 4) : Prop where
  cd : ContDiffAt ℝ D.l u p
  time : TimeFrame (u p).cof

lemma Fine.regular {D} {u : Fields} {p : V 4} (h : Fine D u p) :
    (Rig.unsplit u).Regular D.l p :=
  ⟨h.cd,cd_rawconn h.cd,h.time.sliced,(u p).skew_conn,fun _ => rfl,fun _ => rfl⟩

structure Estimates (u : Hy Fields) (p : V 4) : Prop where
  tracks : JetTracks D.l u D.ref p
  fine : Throughout p (D.Fine u)
  small : ∀ x : Hy (V 4), Near (𝓝 p) x → Negligible D.z.large (flaw u x)

def Margin (u : Hy Fields) (ρ : ℝ) : Prop :=
  ∀ p ∈ Metric.cthickening ρ D.K, D.Estimates u p

variable {D} {u : Hy Fields} {ρ : ℝ} {p : V 4} {x : Hy (V 4)}

section
variable [CEFE.BridgeAPI]

lemma Solved.estimates (h : D.Solved u) : ∀ᶠ p in 𝓝ˢ D.K, D.Estimates u p := by
  filter_upwards [h.tracks,flaw_margin h,D.reference] with _ t f r
  refine ⟨t,fun x hx => ?_,fun x hx => D.b_gap.of_limited (f x hx)⟩
  exact filter_all _ => ⟨¡(t x hx).cd,¡((t x hx).time r.2.1)⟩

lemma Solved.fine (h : D.Solved u) (hp : p ∈ D.K) :
    Throughout p (D.Fine u) :=
  (h.estimates.filter_mono (nhds_le_nhdsSet hp)).self_of_nhds.fine

lemma Solved.margin (h : D.Solved u) : ∀ᶠ ρ in 𝓝 (0:ℝ), D.Margin u ρ :=
  (shrink D.ok.compact h.estimates).mono fun _ h _ hp => h hp

end

namespace Margin
variable (marg : D.Margin u ρ)
include marg

lemma thick (hx : Ev (x ∈ Metric.thickening ρ D.K)) :
    ∃ p, Near (𝓝 p) x ∧ D.Estimates u p := by
  obtain ⟨p,hp,near⟩ := D.ok.compact.cthickening.exists_near
    (hx.mono fun hx => Metric.thickening_subset_cthickening ρ _ hx)
  exact ⟨p,near,marg p hp⟩

lemma room (hx : Ev (x ∈ D.P.Room ρ)) :
    ∃ p, Near (𝓝 p) x ∧ D.Estimates u p :=
  marg.thick (hx.mono fun hx => hx.1)

lemma firm : Firm D.P D.l ρ (Rig.unsplit u) where
  raw x hx := by
    obtain ⟨_,n,e⟩ := marg.room hx
    rw [D.rig]
    exact (e.tracks x n).closeJet
  B x hx := by
    obtain ⟨_,n,e⟩ := marg.room hx
    rw [D.rig]
    exact (e.tracks x n).B.closeJet

lemma extended : Extended D.P D.l ρ (Rig.unsplit u) where
  cd x hx := by
    obtain ⟨_,n,e⟩ := marg.thick hx
    exact (e.tracks x n).metric.cd
  close x hx := by
    obtain ⟨_,n,e⟩ := marg.thick hx
    rw [D.rig]
    exact (e.tracks x n).metric.closeJet

lemma along {c : V 4} {p : Hy (ℝ → V 4)} (h : Shadow D.P ρ c p) :
    (∫ t in (c 0)..1,
      (‖fderiv ℝ (Rig.unsplit u).B (p t)‖ + ‖(Rig.unsplit u).A (p t)‖)) ≲ 1 := by
  let f : Hy (ℝ → ℝ) := fun t => ‖fderiv ℝ (Rig.unsplit u).B (p t)‖ + ‖(Rig.unsplit u).A (p t)‖
  have e : ∀ t : Hy ℝ, Ev (t ∈ uIcc (c 0) 1) → f t ≲ 1 := by
    intro t ht
    obtain ⟨_,n,e⟩ := marg.room (h.2 t ht).1.left
    have j := (e.tracks _ n).B
    have d := j.fderiv_right ((by decide : (0:ℕ∞) + 1 ≤ 100).trans D.l_ge)
    exact limited_of_near (d.near.norm.add j.near.norm)
  obtain ⟨C,-,h⟩ := uniformizeBound (fun t => t ∈ uIcc (c 0) 1) f (fun _ => 1) e
  simp only [abs_one,mul_one] at h
  refine bound_one_iff.mpr ⟨C * |1 - c 0|,?_⟩
  exact h.mono fun h => intervalIntegral.norm_integral_le_of_norm_le_const
    (f := f) fun t ht => h t (uIoc_subset_uIcc ht)

end Margin

/-- Requirement at the sleeve for a blend. -/
def Calibrated (D : Desk) (f : Rig) (q : V 4) : Prop :=
  D.sl.Gauge f D.l q ∧ D.sl.Still f q ∧ (zed q = 0 →
    ∀ᶠ p in 𝓝 (D.sl.map q), f.Exact D.l p)

lemma Margin.blend (marg : D.Margin u ρ) (pos : 0 < ρ)
    (sleeve : Ev (∀ q ∈ D.sl.Collar ρ, D.Calibrated (Rig.unsplit u) q)) :
    Blend D.P D.l ρ D.z (Rig.unsplit u) where
  valid := D.ok
  low := (by decide : (32:ℕ∞ω) ≤ 100).trans D.l100
  pos := pos
  regular x hx := by
    obtain ⟨_,n,e⟩ := marg.room hx
    exact (e.fine.germ x n).mono fun f => f.mono fun _ h => h.regular
  defect x hx := by
    obtain ⟨_,n,e⟩ := marg.room hx
    exact e.small x n
  raw x hx := by
    obtain ⟨_,n,e⟩ := marg.room hx
    exact (e.tracks x n).affords _
  B x hx := by
    obtain ⟨_,n,e⟩ := marg.room hx
    exact (e.tracks x n).B.affords _
  near_B x hx := by
    obtain ⟨_,n,e⟩ := marg.room hx
    rw [D.rig]
    exact (e.tracks x n).B.delta
  near_I x hx := by
    obtain ⟨_,n,e⟩ := marg.room hx
    rw [D.rig]
    exact (e.tracks x n).I.delta
  along _ _ := marg.along
  sleeve := sleeve

/-! ## Retention -/

lemma Solved.retain [CEFE.BridgeAPI] (h : D.Solved u) :
    ∀ᶠ ρ in 𝓝 (0:ℝ), Retain D.P ρ D.z (Rig.unsplit u) m := by
  obtain ⟨O,hO,r⟩ := h.retains
  filter_upwards [shrink D.ok.compact hO,h.margin] with ρ sub marg
  have fine : Ev (∀ x ∈ D.P.Room ρ, D.Fine u x) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    obtain ⟨_,n,e⟩ := marg.room hx
    exact e.fine x n
  refine ⟨4*D.β, D.b_gap.of_limited (.const_mul _ .rfl), ?_⟩
  filter_upwards [r,D.rb.pos,fine] with _ r pos f
  have pos := mul_pos (by norm_num : (0:ℝ) < 4) pos
  refine ⟨m_pos,pos,fun L hL floor down p hp => ?_⟩
  have d : Sweep.Drained .space (lor u) L :=
    ⟨hL,fun _ _ => trivial,fun p hp t =>
      let ⟨U,hU,h⟩ := down p hp t; ⟨U,mem_nhdsWithin_of_mem_nhds hU,h⟩,
      fun _ hp t => ((floor _ hp).2.1.not_gt t).elim⟩
  have le : L ⊆ O := fun _ hp => sub (Metric.thickening_subset_cthickening _ _ (floor _ hp).1.1)
  have ex : ∀ᶠ q in 𝓝 p, Exact u (m^2) q 0 := r L le d (fun _ hp => (floor _ hp).2.2) p hp
  have cd := (f p (floor _ hp).1).cd.of_le D.l3
  have nz := (cd_rawIΩ cd).continuousAt.eventually_ne (pos.trans_le (floor _ hp).2.2).ne'
  filter_upwards [cd.eventually (by decide), eventually_eventually_nhds.mpr ex,nz]
    with _ c e o
  exact (recover_vac c e o).2

omit [Request] [Design] [Scene] [Arenas] in
lemma exact_base {u : Fields} {O : Set (V 4)} {κ β : ℝ} {x : V 3}
    (r : Retains u κ β O) (hx : base x ∈ O) (hi : 4*β ≤ (cap u).Ω (base x)) :
    Exact u κ (base x) 0 := by
  have d : Sweep.Drained .space (lor u) {base x} :=
    ⟨isCompact_singleton, fun _ _ => trivial, by rintro _ rfl t; exact (lt_irrefl _ t).elim,
      by rintro _ rfl t; exact (lt_irrefl _ t).elim⟩
  have ex : ∀ᶠ p in 𝓝 (base x), Exact u κ p 0 :=
    r _ (singleton_subset_iff.mpr hx) d (by rintro _ rfl; exact hi) _ rfl
  exact ex.self_of_nhds

section
variable [CEFE.BridgeAPI] [InitialAPI] [Quiet.EdgeAPI]

/-- Data requirement at foot points. -/
def HasSeed (D : Desk) [UIdx] (f : Rig) (a : V 3) : Prop :=
  rad a ≤ D.b.anchor + 0.01 * D.R →
    f.Ω (base a) = 1 ∧ Coord.sliceData f.phys 0 a = D.s.d a

lemma Solved.hasSeed (h : D.Solved u) {a : V 3} (ha : base a ∈ D.K) :
    Throughout a (D.HasSeed (Rig.unsplit u)) := by
  intro y hy
  refine ev_imp.mpr fun hy' => ?_
  have rad' := (hy.map_nhds continuous_rad.continuousAt).le (.const _) hy'
  rw [D.play.anchor,←add_mul] at rad'
  have inner := D.inner ha (rad'.trans_lt (mul_lt_mul_of_pos_right (by norm_num) D.pos))
  obtain ⟨O,hO,r⟩ := h.retains
  have small : Ev (4*D.β < 1) :=
    ((Near.const _).mul D.rb.near).ev_lt (.const _) (by rw [mul_zero]; norm_num)
  filter_upwards [(h.seed a ha).germ y hy, inner.spec y hy, h.fine ha _ (near_base hy), r,
    (near_base hy).mem (nhds_le_nhdsSet ha hO), small] with _ eq spec f r mem s
  have eq : cutSp u 0 =ᶠ[𝓝 y] D.seed := eq
  have one : (cap u).Ω (base y) = 1 := show (cutSp u 0 y).I.Ω = 1 by
    rw [eq.self_of_nhds]; exact spec.2.2
  have data := selector_cut ((f.cd.of_le D.l3).differentiableAt (by decide))
    (exact_base r mem (one.symm ▸ s.le)) f.time (one.trans_ne one_ne_zero)
  exact ⟨one, data.symm.trans ((selector_congr eq).trans spec.2.1)⟩

lemma Solved.data (h : D.Solved u) :
    ∀ᶠ ρ in 𝓝 (0:ℝ), Ev (∀ a, base a ∈ D.P.Room ρ → D.HasSeed (Rig.unsplit u) a) := by
  obtain ⟨U,hU,e⟩ := compact_room (closed_base.isCompact_preimage D.ok.compact)
    (D.HasSeed (Rig.unsplit u)) (fun _ ha => h.hasSeed ha)
  filter_upwards [shrink D.ok.compact (base_margin (P := (· ∈ U)) hU)] with ρ sub
  exact e.mono fun d a ha => d a (sub (Metric.thickening_subset_cthickening _ _ ha.1) a rfl)

end

/-! ## Checking spacetime agreement -/

def MeetsNear (D : Desk) [UIdx] (f : Rig) (p : V 4) : Prop :=
  ∀ᶠ q in 𝓝 p, D.b.Meets f D.ext q

/-- Properties on the matched patch. High has exact agreement with
the exterior and low is an exact zero-cosmological-parameter solution. -/
structure Matched (D : Desk) [UIdx] (f : Rig) (p : V 4) : Prop where
  factor : f.Ω p = D.c.Ω p
  metric : f.g p = D.hat p
  cont : ContinuousAt D.c.Ω p
  high : 2*D.ζ < D.c.Ω p → D.MeetsNear f p
  low : D.c.Ω p < D.ζ → ∀ᶠ q in 𝓝 p, f.Exact D.l q

section
variable [UIdx]

lemma meets_at {u : Fields} (match_ : Match u D.outer p)
    (g : (cap D.outer).g p = D.hat p) (pos : 0 < D.ζ) (hi : 2*D.ζ < D.c.Ω p) :
    D.b.Meets (Rig.unsplit u) D.ext p := by
  have e := match_.Ω.trans (congrFun D.outer_Ω p)
  refine ⟨e.trans_gt ((mul_pos (by norm_num) pos).trans hi),?_⟩
  change (cap u).physical p = _
  rw [Cap.physical,e,match_.g,g]
  exact D.phys_hot pos hi

end

section
variable [Sparse] [ArenaAPI] [ArenaSeedAPI] [EndAPI] [Canvas.API] [Quiet.EdgeAPI]
  [CEFE.BridgeAPI] [ConformalAPI] [CurvatureAPI]

lemma Solved.matched (h : D.Solved u) {a : V 3} (ha : a ∈ D.patch) :
    Throughout (base a) (D.Matched (Rig.unsplit u)) := by
  have hg := good ha
  intro x hx
  filter_upwards [(h.outer _ ⟨a,ha,rfl⟩).germ x hx,hg.outer_g.germ x hx,
    hg.cold x hx,(h.fine ha.1).germ x hx,hx.ev hg.spots,D.rz.pos]
    with _ hm g cold fine spot pos
  have c := spot.cd.continuousAt
  refine ⟨hm.self_of_nhds.Ω.trans (congrFun D.outer_Ω x),
    hm.self_of_nhds.g.trans g.self_of_nhds,c,fun hi => ?_,fun lo => ?_⟩
  · filter_upwards [hm,g,c.eventually (lt_mem_nhds hi)] with q hm g hi
    exact meets_at hm g pos hi
  · have ex : ∀ᶠ q in 𝓝 x, Exact D.outer 0 q 0 := cold lo
    have e : u =ᶠ[𝓝 x] D.outer := (hm.and ex).mono fun _ h => h.1.full h.2
    filter_upwards [fine,ex,eventually_eventually_nhds.mpr e] with q f ex e
    exact ⟨f.regular,ex.congr e⟩

end

lemma calibrated [UIdx] {f : Rig} {q : V 4} (pos : 0 < D.ζ)
    (st : EndValid D.station.g D.station.W q)
    (plot : ∀ᶠ y in 𝓝 q, D.Plot y)
    (chart : ∀ᶠ p in 𝓝 (D.sl.map q), D.Chart p)
    (hm : ∀ᶠ p in 𝓝 (D.sl.map q), D.Matched f p) :
    D.Calibrated f q := by
  have hp := plot.self_of_nhds
  have r := hp.regular
  have m := hm.self_of_nhds
  have k : D.sl.Regular D.l q :=
    ⟨r.cd_map.of_le D.ok.high,r.cd_factor.of_le D.ok.high,r.pos⟩
  have scale : D.sl.scale f q = zed q := by
    rw [Sleeve.scale,m.factor]
    exact hp.scale
  by_cases z : zed q = 0
  swap
  · exact ⟨⟨k,scale,fun e => (z e).elim⟩,fun e => (z e).elim,fun e => (z e).elim⟩
  have lo : D.c.Ω (D.sl.map q) < D.ζ :=
    ((mul_eq_zero.mp (hp.scale.trans z)).resolve_left r.pos.ne').trans_lt pos
  have eq : D.sl.metric f =ᶠ[𝓝 q] D.station.g := by
    filter_upwards [eventually_eventually_nhds.mpr plot,
      r.cd_map.continuousAt.eventually
        (hm.and (chart.and (m.cont.eventually (ge_mem_nhds lo))))]
      with y plot ⟨m,hc,l⟩
    rw [Sleeve.metric,Coord.pullback,m.metric]
    exact D.sleeve_hat plot hc pos l
  refine ⟨⟨k,scale,fun _ a b => ?_⟩,fun _ x y hx hy => ?_,fun _ => m.low lo⟩
  · rw [eq.eq_of_nhds]
    exact (st.normalized z).value a b
  · rw [Sleeve.radial,eq.fderiv_eq]
    exact (st.normalized z).radial x y hx hy

def Joined (D : Desk) [UIdx] (f : Rig) (q : V 4) : Prop :=
  D.Calibrated f q ∧
    (0 < v q → (v q)⁻¹ ≤ 5*D.z.R → D.MeetsNear f (D.sl.map q))

lemma far (D : Desk) : Near (𝓝 0) ((2*D.ζ)*(5*D.z.R)) := by
  have h := (D.z_gap.mono D.a_le_b).of_limited (.const_mul 2 .rfl)
  exact (h.of_bound (.mul_right .rfl (.mul_left (.const 5) D.ra.inv_bound))).near

lemma high [UIdx] {q : V 4} (hp : D.Plot q)
    (pos : 0 < D.ζ) (far : D.sl.factor q * ((2*D.ζ)*(5*D.z.R)) < 1)
    (hv : 0 < v q) (reach : (v q)⁻¹ ≤ 5*D.z.R) :
    2*D.ζ < D.c.Ω (D.sl.map q) := by
  apply lt_of_mul_lt_mul_left _ hp.regular.pos.le
  rw [hp.scale, ← div_lt_one hv, div_eq_mul_inv]
  rw [← mul_assoc] at far
  exact (mul_le_mul_of_nonneg_left reach
    (mul_nonneg hp.regular.pos.le (by positivity))).trans_lt far

lemma rim_patch (D : Desk) {a : V 3} (ha : a ≠ 0) :
    ∃ x ∈ D.patch, D.sl.map (D.sl.rim a) = base x := by
  have r : rad (D.P.R • dir a) = D.P.R := by
    rw [rad_smul,rad_dir ha,mul_one,abs_of_pos D.ok.radius]
  refine ⟨_,⟨((D.ok.rim _).mpr r).1,?_⟩,D.ok.plot_rim ha⟩
  rw [r,D.play.radius]
  exact mul_le_mul_of_nonneg_right (by norm_num) D.pos.le

section
variable [Sparse] [ArenaAPI] [ArenaSeedAPI] [EndAPI] [Canvas.API] [Quiet.EdgeAPI]
  [CEFE.BridgeAPI] [ConformalAPI] [CurvatureAPI]

lemma Solved.joined (h : D.Solved u) {a : V 3} (ha : a ≠ 0) :
    Throughout (D.sl.rim a) (D.Joined (Rig.unsplit u)) := by
  intro q hq
  obtain ⟨x,hx,e⟩ := D.rim_patch ha
  have hp := (D.plots ha).self_of_nhds
  have np := hq.map_nhds hp.regular.cd_map.continuousAt
  have far := (hq.map_nhds hp.regular.cd_factor.continuousAt).mul D.far
  filter_upwards [D.rz.pos,D.station_valid hp.port q hq,
    hq.ev (eventually_eventually_nhds.mpr (D.plots ha)),
    np.ev (eventually_eventually_nhds.mpr (D.charts ha)),
    (h.matched hx).germ _ (e ▸ np),far.ev (gt_mem_nhds (by rw [mul_zero]; exact one_pos))]
    with _ pos st pl ch m far
  exact ⟨calibrated pos st pl ch m,fun hv r => m.self_of_nhds.high
    (high pl.self_of_nhds pos far hv r)⟩

end

omit [Request] [Design] [Scene] [Arenas] in
lemma collar_uniform (l : Sleeve) (P : Hy (V 4 → Prop))
    (h : ∀ a, a ≠ 0 → Throughout (l.rim a) P) :
    ∀ᶠ ρ in 𝓝 (0:ℝ), Ev (∀ q ∈ l.Collar ρ, P q) := by
  have hc := (isCompact_rad_eq (n := 3) 1).image
    (show Continuous (tx l.early) from continuous_const.tx continuous_id)
  obtain ⟨U,hU,e⟩ := compact_room hc P (by
    rintro _ ⟨a,(ha : rad a = 1),rfl⟩
    have r : l.rim a = tx l.early a := by
      rw [Sleeve.rim,plot,add_zero,←ha,rad_smul_dir]
    exact r ▸ h a (rad_pos_iff.mp (ha.trans_gt one_pos)))
  filter_upwards [shrink hc hU,gt_mem_nhds one_pos] with ρ sub small
  refine e.mono fun e q hq => e q (sub (Metric.thickening_subset_cthickening _ _
    (Metric.mem_thickening_iff.mpr ?_)))
  have n : sp q ≠ 0 := by
    intro z
    simpa only [zed,z,rad_zero,zero_sub,abs_neg,abs_one,lt_self_iff_false]
      using hq.2.trans small
  refine ⟨_,⟨_,rad_dir n,rfl⟩,?_⟩
  conv_lhs => lhs; rw [← tx_sp q]
  rw [dist_tx]
  refine max_lt (by simpa only [Real.dist_eq] using hq.1) ?_
  rw [dist_eq_norm_sub,show sp q - dir (sp q) = zed q • dir (sp q) by
    rw [zed,sub_smul,rad_smul_dir,one_smul],norm_smul,Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (abs_nonneg _) ((norm_le_rad _).trans_eq (rad_dir n))).trans_lt hq.2

lemma seat_patch (D : Desk) {x : V 3} (hx : D.b.anchor ≤ rad x) :
    D.b.seat3 x ∈ D.patch ∧ 0 < D.c.Ω (D.b.seat x) := by
  have k := (D.bend.seat_bottom hx).1
  have iw := D.bend.rad_seat3 x
  refine ⟨⟨k,?_⟩, D.Ω_bottom k (iw.trans_lt (D.bend.index_lt (rad_nonneg _)))⟩
  have le := D.bend.index_mono.monotoneOn D.bend.anchor.le (rad_nonneg _) hx
  rw [D.play.index,D.play.anchor] at le
  rw [iw]
  exact (mul_le_mul_of_nonneg_right (by norm_num) D.pos.le).trans le

/-- At sufficiently large radii, seats use the sleeve map in the early collar. -/
lemma seat_large (D : Desk) (hρ : 0 < ρ) :
    ∃ A, ∀ x, A ≤ rad x →
      ∃ q ∈ D.sl.Collar ρ, D.b.seat x = D.sl.map q ∧ 0 < v q ∧ (v q)⁻¹ = rad x := by
  obtain ⟨A,h⟩ := eventually_atTop.mp ((eventually_gt_atTop (0:ℝ)).and
    (D.bend.seat_sleeve.and
      ((D.bend.beta_lim.eventually (Metric.ball_mem_nhds _ hρ)).and
      (tendsto_inv_atTop_zero.eventually (gt_mem_nhds hρ)))))
  refine ⟨A,fun x hx => ?_⟩
  obtain ⟨pos,seat,t,lo⟩ := h _ hx
  let q := plot (D.b.beta (rad x) - rad x) (rad x)⁻¹ x
  have e : v q = (rad x)⁻¹ := by
    unfold q
    rw [v,plot,sp_tx,rad_smul,rad_dir (rad_pos_iff.mp pos),abs_of_pos (by positivity),mul_one]
    ring
  have vp := e.trans_gt (inv_pos.mpr pos)
  rw [Real.dist_eq] at t
  exact ⟨q,⟨t,(abs_of_pos vp).trans_lt (e.trans_lt lo)⟩,seat x rfl,vp,by rw [e,inv_inv]⟩

namespace Solved
variable [Sparse] [ArenaAPI] [ArenaSeedAPI] [EndAPI] [Canvas.API] [Quiet.EdgeAPI]
  [CEFE.BridgeAPI] [ConformalAPI] [CurvatureAPI]

/-- Bounded seats sample the strictly positive part of the reference.
Hence we're in the high part of the matched patch. -/
lemma seat_bounded (h : D.Solved u) (A : ℝ) :
    Ev (∀ x, rad x ∈ Icc D.b.anchor A → D.MeetsNear (Rig.unsplit u) (D.b.seat x)) := by
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  obtain ⟨y,_,n⟩ := (isCompact_rad_le A).exists_near (hx.mono fun hx => hx.2)
  obtain ⟨hy,pos⟩ := D.seat_patch ((Near.const _).le
    (n.map_nhds continuous_rad.continuousAt) (hx.mono fun hx => hx.1))
  have p : Near (𝓝 (D.b.seat y)) (D.b.seat x) :=
    near_base (n.map_nhds D.bend.continuous_seat3.continuousAt)
  have o := p.map_nhds (D.vacuum hy.1).self_of_nhds.cd_Ω.continuousAt
  have hi := ((Near.const (2:ℝ)).mul D.rz.near).ev_lt o (by rw [mul_zero]; exact pos)
  exact filter_all _ => (¡(h.matched hy _ p)).high ¡hi

lemma collar (h : D.Solved u) :
    ∀ᶠ ρ in 𝓝 (0:ℝ), Ev (∀ q ∈ D.sl.Collar ρ, D.Joined (Rig.unsplit u) q) :=
  collar_uniform D.sl (D.Joined (Rig.unsplit u)) (fun _ ha => h.joined ha)

lemma agree (h : D.Solved u) (hρ : 0 < ρ)
    (join : Ev (∀ q ∈ D.sl.Collar ρ, D.Joined (Rig.unsplit u) q)) :
    Ev (D.b.Agree D.sl ρ D.z.R (Rig.unsplit u) D.ext) := by
  obtain ⟨A,hA⟩ := D.seat_large hρ
  filter_upwards [join,h.seat_bounded A,D.z.positive] with _ j b pos
  constructor
  · intro x hx
    rcases le_total (rad x) A with lo | hi
    · exact b x ⟨hx.1,lo⟩
    · obtain ⟨q,hq,e,hv,eq⟩ := hA x hi
      rw [e]
      exact (j q hq).2 hv ((eq.trans_le hx.2).trans
        (mul_le_mul_of_nonneg_right (by norm_num) pos.le))
  · intro q hq hv reach
    have t : ∀ᶠ p in 𝓝 (D.sl.map q), D.b.Meets (Rig.unsplit u) D.ext p :=
      (j q hq).2 hv reach.2
    exact t.self_of_nhds

/-! ## Final assembly -/

lemma evolved [InitialAPI] (h : D.Solved u) :
    ∃ ρ, Evolved D.T D.s D.P D.b (D.T.mode.order D.k) ρ D.z (Rig.unsplit u) := by
  obtain ⟨ρ,pos,mar,ret,data,col⟩ :=
    ((show ∀ᶠ ρ in 𝓝[>] (0:ℝ), 0 < ρ from self_mem_nhdsWithin).and
      ((h.margin.and (h.retain.and (h.data.and h.collar))).filter_mono
        (nhdsWithin_le_nhds (s := Ioi 0)))).exists
  rw [D.order]
  exact ⟨ρ,rfl,D.goodR,mar.blend pos (col.mono fun c q hq => (c q hq).1),
    mar.firm,mar.extended,ret,h.agree pos col,data⟩

end Solved
end Desk

public theorem evolveAPI [Request] [Design] [Scene] [Arenas] [Sparse]
    [GatedAPI] [RailAPI] [ArenaAPI] [ArenaSeedAPI] [EndAPI] [Canvas.API]
    [Quiet.EdgeAPI] [Quiet.WeylAPI] [ConformalAPI] [CurvatureAPI]
    [SecondAPI] [InitialAPI] [CEFE.BridgeAPI] [Sweep.Gauge.ManufacturingAPI] :
    EvolveAPI :=
  of_desk (fun D => by
    obtain ⟨u,h⟩ := GatedAPI.solve D.inputs
    obtain ⟨ρ,e⟩ := Desk.Solved.evolved h
    exact ⟨ρ,D.z,Rig.unsplit u,e⟩)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Exit.Evolve.evolveAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.Evolve
