module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop.OpticsDelayAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.PhysicalEHAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Deck.SkyAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoPath
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManVel
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop.HeightLimit
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop.MetricLimit
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop.Spin
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.BnormComp
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.VIPhysicalForever

/-!
# The deck and the limiting geometry

Data and hypotheses in the rest of the EH analysis. The chart
covers an entire bulk region, beyond deletion, and has convergence
available there. We also dispose of the short phase here.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.EH

open SmoothBranching

set_option autoImplicit false

public section

/-! ## Scene and backdrop hypotheses -/

open Set Filter Topology Kerr SmoothBranching.Lor

/-- The estimates we use from the late-time analysis. -/
structure Back (d : Backdrop) (H L : ℝ) : Prop where
  valid : d.Valid 20 1
  small : ‖d.m.final‖ < 1/100
  spin : Model.spin d.m.final ≠ 0
  height : d.h.Good d.g d.m H
  delay : d.Delay L

structure Work {S : Scene} (D : Deck S) (p : Place S.N) (d : Backdrop)
    (b C B H L : ℝ) (f : News) : Prop extends Back d H L where
  metric : D.m = d.cyl.g
  phase : d.Phase D.f b B C
  ok : D.Ok
  state : S.Restored p f
  em : Emission S.g S.R S.a S.γ
  proper : D.Proper p
  sight : D.Sight p d b C

structure Long {S : Scene} (D : Deck S) (p : Place S.N) (d : Backdrop)
    (b C B H L : ℝ) (f : News) : Prop extends Work D p d b C B H L f where
  long : C ≤ b

open Backdrop in
theorem eventual [HorizonAPI] [DelayAPI] :
    ∃ H L, ∀ᶠ d in spinning, Back d H L := by
  obtain ⟨H, -, hH⟩ := eventually_horizon
  obtain ⟨L, hL⟩ := DelayAPI.delay
  have hs : ∀ᶠ d in general, ‖d.m.final‖ < 1/100 :=
    tendsto_final.norm.eventually (gt_mem_nhds (by rw [norm_zero]; norm_num))
  refine ⟨H,L,?_⟩
  filter_upwards [spinning_le (eventually_valid 20 one_pos),
    spinning_le hs, spin_final one_pos, spinning_le hH, spinning_le hL] with d hv hs hn hh hl
  exact ⟨hv, hs, rad_pos_iff.mp hn.1, hh, hl⟩

namespace Work
variable {S : Scene} {D : Deck S} {p : Place S.N} {d : Backdrop} {b C B H L : ℝ} {f : News}
variable (h : Work D p d b C B H L f)

include h

lemma base : Base D p f := ⟨h.state, h.em, h.sight.signal⟩

lemma cyl : D.cyl = d.cyl := congrArg stage h.metric

lemma deleted {z} : z ∈ D.cyl.future D.cap ↔ z ∈ d.cyl.future D.cap := by rw [h.cyl]

end Work

/-! ## The open bulk chart -/

noncomputable section
variable {S : Scene}

@[expose] def bulk := {z : V 4 | 0 < z 0 ∧ x z ∈ Ioo 0 wallX}

lemma open_bulk : IsOpen bulk :=
  (isOpen_lt continuous_const (continuous_apply _)).inter (isOpen_Ioo.preimage continuous_x)

@[expose] def domain := {z : V 4 | 0 < z 0 ∧ x z ∈ Ico 0 wallX}

lemma bulk_domain : bulk ⊆ domain :=
  fun _ h => ⟨h.1, h.2.1.le, h.2.2⟩

lemma domain_half {D : Deck S} : domain ⊆ D.half :=
  fun _ h => Deck.mem_half.mpr ⟨h.1.le, h.2⟩

lemma bulk_half {D : Deck S} : bulk ⊆ D.half :=
  bulk_domain.trans domain_half

abbrev k (D : Deck S) := S.g.inChart D.c

@[expose] def zone (D : Deck S) := D.c.symm '' bulk

@[expose] def patch (D : Deck S) := bulk ∩ D.c.symm ⁻¹' S.R

abbrev embed (D : Deck S) (p : Place S.N) := p.e ∘ D.c.symm

namespace Work
variable {D : Deck S} {p : Place S.N} {d : Backdrop} {b C B H L : ℝ} {f : News}
variable (h : Work D p d b C B H L f) {z w : V 4}
include h

lemma target : bulk ⊆ D.c.target :=
  bulk_half.trans h.ok.target_half

lemma map_zone : MapsTo D.c (zone D) bulk := by
  rintro _ ⟨_, hz, rfl⟩
  rwa [h.ok.right (bulk_half hz)]

lemma zone_late : zone D ⊆ S.L :=
  image_subset_iff.mpr fun _ hz => h.ok.late (bulk_half hz)

lemma phys (hz : z ∈ bulk) : D.c.symm z ∈ S.A ∩ S.W :=
  ⟨S.LA (h.ok.late (bulk_half hz)), (h.ok.W_symm (bulk_half hz)).mpr hz.2.1⟩

lemma regular : (k D).Regular 40 bulk :=
  (h.ok.regular.inChartOn h.ok.chart).mono open_bulk
    (fun _ hz => ⟨h.target hz, h.phys hz⟩)

lemma zone_regular : S.g.Regular 40 (zone D) :=
  h.ok.regular.mono (D.c.symm.isOpen_image_of_subset_source open_bulk h.target)
    (image_subset_iff.mpr (fun _ => h.phys))

lemma iso_zone : S.g.IsoEmb (k D) 40 (zone D) bulk D.c :=
  (S.g.isoEmb_chart h.ok.chart).mono h.zone_regular.isOpen
    (fun _ hx => h.ok.source (h.zone_late hx)) h.map_zone

lemma open_patch : IsOpen (patch D) :=
  (D.c.continuousOn_symm.mono h.target).isOpen_inter_preimage
    open_bulk h.state.regularR.isOpen

lemma iso_patch : (k D).IsoEmb p.g 40 (patch D) univ (embed D p) :=
  h.state.iso.comp ((S.g.isoEmb_chart_symm h.ok.chart).mono h.open_patch
    (inter_subset_left.trans h.target) (fun _ hz => hz.2))

variable [Deck.API]

lemma cone (hz : z ∈ bulk) :
    (k D).cone z = Cone.ofSlice (D.R ^ 2 • (x z)⁻¹ ^ 2 • D.m z) := by
  rw [Cone.ofSlice_smul (pow_pos h.ok.R_pos 2)]
  obtain ⟨_, hu, -, hi⟩ := h.ok.iso_phys
  exact hi.cone _ (hu ⟨bulk_half hz, hz.2.1⟩)

lemma mat (hz : z ∈ bulk) : (k D).mat z = D.R ^ 2 • physical d.g z := by
  rw [Lor.mat, h.cone hz, h.metric, d.cyl_g_eq hz.2.1, inv_pow]
  rfl

lemma agrees (hz : z ∈ bulk) : (k D).mat =ᶠ[𝓝 z] D.R ^ 2 • physical d.g :=
  mem_of_superset (open_bulk.mem_nhds hz) fun _ => h.mat

lemma oriented (hz : z ∈ bulk) : (k D).cone z = Cone.ofSlice ((k D).mat z) := by
  rw [Lor.mat, h.cone hz]
  rfl

lemma sliced (hz : z ∈ bulk) : Sliced ((k D).mat z) := by
  rw [Lor.mat, h.cone hz]
  have hs := (h.ok.ambient (bulk_half hz).1).2.self_of_nhds
  exact (hs.smul (pow_pos (inv_pos.mpr hz.2.1) _)).smul (pow_pos h.ok.R_pos _)

lemma future (hz : z ∈ bulk) {v} (hv : (k D).causal z v) : 0 ≤ v 0 :=
  (h.sliced hz).causal_nonneg (h.oriented hz ▸ hv)

lemma temporal : (k D).TemporalOn (fun z => z 0) bulk := by
  intro z hz
  obtain ⟨hc, hp⟩ := temporalOn_ofSlice (fun _ => h.sliced) z hz
  exact ⟨hc, fun v hv => hp v (show (Cone.ofSlice _).causal _ from h.oriented hz ▸ hv)⟩

variable [PathTheory]

lemma achronal (hz : d.h.gap z = 0) (hw : d.h.gap w = 0) :
    ¬ (k D).Chron bulk z w := by
  intro he
  refine hw.not_lt (h.delay.strict ?_ hz.le)
  rw [← h.cyl, ← h.ok.chron_symm (bulk_half he.left_mem) (bulk_half he.right_mem),
    h.ok.same.chron]
  exact he.of_inChart (h.ok.chart.of_le (by decide)) h.target fun _ hz => (h.phys hz).1

lemma causal (he : d.cyl.lor.Causal bulk z w) : (k D).Causal bulk z w := by
  rw [← h.cyl] at he
  obtain ⟨_, hu, -, hi⟩ := h.ok.iso
  have hg : S.g.Causal (zone D) (D.c.symm z) (D.c.symm w) := by
    rw [← h.ok.same.causal_rel]
    exact hi.map_causal' (fun _ hz => hu (bulk_half hz).1) (mapsTo_image _ _) he
  have := h.iso_zone.map_causal hg
  rwa [h.ok.right (bulk_half he.left_mem), h.ok.right (bulk_half he.right_mem)] at this

end Work
end

/-! ## Horizon stays between two cylinders -/

/-! Numerical bounds. -/

@[expose] noncomputable def low : ℝ := 0.4999999
@[expose] noncomputable def high : ℝ := 0.5000001

lemma low_pos : 0 < low := by norm_num [low]
lemma high_lt : high < wallX := by norm_num [high, wallX]
lemma high_pos : 0 < high := by norm_num [high]

lemma ahead {t : ℝ} (ht : 0 ≤ t) : -0.01 < t :=
  lt_of_lt_of_le (by norm_num) ht

lemma dom_two {z : V 4} {m} (hz : z ∈ (stage m).dom) : x z < 2 :=
  hz.2.2.trans_lt wallX_lt_two

lemma bulk_two {z : V 4} (hz : z ∈ bulk) : x z < 2 :=
  hz.2.2.trans wallX_lt_two

namespace Back
variable {d : Backdrop} {H L : ℝ} (h : Back d H L)
variable {z : V 4} {t : ℝ} {n : V 3}
include h

lemma range {u : ℝ × V 3} (hu : 0 ≤ u.1) : d.h u ∈ Icc low high :=
  Ioo_subset_Icc_self (h.height.range (ahead hu))

lemma inside (ht : 0 ≤ t) : d.h (t,n) ∈ Ioo 0 wallX :=
  Icc_subset_Ioo low_pos high_lt (h.range ht)

lemma cd (ht : 0 ≤ t) : ContDiffAt ℝ 20 d.h (t,n) :=
  (h.height.cd (ahead ht)).of_le (by decide)

lemma gap_cd (hz : z ∈ bulk) : ContDiffAt ℝ 20 d.h.gap z :=
  Height.gap_cd (bulk_two hz) (h.cd hz.1.le)

lemma gap_deriv (hz : z ∈ bulk) : fderiv ℝ d.h.gap z ≠ 0 := by
  intro he
  have e := Height.cov_outward (bulk_two hz) ((h.cd hz.1.le).differentiableAt (by decide))
  rw [Height.cov_dot, he, zero_apply] at e
  exact zero_ne_one (neg_inj.mp e)

lemma two (ht : 0 ≤ t) : d.h (t,n) < 2 :=
  (h.inside ht).2.trans wallX_lt_two

lemma pt_ang (ht : 0 ≤ t) (hn : rad n = 1) : ang (d.h.pt t n) = n :=
  Height.ang_pt (h.two ht) hn

lemma pt_gap (ht : 0 ≤ t) (hn : rad n = 1) : d.h.gap (d.h.pt t n) = 0 :=
  Height.gap_pt (h.two ht) hn

lemma pt_bulk (ht : 0 < t) (hn : rad n = 1) : d.h.pt t n ∈ bulk :=
  ⟨ht, by rw [Height.x_pt (h.two ht.le) hn]; exact h.inside ht.le⟩

lemma high_of_gap (ht : 0 ≤ z 0) (hp : 0 ≤ d.h.gap z) : x z ≤ high :=
  (sub_nonneg.mp hp).trans (h.range ht).2

lemma bounded (ht : 0 ≤ z 0) (he : d.h.gap z = 0) : x z ∈ Icc low high := by
  rw [← sub_eq_zero.mp he]; exact h.range ht

end Back

/-! ## Convergence of the chart and horizon level -/

namespace Back
variable {d : Backdrop} {H L : ℝ} (h : Back d H L)
include h

lemma levels (z : ℝ × V 3) :
    TendsCAt 20 atTop (fun (s : ℝ) y => d.h (y.1 + s, y.2))
      (fun _ => Model.xPlus d.m.final) z := by
  have := Backdrop.limit_height (u := fun t : ℝ => (t, 0))
    (Eventually.of_forall fun _ => h.valid)
    (Eventually.of_forall fun _ => h.height)
    h.small tendsto_const_nhds tendsto_id z
  have e (y : ℝ × V 3) (s : ℝ) : y + (s,0) = (y.1 + s, y.2) := Prod.ext rfl (add_zero _)
  simp only [e] at this
  exact this.of_le (by decide)

lemma width : Model.xPlus d.m.final ∈ Ioo 0 wallX :=
  Icc_subset_Ioo low_pos high_lt (isClosed_Icc.mem_of_tendsto
    ((h.levels (0,0)).tendsto_apply tendsto_const_nhds)
    ((eventually_ge_atTop 0).mono fun _ ht => h.range (add_nonneg le_rfl ht)))

end Back

namespace Work
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix
open scoped Matrix.Norms.Elementwise
sb_fix_matrix

variable {S : Scene} {D : Deck S} {p : Place S.N} {d : Backdrop} {b C B H L : ℝ} {f : News}
variable (h : Work D p d b C B H L f)

include h
variable [Deck.API]

lemma settles (z : V 4) (hz : x z ∈ Ioo 0 wallX) :
    TendsCAt 20 atTop (fun (s : ℝ) y => (k D).mat (y + tx s 0))
      (kerrLimit D.R d.m.final) z := by
  have hm := Backdrop.limit_metric (s := id) (Eventually.of_forall fun _ => h.valid)
    h.small tendsto_const_nhds tendsto_id
    (z := z) ⟨hz.1, hz.2.trans (by norm_num [wallX])⟩
  have hx : ContDiffAt ℝ 20 (fun y => (x y ^ 2)⁻¹) z :=
    ((contDiffAt_x (hz.2.trans wallX_lt_two)).pow 2).inv (pow_pos hz.1 _).ne'
  have hr : ContDiffAt ℝ 20 (fun _ => D.R ^ 2) z := contDiffAt_const
  refine (hr.tendsCAt.smul (hx.tendsCAt.smul hm)).congr ?_ (EventuallyEq.refl _ _)
  have ht : Tendsto (fun q : ℝ × V 4 => q.2 0 + q.1) (atTop ×ˢ 𝓝 z) atTop :=
    ((continuous_apply _).continuousAt.tendsto.comp tendsto_snd).add_atTop tendsto_fst
  filter_upwards [ht.eventually (eventually_gt_atTop 0),
    (continuous_x.continuousAt.tendsto.comp tendsto_snd).eventually (isOpen_Ioo.mem_nhds hz)]
    with q h0 hx
  have hq : q.2 + tx q.1 0 ∈ bulk := ⟨h0, by rwa [x_add_time]⟩
  rw [h.mat hq, physical, x_add_time]
  rfl

end Work

/-! ## Compact pieces of the cylinder -/

lemma endpoint {M : Mfd 4} {g : Lor M} {q : ℝ → M} {U K : Set M}
    (hs : g.StronglyCausal U) (hc : IsCompact K) (hk : K ⊆ U)
    (hq : g.CausalOn q (Ici 0)) (hm : ∀ᶠ t in atTop, q t ∈ K) :
    ∃ y ∈ K, Tendsto q atTop (𝓝 y) := by
  obtain ⟨a, ha⟩ := eventually_atTop.mp ((eventually_ge_atTop _).and hm)
  have rel {s t} (hs : a ≤ s) (ht : s ≤ t) : g.Causal U (q s) (q t) :=
    (hq.mono (fun _ h => (ha _ (hs.trans h.1)).1)).causal ht fun _ h =>
      hk (ha _ (hs.trans h.1)).2
  obtain ⟨y, hy, e⟩ : ∃ y ∈ K, MapClusterPt y atTop q :=
    hc.exists_clusterPt (le_principal_iff.mpr hm)
  refine ⟨y, hy, fun V hv => ?_⟩
  obtain ⟨W, hw, near⟩ := hs (hk hy) V hv
  have f := frequently_atTop.mp (e.frequently (eventually_mem_set.mpr hw))
  obtain ⟨s, hs, hsw⟩ := f a
  refine eventually_atTop.mpr ⟨s, fun t ht => ?_⟩
  obtain ⟨u, hu, huw⟩ := f t
  exact near hsw huw (rel hs ht) (rel (hs.trans ht) hu)

lemma slab {S : Scene} {D : Deck S} (h : D.Late)
    {a l r : ℝ} (ha : 0 ≤ a) (b : ℝ) (hl : 0 ≤ l) (hr : r < wallX) :
    IsCompact {y ∈ S.L | D.c y 0 ∈ Icc a b ∧ x (D.c y) ∈ Icc l r} := by
  let K := {z : V 4 | z 0 ∈ Icc a b ∧ x z ∈ Icc l r}
  have hk : K ⊆ D.half := fun _ hz => Deck.mem_half.mpr
    ⟨ha.trans hz.1.1, hl.trans hz.2.1, hz.2.2.trans_lt hr⟩
  convert (isCompact_time_x isCompact_Icc isCompact_Icc).image_of_continuousOn
    (D.c.continuousOn_symm.mono (hk.trans h.target_half)) using 1
  ext y
  constructor
  · exact fun hy => ⟨_, hy.2, h.left hy.1⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨h.late (hk hz), by rwa [h.right (hk hz)]⟩

end

/-!
## Complete causal geodesics in a short exterior

Assume a complete future geodesic remains in a region where late
endpoints are available in the auxiliary manifold. Its future end
must be either at auxiliary Scri or thin (running towards the tip).
Neither is possible for a timelike geodesic.
-/

section
open Set Filter Topology SmoothBranching.Lor SmoothBranching.Cau.Plus

variable {S : Scene} {d : Deck S} {p : Place S.N} {f : News}

/-- Late endpoints exist for paths staying in the indicated set. -/
def Finishes (S : Scene) (U : Set S.N) : Prop :=
  ∀ q, S.h.CausalOn q (Ici 0) → MapsTo q (Ici 0) (U ∩ S.R) →
    (∃ t ≥ 0, q t ∈ S.L) → ∃ y ∈ S.A, Tendsto q atTop (𝓝 y)

namespace Base
variable (h : Base d p f) {v : Tangent S.N}
include h

variable [GeoAPI] [PathTheory] [PushAPI]

/-- Account for the future end of a complete geodesic. -/
lemma end_cases (arr : S.full.Arrivals) {U} (hu : Finishes S U)
    (hv : S.g.IsCausal v) (hne : v.vec ≠ 0) (hl : Ici 0 ⊆ S.g.life S.R v)
    (hm : MapsTo (S.g.pos S.R v) (Ici 0) U) :
    (d.sky p).Thin (S.g.pos S.R v) ∨
      Light S.g v ∧ ∃ x ∈ S.scri, Tendsto (S.g.pos S.R v) atTop (𝓝 x) := by
  have sh := h.state.toShape
  let q := S.g.pos S.R v
  have hq : S.h.CausalOn q (Ici 0) :=
    sh.same.causalOn.symm ▸
      ((h.state.regularR.of_le (by decide)).causalOn_pos hv).mono hl
  have hr : MapsTo q (Ici 0) S.R := fun _ ht => Lives.pos_mem (hl ht)
  by_cases he : ∃ x ∈ S.A, Tendsto q atTop (𝓝 x)
  · obtain ⟨x, hx, hxq⟩ := he
    have hw : S.R ⊆ S.full.P := inter_subset_inter_left _ sh.DA
    have hg : S.g.Regular 2 S.full.P := sh.regular.of_le (by decide)
    have hl' := hl.trans (life_mono hw)
    have hu' : upperEnd (S.g.life S.full.P v) = atTop := by
      rw [← upperEnd_inter_Ici (hl' self_mem_Ici), inter_eq_self_of_subset_right hl', upperEnd_Ici]
    have hb := Lives.base_mem (hl' self_mem_Ici)
    have hxq' : Tendsto (S.g.pos S.full.P v) (upperEnd (S.g.life S.full.P v)) (𝓝 x) :=
      hu'.symm ▸ hxq.congr' ((eventually_ge_atTop 0).mono fun _ ht =>
        (Lives.pos_mono (hl ht) hg hw).symm)
    have hn : x ∉ S.full.P := fun h => hg.no_endpoint hb hne (.inl rfl) h hxq'
    exact .inr ⟨(arr v hb hv x ⟨hx, hn⟩ hxq').1,
      x, ⟨hx, fun hw => hn ⟨hx, hw⟩⟩, hxq⟩
  · have ht : S.IsTip q := by
      refine ⟨⟨hq, ?_, fun x hx e => he ⟨x, sh.E0A hx, e⟩⟩,
        fun x hx e => he ⟨x, S.EA hx, e⟩⟩
      intro t ht
      exact (hr ht).1.resolve_right fun h =>
        he (hu q hq (fun _ hs => ⟨hm hs, hr hs⟩) ⟨t, ht, h.1⟩)
    obtain ⟨x, hx, f, hf⟩ := h.state.tip_steep q ht
    refine .inl ⟨x, S.dawnR hx, ?_, f, ?_⟩
    · exact ((eventually_ge_atTop 0).and hf).mono fun _ ht =>
        sh.pastR.chron sh.goodOn ht.2.1 (hr ht.1)
    · exact hf.mono fun _ ht z hxz hzq => ht.2 z (hxz.mono sh.RA) (hzq.mono sh.RA)

lemma account (arr : S.full.Arrivals)
    (hu : Finishes S (closure (d.sky p).seen)) :
    (d.sky p).Account S.scri :=
  fun _ hv hl hm => (h.end_cases arr hu hv.1 hv.2.2 hl hm).imp_right And.right

private lemma not_time (arr : S.full.Arrivals) (hu : Finishes S S.R)
    (hv : S.g.UnitTime v) (hl : Ici 0 ⊆ S.g.life S.R v) : False := by
  have hg : S.g.Regular 2 S.R := h.state.regularR.of_le (by decide)
  have hc := hg.good _ (Lives.base_mem (hl self_mem_Ici))
  rcases h.end_cases arr hu (hc.causal_of_time hv.1) (hc.ne_zero hv.1) hl
    (fun _ ht => Lives.pos_mem (hl ht)) with ⟨_, -, hd, F, hf⟩ | ⟨hL, -⟩
  · have inf : S.g.Forever (S.g.pos S.R v) := by
      refine ⟨1, zero_lt_one, ?_⟩
      filter_upwards [eventually_ge_atTop 0] with t ht
      have hl : S.g.Lives S.R v t := hl ht
      rw [(hl.hasVelAt_pos hg).vel]
      have hun := hl.unitTime hg hv
      refine ⟨hl.cdAt_path hg le_rfl (by decide),
        (hg.good _ hl.pos_mem).causal_of_time hun.1, ?_⟩
      · change 1 ≤ Real.sqrt (-S.g.normSq _)
        rw [hun.2, neg_neg, Real.sqrt_one]
    apply inf.not_bounded F 0
    filter_upwards [hd, hf] with t hx ht
    have good : S.h.GoodOn S.R := h.state.goodOn.mono h.state.RA
    exact ht _ (hx.causal good) (.refl hx.right_mem)
  · exact (neg_ne_zero.mpr one_ne_zero) (hv.2.symm.trans hL.2.1)

lemma incomplete (arr : S.full.Arrivals) (hu : Finishes S S.R)
    (onto : p.e '' S.R = univ)
    (w : Tangent p.M) (hw : p.g.UnitTime w) : BddAbove (p.g.life univ w) := by
  obtain ⟨x, -⟩ := show w.base ∈ p.e '' S.R by rw [onto]; exact mem_univ _
  let : Nonempty S.N := ⟨x⟩
  let a := Function.invFunOn p.e S.R
  have hi : p.g.LocalIso S.g 1 univ S.R a :=
    onto ▸ ((h.state.iso.of_le (by decide)).invFunOn.toLocalIso)
  have hv : S.g.UnitTime (tangentMap _ _ a w) :=
    ⟨(hi.time_iff (mem_univ _)).mpr hw.1, (hi.bil (mem_univ _) _ _).trans hw.2⟩
  by_contra hn
  have hg := h.signal.spacetime
  apply h.not_time arr hu hv
  intro t ht
  obtain ⟨z, hz, htz⟩ := not_bddAbove_iff.mp hn t
  exact hi.lives hg (h.state.regularR.of_le (by decide))
    ((p.g.life_ordConnected _ _).out (hg.lives_zero (mem_univ _)) hz ⟨ht, htz.le⟩)

end Base
end

/-! ## Short future: late endpoints exist away from the exit wall -/

open Set Filter Topology Kerr SmoothBranching.Lor

namespace Work
variable {S : Scene} {D : Deck S} {p : Place S.N} {d : Backdrop} {b C B H L : ℝ} {f : News}
variable (h : Work D p d b C B H L f)

include h
variable [Deck.API] [PathTheory]

lemma short_time (hb : b < C) : ∃ T, ∀ y ∈ S.D ∩ S.L, D.c y 0 < T := by
  obtain ⟨n, hn, hf⟩ := h.phase.short hb
  let w := D.edgeAt n
  have hw := h.ok.edge_cap hn
  have hwL := hw.1.2
  have gap : 0 < d.h.gap (D.c w) := by
    rw [h.ok.edge_chart hn, Optics.edgePt, Height.gap_polar _ _
      ((h.ok.edge.val _ hn).2.trans wallX_lt_two) hn]
    exact sub_pos.mpr hf
  obtain ⟨T, hT⟩ := h.delay.access (h.ok.halfL hwL).1
    ((h.ok.W_iff hwL).mp (h.ok.edge_W hn)) gap
  refine ⟨T, fun y hy => lt_of_not_ge fun ht => ?_⟩
  have hwy : S.h.Chron S.A w y := by
    rw [h.ok.chron_iff hwL hy.2, h.cyl]
    exact hT _ (h.ok.halfL hy.2).1 ht
  exact hw.2 ((S.D_early hw.1.1).mp
    (h.state.pastD (hwy.causal h.state.goodOn) hy.1))

lemma finishes (hb : b < C) {U} (hu : D.Away (U ∩ S.R)) : Finishes S U := by
  obtain ⟨T, hT⟩ := h.short_time hb
  obtain ⟨r, hr, away⟩ := hu
  rintro q hq hm ⟨t, ht, hL⟩
  refine Exists.imp (fun y hy => ⟨S.LA hy.1.1, hy.2⟩)
    (endpoint h.ok.gh_late.strong (slab h.ok.toLate le_rfl T le_rfl hr)
      (fun _ h => h.1) hq ?_)
  filter_upwards [eventually_ge_atTop t] with u hu
  have htu : S.h.Causal S.A (q t) (q u) :=
    (hq.mono (fun _ h => ht.trans h.1)).causal hu fun _ h' => h.state.RA (hm (ht.trans h'.1)).2
  have hl := h.ok.futureL htu.reverse hL
  have hr := hm (ht.trans hu)
  have hw := h.ok.halfL hl
  exact ⟨hl, ⟨hw.1.1, (hT _ ⟨hr.2.1, hl⟩).le⟩, hw.1.2.1, away _ ⟨hr, hl⟩⟩

variable [GeoAPI] [PushAPI] [ArrivalsAPI] [Deck.SkyAPI]

public lemma account (hb : b < C) : (D.sky p).Account S.scri :=
  h.base.account (ArrivalsAPI.arrivals h.ok.full_sound) (h.finishes hb h.sight.away)

public lemma incomplete (hb : b < C) (hw : D.Away S.R) :
    ∀ w, p.g.UnitTime w → BddAbove (p.g.life univ w) :=
  h.base.incomplete (ArrivalsAPI.arrivals h.ok.full_sound)
    (h.finishes hb (by rwa [inter_self])) (h.proper.onto hw)

end Work

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.EH
