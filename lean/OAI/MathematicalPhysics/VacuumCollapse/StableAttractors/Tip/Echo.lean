module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalREchoes
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tip.Emission
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthLocal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFiniteDifference
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoAtlasTangent
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalCalculus
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalLocal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoGeodesicChange
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGeodesicCoordBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoGeodesicTransport
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEJoint
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Change
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoSTCurvature
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EarlySlab.GlobalREarlyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalRInfinityNull
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalRSignals
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthPersist

/-!
# Realization in a collapse patch

Contents:
* Anchoring the scene in spacetime
* Arc of timelike emitters
* Arbitrary trajectories trapped at the tip
* A basin model and the associated seed
* A realized basin anchors a scene
* Repeated curvature and visibility tests
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tip

set_option autoImplicit false
open scoped Accelerate

@[expose] public section

/-!
## Anchoring the scene in spacetime

Transport of flights and Jacobi crushing through the patch
isometry. Also tools needed for pulling back geodesics.
-/

section

open Set Filter Topology

open EarlySlab (core orient mem_core)

/-- Identification of the patch into which this scene is realized. -/
structure Anchor (S : ST) (s : Scene) where
  P : CollapsePatch S
  base : Set S
  ok : s.OK
  reg : S.Regular 40
  early : P.early.Regular
  embed : P.Embedded base
  roots : P.Rooted base
  eqn : s.G = P.early.g

variable {S : ST} {s : Scene} {m u : ℝ}

namespace Anchor

variable (A : Anchor S s) {x : X 4}

abbrev zone := ST.coord A.P.domain s.G orient
def D := A.zone.diff S.toAtlas A.P.place

include A
theorem reg₂ : S.Regular 2 := A.reg.of_le (by decide)
theorem reg₁ : S.Regular 1 := A.reg.of_le (by decide)

theorem local₂ : A.zone.Regular 2 := by
  rw [zone, A.eqn]
  exact A.embed.regular.of_le (by decide)

theorem local₁ : A.zone.Regular 1 := A.local₂.of_le (by decide)

theorem iso : A.zone.IsoEmb S A.P.place := by
  suffices ∀ G : Cyl.GField, G = A.P.early.g →
      (ST.coord A.P.domain G orient).IsoEmb S A.P.place from this _ A.eqn
  rintro _ rfl
  exact A.embed.isoEmb

theorem metric₂ (x) (hx : x ∈ A.P.domain) : MetricAt 2 s.G x := by
  rw [A.eqn]
  have h := (A.early.useAt (A.early.domain_open.1 hx)).metric
  exact ⟨h.reg.of_le (by decide), h.symm, h.det⟩

theorem metric₁ (x) (hx : x ∈ A.P.domain) : MetricAt 1 s.G x :=
  let h := A.metric₂ _ hx
  ⟨h.reg.of_le (by decide), h.symm, h.det⟩

theorem mem (hx : x ∈ core) : x ∈ A.zone.pts := A.early.core_sub_domain hx

theorem det (hx : x ∈ core) : (A.D x).det ≠ 0 :=
  (A.iso.isoAt (A.mem hx)).det A.local₂ (A.mem hx)

theorem inv (hx : x ∈ core) (v : X 4) : (A.D x).mv ((A.D x).inv.mv v) = v :=
  Mat.mv_inv_mv (A.det hx) _

theorem inj : InjOn A.P.place core :=
  A.iso.emb.inj.mono (fun _ => A.mem)

theorem bil (hx : x ∈ core) (v w : X 4) :
    (S.g (A.P.place x)).bil ((A.D x).mv v) ((A.D x).mv w) = (s.G x).bil v w :=
  (A.iso.isoAt (A.mem hx)).bil (A.mem hx) ..

theorem future (hx : x ∈ core) (v : X 4) :
    S.Future (A.P.place x) ((A.D x).mv v) ↔ Future (s.G x) dtCov v := by
  refine ((A.iso.isoAt (A.mem hx)).future_iff A.local₂ A.reg₂ (A.mem hx)).trans ?_
  change Future _ (orient _) _ ↔ _
  rw [EarlySlab.orient_inner (hx.2.trans (by norm_num))]

theorem kretsch_eq (hx : x ∈ core) : S.kretsch (A.P.place x) = kretsch s.G x :=
  ((A.iso.isoAt (A.mem hx)).kretsch A.local₂ A.reg₂ (A.mem hx)).symm.trans
    (A.local₂.kretsch_coord (A.mem hx) (A.metric₂ _ (A.mem hx)))

theorem pull {I : Set ℝ} {y v : ℝ → X 4} (hy : MapsTo y I core)
    (hg : S.Geodesic (A.P.place ∘ y) v I) :
    Coord.Geodesic s.G y (fun t => (A.D (y t)).inv.mv (v t)) I :=
  let hm : MapsTo y I A.zone.pts := fun _ h => A.mem (hy h)
  (ST.geodesic_coord A.local₁ A.metric₁ hm).mp
    (A.iso.lift_geodesic A.local₁ A.reg₁ hm hg)

end Anchor

theorem Flight.in_core (f : Flight s m 0) (hu : u ∈ f.span) : f.x u ∈ core :=
  mem_core.mpr ⟨f.τ_mem hu, f.stays.core (f.τ_mem hu)⟩

namespace Anchor

variable (A : Anchor S s) (f : Flight s m 0)

def emitter : Emitter S where
  x := A.P.place ∘ f.x
  v u := (A.D (f.x u)).mv (f.vel u)
  life := f.life
  τ := f.τ

theorem in_zone : MapsTo f.x f.span A.zone.pts :=
  fun _ hu => A.mem (f.in_core hu)

theorem zone_geo : A.zone.Geodesic f.x f.vel f.span :=
  (ST.geodesic_coord A.local₁ A.metric₁ (A.in_zone f)).mpr f.geodesic

theorem emitter_geo : S.Geodesic (A.emitter f).x (A.emitter f).v f.span :=
  (A.iso.geodesic_iff A.local₁ A.reg₁ (A.in_zone f)).mpr (A.zone_geo f)

private def back (J : ℝ → X 4) (u : ℝ) := (A.D (f.x u)).inv.mv (J u)

private theorem push_back (J : ℝ → X 4) (hu : u ∈ f.span) :
    (A.D (f.x u)).mv (A.back f J u) = J u :=
  A.inv (f.in_core hu) _

private theorem back_jacobi {I : Set ℝ} (hI : I ⊆ f.span) {J K : ℝ → X 4}
    (hj : S.Jacobi (A.emitter f).x (A.emitter f).v J K I) :
    Coord.Jacobi s.G f.x f.vel (A.back f J) (A.back f K) I := by
  have ht := ((A.zone_geo f).mono hI).tangent
  refine (ST.jacobi_coord A.local₂ A.metric₂ ht).mp
    ((A.iso.jacobi_iff A.local₂ A.reg₂ ht).mp ?_)
  exact hj.congr (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ h => (A.push_back f _ (hI h)).symm) (fun _ h => (A.push_back f _ (hI h)).symm)

theorem emitter_crushed (he : f.Echo) {d : ℕ} (hd : 2 ≤ d) (hd' : d ≤ 4) :
    (A.emitter f).Crushed d := by
  intro a ha J K hj ho
  have hs := f.sub ha
  refine (he.crushed hd hd' ha (fun i => A.back_jacobi f hs (hj i)) ?_).congr' ?_
  · intro i u hu
    rw [← A.bil (f.in_core (hs hu)), A.push_back _ _ (hs hu)]
    exact ho i u hu
  · filter_upwards [f.left] with u hu
    apply congrArg Mat.det
    funext i j
    rw [← A.bil (f.in_core hu), A.push_back _ _ hu, A.push_back _ _ hu]
    rfl

theorem emitter_kretsch (u : ℝ) (hu : u ∈ f.span) :
    S.kretsch ((A.emitter f).x u) = kretsch s.G (f.x u) :=
  A.kretsch_eq (f.in_core hu)

theorem emitter_good (he : f.Echo) : (A.emitter f).Good A.P A.base m where
  life := f.life_pos
  base_mem := (A.embed.initial _ (A.in_zone f f.zero_mem)).mpr ((f.time _).trans f.τ_zero)
  geodesic := A.emitter_geo f
  future _ hu := (A.future (f.in_core hu) _).mpr (f.future hu)
  nonzero _ hu hz := f.nonzero hu
    (Mat.mv_injective (A.det (f.in_core hu)) (hz.trans (Mat.mv_zero _).symm))
  norm _ hu := (A.bil (f.in_core hu) _ _).trans (f.norm hu)
  located _ hu := ⟨f.τ_mem hu, _, f.stays.core (f.τ_mem hu), rfl⟩
  mono := f.τ_mono
  late := f.τ_late
  high := he.high (A.emitter_kretsch f)
  low := he.low (A.emitter_kretsch f)
  area := A.emitter_crushed f he le_rfl (by decide)
  volume _ := A.emitter_crushed f he (by decide) (by decide)
  endless q hq h := by
    have ht : Tendsto (A.emitter f).x (𝓝[<] f.life) (𝓝[S.pts] q) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨h, mem_of_superset f.left fun _ hu => A.iso.map.maps (A.in_zone f hu)⟩
    obtain ⟨C, hC⟩ := exists_gt (S.kretsch q)
    apply he.high (A.emitter_kretsch f) C
    have hk := (A.reg₂.continuousOn_kretsch q hq).tendsto.comp ht
    exact (hk.eventually (gt_mem_nhds hC)).mono fun _ hx => not_lt_of_ge hx.le

end Anchor
end

/-!
## Arc of timelike emitters

Launch is smooth on trapped phases; we will also need this
to prove nullity.

To extract an embedded arc, amplitude dependence gives both
injectivity and smoothness. Restrict to where the resulting
curve in the tangent bundle has nonzero velocity.
-/

section

open Set Filter Topology

private theorem subarc {d : ℕ} {M : Atlas d} {f : ℝ → M} {s : Set ℝ} {a : ℝ}
    (hM : M.Good 1) (hs : s ∈ 𝓝 a) (hf : M.Plot 1 f s) (hi : InjOn f s) :
    ∃ g : ℝ → ℝ, MapsTo g (Icc 0 1) s ∧
      M.Plot 1 (f ∘ g) (Icc 0 1) ∧ InjOn (f ∘ g) (Icc 0 1) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, M.vel (Icc 0 1) (f ∘ g) x 1 ≠ 0 := by
  have ha := mem_of_mem_nhds hs
  obtain ⟨c, hc, hca⟩ := hM.exists_chart (hf.maps ha)
  let F := c.coord ∘ f
  have h := (hf.plotAt ha).tendsto
  rw [nhdsWithin_eq_nhds.mpr hs] at h
  obtain ⟨l, u, ha', hu⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem hs (h (hc.dom_mem hca)))
  have hF : COn 1 F (Ioo l u) := fun x hx =>
    ((hf.plotAt (hu hx).1).in_chart hM hc (hu hx).1 (hu hx).2).cAt
      (mem_of_superset (isOpen_Ioo.mem_nhds hx) (hu.trans inter_subset_left))
  have hd {x} (hx : x ∈ Ioo l u) := (hF x hx).differentiableAt (by decide)
  -- Find a point where velocity doesn't vanish.
  have hex : ∃ x ∈ Ioo l u, deriv F x ≠ 0 := by
    by_contra! hzero
    obtain ⟨b, hab, hbu⟩ := exists_between ha'.2
    have hb : b ∈ Ioo l u := ⟨ha'.1.trans hab, hbu⟩
    have he := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun _ hx => (hd hx).differentiableWithinAt) (fun _ hx => hzero _ hx) ha' hb
    exact hab.ne (hi ha (hu hb).1 (hc.left.injOn hca (hu hb).2 he))
  obtain ⟨x, hx, hx'⟩ := hex
  have hcF : ContinuousAt (deriv F) x :=
    ((hF _ hx).continuousAt_fderiv (by decide)).clm_apply continuousAt_const
  -- Fit an interval into that open condition.
  obtain ⟨y, hxy, hq⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp (mem_nhdsWithin_of_mem_nhds
    (inter_mem (isOpen_Ioo.mem_nhds hx) (hcF (compl_singleton_mem_nhds hx'))))
  let r := y-x
  have hr : 0 < r := sub_pos.mpr hxy
  let g (z : ℝ) := x + r*z
  have hg : MapsTo g (Icc 0 1) (Icc x y) := fun z hz =>
    ⟨le_add_of_nonneg_right (mul_nonneg hr.le hz.1),
     (le_sub_iff_add_le'.mp (mul_le_of_le_one_right hr.le hz.2))⟩
  have hgs : MapsTo g (Icc 0 1) s := fun _ hz => (hu (hq (hg hz)).1).1
  have hgsm : COn 1 g (Icc 0 1) := fun _ _ =>
    contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)
  have hp := hf.comp hgsm.cNear hgs
  refine ⟨g, hgs, hp, hi.comp ?_ hgs, ?_⟩
  · exact fun _ _ _ _ he => mul_left_cancel₀ hr.ne' (add_left_cancel he)
  · intro z hz he
    obtain ⟨hgz, hgz'⟩ := hq (hg hz)
    have h₁ := ((hp.plotAt hz).tangentAt hM hz).in_chart hM hc hz (hu hgz).2
    rw [he, Mat.mv_zero] at h₁
    have hg' : HasDerivAt g r z := by
      simpa only [mul_one] using ((hasDerivAt_id' z).const_mul r).const_add x
    have h₂ := (hd hgz).hasDerivAt.scomp z hg'
    exact smul_ne_zero hr.ne' (show deriv F (g z) ≠ 0 from hgz')
      ((uniqueDiffOn_Icc zero_lt_one z hz).eq_deriv _ h₂.hasDerivWithinAt h₁)

namespace Anchor

open Ray hiding tick

variable {S : ST} {s : Scene} (A : Anchor S s)

/-- Launch at unit mass. -/
def put (z : State) : S.tan :=
  ⟨A.P.place (event 0 z), (A.D (event 0 z)).mv (velocity s.G (mass 1) 0 z)⟩

include A
theorem tan_good : S.tan.Good 1 := A.reg₁.good.tan le_rfl

theorem put_plot : S.tan.Plot 1 A.put (staysSet s.G 1) := by
  let p (z : State) : A.zone.tan := ⟨event 0 z, velocity s.G (mass 1) 0 z⟩
  have hp : A.zone.tan.Plot 1 p (staysSet s.G 1) := by
    refine (Atlas.plot_tan_euclid A.local₁.thick).mpr ⟨?_, COn.cNear ?_, COn.cNear ?_⟩
    · rintro _ ⟨Z, hZ, rfl⟩
      exact A.mem ⟨(event_time 0 (Z 0)).ge, event_core.mpr (hZ.core le_rfl)⟩
    · intro z hz
      exact event_smooth.contDiffAt.comp z (contDiffAt_const.prodMk contDiffAt_id)
    · rintro _ ⟨Z, hZ, rfl⟩
      exact ((hZ.sol.good 0 self_mem_Ici).reg_velocity.of_le (by decide)).comp _
        (contDiffAt_const.prodMk contDiffAt_id)
  exact (A.iso.map.tan A.local₁.good A.reg₁.good).comp_plot hp
    (A.local₁.good.tan le_rfl) A.tan_good

theorem initial_put (f : Flight s 1 0) : (A.emitter f).initial = A.put (f.Z 0) := by
  change Atlas.TanPt.mk (A.P.place (f.x 0)) ((A.D (f.x 0)).mv (f.vel 0)) = _
  rw [Flight.x, Flight.vel, f.τ_zero]
  rfl

theorem initial_inj {m : ℝ} {f g : Flight s m 0}
    (he : (A.emitter f).initial = (A.emitter g).initial) : f.Z 0 = g.Z 0 := by
  have hx := A.inj (f.in_core f.zero_mem) (g.in_core g.zero_mem)
    (congrArg Atlas.TanPt.base he)
  have hv : (A.D (f.x 0)).mv (f.vel 0) = (A.D (g.x 0)).mv (g.vel 0) :=
    congrArg Atlas.TanPt.vec he
  rw [hx] at hv
  have hv' := Mat.mv_injective (A.det (g.in_core g.zero_mem)) hv
  have hf := f.state_eq f.zero_mem
  rw [hx, hv', g.state_eq g.zero_mem, f.τ_zero, g.τ_zero] at hf
  exact hf.symm

theorem ray : ∃ f : Flight s 0 0, f.Echo := by
  obtain ⟨_, _, h⟩ := A.ok.family (m := 0) le_rfl
  obtain ⟨Z, hZ, _⟩ := h.self_of_nhds
  exact ⟨⟨Z, A.ok, hZ.toStays⟩, _, hZ⟩

private theorem arc : ∃ f : ℝ → Flight s 1 0,
    let p := fun a => (A.emitter (f a)).initial
    (∀ a ∈ Icc (0 : ℝ) 1, (f a).Echo) ∧ S.tan.Plot 1 p (Icc 0 1) ∧ InjOn p (Icc 0 1) ∧
    ∀ a ∈ Icc (0 : ℝ) 1, S.tan.vel (Icc 0 1) p a 1 ≠ 0 := by
  obtain ⟨x, hx, hf⟩ := A.ok.family zero_le_one
  have hf' : ∀ᶠ a in 𝓝 1, ∃ f : Flight s 1 0, s.Emits 1 a f.Z ∧ f.Z 0 = x a :=
    hf.mono fun _ ⟨Z, hZ, he⟩ => ⟨⟨Z, A.ok, hZ.toStays⟩, hZ, he⟩
  have : Nonempty (Flight s 1 0) := ⟨hf'.self_of_nhds.choose⟩
  obtain ⟨U, hU, h⟩ := eventually_iff_exists_mem.mp
    (hf'.and (hx.eventually (by decide)))
  choose! f hf hf' using fun a ha => (h a ha).1
  have hsmooth : COn 1 x U := fun a ha => (h a ha).2
  let p a := (A.emitter (f a)).initial
  have hp : S.tan.Plot 1 p U := by
    have hm : MapsTo x U (staysSet s.G 1) := fun a ha => ⟨_, (f a).stays, hf' a ha⟩
    exact (A.put_plot.comp hsmooth.cNear hm).congr fun a ha =>
      (A.initial_put _).trans (congrArg A.put (hf' a ha))
  have hi : InjOn p U := fun _ ha _ hb he =>
    A.ok.amplitude_unique (hf _ ha) (hf _ hb) (A.initial_inj he)
  obtain ⟨g, hg, hgp⟩ := subarc A.tan_good hU hp hi
  exact ⟨f ∘ g, fun _ ha => ⟨_, hf _ (hg ha)⟩, hgp⟩

def fromEcho (e : Emitter S) : Prop := ∃ m, ∃ f : Flight s m 0, f.Echo ∧ A.emitter f = e

theorem echoes {f : Flight s 0 0} (hf : f.Echo) :
    ∃ es : Emitters S, es.ray = A.emitter f ∧ es.Good A.P A.base ∧
      (∀ e ∈ es.members, A.fromEcho e) ∧ s.pattern.record.Fits es := by
  obtain ⟨g, hg, hp, hi, hv⟩ := A.arc
  let es : Emitters S := ⟨A.emitter f, fun a => A.emitter (g a)⟩
  have hm : ∀ e ∈ es.members, A.fromEcho e := by
    rintro e (h | ⟨a, ha, rfl⟩)
    · exact ⟨_, f, hf, Eq.symm h⟩
    · exact ⟨_, _, hg a ha, rfl⟩
  refine ⟨es, rfl,
    ⟨A.emitter_good f hf, fun a ha => A.emitter_good _ (hg a ha), hp, hi, hv⟩, hm, ?_⟩
  intro e he
  obtain ⟨_, f, hf, rfl⟩ := hm _ he
  exact hf.fits (K := fun u => S.kretsch ((A.emitter f).x u)) (A.emitter_kretsch f)

end Anchor
end

/-!
## Arbitrary trajectories trapped at the tip

Given a future geodesic accumulating at the tip and a starting
point above the base (e.g. some sufficiently late point), the
entire tail is in the core. Converting to a flight gives

* future affine boundedness,
* lower bound on remaining length in the null case,
* initial tangent data (if starting on the base) represented by
  trapped phases on the initial slice. Hence the unit launches
  trapped at the tip are null for volume.
-/

section

open Set Filter Topology

namespace Anchor

open Ray hiding tick
open EarlySlab (core mem_core)

variable {S : ST} {s : Scene} (A : Anchor S s)

private theorem cofinal {x : ℝ → S} {I : Set ℝ} (h : A.P.ToTip x I)
    {u : ℝ} (hu : u ∈ I) (t : ℝ) :
    ∃ v ∈ I, u ≤ v ∧ ∃ τ ≥ t, A.P.Located (x v) τ := by
  have : Nonempty I := ⟨⟨u, hu⟩⟩
  obtain ⟨v, hv⟩ := ((eventually_ge_atTop (⟨u, hu⟩ : I)).and
    (eventually_map.mp (h t))).exists
  exact ⟨_, v.prop, hv⟩

/-- A future geodesic with some point above the base. -/
structure Trace (m : ℝ) where
  x : ℝ → S
  v : ℝ → X 4
  I : Set ℝ
  connected : I.OrdConnected
  geo : S.Geodesic x v I
  future : ∀ u ∈ I, S.Future (x u) (v u)
  nz : ∀ u ∈ I, v u ≠ 0
  tip : A.P.ToTip x I
  a : ℝ
  start : a ∈ I
  above : x a ∈ S.J A.base
  norm : (S.g (x a)).bil (v a) (v a) = -m

namespace Trace

variable {A} {m u b : ℝ} (q : A.Trace m)

theorem le (hu : u ∈ q.I) (hb : b ∈ q.I) (hub : u ≤ b) : S.Le (q.x u) (q.x b) :=
  (ST.Causal.of_tangent A.reg₁ q.connected q.geo.tangent q.future).le hub
    (q.connected.out hu hb)

def tail := q.I ∩ Ici q.a
theorem conn : q.tail.OrdConnected := q.connected.inter ordConnected_Ici
theorem first : q.a ∈ q.tail := ⟨q.start, self_mem_Ici⟩

def y (u : ℝ) := Classical.epsilon fun y => y ∈ core ∧ A.P.place y = q.x u
def t (u : ℝ) := q.y u 0
def vel (u : ℝ) := (A.D (q.y u)).inv.mv (q.v u)

theorem y_spec (hu : u ∈ q.tail) : q.y u ∈ core ∧ A.P.place (q.y u) = q.x u := by
  obtain ⟨b, hb, hub, τ, -, hl⟩ := A.cofinal q.tip hu.1 0
  obtain ⟨_, _, ht, x, hx, he⟩ := A.roots.down
    ((q.le q.start hu.1 hu.2).mem_J q.above) (q.le hu.1 hb hub) hl
  have h : ∃ y ∈ core, A.P.place y = q.x u := ⟨_, mem_core.mpr ⟨ht, hx⟩, he⟩
  exact Classical.epsilon_spec h

theorem core_y (hu : u ∈ q.tail) : q.y u ∈ core := (q.y_spec hu).1
theorem eq_y (hu : u ∈ q.tail) : A.P.place (q.y u) = q.x u := (q.y_spec hu).2
theorem y_eq (u : ℝ) : X.cons (q.t u) (X.tail (q.y u)) = q.y u := X.cons_tail _

theorem loc (hu : u ∈ q.tail) : A.P.Located (q.x u) (q.t u) := by
  refine ⟨(q.core_y hu).1, X.tail (q.y u), (q.core_y hu).2, ?_⟩
  rw [q.y_eq, q.eq_y hu]

theorem mono : MonotoneOn q.t q.tail := fun _ hu _ hb hub =>
  A.roots.mono (q.loc hu) (q.loc hb) (q.le hu.1 hb.1 hub)

theorem late (d : ℝ) : ∃ b ∈ q.tail, d ≤ q.t b := by
  obtain ⟨b, hb, hab, τ, hd, hl⟩ := A.cofinal q.tip q.start d
  exact ⟨b, ⟨hb, hab⟩, hd.trans (A.roots.mono hl (q.loc ⟨hb, hab⟩) (q.le hb hb le_rfl))⟩

theorem push (hu : u ∈ q.tail) : (A.D (q.y u)).mv (q.vel u) = q.v u :=
  A.inv (q.core_y hu) _

theorem geodesic : Coord.Geodesic s.G q.y q.vel q.tail :=
  A.pull (fun _ => q.core_y)
    ((q.geo.mono inter_subset_left).congr (fun _ h => (q.eq_y h).symm) (fun _ _ => rfl))

theorem temp (hu : u ∈ q.tail) : TemporalAt 2 s.G (q.y u) :=
  q.y_eq u ▸ A.ok.trap.temp (mem_Ici.mpr (q.core_y hu).1) (q.core_y hu).2

theorem pos (hu : u ∈ q.tail) : 0 < q.vel u 0 := by
  apply (q.temp hu).eventually_temporal.self_of_nhds.coord_pos
  · rw [← A.future (q.core_y hu), q.push hu, q.eq_y hu]
    exact q.future _ hu.1
  · intro h
    apply q.nz _ hu.1
    rw [← q.push hu, h, Mat.mv_zero]

theorem norm_vel :
    (s.G (q.y q.a)).bil (q.vel q.a) (q.vel q.a) = -m := by
  rw [← A.bil (q.core_y q.first), q.push q.first, q.eq_y q.first, q.norm]

theorem nonneg (q : A.Trace m) : 0 ≤ m :=
  neg_nonpos.mp (q.norm ▸ (q.future _ q.start).1)

def T := q.t q.a
def state (u : ℝ) := Ray.state s.G (q.y u) (q.vel u)
def Z (t : ℝ) := flow s.G (mass m) q.T t (q.state q.a)

theorem onto {t : ℝ} (ht : q.T ≤ t) : ∃ u ∈ q.tail, q.t u = t := by
  have hc : ContinuousOn q.t q.tail :=
    (continuous_apply 0).comp_continuousOn q.geodesic.continuousOn
  obtain ⟨b, hb, htb⟩ := q.late t
  exact q.conn.isPreconnected.intermediate_value q.first hb hc ⟨ht, htb⟩

theorem flow (hu : u ∈ q.tail) :
    Flows s.G (mass m) q.T (q.t u) (q.state q.a) ∧
    q.Z (q.t u) = q.state u ∧
    affine s.G (mass m) q.T (q.t u) (q.state q.a) = u - q.a :=
  let hs := q.conn.uIcc_subset q.first hu
  flow_of_geodesic (q.geodesic.mono hs) (fun _ hv => q.temp (hs hv))
    q.norm_vel (fun _ hv => q.pos (hs hv))

theorem start_state : q.Z q.T = q.state q.a := (q.flow q.first).2.1

theorem stays : Stays s.G m q.Z q.T := by
  refine ⟨q.nonneg, sol_flow.mono ?_, ?_⟩
  · intro t ht
    obtain ⟨u, hu, rfl⟩ := q.onto ht
    exact (q.flow hu).1
  · intro t ht
    obtain ⟨u, hu, rfl⟩ := q.onto ht
    rw [(q.flow hu).2.1]
    exact (q.core_y hu).2

def flight : Flight s m q.T := ⟨q.Z, A.ok, q.stays⟩

theorem clock (hu : u ∈ q.tail) : q.flight.r (q.t u) = u - q.a := by
  rw [Flight.r, flight]
  dsimp only
  rw [q.start_state]
  exact (q.flow hu).2.2

theorem bounded : BddAbove q.I := by
  refine ⟨q.flight.life + q.a, fun u hu => ?_⟩
  rcases le_total u q.a with h | h
  · exact h.trans (le_add_of_nonneg_left q.flight.life_pos.le)
  · rw [← sub_le_iff_le_add, ← q.clock ⟨hu, h⟩]
    exact (q.flight.lt (q.mono q.first ⟨hu, h⟩ h)).le

end Trace

theorem bounded {I : Set ℝ} {x : ℝ → S} {v : ℝ → X 4} (hi : I.OrdConnected)
    (hg : S.Geodesic x v I) (hf : ∀ u ∈ I, S.Future (x u) (v u)) (hn : ∀ u ∈ I, v u ≠ 0)
    (ht : A.P.ToTip x I) : BddAbove I := by
  rcases I.eq_empty_or_nonempty with rfl | ⟨_, hu⟩
  · exact bddAbove_empty
  obtain ⟨a, ha, -, _, -, hl⟩ := A.cofinal ht hu 0
  exact Trace.bounded (A := A)
    ⟨x, v, I, hi, hg, hf, hn, ht, a, ha, A.roots.above hl, (neg_neg _).symm⟩

/-- A flight realizing the terminal tail with the same affine normalization. -/
def Tail (x : ℝ → S) (b : ℝ) {T : ℝ} (f : Flight s 0 T) : Prop :=
  ∃ t, Tendsto t (𝓝[<] b) atTop ∧ ∀ᶠ u in 𝓝[<] b,
    x u = A.P.place (event (t u) (f.Z (t u))) ∧ b-u = f.life - f.r (t u)

theorem tail {a b : ℝ} {x : ℝ → S} {v : ℝ → X 4} (hab : a < b)
    (hg : S.Geodesic x v (Ioo a b)) (hf : ∀ u ∈ Ioo a b, S.Lightlike (x u) (v u))
    (ht : A.P.ToTip x (Ioo a b)) :
    ∃ T : ℝ, ∃ f : Flight s 0 T, A.Tail x b f := by
  obtain ⟨_, hv⟩ := nonempty_Ioo.mpr hab
  obtain ⟨d, hd, -, _, -, hl⟩ := A.cofinal ht hv 0
  let q : A.Trace 0 := ⟨x, v, _, ordConnected_Ioo, hg,
    fun _ hu => (hf _ hu).future, fun _ hu => (hf _ hu).ne,
    ht, d, hd, A.roots.above hl, (hf d hd).1.trans neg_zero.symm⟩
  have he : q.tail ∈ 𝓝[<] b :=
    inter_mem (Ioo_mem_nhdsLT hab) (mem_of_superset (Ico_mem_nhdsLT hd.2) Ico_subset_Ici_self)
  have hl : Tendsto q.t (𝓝[<] b) atTop := by
    refine tendsto_atTop.mpr fun T => ?_
    obtain ⟨u, hu, htu⟩ := q.late T
    filter_upwards [he, Ico_mem_nhdsLT hu.1.2] with v hv huv
    exact htu.trans (q.mono hu hv huv.1)
  refine ⟨_, q.flight, q.t, hl, ?_⟩
  have hend : q.flight.life = b - q.a :=
    tendsto_nhds_unique ((q.flight.tendsto.comp hl).congr'
      (eventually_of_mem he fun _ hu => q.clock hu)) (tendsto_nhdsWithin_of_tendsto_nhds
        (tendsto_id.sub_const _))
  filter_upwards [he] with u hu
  rw [hend, q.clock hu, sub_sub_sub_cancel_right]
  refine ⟨(q.eq_y hu).symm.trans (congrArg _ ?_), rfl⟩
  rw [show q.flight.Z (q.t u) = _ from (q.flow hu).2.1]
  exact (q.y_eq u).symm

theorem Tail.lower {A : Anchor S s} {x : ℝ → S} {b T : ℝ} {f : Flight s 0 T}
    (htail : A.Tail x b f) {r : ℝ} (hr : r*s.c < s.c)
    (hd : Decays (r*s.c) (fun t => freq (f.Z t))) :
    ∃ C > 0, ∀ d, ∀ᶠ u in 𝓝[<] b, ∃ τ ≥ d, A.P.Located (x u) τ ∧
      C * Real.exp (-(2-r) * (s.c*τ)) ≤ b-u := by
  obtain ⟨t, hl, he⟩ := htail
  obtain ⟨C, hC, hc⟩ := f.lower hr hd
  refine ⟨C, hC, fun d => ?_⟩
  filter_upwards [he, hl.eventually hc, hl.eventually (eventually_ge_atTop d),
    hl.eventually (eventually_ge_atTop T), hl.eventually (eventually_ge_atTop 0)]
    with u hu hc hd ht h0
  rw [hu.1, hu.2]
  refine ⟨_, hd, ⟨h0, _, f.stays.core ht, rfl⟩, ?_⟩
  rw [neg_mul, ← mul_assoc, sub_mul]
  exact hc

theorem Trace.launch {A} (q : Trace (s := s) (S := S) A 1) (h : q.x q.a ∈ A.base) :
    (⟨q.x q.a, q.v q.a⟩ : S.tan) ∈ A.put '' staysSet s.G 1 := by
  have hy := q.core_y q.first
  have ht : q.T = 0 := (A.embed.initial _ (A.mem hy)).mp ((q.eq_y q.first).symm ▸ h)
  refine ⟨q.state q.a, ⟨q.Z, ht ▸ q.stays, ht ▸ q.start_state⟩, ?_⟩
  have hx : event 0 (q.state q.a) = q.y q.a := ht ▸ q.y_eq q.a
  have hv : velocity s.G (mass 1) 0 (q.state q.a) = q.vel q.a := by
    rw [velocity, hx]
    exact vel_tail ((q.temp q.first).eventually_temporal.self_of_nhds)
      q.norm_vel (q.pos q.first).le
  rw [put, hx, hv, q.eq_y q.first, q.push q.first]

theorem nil : S.tan.Null 6 (A.P.tipLaunch A.base) := by
  apply (A.put_plot.null_image Subset.rfl (by norm_num) (A.ok.null 1)).mono
  rintro u ⟨⟨hp, hb, hf, hn⟩, h⟩
  have hx := ST.shoot_zero hp u.vec
  have hv := ST.shootVel_zero hp u.vec
  let q : A.Trace 1 := {
    x := _
    v := _
    I := _
    connected := ST.ordConnected_times
    geo := A.reg₂.geodesic_shoot u.base u.vec
    future := fun _ ht => A.reg₂.shoot_future ht hf.future
    nz := fun _ ht => A.reg₂.shoot_ne ht hf.ne
    tip := h
    a := 0
    start := ST.zero_mem_times.mpr hp
    above := hx.symm ▸ (show u.base ∈ S.J A.base from ⟨_, hb, ST.Le.refl hp⟩)
    norm := by rw [hx, hv, hn] }
  have hx : q.x q.a = _ := hx
  have hv : q.v q.a = _ := hv
  simpa only [hx, hv] using q.launch (by rwa [hx])

end Anchor
end

/-!
## A basin model and the associated seed

Bridge from the local hypotheses to seed conditions, in
particular passing from rescaled metrics (in the marked-ray
and frequency tests) to physical metrics.
-/

section

open Set Filter Topology

open Cyl
open Ray hiding tick

/-- Local basin data (before a particular launch). -/
structure Basin where
  m : Model
  p : Orbit
  M : ℕ
  J : ℕ
  κ : ℝ
  δ : ℝ
  model : LocalModel m p M J κ δ
  hJ : 100 ≤ J
  hκ : κ ∈ Ioo 0 0.001
  hδ : δ ∈ Ioo 0 κ

theorem core_tube : tube 0.45 ⊆ tube 1 := fun _ h =>
  tube_mem.mpr ((tube_mem.mp h).trans (by norm_num))

namespace Basin

variable (B : Basin)

def seed : Seed where
  g := B.m.phys .inner
  orb := B.p
  c := B.m.c
  L := B.m.L
  b := (B.κ - B.δ)*B.m.c

def time (n : ℕ) := tick B.m.L n

theorem cpos : 0 < B.m.c := B.model.scale.rate

theorem scale (n : ℕ) : GoodScale ⊤ (B.time n) B.m.c B.m.scl := by
  simpa only [time, tick, Int.cast_natCast] using B.model.scale.int_mul (n : ℤ)

private def conformal (x : X 4) := Real.exp (2 * B.m.scl .inner x)

private theorem conf_reg (x : X 4) (hx : x ∈ tube 1) :
    CAt 2 B.conformal x ∧ 0 < B.conformal x :=
  ⟨(contDiffAt_const.mul ((B.model.scale.of_le le_top).reg .inner x hx)).exp, Real.exp_pos _⟩

private theorem flow_eq :
    flow (B.m.phys .inner) 0 = flow (B.m.g .inner) 0 :=
  flow_conf_null (a := B.conformal) (fun _ => Real.exp_pos _) _

theorem dflow_eq : dflow (B.m.phys .inner) = dflow (B.m.g .inner) := by
  funext a b z
  rw [dflow, B.flow_eq]; rfl

theorem factor_eq : factor (B.m.phys .inner) = factor (B.m.g .inner) := by
  funext a b z
  rw [factor, B.flow_eq]; rfl

theorem segment {a b : ℝ} {z : State} (hs : Segment (B.m.phys .inner) a b z (tube 0.45)) :
    Segment (B.m.g .inner) a b z (tube 1) := by
  apply (segment_conf B.conf_reg).mp
  exact ⟨hs.flows, fun _ ht => core_tube (hs.stays _ ht)⟩

private theorem repels : Repels (B.m.phys .inner) B.m.L B.m.c B.p := by
  have h := B.model.marked
  refine ⟨⟨?_, h.shift⟩, h.clearance, ?_, ?_⟩
  · refine (sol_conf (G := B.m.g .inner) (a := B.conformal)
      (fun t _ => B.conf_reg _ (tube_mem.mpr
        ((h.clearance t).2.le.trans (by norm_num))))).mpr ?_
    rw [mul_zero]
    exact h.sol
  · rw [B.dflow_eq]; exact h.backward
  · rw [B.dflow_eq]; exact h.forward

private theorem rates : Freq (B.m.phys .inner) (tube 0.45) (-B.m.c) (-B.seed.b) := by
  obtain ⟨l, hl, u, hu, C, h⟩ := B.model.inner
  refine ⟨l, lt_trans ?_ hl, u, lt_of_lt_of_le hu ?_, C, fun a b z hab hs => ?_⟩
  · rw [neg_mul, neg_lt_neg_iff]
    exact mul_lt_of_lt_one_left B.cpos (by linarith only [B.hκ.2])
  · rw [neg_mul, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_right (le_max_left ..) B.cpos.le
  · rw [B.factor_eq]
    exact h _ _ _ hab (B.segment hs)

theorem good : Cyl.Good 3 B.m.phys := by
  have hJ := B.hJ
  exact (B.model.good.of_le (by exact_mod_cast (show 3 ≤ B.J by omega))).phys
    (B.model.scale.of_le le_top)

theorem ok : B.seed.OK where
  hL := B.model.pos
  hb := mul_pos (sub_pos.mpr B.hδ.2) B.cpos
  bk := (lt_div_iff₀ B.cpos).mp ((le_max_left ..).trans_lt B.model.rate.1)
  kc := by
    change B.p.κ < B.m.c / 100
    have h : B.p.κ / B.m.c < 1/100 :=
      (B.model.rate.2.trans_le (min_le_right ..)).trans (by linarith only [B.hκ.2])
    linarith only [(div_lt_iff₀ B.cpos).mp h]
  model := by
    constructor
    · intro _ _ _ hx
      exact (B.good.of_le (by decide)).good .inner _ (core_tube (tube_mem_cons.mpr hx))
    · intro t x _ hx
      have e : rad (X.cons t x) = 0.45 := (rad_cons ..).trans hx
      exact B.good.both _ (core_tube (tube_mem.mpr e.le)) e.ge
  reg x hx := (B.good.good .inner x (core_tube hx)).smooth
  echo n := by
    funext x
    change (w B.m.c (B.time n) ^ 2)⁻¹ •
      Cyl.phys B.m.scl B.m.g .inner (echo .inner (B.time n) x) = _
    rw [(B.scale n).phys_echo ((B.model.periodic .inner).nat_mul n)]
    have e : w B.m.c (B.time n) ^ 2 = Real.exp (-2*B.m.c*B.time n) := by
      rw [w, sq, ← Real.exp_add]
      congr 1
      ring
    rw [e, inv_smul_smul₀ (Real.exp_ne_zero _)]
    rfl
  rates := B.rates
  rep := B.repels
  high := B.model.tests.pos
  low := B.model.tests.neg

theorem exponent : B.seed.pattern.record.ν = 4/(2-B.p.κ/B.m.c) := by
  rw [← mul_div_mul_right 4 _ B.cpos.ne', sub_mul, div_mul_cancel₀ _ B.cpos.ne']
  rfl

end Basin
end

/-!
## A realized basin anchors a scene

Use the tracking rate to obtain C³ convergence with rate on
windows, compactifying the window index at infinity.
-/

section

open Set Filter Topology

open Cyl

/-- One realization in such a basin. -/
structure Run (B : Basin) (S : ST) where
  l : Launch
  Λ : ℝ
  ε : ℝ
  tracks : Tracks B.m l B.M B.J Λ ε
  α : ℝ
  pos : 0 < α
  reg : S.Regular 40
  P : CollapsePatch S
  base : Set S
  launched : P.early = EarlySlab.ofLaunch l α
  regular : P.early.Regular
  embed : P.Embedded base
  roots : P.Rooted base

namespace Run

variable {B : Basin} {S : ST} (r : Run B S)

def σ := r.tracks.converges.decay.choose

def η := min (r.σ / 2) (B.m.c / 2)

def d := Real.exp (2*r.l.D)
theorem d_pos : 0 < r.d := Real.exp_pos _

theorem hσ : 0 < r.σ := r.tracks.converges.decay.choose_spec.1
theorem hη : 0 < r.η := lt_min (half_pos r.hσ) (half_pos B.cpos)

def scene : Scene where
  toSeed := B.seed
  G := r.P.early.g
  C := r.α * Real.exp r.l.D
  η := r.η

/-- Rescaled metric difference on an echo window, with rate factored out. -/
def delta (s : Side) (n : ℕ∞) : GField := match n with
  | ⊤ => 0
  | (j : ℕ) => fun x =>
    (w r.η (B.time j))⁻¹ • (err B.m r.l s (echo s (B.time j) x))

private theorem err_reg (s : Side) {x : X 4} (hx : x ∈ slab (early s)) :
    CAt 3 (err B.m r.l s) x := by
  have hJ := B.hJ
  apply (r.tracks.good.of_le (show 3 ≤ ((B.J - 3 : ℕ) : ℕ∞) by
    exact_mod_cast (show 3 ≤ B.J - 3 by omega))).good s x hx |>.smooth.sub
  exact contDiffAt_const.smul ((B.model.good.of_le (by
    exact_mod_cast (show 3 ≤ B.J by omega))).good s x hx.1).smooth

private theorem ready (s : Side) (x : X 4) {h R : ℝ}
    (hh : R+1 ≤ h) (hx : |x 0| < R) :
    let t := echo s h x 0
    Icc t (t+1) ⊆ early s ∧ h-R ≤ |t| := by
  rw [abs_lt] at hx
  rw [echo_time]
  cases s <;> simp only [Side.sign, early]
  · refine ⟨fun y hy => mem_Ici.mpr ?_, le_trans ?_ (le_abs_self _)⟩
    · linarith only [hy.1, hh, hx.1]
    · linarith only [hx.1]
  · refine ⟨fun y hy => mem_Iic.mpr ?_, le_trans ?_ (neg_le_abs _)⟩
    · linarith only [hy.2, hh, hx.2]
    · linarith only [hx.2]

private theorem translate {x : X 4} {s : Side} {h : ℝ} {f : GField}
    (hf : CAt 3 f (echo s h x)) (j : ℕ) :
    CAt 3 (fun z => f (echo s h z)) x ∧
    iteratedFDeriv ℝ j (fun z => f (echo s h z)) x = iteratedFDeriv ℝ j f (echo s h x) := by
  simp only [echo_eq] at hf ⊢
  rw [iteratedFDeriv_comp_add_right]
  exact ⟨hf.comp x (contDiffAt_id.add contDiffAt_const), rfl⟩

/-- Vanishing on time-bounded windows, through 3 derivatives.
By tracking at rate σ > η, shifting in time on each side. -/
private theorem delta_decay (s : Side) (R : ℝ) (j : ℕ) (hj : j ≤ 3) (a : ℝ) (ha : 0 < a) :
    ∀ᶠ n in 𝓝 (⊤ : ℕ∞), ∀ x ∈ tube 1, |x 0| < R →
      CAt 3 (r.delta s n) x ∧ ‖iteratedFDeriv ℝ j (r.delta s n) x‖ < a := by
  obtain ⟨C, hC⟩ := r.tracks.converges.decay.choose_spec.2
  have hv : r.η < r.σ := (min_le_left ..).trans_lt (half_lt_self r.hσ)
  let D := FiniteDifference.factor (X 4) ^ j
  have ht : Tendsto (fun h => D * (|C| * (w (r.σ-r.η) h * w r.σ (-R)))) atTop (𝓝 0) := by
    simpa only [zero_mul, mul_zero] using
      (((tendsto_w (sub_pos.mpr hv)).mul_const (w r.σ (-R))).const_mul |C|).const_mul D
  apply eventually_enat
  swap
  · intro x _ _
    rw [show r.delta s ⊤ = 0 from rfl, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
    exact ⟨contDiffAt_const, ha⟩
  have ht' : Tendsto B.time atTop atTop := tendsto_tick B.model.pos
  filter_upwards [ht'.eventually (eventually_ge_atTop (R+1)),
    ht'.eventually (ht.eventually (gt_mem_nhds ha))] with n hn ha' x hx hx'
  obtain ⟨hi, hl⟩ := ready s x hn hx'
  set y := echo s (B.time n) x
  have hy0 : y 0 ∈ Icc (y 0) (y 0+1) := left_mem_Icc.mpr (le_add_of_nonneg_right zero_le_one)
  have hy : y ∈ tube 1 := echo_tube.mpr hx
  have hd := r.err_reg s (x := y) ⟨hy, hi hy0⟩
  have hj' : (j : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hj
  obtain ⟨he, hi'⟩ := translate hd j
  rw [show r.delta s n = fun z =>
    (w r.η (B.time n))⁻¹ • err B.m r.l s (echo s (B.time n) z) from rfl]
  refine ⟨contDiffAt_const.fun_smul he, lt_of_le_of_lt ?_ ha'⟩
  rw [iteratedFDeriv_const_smul_apply' (hf := he.of_le hj'), hi', norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (w_pos ..).le)]
  have hb : ‖iteratedFDeriv ℝ j (err B.m r.l s) y‖ ≤
      D * (|C| * Real.exp (-r.σ * (B.time n - R))) := by
    apply FiniteDifference.iter_bound (hd.of_le hj') (by positivity)
    intro v hv
    apply ((hC s _ hi).partials y ⟨hy, hy0⟩ v (by have := B.hJ; omega)).trans
    exact mul_le_mul (le_abs_self _) (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left hl (neg_nonpos.mpr r.hσ.le))) (by positivity) (abs_nonneg _)
  rw [w_sub, div_mul_eq_mul_div, ← w_time_add, ← mul_div_assoc, ← mul_div_assoc,
    inv_mul_le_iff₀ (w_pos ..), mul_div_cancel₀ _ (w_ne _ _)]
  rw [neg_mul] at hb
  exact hb

private theorem delta_joint (s : Side) {x : X 4} (hx : rad x < 1) :
    Joint 3 (r.delta s) ⊤ x := by
  obtain ⟨R, hR⟩ := exists_gt |x 0|
  let U := {z : X 4 | rad z < 1 ∧ |z 0| < R}
  have ho : IsOpen U := (isOpen_lt continuous_rad continuous_const).inter
    (isOpen_lt (continuous_apply _).abs continuous_const)
  intro j hj
  have hj' : j ≤ 3 := by exact_mod_cast hj
  filter_upwards [continuous_fst.continuousAt.eventually
    (r.delta_decay s R j hj' 1 zero_lt_one),
    continuous_snd.continuousAt (ho.mem_nhds (show x ∈ U from ⟨hx, hR⟩))] with ⟨n, y⟩ hn hy
  change y ∈ U at hy
  have hd := (hn y hy.1.le hy.2).1
  have hj'' : (j : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hj'
  refine ⟨hd.of_le hj'', ?_⟩
  by_cases he : n = ⊤
  · subst n
    unfold ContinuousAt
    simp only [show r.delta s ⊤ = 0 from rfl, iteratedFDeriv_zero, Pi.zero_apply]
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [continuous_fst.continuousAt.eventually
      (r.delta_decay s R j hj' ε hε), continuous_snd.continuousAt (ho.mem_nhds hy)] with z hz hz'
    rw [dist_zero_right]
    exact (hz z.2 hz'.1.le hz'.2).2
  · refine (((hd.continuousAt_iteratedFDeriv hj'').tendsto).comp
      (continuous_snd.continuousAt (x := (n, y)))).congr' ?_
    have hev : ∀ᶠ k in 𝓝 n, k = n := by rw [ENat.nhds_eq_pure he]; exact rfl
    filter_upwards [continuous_fst.continuousAt.eventually hev] with z hz
    rw [hz]; rfl

private theorem delta_cv (s : Side) {x : X 4} {z : ℋ (X 4)} {n : ℋ ℕ}
    (hn : Follows n atTop) (hz : Cv z x) (hm : Ev (z ∈ tube 1)) :
    Cv (r.delta s n z) 0 := by
  obtain ⟨R, hR⟩ := exists_gt |x 0|
  have hr : Ev (|z 0| < R) := hz ((isOpen_lt (continuous_apply _).abs continuous_const).mem_nhds hR)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  change Ev (dist (r.delta s n z) 0 < ε)
  evt [hm, hr, (cv_enat hn).ev (r.delta_decay s R 0 (by decide) ε hε)] with hm hr hd
  simpa using (hd z hm hr).2

/-- Pair in the normalization which matches the model in rescaled variables.
Used both for building the scene and in transferring the causal tests. -/
def proxy : Pair := fun s x => r.d⁻¹ • r.l.g s x

theorem pair (s : Side) (x : X 4) :
    r.P.early.pair s x =
      (r.scene.C ^ 2 * Real.exp (2 * B.m.scl s x)) • r.proxy s x := by
  rw [r.launched]
  change r.α ^ 2 • Real.exp (2 * r.l.scl s x) • r.l.g s x =
    ((r.α * Real.exp r.l.D) ^ 2 * _) • r.d⁻¹ • _
  rw [r.tracks.converges.scale, mul_pow,
    show Real.exp r.l.D ^ 2 = r.d by rw [d, two_mul, Real.exp_add, sq],
    mul_assoc, mul_comm r.d, mul_smul, mul_smul, smul_inv_smul₀ r.d_pos.ne']

theorem Cpos : 0 < r.scene.C := mul_pos r.pos (Real.exp_pos _)

theorem proxy_echo (s : Side) (n : ℕ) (x : X 4) :
    r.proxy s (echo s (B.time n) x) = B.m.g s x +
      w r.η (B.time n) • r.d⁻¹ • r.delta s n x := by
  set y := echo s (B.time n) x
  have e : B.m.g s y = B.m.g s x := ((B.model.periodic s).nat_mul n).echo s x
  change r.d⁻¹ • r.l.g s y = _ + _ • _ • (w r.η (B.time n))⁻¹ •
    (r.l.g s y - r.d • B.m.g s y)
  rw [smul_comm _ r.d⁻¹, smul_inv_smul₀ (w_ne _ _), smul_sub,
    inv_smul_smul₀ r.d_pos.ne', e, add_sub_cancel]

theorem cmp (s : Side) {n : ℋ ℕ} (hn : Follows n atTop) {y : ℋ (X 4)} {x : X 4}
    (hy : Cv (echo s (-(B.time n)) y) x) (hm : Ev (y ∈ tube 1)) :
    Cv (r.proxy s y) (B.m.g s x) := by
  have hm' : Ev (echo s (-(B.time n)) y ∈ tube 1) := hm.mono (echo_tube.mpr ·)
  have hx : x ∈ tube 1 := (tube_closed _).mem_of_tendsto hy hm'
  have hd := (r.delta_cv s hn hy hm').const_smul r.d⁻¹
  have ht := tick_follows B.model.pos hn
  have hw : Cv (w r.η (B.time n)) 0 := cv_w_zero ht r.hη
  have hc := (hy.post (B.model.good.good s _ hx).smooth.continuousAt).add (hw.smul hd)
  simpa only [← r.proxy_echo, ← echo_add, add_neg_cancel, echo_zero, zero_smul, add_zero] using hc

theorem local_eq {x : X 4} (hx : rad x ≤ 0.75) :
    r.scene.G x = r.P.early.pair .inner x := ite_eq_left hx

private theorem view (n : ℕ) {x : X 4} (hx : rad x ≤ 0.75) :
    r.scene.view n x =
      Real.exp (2 * B.m.scl .inner x) • r.proxy .inner (echo .inner (B.time n) x) := by
  change ((r.scene.C * w B.m.c (B.time n)) ^ 2)⁻¹ •
    r.scene.G (echo .inner (B.time n) x) = _
  have hx' := le_of_eq_of_le (rad_echo .inner (B.time n) x) hx
  have e : Real.exp (2 * B.m.scl .inner (echo .inner (B.time n) x)) =
      w B.m.c (B.time n) ^ 2 * Real.exp (2 * B.m.scl .inner x) := by
    rw [(B.scale n).shift, w, sq, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  rw [r.local_eq hx', r.pair, e, ← mul_assoc, ← mul_pow, mul_smul,
    inv_smul_smul₀ (pow_ne_zero _ (mul_pos r.Cpos (w_pos ..)).ne')]

private theorem error (n : ℕ∞) {x : X 4} (hx : rad x ≤ 0.75) :
    r.scene.error n x = Real.exp (2 * B.m.scl .inner x) •
      r.d⁻¹ • r.delta .inner n x := by
  cases n with
  | top => change 0 = _ • _ • (0 : Mat 4); rw [smul_zero, smul_zero]
  | coe n =>
    change (w r.η (B.time n))⁻¹ •
      (r.scene.view n x - Real.exp (2 * B.m.scl .inner x) • B.m.g .inner x) = _
    rw [r.view n hx, proxy_echo, smul_add, add_sub_cancel_left, smul_comm _ (Real.exp _),
      inv_smul_smul₀ (w_ne _ _)]

private theorem tracked {x : X 4} (hx : x ∈ tube 0.45) : Joint 3 r.scene.error ⊤ x := by
  have hl : rad x < 0.75 := (tube_mem.mp hx).trans_lt (by norm_num)
  have hf : CAt 3 (fun x => Real.exp (2 * B.m.scl .inner x)) x :=
    (contDiffAt_const.mul ((B.model.scale.of_le le_top).reg .inner _ (core_tube hx))).exp
  have hd := r.delta_joint .inner (hl.trans (by norm_num))
  refine ((joint_id.post hf).smul (joint_const.smul (f := fun _ _ => r.d⁻¹) hd)).congr ?_
  filter_upwards [continuous_snd.continuousAt.eventually
    (continuous_rad.continuousAt.eventually (gt_mem_nhds hl))]
    with z hz using r.error z.1 hz.le

private theorem trap : Trap r.scene.G (Ici 0) where
  temp {t x} ht hx := by
    have hx' := (tube_mem_cons (t := t)).mpr hx
    refine ((r.regular.good.good .inner _ ⟨core_tube hx', ht⟩).of_le (by decide)).congr ?_
    have hl : rad (X.cons t x) < 0.75 := (tube_mem.mp hx').trans_lt (by norm_num)
    exact (continuous_rad.continuousAt.eventually (gt_mem_nhds hl)).mono
      fun _ hy => r.local_eq hy.le
  sw {t x} ht hx := by
    have he := (rad_cons t x).trans hx
    rw [SwitchTime, r.local_eq (he.le.trans (by norm_num))]
    exact r.regular.good.both _ ⟨core_tube he.le, ht⟩ he.ge

theorem ok : r.scene.OK where
  toOK := B.ok
  hC := r.Cpos
  hη := r.hη
  ηc := (min_le_right ..).trans_lt (half_lt_self B.cpos)
  trap := r.trap
  tracked _ := r.tracked

def anchor : Anchor S r.scene where
  P := r.P
  base := r.base
  ok := r.ok
  reg := r.reg
  early := r.regular
  embed := r.embed
  roots := r.roots
  eqn := rfl

end Run
end

/-!
## Repeated curvature and visibility tests

Transport the model tests to late windows. This concludes the
analysis of the singular emitters needed for Part I.
-/

open Set Filter Topology

open Cyl
open EarlySlab (core mem_core)

variable {S : ST} {B : Basin}

namespace Run

variable (r : Run B S)

def K (x : X 4) := S.kretsch (r.P.place x)

theorem K_eq {x : X 4} (hx : x ∈ core) : r.K x = kretsch r.scene.G x := r.anchor.kretsch_eq hx

/-- Kretschmann scaling, for the early slab metric. -/
theorem cv_k {n : ℋ ℕ} (hn : Follows n atTop) {x : X 4} (hx : x ∈ tube 0.45)
    {y : ℋ (X 4)} (hy : Cv y x) :
    Cv (w (4*B.m.c) (B.time n) * kretsch r.scene.G (echo .inner (B.time n) y))
      ((r.scene.C^4)⁻¹ * kretsch (B.m.phys .inner) x) :=
  (r.ok.near_kretsch hn hx (Near.same hy)).left

private theorem K_cont : ContinuousOn r.K core :=
  r.anchor.reg₂.continuousOn_kretsch.comp
    (r.anchor.iso.map.cont.mono (fun _ => r.anchor.mem))
    (fun _ hx => r.anchor.iso.map.maps (r.anchor.mem hx))

private theorem cv_cons {x : ℋ (X 3)} {x₀ : X 3} {t : ℋ ℝ} {t₀ : ℝ}
    (ht : Cv t t₀) (hx : Cv x x₀) : Cv (X.cons t x) (X.cons t₀ x₀) :=
  Cv.post (ht.prodMk_nhds hx) (X.consEquiv 3).toContinuousLinearEquiv.continuous.continuousAt

private theorem echo_cons (h t : ℝ) (x : X 3) :
    echo .inner h (X.cons t x) = X.cons (h+t) x := by
  rw [echo, ← X.cons_add, add_zero, add_comm t]

private theorem bounded_K {t : ℋ ℝ} {x : ℋ (X 3)}
    (ht : Ev (0 ≤ t)) (hx : Ev (x ∈ ball 0.45)) :
    ∃ a, Cv (w (4*B.m.c) t * r.K (X.cons t x)) a := by
  obtain ⟨x₀, hx₀, hc⟩ := exists_cv_mem (ball_compact _) hx
  have hm : Ev (X.cons t x ∈ core) := (ht.and hx).mono (mem_core.mpr ·)
  by_cases hl : Follows t atTop
  · obtain ⟨n, u, z, hn, hu, rfl⟩ := tick_split B.model.pos hl
    have hk := r.cv_k hn (tube_mem_cons.mpr hx₀) (cv_cons hu hc)
    refine ⟨_, Cv.congr_ev ((cv_w (4*B.m.c) hu).mul hk) ?_⟩
    evt [hm]
    rw [echo_cons, r.K_eq hm, w_time_add, mul_left_comm, mul_assoc]
    rfl
  · obtain ⟨b, hb⟩ := not_forall.mp (mt tendsto_atTop.mpr hl)
    have hu : Ev (t ∈ Icc 0 b) := by
      have hb' : Ev (¬b ≤ t) := Ev.not_iff.mpr hb
      evt [ht, hb']
      exact ⟨ht, (lt_of_not_ge hb').le⟩
    obtain ⟨z, hz, hu⟩ := exists_cv_mem isCompact_Icc hu
    have hk := (r.K_cont _ (mem_core.mpr ⟨hz.1, hx₀⟩)).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨cv_cons hu hc, hm⟩)
    exact ⟨_, (cv_w _ hu).mul hk⟩

theorem upper :
    ∃ C > 0, ∀ p τ, r.P.Located p τ →
      1 + |S.kretsch p| ≤ C * Real.exp (4 * (B.m.c * τ)) := by
  have hu : ∀ᶠ C in atTop, ∀ t : ℝ, 0 ≤ t → ∀ x ∈ ball 0.45,
      |w (4*B.m.c) t * r.K (X.cons t x)| ≤ C := by
    apply eventually_of_follows
    intro C hc
    rw [Ev.forall_iff]; intro t
    rw [Ev.imp_iff]; intro ht
    rw [Ev.forall_iff]; intro x
    rw [Ev.imp_iff]; intro hx
    obtain ⟨a, ha⟩ := r.bounded_K ht hx
    obtain ⟨b, hb⟩ := exists_gt |a|
    evt [Cv.ev ha.abs (gt_mem_nhds hb), hc.ev (eventually_ge_atTop b)] with h hC
    exact h.le.trans hC
  obtain ⟨C, hu, hC⟩ := (hu.and (eventually_gt_atTop 0)).exists
  refine ⟨1+C, by positivity, ?_⟩
  rintro _ t ⟨ht, x, hx, rfl⟩
  rw [add_mul, one_mul]
  refine add_le_add (Real.one_le_exp ?_) ?_
  · have := B.cpos; positivity
  have h := hu t ht x hx
  rwa [abs_mul, abs_of_pos (w_pos ..), w, mul_assoc, Real.exp_neg,
    inv_mul_le_iff₀ (Real.exp_pos _), mul_comm _ C] at h

section Transfer

variable {x y : X 4}

private theorem ch_pair {s : Side} (h : Ch (r.proxy s) x y) :
    Ch (r.P.early.pair s) x y := by
  have step {x y} (h : Step (r.proxy s) x y) : Step (r.P.early.pair s) x y := by
    refine ⟨h.start, h.stop, fun t ht => ?_⟩
    rw [r.pair, timelike_smul (mul_pos (pow_pos r.Cpos _) (Real.exp_pos _))]
    exact h.time t ht
  induction h with
  | single h => exact .single (step h)
  | tail _ h ih => exact .tail ih (step h)

private theorem send_pair (h : Send r.proxy x y) : Send r.P.early.pair x y := by
  obtain ⟨z, h⟩ := h
  exact ⟨z, h.via, h.first.imp_left r.ch_pair, r.ch_pair h.second⟩

private def rim (h : Horizon) (t : ℝ) (θ : X 3) :=
  X.cons t (horPos h t θ)

private theorem rim_surj {k : ℕ∞} {s : Side} {g : GField} {I : Set ℝ} {h : Horizon}
    (hh : IsHorizon k s g I h) {t : ℝ} (ht : t ∈ I) (hy : y 0 = t) (hg : gap h y = 0) :
    ∃ θ ∈ shell 3, rim h t θ = y := by
  subst t
  have hr := hh.rad_mem ht hg
  refine ⟨_, ang_mem (rad_pos.mp (lt_trans (by norm_num) hr.1)), ?_⟩
  rw [rim, hh.pos_ang, hh.pos_eq ht hg, X.cons_tail]

variable {n : ℋ ℕ} (hn : Follows n atTop)

include hn

private theorem late (t T : ℝ) : Ev (t - B.time n < T) :=
  (tick_follows B.model.pos hn).ev (eventually_gt_atTop (t-T))
    |>.mono (sub_lt_comm.mp ·)

private theorem rim_cv (t : ℝ) {θ : ℋ (X 3)} {θ₀ : X 3}
    (hθ : Ev (θ ∈ shell 3)) (hc : Cv θ θ₀) :
    Cv (echo .outer (-(B.time n)) (rim r.P.early.horizon (t-B.time n) θ))
      (rim B.m.H t θ₀) := by
  have hl : θ₀ ∈ shell 3 := hc.mem_closed (isClosed_shell _) hθ
  have hx := (cv_cons (cv_const (a := t)) hc).post
    (B.model.horizon.reg (X.cons t θ₀) (mem_univ _)
      (rad_pos.mpr (ne_zero_of_mem_shell hl))).continuousAt
  have hd : Cv (r.P.early.horizon (X.cons (t-B.time n) θ) - B.m.H (X.cons t θ)) 0 := by
    rw [r.launched]
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨T, hT⟩ := r.tracks.horConverges _ (half_pos hε)
    evt [hθ, late (B := B) hn t T] with hθ ht
    rw [dist_zero_right, Real.norm_eq_abs]
    have e : B.m.H (X.cons (t-B.time n) θ) = B.m.H (X.cons t θ) :=
      (B.model.horPeriodic.nat_mul n).neg.cons t θ
    rw [← e]
    exact (hT (X.cons (t-B.time n) θ) ht.le (mem_shell.mp hθ)).trans_lt (half_lt_self hε)
  have hh : Cv (r.P.early.horizon (X.cons (t-B.time n) θ)) (B.m.H (X.cons t θ₀)) := by
    simpa only [sub_add_cancel, zero_add] using hd.add hx
  refine Cv.congr_ev (cv_cons (cv_const (a := t))
    (hh.smul (hc.post (continuousAt_ang (ne_zero_of_mem_shell hl))))) ?_
  evt []
  rw [rim, echo, ← X.cons_add, neg_neg, sub_add_cancel, add_zero, horPos]

variable {z : ℋ (X 4)} (hc : Cv (echo .inner (-(B.time n)) z) x)
  (hm : Ev (z ∈ tube 1))
include hc

private theorem late_inner (T : ℝ) : Ev (T ≤ z 0) := by
  have h := hc.post (continuous_apply 0).continuousAt
  simp only [echo_time, Side.sign, neg_mul_neg, one_mul] at h
  obtain ⟨b, hb⟩ := exists_lt (x 0)
  evt [h.ev (lt_mem_nhds hb), late (B := B) hn T b] with h ht
  linarith only [h, ht]

include hm

private theorem message {t : ℝ} {θ : ℋ (X 3)} {θ₀ : X 3}
    (hθ : Ev (θ ∈ shell 3)) (hv : Cv θ θ₀)
    (hs : Send B.m.g x (rim B.m.H t θ₀)) :
    Ev (let y := cross .outer (rim r.P.early.horizon (t-B.time n) θ)
        y ∈ r.P.early.edge ∧ r.P.early.strip.Lt z y) := by
  let y : ℋ (X 4) := rim r.P.early.horizon (t-B.time n) θ
  have ht : Ev (y 0 < 0.46) := late (B := B) hn t _
  have hi : Ev (y 0 ∈ early .outer) := ht.mono (fun h => h.le.trans (by norm_num))
  have hg : Ev (gap r.P.early.horizon y = 0) := by
    evt [hi, hθ]
    exact r.regular.null.gap_pos_eq hi (ne_zero_of_mem_shell hθ)
  have hy : Ev (y ∈ tube 1) := by
    evt [hi, hg]
    exact (r.regular.null.rad_mem hi hg).2.le.trans (by norm_num)
  have hp : Ev (Send r.proxy z y) := hs.echo_stable hc (r.rim_cv hn t hθ hv)
    (hm.and hy) (fun s => r.cmp s hn)
  evt [ht, hg, hp, late_inner hn hc 2] with ht hg hp hz
  exact ⟨r.regular.edge_outer ht hg, r.regular.lt_of_send hz (r.send_pair hp) ht hg⟩

private theorem some :
    Ev (∃ y ∈ r.P.early.edge, r.P.early.strip.Lt z y) := by
  have hx := hc.mem_closed (tube_closed _) (hm.mono (echo_tube.mpr ·))
  obtain ⟨y, hg, hs⟩ := B.model.tests.some x hx
  obtain ⟨θ, hθ, he⟩ := rim_surj B.model.horizon (mem_univ (y 0)) rfl hg
  have h : Send B.m.g x (rim B.m.H (y 0) θ) := by rwa [he]
  refine (r.message hn hc hm (Ev.all hθ) cv_const h).mono ?_
  exact fun h => ⟨_, h⟩

private theorem cut {t : ℝ}
    (hs : ∀ y : X 4, y 0 = t → gap B.m.H y = 0 → Send B.m.g x y) :
    Ev (∀ p ∈ r.P.early.edge, EarlySlab.t p = t-B.time n → r.P.early.strip.Lt z p) := by
  have h : Ev (∀ θ ∈ shell 3, r.P.early.strip.Lt z
      (cross .outer (rim r.P.early.horizon (t-B.time n) θ))) := by
    rw [Ev.forall_iff]
    intro θ
    rw [Ev.imp_iff]
    intro hθ
    obtain ⟨a, ha, h⟩ := exists_cv_mem (isCompact_shell _) hθ
    have hs' : Send B.m.g x (rim B.m.H t a) :=
      hs _ rfl (B.model.horizon.gap_pos_eq (mem_univ _) (ne_zero_of_mem_shell ha))
    exact (r.message hn hc hm hθ h hs').mono (fun h => h.2)
  evt [h, late (B := B) hn t 0.49] with h ht
  intro p hp he
  obtain ⟨hg, hi⟩ := r.regular.edge_cross hp
  obtain ⟨θ, hθ, he⟩ := rim_surj r.regular.null ht.le he hg
  simpa only [he, hi] using h θ hθ

private theorem ch {p : ℋ (X 4)} (hc' : Cv (echo .inner (-(B.time n)) p) y)
    (hm' : Ev (p ∈ tube 1)) (h : Ch (B.m.g .inner) x y) :
    Ev (r.P.early.strip.Lt z p) := by
  have hp : Ev (Ch (r.proxy .inner) z p) :=
    h.echo_stable hc hc' (hm.and hm') (r.cmp _ hn)
  evt [hp, late_inner hn hc 2] with hp hz
  exact r.regular.lt_of_ch hz (r.ch_pair hp)

end Transfer

section Reach

variable {m u v : ℝ} (f : Flight r.scene m 0)

private theorem le_strip (hu : u ∈ f.span) (hv : v ∈ f.span) (huv : u ≤ v) :
    r.P.early.strip.Le (f.x u) (f.x v) := by
  have hc : r.P.early.pre.Causal f.x f.span := by
    refine ST.Causal.of_tangent r.anchor.local₁ ordConnected_Ico
      (r.anchor.zone_geo f).tangent ?_
    intro u hu
    change Future _ (EarlySlab.orient _) _
    rw [EarlySlab.orient_inner ((f.in_core hu).2.trans (by norm_num))]
    exact f.future hu
  exact (r.regular.pre_le_iff.mp (hc.le huv (ordConnected_Ico.out hu hv))).1

theorem reach (he : f.Echo) (hu : u ∈ f.span) (T : ℝ) :
    ∃ t < T, ∀ p ∈ r.P.early.edge, EarlySlab.t p = t → r.P.early.strip.Lt (f.x u) p := by
  obtain ⟨a, he⟩ := he
  let n : ℋ ℕ := Cur.n
  have hn : Follows n atTop := follows_n
  have ht := tick_follows B.model.pos hn
  let z : ℋ (X 4) := Ray.event (B.time n) (f.Z (B.time n))
  have hc : Cv (echo .inner (-(B.time n)) z) (B.p.x 0) := by
    refine (Scene.OK.near_event he hn (cv_const (a := 0))).left.congr_ev ?_
    evt []
    unfold z
    rw [add_zero, echo, event_add, neg_add_cancel]
    rfl
  have ht0 : Ev (0 ≤ B.time n) := ht.ev (eventually_ge_atTop 0)
  have hm : Ev (z ∈ tube 1) := by
    evt [ht0]
    exact core_tube (event_core.mpr (f.stays.core ht0))
  have hle : Ev (r.P.early.strip.Le (f.x u) z) := by
    evt [ht0, ht.ev (f.tendsto.eventually (lt_mem_nhds hu.2))] with ht0 h
    have hl := r.le_strip f hu (f.r_mem ht0) h.le
    simpa only [Flight.x, f.τ_r ht0] using hl
  obtain ⟨t, hs⟩ := B.model.tests.cut 0
  apply Ev.const_iff.mp
  evt [r.cut hn hc hm hs, late (B := B) hn t T, hle] with hk ht hle
  exact ⟨_, ht, fun p hp he => ST.Le.trans_lt hle
    (r.regular.strip_regular.of_le (by decide)) r.regular.strip_gated (hk p hp he)⟩

end Reach

section Peaks

private def fan (x : X 4) (s : ℝ) : Prop :=
  ∀ y : X 3, len y ≤ 0.45 →
    S.Le (r.P.place x) (r.P.place (X.cons s y)) ∧
    r.P.early.strip.Lt x (X.cons s y) ∧
    ∃ z ∈ r.P.early.edge, r.P.early.strip.Lt (X.cons s y) z

private theorem locate {x : X 4} (hx : x ∈ core) :
    r.P.Located (r.P.place x) (x 0) :=
  ⟨hx.1, X.tail x, hx.2, congrArg _ (X.cons_tail x)⟩

private theorem respects {x : X 4} {s : ℝ} (hs : 0 ≤ s) (h : r.fan x s) :
    x ∈ core ∧ x 0 ≤ s := by
  have h0 : len (0 : X 3) ≤ 0.45 := by simp; norm_num
  obtain ⟨hle, hlt, _⟩ := h _ h0
  have hy := mem_core.mpr ⟨hs, h0⟩
  have hx := r.regular.core_of_le
    (hlt.le (r.regular.strip_regular.of_le (by decide))) hy
  exact ⟨hx, r.roots.mono (r.locate hx) (r.locate hy) hle⟩

private theorem fans {x : X 4} (hx : x ∈ tube 1) {s : ℝ}
    (h : ∀ y ∈ tube 1, y 0 = s → Ch (B.m.g .inner) x y)
    {n : ℋ ℕ} (hn : Follows n atTop) :
    Ev (r.fan (echo .inner (B.time n) x) (B.time n + s)) := by
  unfold fan
  rw [Ev.forall_iff]; intro y
  rw [Ev.imp_iff]; intro hy
  obtain ⟨y₀, hy₀, hc⟩ := exists_cv_mem (ball_compact 0.45) hy
  have hc' : Cv (echo .inner (-(B.time n)) (X.cons (B.time n + s) y)) (X.cons s y₀) := by
    simpa only [echo_cons, neg_add_cancel_left] using cv_cons (cv_const (a := s)) hc
  have hm' : Ev (X.cons (B.time n + s) y ∈ tube 1) :=
    hy.mono (fun hy => core_tube (tube_mem_cons.mpr hy))
  have hsome := r.some hn hc' hm'
  have hlt : Ev (r.P.early.strip.Lt (echo .inner (B.time n) x) (X.cons (B.time n + s) y)) := by
    refine r.ch hn ?_ ?_ hc' hm' (h _ (core_tube (tube_mem_cons.mpr hy₀)) rfl)
    · simp only [← echo_add, neg_add_cancel, echo_zero]; exact cv_const
    · evt []; exact echo_tube.mpr hx
  have hs : Ev (0 ≤ B.time n + s) := (tick_follows B.model.pos hn).ev
    ((eventually_ge_atTop (-s)).mono fun _ => neg_le_iff_add_nonneg.mp)
  evt [hlt, hsome, hs, hy]
  have hle := hlt.le (r.regular.strip_regular.of_le (by decide))
  have hd := r.anchor.mem (mem_core.mpr ⟨hs, hy⟩)
  exact ⟨r.embed.le_of_strip r.reg r.regular hle hd, hlt, hsome⟩

private theorem place_bound {a d τ h c k : ℝ} (hc : 0 < c) (ha : 0 < a)
    (ht : τ ≤ h+d) (hk : a ≤ |w (4*c) h * k|) :
    a * w (4*c) d * Real.exp (4*(c*τ)) ≤ |k| := by
  rw [abs_mul, abs_of_pos (w_pos ..), w, Real.exp_neg, le_inv_mul_iff₀ (Real.exp_pos _)] at hk
  rw [w, mul_assoc, ← Real.exp_add]
  refine le_trans ?_ hk
  rw [mul_comm a]
  apply mul_le_mul_of_nonneg_right _ ha.le
  exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left ht hc.le])

private theorem peak :
    ∃ C > 0, ∀ T, ∀ᶠ τ in atTop,
      ∃ d ≥ T, 0 ≤ d ∧ ∃ p : X 3, len p ≤ 0.45 ∧
        C * Real.exp (4 * (B.m.c * τ)) ≤ |r.K (X.cons d p)| ∧
        ∃ t ∈ Icc d τ, r.fan (X.cons d p) t := by
  obtain ⟨x, s, hk, hx, h⟩ := B.model.tests.slice
  obtain ⟨a, ha, hak⟩ := exists_between
    (abs_pos.mpr (mul_ne_zero (inv_pos.mpr (pow_pos r.Cpos 4)).ne' hk))
  refine ⟨a * w (4*B.m.c) (s+B.m.L), mul_pos ha (w_pos ..), fun T => ?_⟩
  apply eventually_of_follows
  intro τ hτ
  have hl : Follows (τ - (s+B.m.L)) atTop := tendsto_atTop.2 fun b =>
    (hτ.eventually (eventually_ge_atTop _)).mono fun _ => le_sub_iff_add_le.mpr
  obtain ⟨n, t, _, _, hn, _, ht, he⟩ := tick_split_bdd B.model.pos hl
  have htime : Follows (B.time n) atTop := tick_follows B.model.pos hn
  let y : ℋ (X 4) := echo .inner (B.time n) x
  have hy : Ev (y ∈ core ∧ y 0 ≤ B.time n + s) := by
    evt [r.fans hx.le h hn, htime.ev (eventually_ge_atTop (-s))] with hf ht
    exact r.respects (neg_le_iff_add_nonneg.mp ht) hf
  have hx' : x ∈ tube 0.45 := by
    apply Ev.const_iff.mp
    evt [hy]
    exact echo_tube.mp hy.1.2
  have hk : Ev (a < |w (4*B.m.c) (B.time n) * kretsch r.scene.G y|) :=
    Cv.ev (r.cv_k hn hx' cv_const).abs (lt_mem_nhds hak)
  evt [hk, hy, ht, r.fans hx.le h hn, htime.ev (eventually_ge_atTop (T - x 0))]
    with hk hy ht hf hl
  refine ⟨y 0, ?_, hy.1.1, X.tail y, hy.1.2, ?_⟩
  · simp only [y, echo_time, Side.sign]
    linarith only [hl]
  rw [X.cons_tail, r.K_eq hy.1]
  have e : τ - (s+B.m.L) = B.time n + t := congrFun he inferInstance
  exact ⟨place_bound B.cpos ha (by linarith only [ht.2, e]) hk.le,
    _, ⟨hy.2, by linarith only [ht.1, e]⟩, hf⟩

end Peaks

/-- Singular emitters and further conclusions, given a choice of null
echo flight (available from `Anchor.ray`). -/
theorem generation {f : Flight r.scene 0 0} (he : f.Echo) :
    ∃ es : Emitters S, es.ray = r.anchor.emitter f ∧
      r.P.Echoes r.base es B.m.c (B.κ - B.δ) (B.p.κ / B.m.c) ∧ B.seed.pattern.record.Fits es := by
  obtain ⟨es, heq, hg, hm, hf⟩ := r.anchor.echoes he
  refine ⟨es, heq, ⟨hg, r.upper, r.peak, ?_, r.anchor.bounded, ?_, ?_, r.anchor.nil⟩, hf⟩
  · rintro _ _ ⟨e, he, u, hu, rfl, rfl⟩
    obtain ⟨_, f, he', rfl⟩ := hm _ he
    exact ⟨_, f.stays.core (f.τ_mem hu), rfl, r.reach f he' hu⟩
  · intro a b x v hab hg hf ht
    obtain ⟨_, f', h⟩ := r.anchor.tail hab hg hf ht
    exact h.lower r.ok.b_lt_c (r.ok.freq_upper f'.stays (r.ok.rate _))
  · rw [heq]
    have e (τ : ℝ) : -(2-B.p.κ/B.m.c) * (B.m.c*τ) = -((2*r.scene.c-r.scene.k)*τ) := by
      change _ = -((2*B.m.c-B.p.κ)*τ)
      rw [← mul_assoc, neg_mul, sub_mul, div_mul_cancel₀ _ B.cpos.ne', neg_mul]
    simp only [e]
    exact he.upper

end Run

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tip
