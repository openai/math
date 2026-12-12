import OAI.Geometry.Manifold.Collars.IncreasingDiffeomorphisms
import OAI.Geometry.Manifold.SurfaceOrientation

/-!
Radial reparametrizations align disjoint charts around the punctures of a sphere while prescribing
the coordinates of the boundary collars.
-/

namespace OAI.Geometry.Manifold.Surface.PunctureCharts

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Function Filter _root_.Topology Metric
open Gluing Cutting
open Surface RiemannSphere Holomorphic ChartExtension

open scoped _root_.Manifold ContDiff

/-- One center. `coord` used only inside the disk of radius cap. `radialProfile` used at depths
[0,1]. -/
structure PunctureChart where
  coord : ℂ → RiemannSphere
  radius : ℝ
  injective : InjOn coord (ball 0 radius)
  holomorphicAt : ∀ z, ‖z‖ < radius → IsLocalBiholomorphAt coord z
  radialProfile : ℝ → ℝ
  nonneg_zero : 0 ≤ radialProfile 0
  lt_radius_one : radialProfile 1 < radius
  smooth : ContDiff ℝ ∞ radialProfile
  deriv_pos : ∀ t, 0 < t → 0 < deriv radialProfile t

variable {ι : Type}

/-- A collection of leg charts. -/
structure DisjointCharts (ι : Type) where
  chart : ι → PunctureChart
  separate : ∀ {i j z w}, ‖z‖ < (chart i).radius → ‖w‖ < (chart j).radius →
    (chart i).coord z = (chart j).coord w → i = j

def orientedSphere : Collars.OrientedManifold 2 where
  toOpenManifold := smoothSphere
  orientation := Orientation.Surface.sphereOrientation
  hausdorff := inferInstanceAs (T2Space RiemannSphere)
  secondCountable := Orientation.Surface.orb_secondCountable

def DisjointCharts.surface (T : DisjointCharts ι) : Set RiemannSphere :=
  {x | ∀ i z, ‖z‖ ≤ (T.chart i).radialProfile 0 → (T.chart i).coord z ≠ x}

/-- A model of the disk complement. -/
structure SurfaceCharts (ι : Type) (M : Collars.OrientedManifold 2) extends DisjointCharts ι where
  embedding : Collars.OrientedEmbedding M orientedSphere
  exact_range : range embedding.f = toDisjointCharts.surface

private lemma strict {f : ℝ → ℝ} (s : Continuous f)
    (k : ∀ t, 0 < t → 0 < deriv f t) :
    StrictMonoOn f (Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici _) s.continuousOn <| by
    rw [interior_Ici]; exact fun t h => k t h

namespace PunctureChart
variable (S : PunctureChart)

lemma rise : StrictMonoOn S.radialProfile (Ici 0) :=
  strict S.smooth.continuous S.deriv_pos

lemma radialProfile_zero_lt_one : S.radialProfile 0 < S.radialProfile 1 :=
  S.rise self_mem_Ici (mem_Ici.mpr zero_le_one) zero_lt_one

lemma radialProfile_zero_lt_radius : S.radialProfile 0 < S.radius :=
  S.radialProfile_zero_lt_one.trans S.lt_radius_one

lemma radius_pos : 0 < S.radius := S.nonneg_zero.trans_lt S.radialProfile_zero_lt_radius

def polarCoord (θ : Circle) (r : ℝ) : RiemannSphere := S.coord (r • (θ : ℂ))

private lemma radial (θ : Circle) {r : ℝ} (hr : 0 ≤ r) :
    ‖r • (θ : ℂ)‖ = r := by simp [abs_of_nonneg hr]

lemma polarCoord_pos {r} (θ : Circle) (hr : r ∈ Ioo 0 S.radius) :
    Orientation.PreservesOrientationAt (Orientation.rightFirst Orientation.circleOrientation
        Orientation.realOrientation) Orientation.Surface.sphereOrientation (uncurry S.polarCoord)
      (θ, r) :=
  (Orientation.positiveAt_polar θ hr.1).comp (Orientation.Surface.positiveAt_of_holomorphicChart (S.holomorphicAt _ (by rw [radial _ hr.1.le]; exact hr.2)))

structure Scale (u : ℝ) where
  f : ℝ → ℝ
  agrees (d : ℝ) : d ∈ Icc (0 : ℝ) 1 → f (u*d) = S.radialProfile d
  cutoffRadius : ℝ
  inside : cutoffRadius < S.radius
  fixed : ∀ x, cutoffRadius ≤ x → f x = x
  smooth : ContDiff ℝ ∞ f
  deriv_pos : ∀ x, 0 < x → 0 < deriv f x

lemma make {u : ℝ} (hu : u ∈ Ioo 0 S.radius) :
    Nonempty (S.Scale u) := by
  obtain ⟨upos, uc⟩ := hu
  obtain ⟨w, lo, hi⟩ := exists_between (max_lt uc S.lt_radius_one)
  obtain ⟨l, k⟩ := max_lt_iff.mp lo
  let g := fun x => S.radialProfile (x/u)
  have gs : ContDiff ℝ ∞ g := S.smooth.comp (by fun_prop)
  have gv (x) (h : 0 < x) : 0 < deriv g x := by
    have a := ((S.smooth.differentiable (by decide)) (x/u)).hasDerivAt
    change 0 < deriv (S.radialProfile ∘ (fun x => x/u)) x
    rw [(a.comp x ((hasDerivAt_id' x).div_const u)).deriv]
    exact mul_pos (S.deriv_pos _ (by positivity)) (by positivity)
  obtain ⟨p, hp⟩ :=
    Collars.IncreasingDiffeo.extend_germ (Skein.FramedFamily.smoothAt_of_global gs.contMDiff u)
    (gv u upos)
  have low : p u < Collars.IncreasingDiffeo.refl w := by
    rw [← hp.eq_of_nhds]; simpa only [g, div_self upos.ne'] using! k
  obtain ⟨q, y, z, uy, zw, lq, rq⟩ := p.splice Collars.IncreasingDiffeo.refl l low
  let f (x) := if x ≤ u then g x else q x
  have cases (x) : f =ᶠ[𝓝 x] g ∨ f =ᶠ[𝓝 x] q.fn := by
    rcases lt_trichotomy x u with h|rfl|h
    · exact Or.inl ((eventually_lt_nhds h).mono fun t ht => ite_eq_left ht.le)
    · left
      filter_upwards [hp, eventually_lt_nhds uy] with t h ht
      unfold f
      split
      · rfl
      exact (lq _ ht.le).trans h.symm
    exact Or.inr ((eventually_gt_nhds h).mono fun t ht => ite_eq_right ht.not_ge)

  refine ⟨⟨f, fun d hd => ?_, w, hi, fun x hx => ?_, contDiff_iff_contDiffAt.mpr fun x => ?_,
    fun x hx => ?_⟩⟩
  · have : u*d ≤ u := by simpa using mul_le_mul_of_nonneg_left hd.2 upos.le
    rw [show f _ = _ from ite_eq_left this]
    unfold g; rw [mul_div_cancel_left₀ _ upos.ne']
  · exact (ite_eq_right (l.trans_le hx).not_ge).trans (rq _ (zw.le.trans hx))
  · rcases cases x with h|h
    · exact gs.contDiffAt.congr_of_eventuallyEq h
    exact q.smooth.contDiffAt.congr_of_eventuallyEq h
  · rcases cases x with h|h <;> rw [h.deriv_eq]
    · exact gv _ hx
    exact q.speed _

namespace Scale

variable {S} {u} (a : S.Scale u)

lemma rising : StrictMonoOn a.f (Ici 0) := strict a.smooth.continuous a.deriv_pos

lemma low : a.f 0 = S.radialProfile 0 := by simpa using a.agrees 0 (by constructor <;> norm_num)

lemma high : a.f S.radius = S.radius := a.fixed _ a.inside.le

lemma core {x} (hx : x ∈ Ioo 0 S.radius) : a.f x ∈ Ioo (S.radialProfile 0) S.radius :=
  ⟨a.low ▸ a.rising self_mem_Ici hx.1.le hx.1,
    (a.rising hx.1.le S.radius_pos.le hx.2).trans_eq a.high⟩

end Scale

end PunctureChart

namespace DisjointCharts
variable (T : DisjointCharts ι)

/-- Equality through two charts forces the very same slot and coordinates. -/
lemma injective {i j} {z w : ℂ}
    (hz : ‖z‖ < (T.chart i).radius) (hw : ‖w‖ < (T.chart j).radius)
    (e : (T.chart i).coord z = (T.chart j).coord w) : i = j ∧ z = w := by
  obtain rfl := T.separate hz hw e
  exact ⟨rfl, (T.chart i).injective (mem_ball_zero_iff.mpr hz) (mem_ball_zero_iff.mpr hw) e⟩

def center (i) := (T.chart i).coord 0

def punctured : Set RiemannSphere := (range T.center)ᶜ

def outsideDiscs (x : RiemannSphere) := ∀ i z, ‖z‖ < (T.chart i).radius → (T.chart i).coord z ≠ x

lemma fits (i) : ‖(0 : ℂ)‖ < (T.chart i).radius := by rw [norm_zero]; exact (T.chart i).radius_pos

lemma center_injective : Injective T.center :=
  fun i j => T.separate (T.fits i) (T.fits j)

lemma outsideDiscs_surface {x} (hx : T.outsideDiscs x) : x ∈ T.surface :=
  fun i z h => hx i z (h.trans_lt (T.chart i).radialProfile_zero_lt_radius)

lemma surface_subset_punctured : T.surface ⊆ T.punctured := by
  rintro _ h ⟨i, rfl⟩
  exact h i 0 (by rw [norm_zero]; exact (T.chart i).nonneg_zero) rfl

lemma outside_or_polar {x} (hx : x ∈ T.punctured) :
    T.outsideDiscs x ∨ ∃ i θ r, r ∈ Ioo 0 (T.chart i).radius ∧ (T.chart i).polarCoord θ r = x := by
  by_cases h : T.outsideDiscs x
  · exact Or.inl h
  right
  unfold outsideDiscs at h
  push Not at h
  obtain ⟨i, z, hz, rfl⟩ := h
  have nz : z ≠ 0 := by rintro rfl; exact hx ⟨i,rfl⟩
  let θ : Circle := ⟨‖z‖⁻¹ • z, by
    change _ ∈ sphere (0 : ℂ) 1; simp [nz]⟩
  exact ⟨i, θ,‖z‖, ⟨norm_pos_iff.mpr nz, hz⟩,
    congrArg _ (smul_inv_smul₀ (norm_ne_zero_iff.mpr nz) z)⟩

open PunctureChart

private lemma polarCoord_small {c r : ℝ} (θ : Circle) (h : r ∈ Ioo 0 c) :
    ‖r • (θ : ℂ)‖ < c := (radial _ h.1.le).trans_lt h.2

lemma polar_in_disc {i r} (θ : Circle) (hr : r ∈ Ioo 0 (T.chart i).radius) :
    ¬T.outsideDiscs ((T.chart i).polarCoord θ r) :=
  fun h => h i _ (polarCoord_small θ hr) rfl

lemma polarCoord_punctured {i r} (θ : Circle) (hr : r ∈ Ioo 0 (T.chart i).radius) :
    (T.chart i).polarCoord θ r ∈ T.punctured := by
  rintro ⟨j, e⟩
  have l := (T.injective (polarCoord_small θ hr) (T.fits j) e.symm).2
  exact hr.1.ne ((radial θ hr.1.le).symm.trans (by rw [l, norm_zero])).symm

lemma polarCoord_surface {i r} (θ : Circle) (hr : r ∈ Ioo 0 (T.chart i).radius) :
    (T.chart i).polarCoord θ r ∈ T.surface ↔ (T.chart i).radialProfile 0 < r := by
  constructor
  · intro h
    by_contra! k
    exact h i _ ((radial θ hr.1.le).le.trans k) rfl
  intro h j z hz e
  obtain ⟨rfl, rfl⟩ := T.injective
    (hz.trans_lt (T.chart j).radialProfile_zero_lt_radius) (polarCoord_small θ hr) e
  exact h.not_ge ((radial θ hr.1.le).ge.trans hz)

lemma polarCoord_inj {i j θ ψ r s} (hr : r ∈ Ioo 0 (T.chart i).radius)
    (hs : s ∈ Ioo 0 (T.chart j).radius)
    (e : (T.chart i).polarCoord θ r = (T.chart j).polarCoord ψ s) :
    i = j ∧ θ = ψ ∧ r = s := by
  obtain ⟨h, g⟩ := T.injective (polarCoord_small θ hr) (polarCoord_small ψ hs) e
  have l : r = s := by rw [← radial θ hr.1.le, g, radial ψ hs.1.le]
  subst s
  exact ⟨h, Subtype.ext (smul_right_injective _ hr.1.ne' g), rfl⟩

variable {u : ι → ℝ} (a : ∀ i, (T.chart i).Scale (u i))

structure Reparametrizes (f : RiemannSphere → RiemannSphere) : Prop where
  fixed_outside (x) : T.outsideDiscs x → f x = x
  depth (i) (θ) {r} : r ∈ Ioo 0 (T.chart i).radius →
    f ((T.chart i).polarCoord θ r) = (T.chart i).polarCoord θ ((a i).f r)

lemma exists_reparametrization : ∃ f, Reparametrizes T a f := by
  let I := {v : ι × Circle × ℝ // v.2.2 ∈ Ioo 0 (T.chart v.1).radius}
  let F : I → RiemannSphere := fun v => (T.chart v.val.1).polarCoord v.val.2.1 v.val.2.2
  let G : I → RiemannSphere :=
    fun v => (T.chart v.val.1).polarCoord v.val.2.1 ((a v.val.1).f v.val.2.2)
  have inj : Injective F := by
    rintro ⟨⟨i, θ, r⟩, h⟩ ⟨⟨j, ψ, s⟩, k⟩ e
    obtain ⟨h1, h2, h3⟩ := T.polarCoord_inj h k e
    exact Subtype.ext (Prod.ext h1 (Prod.ext h2 h3))
  refine ⟨extend F G id, ⟨fun x h => ?_, fun i θ r hr => ?_⟩⟩
  · have d : ¬ ∃ v, F v = x := by
      rintro ⟨⟨⟨i, θ, r⟩, hr⟩, rfl⟩; exact T.polar_in_disc θ hr h
    unfold extend; rw [dite_eq_right d]; rfl
  · exact inj.extend_apply G id ⟨(i, θ, r), hr⟩

lemma profile_mem {i r} (hr : r ∈ Ioo 0 (T.chart i).radius) :
    (a i).f r ∈ Ioo 0 (T.chart i).radius := by
  obtain ⟨l, h⟩ := (a i).core hr
  exact ⟨(T.chart i).nonneg_zero.trans_lt l, h⟩

namespace Reparametrizes
variable {T a} {f : RiemannSphere → RiemannSphere} (v : T.Reparametrizes a f)
include v

lemma bij : BijOn f T.punctured T.surface := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rcases T.outside_or_polar hx with h|⟨i,θ,r,hr,rfl⟩
    · rw [v.fixed_outside x h]
      exact T.outsideDiscs_surface h
    rw [v.depth _ _ hr]
    exact (T.polarCoord_surface _ (T.profile_mem a hr)).mpr ((a i).core hr).1
  · intro x hx y hy e
    rcases T.outside_or_polar hx with h|⟨i,θ,r,hr,rfl⟩ <;>
      rcases T.outside_or_polar hy with k|⟨j,ψ,s,hs,rfl⟩
    · rwa [v.fixed_outside x h, v.fixed_outside y k] at e
    · rw [v.fixed_outside x h, v.depth _ _ hs] at e
      exact (T.polar_in_disc _ (T.profile_mem a hs) (e ▸ h)).elim
    · rw [v.depth _ _ hr, v.fixed_outside y k] at e
      exact (T.polar_in_disc _ (T.profile_mem a hr) (e.symm ▸ k)).elim
    rw [v.depth _ _ hr, v.depth _ _ hs] at e
    obtain ⟨rfl, rfl, h⟩ := T.polarCoord_inj (T.profile_mem a hr) (T.profile_mem a hs) e
    rw [(a i).rising.injOn hr.1.le hs.1.le h]

  · intro y hy
    rcases T.outside_or_polar (T.surface_subset_punctured hy) with h|⟨i,θ,r,hr,rfl⟩
    · exact ⟨y, T.surface_subset_punctured hy, v.fixed_outside y h⟩
    have k : r ∈ Ioo ((a i).f 0) ((a i).f (T.chart i).radius) := by
      rw [(a i).low, (a i).high]
      exact ⟨(T.polarCoord_surface _ hr).mp hy, hr.2⟩
    obtain ⟨s, hs, rfl⟩ := intermediate_value_Ioo (T.chart i).radius_pos.le
      (a i).smooth.continuous.continuousOn k
    exact ⟨_, T.polarCoord_punctured θ hs, v.depth _ _ hs⟩

lemma pos [Finite ι] {x} (hx : x ∈ T.punctured) :
    Orientation.PreservesOrientationAt Orientation.Surface.sphereOrientation
      Orientation.Surface.sphereOrientation f x := by
  rcases T.outside_or_polar hx with d|⟨i,θ,r,hr,rfl⟩
  · apply ((Orientation.PreservesOrientation.identity
          Orientation.Surface.sphereOrientation).pointwise x).germ
    have out (i) : ∀ᶠ y in 𝓝 x, y ∉ (T.chart i).coord '' closedBall 0 (a i).cutoffRadius := by
      have k := isCompact_closedBall (0 : ℂ) (a i).cutoffRadius
      have small {z} (hz : z ∈ closedBall (0 : ℂ) (a i).cutoffRadius) :
          ‖z‖ < (T.chart i).radius :=
        (mem_closedBall_zero_iff.mp hz).trans_lt (a i).inside
      exact (k.image_of_continuousOn
        (fun z hz => ((T.chart i).holomorphicAt z (small hz)).contMDiffAt.continuousAt.continuousWithinAt)
        ).isClosed.isOpen_compl.mem_nhds (by rintro ⟨z,h,e⟩; exact d i z (small h) e)

    filter_upwards [eventually_all.mpr out, (finite_range T.center).isClosed.isOpen_compl.mem_nhds
        hx]
      with y hy h
    rcases T.outside_or_polar h with k|⟨i,θ,r,hr,rfl⟩
    · exact (v.fixed_outside y k).symm
    have l : (a i).cutoffRadius < r := by
      by_contra! ge
      exact hy i ⟨_, mem_closedBall_zero_iff.mpr ((radial θ hr.1.le).le.trans ge), rfl⟩
    rw [v.depth i θ hr, (a i).fixed _ l.le, id_eq]
  · apply ((T.chart i).polarCoord_pos θ hr).of_comp_right
    have p :
        Orientation.PreservesOrientationAt Orientation.realOrientation Orientation.realOrientation
          (a i).f r :=
      Orientation.positiveAt_real (.of_forall fun _ => (a i).smooth.contDiffAt) ((a i).deriv_pos _ hr.1)
    apply ((((Orientation.PreservesOrientation.identity Orientation.circleOrientation).pointwise
            θ).prod p).comp
      ((T.chart i).polarCoord_pos θ (T.profile_mem a hr))).germ
    filter_upwards [(isOpen_Ioo.preimage continuous_snd).mem_nhds
      (show (θ, r) ∈ Prod.snd ⁻¹' _ from hr)]
      with z hz
    exact (v.depth _ _ hz).symm

end Reparametrizes
end DisjointCharts

namespace SurfaceCharts

variable {M N : Collars.OrientedManifold 2} (S : SurfaceCharts ι M) (T : SurfaceCharts ι N)

/-- Coverage by compressed sphere. -/
private lemma launch [Finite ι] {u : ι → ℝ} (hu : ∀ i, u i ∈ Ioo 0 (S.chart i).radius) :
    ∃ g, BijOn g S.toDisjointCharts.punctured univ ∧
      (∀ x ∈ S.toDisjointCharts.punctured, Orientation.PreservesOrientationAt
          Orientation.Surface.sphereOrientation M.orientation g x) ∧
      ∀ i θ d, d ∈ Ioc (0 : ℝ) 1 →
        S.embedding.f (g ((S.chart i).polarCoord θ (u i*d))) =
        (S.chart i).polarCoord θ ((S.chart i).radialProfile d) := by
  let a := fun i => Classical.choice ((S.chart i).make (hu i))
  obtain ⟨f, h⟩ := S.toDisjointCharts.exists_reparametrization a
  have find (x) (hx : x ∈ S.toDisjointCharts.punctured) : ∃ y, S.embedding.f y = f x := by
    change _ ∈ range S.embedding.f
    rw [S.exact_range]
    exact h.bij.1 hx
  obtain ⟨x, hx⟩ : S.toDisjointCharts.punctured.Nonempty :=
    (finite_range _).infinite_compl.nonempty
  have : Nonempty M.X := ⟨(find x hx).choose⟩
  choose! g good using find
  refine ⟨g, ⟨fun _ _ => trivial, fun x hx y hy e => ?_, ?_⟩,
    fun x hx => ?_, fun i θ d hd => ?_⟩

  · apply h.bij.injOn hx hy
    rw [← good x hx, e, good y hy]
  · intro y _
    obtain ⟨x, hx, e⟩ := h.bij.surjOn (show S.embedding.f y ∈ S.toDisjointCharts.surface by
      rw [← S.exact_range]; exact mem_range_self _)
    exact ⟨x, hx, S.embedding.inj ((good x hx).trans e)⟩
  · apply (S.embedding.preservesOrientation.pointwise _).of_comp_left S.embedding.inj
    apply (h.pos hx).germ
    filter_upwards [(finite_range S.toDisjointCharts.center).isClosed.isOpen_compl.mem_nhds hx]
      with y hy
    exact (good y hy).symm
  · have r : u i*d ∈ Ioo 0 (S.chart i).radius :=
      ⟨mul_pos (hu i).1 hd.1,
        (mul_le_of_le_one_right (hu i).1.le hd.2).trans_lt (hu i).2⟩
    rw [good _ (S.toDisjointCharts.polarCoord_punctured θ r), h.depth _ _ r,
      (a i).agrees _ ⟨hd.1.le, hd.2⟩]

theorem exists_matchingEmbedding [Finite ι] :
    ∃ j : Collars.OrientedEmbedding M N, Surjective j.f ∧
      ∀ i θ d, d ∈ Ioc (0 : ℝ) 1 → ∀ x,
        S.embedding.f x = (S.chart i).polarCoord θ ((S.chart i).radialProfile d) →
        T.embedding.f (j.f x) = (T.chart i).polarCoord θ ((T.chart i).radialProfile d) := by
  obtain ⟨k, kp, kb, e⟩ := align
    (fun i => (S.chart i).holomorphicAt 0 (S.toDisjointCharts.fits i))
    (fun i => (T.chart i).holomorphicAt 0 (T.toDisjointCharts.fits i))
    S.toDisjointCharts.center_injective T.toDisjointCharts.center_injective

  have iso : BijOn k S.toDisjointCharts.punctured T.toDisjointCharts.punctured := by
    have mark (i) : k (S.toDisjointCharts.center i) = T.toDisjointCharts.center i :=
      (e i).eq_of_nhds
    refine ⟨?_, kb.1.injOn, ?_⟩
    · rintro x hx ⟨i, d⟩
      exact hx ⟨i, kb.1 ((mark i).trans d)⟩
    · intro y hy
      obtain ⟨x, rfl⟩ := kb.2 y
      refine ⟨x, ?_, rfl⟩
      rintro ⟨i, rfl⟩
      exact hy ⟨i, (mark i).symm⟩

  have step (i) : ∃ u, u ∈ Ioo 0 (S.chart i).radius ∧ u ∈ Ioo 0 (T.chart i).radius ∧
      ∀ (θ : Circle) d, d ∈ Ioc (0 : ℝ) 1 →
        k ((S.chart i).polarCoord θ (u*d)) = (T.chart i).polarCoord θ (u*d) := by
    obtain ⟨r, rp, b⟩ := nhds_basis_closedBall.mem_iff.mp (e i)
    obtain ⟨u, p, h⟩ :=
      exists_between (lt_min rp (lt_min (S.chart i).radius_pos (T.chart i).radius_pos))
    simp only [lt_min_iff] at h
    refine ⟨u, ⟨p, h.2.1⟩, ⟨p, h.2.2⟩, fun θ d hd => ?_⟩
    exact b (mem_closedBall_zero_iff.mpr ((PunctureChart.radial θ (mul_pos p hd.1).le).le.trans
      ((mul_le_of_le_one_right p.le hd.2).trans h.1.le)))
  choose u hu hv l using step

  obtain ⟨g, gb, gp, m⟩ := S.launch hu
  obtain ⟨f, fb, fp, n⟩ := T.launch hv
  choose h hh e using (fun x => gb.surjOn (mem_univ x))
  let j := (f ∘ k) ∘ h
  have rule {x} (hx : x ∈ S.toDisjointCharts.punctured) : j (g x) = f (k x) :=
    congrArg (f ∘ k) (gb.injOn (hh _) hx (e _))
  have q := fb.comp iso
  refine ⟨⟨j, Orientation.positive_of ?_, ?_⟩, ?_, ?_⟩
  · intro x
    obtain ⟨x, hx, rfl⟩ := gb.surjOn (mem_univ x)
    apply (gp x hx).of_comp_right
    apply ((kp.pointwise x).comp (fp _ (iso.1 hx))).germ
    filter_upwards [(finite_range S.toDisjointCharts.center).isClosed.isOpen_compl.mem_nhds hx]
      with y hy
    exact (rule hy).symm
  · intro x y hxy
    rw [← e x, q.injOn (hh x) (hh y) hxy, e y]
  · intro y
    obtain ⟨x, hx, rfl⟩ := q.surjOn (mem_univ y)
    exact ⟨g x, rule hx⟩
  · intro i θ d hd x hx
    change T.embedding.f (j x) = _
    rw [S.embedding.inj (hx.trans (m i θ d hd).symm),
      rule (S.toDisjointCharts.polarCoord_punctured _ ⟨mul_pos (hu i).1 hd.1,
        (mul_le_of_le_one_right (hu i).1.le hd.2).trans_lt (hu i).2⟩),
      l i θ d hd, n i θ d hd]

end SurfaceCharts

end

end OAI.Geometry.Manifold.Surface.PunctureCharts
