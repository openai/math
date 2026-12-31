module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Rough.Strategy
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.CalcArrayCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Rough.Weak.Geometry
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Axial.Reduction
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Axial.Smooth
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Variation
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Smooth
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Coeff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoAtlasSub
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalBasic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD

/-!
# Low-order estimate on null fronts

ERough.2. Solve longitudinal equations, carry out a multiplier
estimate for a diagonal block, and combine with axial reduction to
deduce the qualitative low estimate. The algebra and energies used
here are prepared in Science, Measure and Geometry.

## Longitudinal transport

First we solve the internal problem, by ordinary characteristics.
Solutions remain supported: trajectories leaving a source point stay
in the support zone until their time reaches the top of the rectangle.

We then lift this solvability to `Poly`. The coefficients here need
only be smooth. For estimates (also implying exact uniqueness of supported
solutions) we put the low bounds back in.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Rough

set_option autoImplicit false

open scoped Accelerate

noncomputable section
section
namespace Weak
open VacuumCollapse.Extensions

open Set Filter Topology

/-! ## Global smooth transport -/

namespace Line

open Ode

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- Smooth coefficients for the transport equation
`v · ∂ q = M q + f` (globally defined, bounded v).
Use zero data at time `start`. -/
structure System (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  v : X 4 → X 4
  M : X 4 → V →L[ℝ] V
  f : X 4 → V
  start : ℝ
  time x : v x 1 = 1
  bd : ∃ C, ∀ x, ‖v x‖ ≤ C
  sv x : CAt ⊤ v x
  sM x : CAt ⊤ M x
  sf x : CAt ⊤ f x

namespace System

variable (S : System V)

def path (x : X 4) (t : ℝ) := flow (fun _ => S.v) (x 1) t x

/-- Field for vertical transport along a ruling, depending on x only via the path. -/
def lift (x : X 4) (t : ℝ) (z : V) := S.M (S.path x t) z + S.f (S.path x t)

/-- Solution: vertical flow along x's ruling up to time x. -/
def sol (x : X 4) : V := flow (S.lift x) S.start (x 1) 0

omit [CompleteSpace V] in section

lemma vel_c (z) : CAt ⊤ (Function.uncurry fun _ : ℝ => S.v) z :=
  CAt.chain (f := Prod.snd) (S.sv _) contDiffAt_snd

lemma flows (s t x) : Flows (fun _ => S.v) s t x := by
  obtain ⟨C, h⟩ := S.bd
  exact (flows_continue (B := C) isClosed_univ
    (fun q _ => regular_of_contDiffAt (S.vel_c _) (by simp))
    (mem_univ (s, x))
    (fun _ _ _ _ => ⟨h _, Eventually.of_forall fun _ => mem_univ _⟩)).1

lemma deriv (x t) : HasDerivAt (S.path x) (S.v (S.path x t)) t :=
  (S.flows ..).hasDerivAt

lemma path_self (x) : S.path x (x 1) = x := flow_self

lemma path_affine {i c} (hv : ∀ x, S.v x i = c) (x t) :
    S.path x t i - t*c = x i - x 1*c := by
  have h r : HasDerivAt (fun r => S.path x r i - r*c) 0 r := by
    simpa [hv] using! (hasDerivAt_pi.mp (S.deriv x r) i).sub ((hasDerivAt_id' r).mul_const c)
  simpa [S.path_self] using is_const_of_deriv_eq_zero (fun r => (h r).differentiableAt)
    (fun r => (h r).deriv) t (x 1)

lemma path_time (x t) : S.path x t 1 = t := by
  simpa [sub_eq_zero] using S.path_affine S.time x t

lemma path_zero (hv : ∀ x, S.v x 0 = 0) (x t) : S.path x t 0 = x 0 := by
  simpa using S.path_affine hv x t

lemma path_path (x t r) : S.path (S.path x t) r = S.path x r := by
  rw [path, S.path_time]
  exact (S.flows ..).flow_change (S.flows ..)

lemma flow_c (p) :
    CAt ⊤ (fun p : ℝ × ℝ × X 4 => flow (fun _ => S.v) p.1 p.2.1 p.2.2) p :=
  (S.flows p.1 p.2.1 p.2.2).contDiffAt fun _ _ => S.vel_c _

lemma path_joint (p) : CAt ⊤ (Function.uncurry S.path) p :=
  CAt.chain (f := fun p : X 4 × ℝ => (p.1 1, p.2, p.1)) (S.flow_c _)
    ((CAt.chain (coord_c _ _) contDiffAt_fst).prodMk (contDiffAt_snd.prodMk contDiffAt_fst))

lemma path_c (x t) : CAt ⊤ (S.path x) t :=
  CAt.chain (f := fun t => (x, t)) (S.path_joint _) ((CAt.const _).prodMk contDiffAt_id)

lemma lift_c (z) : CAt ⊤ (fun z : X 4 × ℝ × V => S.lift z.1 z.2.1 z.2.2) z := by
  have g : CAt ⊤ (fun z : X 4 × ℝ × V => S.path z.1 z.2.1) z :=
    CAt.chain (S.path_joint _) (contDiffAt_fst.prodMk contDiffAt_snd.fst)
  exact (((S.sM _).chain g).clm_apply contDiffAt_snd.snd).add ((S.sf _).chain g)

end

lemma lift_flows (x t) : Flows (S.lift x) S.start t 0 := by
  apply Coeff.flows_affine (A := fun r => S.M (S.path x r)) (g := fun r => S.f (S.path x r))
  · exact fun r _ => ((S.sM _).chain (S.path_c x r)).of_le (by simp)
  · exact fun r _ => ((S.sf _).chain (S.path_c x r)).of_le (by simp)

lemma sol_c (x) : CAt ⊤ S.sol x := by
  exact CAt.chain (f := fun x : X 4 => (x, S.start, x 1, (0 : V)))
    (contDiffAt_flow_param le_top (S.lift_flows x (x 1)) (fun _ _ => S.lift_c _)).1
    (contDiffAt_id.prodMk ((CAt.const _).prodMk ((coord_c _ x).prodMk (CAt.const _))))

lemma sol_deriv (x) : fderiv ℝ S.sol x (S.v x) = S.M x (S.sol x) + S.f x := by
  have h := ((S.sol_c _).diff le_top).hasFDerivAt.comp_hasDerivAt _ (S.deriv x (x 1))
  rw [S.path_self] at h
  apply h.unique
  have e : S.sol ∘ S.path x = fun t => flow (S.lift x) S.start t 0 := by
    funext t
    have g : S.lift (S.path x t) = S.lift x := by
      funext r z; rw [lift, lift, S.path_path]
    rw [Function.comp_apply, sol, S.path_time, g]
  have b := (S.lift_flows x (x 1)).hasDerivAt
  rw [lift, S.path_self] at b
  rw [e]
  exact b

lemma sol_zero (x) (h : ∀ t ∈ uIcc S.start (x 1), S.f (S.path x t) = 0) :
    S.sol x = 0 := by
  exact (S.lift_flows x (x 1)).flow_of_sol
    (z := fun _ => 0)
    (fun t ht => by
      rw [lift, map_zero, h t ht, add_zero]
      exact (hasDerivAt_const t (0:V)).hasDerivWithinAt)
    rfl

end System
end Line

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-! ## Generator causality -/

lemma local_mono {f : ℝ → ℝ} {x} (h : CAt 1 f x) (g : 0 < deriv f x) :
    ∃ U ∈ 𝓝 x, MonotoneOn f U := by
  have cd : ContinuousAt (deriv f) x :=
    (h.continuousAt_fderiv (by decide)).clm_apply continuousAt_const
  obtain ⟨r, rp, e⟩ := Metric.eventually_nhds_iff.mp (cd.eventually (lt_mem_nhds g))
  refine ⟨Metric.ball x r, Metric.ball_mem_nhds _ rp,
    (strictMonoOn_of_deriv_pos (convex_ball ..) ?_
      (fun y hy => e (show y ∈ Metric.ball x r from interior_subset hy))).monotoneOn⟩
  intro y hy
  exact (differentiableAt_of_deriv_ne_zero
    (show 0 < deriv f y from e hy).ne').continuousAt.continuousWithinAt

open ER

abbrev region (B : Box) := ST.coord B.patch (tensor B.g)

/-- Pushing the ruling into regular coordinates gives a causal path:
velocity future null, so derivatives of causal test functions are positive. -/
lemma generator_causal {B : Box} (v : B.Valid)
    {z : ℝ → X 4} (hc : ∀ t, CAt 1 z t) {J : Set ℝ} (m : MapsTo z J B.dom)
    (h : ∀ t ∈ J, HasDerivAt z (B.D (z t)) t) :
    (region B).Causal (B.y ∘ z) J := by
  have p : MapsTo (B.y ∘ z) J B.patch := fun _ ht => ⟨_, m ht, rfl⟩
  have r (t) (ht : t ∈ J) : CAt 1 (B.y ∘ z) t :=
    CAt.chain (f := z) (g := B.y) ((v.smooth_y _ (m ht)).lower le_top) (hc t)
  refine ⟨p, fun t ht => (r t ht).continuousAt.continuousWithinAt, ?_⟩
  intro t ht f0 hf
  let f : X 4 → ℝ := f0
  have cf : CAt 1 f ((B.y ∘ z) t) :=
    ((Atlas.funcAt_euclid (p ht)).mp hf.reg).cAt (v.open_patch.mem_nhds (p ht))
  suffices d : 0 < deriv (f ∘ B.y ∘ z) t by
    obtain ⟨U, o, n⟩ := local_mono (CAt.chain cf (r t ht)) d
    exact ⟨U, nhdsWithin_le_nhds o, n⟩
  let w := (B.J (z t)).mv (B.D (z t))
  have dw : HasDerivAt (B.y ∘ z) w t := by
    rw [show w = _ from jac_mv ..]
    exact ((v.smooth_y _ (m ht)).diff le_top).hasFDerivAt.comp_hasDerivAt t (h t ht)
  rw [((cf.diff le_rfl).hasFDerivAt.comp_hasDerivAt t dw).deriv]
  have op : Thick B.patch := by
    unfold Thick; rw [v.open_patch.interior_eq]; exact subset_closure
  rw [← eDeriv_of_cAt op (p ht) cf, ← Atlas.deriv_euclid (p ht)]
  have fut : 0 < w 0 := v.future _ (m ht)
  apply hf.pos
  · change Future (tensor B.g (B.y (z t))) dtCov w
    constructor
    · have e := v.norm_fr 0 0 _ (m ht)
      rw [Box.metric, Mat.smul_bil, Mat.pull_bil, show Box.η 0 0 = 0 by rfl] at e
      exact ((mul_eq_zero.mp e).resolve_left (inv_ne_zero (v.depth_pos _ (m ht)).ne')).le
    · simpa [dtCov] using fut.le
  · intro eq; rw [eq] at fut; exact lt_irrefl _ fut

/-! ## Internal supported solver -/

def lat (a b : X 4) : Set (X 4) :=
  {x | ∀ i : Fin 2, x (screen i) ∈ Ioo (a (screen i)) (b (screen i))}

lemma lat_open (a b) : IsOpen (lat a b) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  show ∀ᶠ y in 𝓝 x, ∀ i, y (screen i) ∈ _
  exact eventually_all.mpr fun i =>
    (coord_c _ x).continuousAt.eventually (isOpen_Ioo.eventually_mem (hx i))

lemma rectangle_of_lat {a b x} (h : x ∈ lat a b)
    (u : x 0 ∈ Icc (a 0) (b 0)) (t : x 1 ∈ Icc (a 1) (b 1)) : x ∈ Icc a b :=
  ⟨fun i => coordCases i u.1 t.1 (fun j => (h j).1.le),
   fun i => coordCases i u.2 t.2 (fun j => (h j).2.le)⟩

/-- Setting for the support argument: in the rectangle our allowed zone Z
is closed, stays away from lateral edges, and is stable under causal future. -/
structure Permits (B : Box) (a b : X 4) (Z : Set (X 4)) : Prop where
  valid : B.Valid
  sub : Icc a b ⊆ B.dom
  compact : IsCompact (Icc a b ∩ Z)
  lateral : Icc a b ∩ Z ⊆ lat a b
  reach {s t : ℝ} {z : ℝ → X 4} : s ≤ t → MapsTo z (Icc s t) (Icc a b) →
    (region B).Causal (B.y ∘ z) (Icc s t) → z s ∈ Z → z t ∈ Z

namespace Permits

variable {B : Box} {a b : X 4} {Z : Set (X 4)} (P : Permits B a b Z)
include P

/-- If a path through our rectangle starts in the zone, propagate forward:
causality keeps it in the zone, and staying off lateral edges lets us continue
(t and U components being automatic). -/
lemma follow (S : Line.System V) (hv : EqOn S.v B.D (Icc a b))
    (hu : ∀ x, S.v x 0 = 0) {x} (hx : x ∈ Icc a b)
    {s} (hst : s ∈ Icc (a 1) (x 1)) (hs : S.path x s ∈ Icc a b ∩ Z) :
    x ∈ Z := by
  let z := S.path x
  have forward {t} (e : s ≤ t) (m : MapsTo z (Icc s t) (Icc a b)) :
      z t ∈ Z := by
    refine P.reach e m (generator_causal P.valid
      (fun _ => (S.path_c _ _).lower le_top) (fun _ h => P.sub (m h))
      (fun r hr => ?_)) hs.2
    rw [← hv (m hr)]; exact S.deriv x r
  have c : Continuous z := continuous_iff_continuousAt.mpr fun _ =>
    (S.path_c _ _).continuousAt
  have cl : IsClosed (z ⁻¹' Icc a b ∩ Icc s (x 1)) :=
    (isClosed_Icc.preimage c).inter isClosed_Icc
  have m : Icc s (x 1) ⊆ z ⁻¹' Icc a b := by
    apply cl.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset hs.1
    intro t ht m
    have l := P.lateral ⟨m (right_mem_Icc.mpr ht.1), forward ht.1 m⟩
    filter_upwards [Ioo_mem_nhdsGT ht.2, nhdsWithin_le_nhds
      ((c.continuousAt).eventually ((lat_open ..).eventually_mem l))] with r hr lr
    apply rectangle_of_lat lr
    · unfold z; rw [S.path_zero hu]; exact ⟨hx.1 _, hx.2 _⟩
    · unfold z; rw [S.path_time]
      exact ⟨(hst.1.trans ht.1).trans hr.1.le, hr.2.le.trans (hx.2 _)⟩
  rw [← S.path_self x]; exact forward hst.2 m

lemma ext_velocity :
    ∃ v : X 4 → X 4, (∀ x, CAt ⊤ v x) ∧ (∃ C, ∀ x, ‖v x‖ ≤ C) ∧
      EqOn v B.D (Icc a b) ∧ ∀ x, v x 0 = 0 ∧ v x 1 = 1 := by
  obtain ⟨v, c, e, bd, d⟩ := extend_on isCompact_Icc P.valid.open_dom P.sub
    (P.valid.smooth_fr 0) (axis (X 4) 1)
  refine ⟨v, c, bd, e, fun x => ?_⟩
  rcases d x with r|⟨hx, t, r⟩
  · simp [r]
  · change v x = t • (B.D x - _) + _ at r
    simp [r, P.valid.D_U x hx, P.valid.D_t x hx]

end Permits

def Near (K : Set (X 4)) (f : X 4 → V) : Prop :=
  ∀ x ∈ K, ∀ᶠ y in 𝓝 x, CAt ⊤ f y

lemma Near.region {K : Set (X 4)} {f : X 4 → V} (h : Near K f) :
    ∃ U, IsOpen U ∧ K ⊆ U ∧ COn ⊤ f U :=
  ⟨interior {y | CAt ⊤ f y}, isOpen_interior,
    fun _ hx => mem_interior_iff_mem_nhds.mpr (h _ hx),
    fun _ hy => interior_subset hy⟩

/-- Smooth transport solvability with support in the zone.
We extend to global equations, cutting off the source within
the lateral edges. Thus for a target x in the rectangle, the only
possible contributions along x's path are themselves within the rectangle,
so propagation of support follows by the preceding forward argument. -/
lemma Permits.solve [CompleteSpace V] {B : Box} {a b : X 4} {Z : Set (X 4)}
    (P : Permits B a b Z) {M : X 4 → V →L[ℝ] V} {f : X 4 → V}
    (hM : Near (Icc a b) M) (hf : Near (Icc a b) f)
    (s : ∀ x ∈ Icc a b, x ∉ Z → f x = 0) :
    ∃ q : X 4 → V, (∀ x, CAt ⊤ q x) ∧ (∀ x ∈ Icc a b, x ∉ Z → q x = 0) ∧
      ∀ x ∈ Icc a b, fderiv ℝ q x (B.D x) = M x (q x) + f x := by
  obtain ⟨v, hv, bd, ev, c⟩ := P.ext_velocity
  obtain ⟨U, o, i, sm⟩ := hM.region
  obtain ⟨A, hA, eA, -, -⟩ := extend_on isCompact_Icc o i sm 0
  obtain ⟨W, r, j, ss⟩ := hf.region
  obtain ⟨g, hg, e, -, p⟩ := extend_on P.compact (r.inter (lat_open ..))
    (fun _ h => ⟨j h.1, P.lateral h⟩) (fun _ h => ss _ h.1) 0
  have eg : EqOn g f (Icc a b) := by
    intro x hx
    by_cases m : x ∈ Z
    · exact e ⟨hx, m⟩
    · rcases p x with l | ⟨-, t, l⟩ <;> simp [l, s x hx m]
  let S : Line.System V :=
    ⟨v, A, g, a 1, fun x => (c x).2, bd, hv, hA, hg⟩
  have uu : ∀ x, S.v x 0 = 0 := fun x => (c x).1
  refine ⟨S.sol, S.sol_c, ?_, ?_⟩
  · intro x hx hn
    apply S.sol_zero
    rw [uIcc_of_le (show S.start ≤ _ from hx.1 1)]
    intro t ht
    change g _ = 0
    rcases p (S.path x t) with e0|⟨m, -⟩
    · exact e0
    have w : S.path x t ∈ Icc a b := by
      apply rectangle_of_lat m.2
      · rw [S.path_zero uu]; exact ⟨hx.1 _, hx.2 _⟩
      · rw [S.path_time]; exact ⟨ht.1, ht.2.trans (hx.2 _)⟩
    rw [eg w]
    exact s _ w fun h => hn (P.follow S ev uu hx ht ⟨w, h⟩)
  · intro x hx
    rw [← ev hx, ← eg hx, ← eA hx]
    exact S.sol_deriv x

variable {ι : Type} [Fintype ι]

abbrev Family (ι : Type) := ι → X 4 → ℝ

def Local (K Z : Set (X 4)) (f : Family ι) :=
  ∀ i, Near K (f i) ∧ ∀ x ∈ K, x ∉ Z → f i x = 0

def Solves (B : Box) (K Z : Set (X 4)) (M : ι → Family ι) (f q : Family ι) : Prop :=
  Local K Z q ∧
    ∀ i x, x ∈ K →
      B.der 0 (q i) x = (∑ j, M i j x * q j x) + f i x

def solver (B : Box) (K Z : Set (X 4)) (M : ι → Family ι) (f : Family ι) : Family ι :=
  Classical.epsilon (Solves B K Z M f)

lemma Near.pi {K : Set (X 4)} {f : ι → X 4 → V} (h : ∀ i, Near K (f i)) :
    Near K (fun x i => f i x) :=
  fun x hx => (eventually_all.mpr fun i => h i x hx).mono fun _ hy => CAt.pi_iff.mpr hy

lemma solver_ok {B : Box} {a b : X 4} {Z : Set (X 4)} (P : Permits B a b Z)
    {M : ι → Family ι} {f : Family ι}
    (hM : ∀ i j, Near (Icc a b) (M i j)) (hf : Local (Icc a b) Z f) :
    Solves B (Icc a b) Z M f (solver B (Icc a b) Z M f) := by
  apply Classical.epsilon_spec
  let amv : (ι → ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] (ι → ℝ) := Matrix.mulVecRealCLM
  have h : Near (Icc a b) (fun x => amv fun i j => M i j x) :=
    fun x hx => (Near.pi (fun i => Near.pi (hM i)) x hx).mono fun _ g => g.clm amv
  obtain ⟨q, c, s, e⟩ := P.solve h (Near.pi fun i => (hf i).1)
    (fun x hx hn => funext fun i => (hf i).2 x hx hn)
  refine ⟨fun i x => q x i, fun i => ⟨?_, ?_⟩, fun i x hx => ?_⟩
  · exact fun _ _ => Eventually.of_forall fun x => CAt.pi_iff.mp (c x) i
  · exact fun x hx hn => congrFun (s x hx hn) i
  · have d : B.der 0 (fun x => q x i) x = fderiv ℝ (fun x => q x i) x (B.D x) := by
      rw [fderiv_eq_sum]; rfl
    rw [d, fderiv_apply ((c x).diff le_top)]
    exact congrFun (e x hx) i

/-! ## Lifting to the rectangle algebra -/

variable [Run]
open Run

lemma permits : Ev (Permits box c.lo top zone) := by
  evt [box_valid, sub_box, sub_rect, adm, zone_margin] with v sub r a m
  refine ⟨v, sub, ?_, ?_, ?_⟩
  · have y : ContinuousOn box.y rect :=
      fun x hx => (v.smooth_y x (sub hx)).continuousAt.continuousWithinAt
    exact isCompact_Icc.of_isClosed_subset
      (y.preimage_isClosed_of_isClosed isClosed_Icc a.closed) inter_subset_left
  · exact fun x hx i => ⟨(m x hx.1 hx.2).1 _, (m x hx.1 hx.2).2 i⟩
  · intro s t z h sub' g b
    exact a.causal _ _ b (g.leIn h subset_rfl (fun _ e => ⟨_, r (sub' e), rfl⟩))

section

/-- Transport equation with support, in the rectangle algebra. -/
structure Carries (A : ι → ι → Poly) (g q : ι → Poly) : Prop where
  supp (i) : Supp (q i)
  eq (i) : D (q i) = (∑ j, A i j * q j) + g i

variable {A : ι → ι → Poly} {g : ι → Poly}

/-- Vertical solves on representatives give solutions in the algebra. -/
lemma via_solver {M : ℋ (ι → Family ι)} (hM : ∀ i j, Rep (A i j) (M i j))
    {f : ℋ (Family ι)} (hf : ∀ i, Rep (g i) (f i)) (s : ∀ i, Supp (g i)) :
    ∃ q, Carries A g q ∧ ∀ i, Rep (q i) (solver box rect zone M f i) := by
  have m : Ev (∀ i j, Near rect (M i j)) :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => (hM i j).reg
  have l : Ev (Local rect zone f) :=
    Filter.eventually_all.mpr fun i => Ev.and_iff.mpr ⟨(hf i).reg, (hf i).supp.mp (s i)⟩
  let u : ℋ (Family ι) := solver box rect zone M f
  have k : Ev (Solves box rect zone M f u) := by
    evt [permits, m, l] with p m l
    exact solver_ok p m l
  have r (i) : Rep (inRing (u i)) (u i) :=
    Reg.rep (k.mono fun h => (h.1 i).1)
  refine ⟨_, ⟨fun i => (r i).supp.mpr (k.mono fun h => (h.1 i).2), ?_⟩, r⟩
  intro i
  exact ((r i).dir 0).eq ((Rep.sum_fun fun j => (hM i j).mul (r j)).add (hf i))
    (k.mono fun h _ hx => h.2 i _ hx)

lemma exists_carries (A : ι → ι → Poly) (s : ∀ i, Supp (g i)) : ∃ q, Carries A g q := by
  obtain ⟨q, h, _⟩ := via_solver (M := fun i j => raw (A i j)) (f := fun i => raw (g i))
    (fun i j => rep (A i j)) (fun i => rep (g i)) s
  exact ⟨q, h⟩

def carry (A : ι → ι → Poly) (g : ι → Poly) : ι → Poly :=
  Classical.epsilon (Carries A g)

lemma carry_ok (A : ι → ι → Poly) (s : ∀ i, Supp (g i)) :
    Carries A g (carry A g) := Classical.epsilon_spec (exists_carries A s)

variable {q : ι → Poly}

/-! ## Transport estimates -/

lemma largest (f : ι → N) (i : ι) : ∃ j, ∀ k, f k ≼ f j := by
  obtain ⟨j, -, h⟩ := Finset.exists_max_image Finset.univ (fun k => |f k|) ⟨i, Finset.mem_univ _⟩
  exact ⟨j, fun k => .of_abs (h k (Finset.mem_univ _))⟩

/-- Estimate (full inverse-lambda gain); in particular, uniqueness. -/
lemma transport (h : Carries A g q) (c : ∀ i j, Calm (A i j)) (i) :
    ∃ j, lam * H.norm (q i) ≼ H.norm (g j) := by
  obtain ⟨j, b⟩ := largest (fun k => H.norm (q k)) i
  refine ⟨j, (Costs.mul .self (b i)).trans ?_⟩
  have t := d_gain (h.supp j)
  rw [h.eq] at t
  have a : H.norm (∑ k, A j k * q k) ≼ H.norm (q j) :=
    .norm_sum fun k => (b k).norm_mul (c j k)
  rcases (t.trans (.of_le (H.pos _) (H.norm_add ..))).add_cases with e|e
  · rw [(e.trans a).absorb, mul_zero]; exact Costs.zero
  · exact e

lemma Costs.gain {x y : N} (h : lam * x ≼ y) : x ≼ lam⁻¹ * y := by
  simpa only [inv_mul_cancel_left₀ lam_pos.ne'] using (Costs.refl lam⁻¹).mul h

lemma Costs.drop {x y : N} (h : lam * x ≼ y) : x ≼ y :=
  h.gain.trans (lam_inv.mul_left .self)

lemma Carries.sub {r f : ι → Poly} (h : Carries A g q) (k : Carries A f r) :
    Carries A (fun i => g i - f i) (fun i => q i - r i) where
  supp i := (h.supp i).sub (k.supp i)
  eq i := by
    rw [map_sub, h.eq, k.eq]
    simp only [mul_sub, Finset.sum_sub_distrib]
    abel

lemma Carries.unique {r : ι → Poly} (h : Carries A g q) (k : Carries A g r)
    (c : ∀ i j, Calm (A i j)) : q = r := by
  funext i
  obtain ⟨_, t⟩ := transport (h.sub k) c i
  rw [sub_self, H.norm_zero] at t
  exact sub_eq_zero.mp (H_faithful t.drop.eq_zero)

lemma carry_rep {M : ℋ (ι → Family ι)} (hM : ∀ i j, Rep (A i j) (M i j))
    (c : ∀ i j, Calm (A i j))
    {f : ℋ (Family ι)} (hf : ∀ i, Rep (g i) (f i)) (s : ∀ i, Supp (g i)) (i) :
    Rep (carry A g i) (solver box rect zone M f i) := by
  obtain ⟨r, h, t⟩ := via_solver hM hf s
  rw [(carry_ok A s).unique h c]
  exact t i

lemma Carries.mild (h : Carries A g q) (c : ∀ i j, Calm (A i j))
    (m : ∀ i, Mild (g i)) (i) : Mild (q i) :=
  let ⟨j, e⟩ := transport h c i
  mild_H.mpr (e.drop.coarse.trans (mild_H.mp (m j)))

lemma Carries.faint (h : Carries A g q) (c : ∀ i j, Calm (A i j))
    (f : ∀ i, Faint (g i)) (i) : Faint (q i) :=
  let ⟨j, e⟩ := transport h c i
  faint_H.mpr ((faint_H.mp (f j)).of_costs e.drop.coarse)

variable {κ : Type} [Fintype κ]
open Classical in
/-- Kronecker sum for enlarging a transport system. -/
def coupled (A : ι → ι → Poly) (B : κ → κ → Poly) (x y : ι × κ) : Poly :=
  (if y.2 = x.2 then A x.1 y.1 else 0) + (if y.1 = x.1 then B x.2 y.2 else 0)

lemma coupled_eq (A : ι → ι → Poly) (B : κ → κ → Poly) (r : ι × κ → Poly) (i a) :
    ∑ y, coupled A B (i, a) y * r y =
      (∑ j, A i j * r (j, a)) + ∑ b, B a b * r (i, b) := by
  classical
  simp only [coupled, add_mul, Finset.sum_add_distrib]
  congr 1
  · rw [Fintype.sum_prod_type]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

variable {B : κ → κ → Poly}

omit [Fintype ι] [Fintype κ] in
lemma coupled_calm (a : ∀ i j, Calm (A i j)) (b : ∀ i j, Calm (B i j)) (i j) :
    Calm (coupled A B i j) := by
  unfold coupled
  apply Small.add
  · split; apply a; exact Small.zero
  · split; apply b; exact Small.zero

omit [Fintype ι] [Fintype κ] in
lemma coupled_stable (a : ∀ i j, Stable (A i j)) (b : ∀ i j, Stable (B i j)) (i j) :
    Stable (coupled A B i j) := by
  unfold coupled
  apply Stable.add
  · split; apply a; exact .zero
  · split; apply b; exact .zero

lemma Carries.deriv (h : Carries A g q) :
    Carries (coupled A (br 0))
      (fun x => dir x.2 (g x.1) + ∑ j, dir x.2 (A x.1 j) * q j)
      (fun x => dir x.2 (q x.1)) where
  supp x := (h.supp _).dir _
  eq := by
    rintro ⟨i, a⟩
    have k : D (dir a (q i)) = _ := sub_eq_iff_eq_add'.mp (bracket 0 a (q i))
    rw [k, h.eq, map_add, map_sum, coupled_eq]
    simp only [product, Finset.sum_add_distrib]
    abel

end

/-! ### Coarse control through derivatives

To propagate (L²) moderateness including through longitudinal
integration, define a generated class `Regular` of fields.

* Seeds are supported fields in families indexed by regular-coordinate
  derivative words, closed under further such derivatives, and moderate.
  Ultimately the pullbacks of the physical solution components with their
  derivatives provide such families.
* Include multiplications by stable coefficients and the required
  longitudinal solves.
* All regular fields are supported and moderate (this uses transport
  with calm coefficients).
* They are closed under derivatives too! For this last step use
  induction again. In the solve step the commuted system
  (`Carries.deriv`) is itself an allowed solve, with input regular by IH.
-/

inductive Regular : Poly → Prop
  | seed (f : List (Fin 4) → Poly) (m : ∀ w, Mild (f w))
      (d : ∀ w i, std i (f w) = f (i::w))
      (w) (s : Supp (f w)) : Regular (f w)
  | zero : Regular 0
  | add {u v} : Regular u → Regular v → Regular (u+v)
  | neg {u} : Regular u → Regular (-u)
  | mul {u v} : Regular u → Stable v → Regular (v*u)
  | carry {ι : Type} [Fintype ι] {A : ι → ι → Poly} {g q : ι → Poly}
      (h : Carries A g q) (c : ∀ i j, Calm (A i j)) (s : ∀ i j, Stable (A i j))
      (r : ∀ i, Regular (g i)) (i : ι) :
      Regular (q i)

section
variable {u : Poly}

namespace Regular
lemma ok (h : Regular u) : Supp u ∧ Mild u := by
  induction h with
  | seed _ m _ w s => exact ⟨s, m w⟩
  | zero => exact ⟨.zero, .zero⟩
  | add _ _ h g => exact ⟨h.1.add g.1, h.2.add g.2⟩
  | neg _ h => exact ⟨h.1.neg, h.2.neg⟩
  | mul _ s h => exact ⟨h.1.mul, h.2.mul s.bound⟩
  | carry h c _ _ i ih => exact ⟨h.supp i, h.mild c (fun i => (ih i).2) i⟩

lemma supp (h : Regular u) : Supp u := h.ok.1
lemma mild (h : Regular u) : Mild u := h.ok.2

lemma sum {β : Type} {s : Finset β} {f : β → Poly} (h : ∀ i, Regular (f i)) :
    Regular (∑ i ∈ s, f i) :=
  Finset.sum_induction _ Regular (fun _ _ => add) zero (fun i _ => h i)

lemma dir (h : Regular u) : ∀ a, Regular (dir a u) := by
  induction h with
  | seed f m d w s =>
    have b j : Regular (std j (f w)) := by
      have t : Supp (std j (f w)) := by rw [std_eq]; exact .sum fun _ => (s.diff _).mul
      rw [d] at t ⊢
      exact seed f m d _ t
    intro a
    rw [dir_eq]
    apply sum; intro i
    rw [← jac_std i]
    exact (sum fun j =>
      (b j).mul (stable_jacP ..)).mul (stable_fr ..)
  | zero => intro a; rw [map_zero]; exact zero
  | add _ _ h g => intro a; rw [map_add]; exact add (h a) (g a)
  | neg _ h => intro a; rw [map_neg]; exact neg (h a)
  | mul h v g => intro a; rw [product]; exact add (h.mul (v.dir a)) ((g a).mul v)
  | carry h c s r i ih =>
    intro a
    refine carry h.deriv (coupled_calm c calm_D_br) (coupled_stable s (stable_br 0)) ?_ (i, a)
    exact fun _ => (ih _ _).add (sum fun _ => (carry h c s r _).mul ((s _ _).dir _))

lemma diff (h : Regular u) (i) : Regular (diff i u) := by
  rw [← back_dir]
  exact sum fun _ => (h.dir _).mul (stable_back _ _)

end Regular

lemma Regular.std (h : Regular u) (i) : Regular (std i u) := by
  rw [std_eq]; exact .sum fun _ => (h.diff _).mul (stable_jinv _ _)

lemma Faint.derivative (h : Faint u) (g : Regular u) (i) : Faint (diff i u) :=
  h.diff_of_mild g.supp i (g.diff i).mild ((g.diff i).diff i).mild

lemma Faint.dir (h : Faint u) (g : Regular u) (i) : Faint (dir i u) := by
  rw [dir_eq]; exact .sum fun _ => (h.derivative g _).mul (stable_fr _ _).bound

lemma Faint.std (h : Faint u) (g : Regular u) (i) : Faint (std i u) := by
  rw [std_eq]; exact .sum fun _ => (h.derivative g _).mul (stable_jinv _ _).bound

end

/-! ## Screen layers

Our three layers are measure bounds for supported fields:
`Middle` is spacetime L²; `Plus` controls after paying a Hardy weight;
`Minus` allows spending one screen derivative or one Hardy weight
on the field. Bounds are at the low loss rate, so a factor of the
inverse weight slope (`lam⁻¹`) is a strict gain.
-/

section

structure Middle (a : N) (u : Poly) : Prop where
  supp : Supp u
  norm : H.norm u ≼ a

def Plus (a : N) (u : Poly) := Middle a (W*u)

/-- Negative layer by representation. -/
def Minus (a : N) (u : Poly) :=
  ∃ y : Poly, ∃ x : Fin 2 → Poly, Middle a y ∧ (∀ i, Middle a (x i)) ∧
    u = W * y + ∑ i, E i (x i)

variable {a b : N} {u v : Poly}

namespace Middle

lemma mono (h : Middle a u) (e : a ≼ b) : Middle b u := ⟨h.supp, h.norm.trans e⟩

lemma zero : Middle a 0 := ⟨.zero, .norm_zero⟩

lemma add (h : Middle a u) (g : Middle a v) : Middle a (u+v) :=
  ⟨h.supp.add g.supp, h.norm.norm_add g.norm⟩

lemma neg (h : Middle a u) : Middle a (-u) := ⟨h.supp.neg, h.norm.norm_neg⟩

lemma sub (h : Middle a u) (g : Middle a v) : Middle a (u-v) := by
  rw [sub_eq_add_neg]; exact h.add g.neg

lemma sum {u : ι → Poly} (h : ∀ i, Middle a (u i)) : Middle a (∑ i, u i) :=
  ⟨.sum (fun i => (h i).supp), .norm_sum (fun i => (h i).norm)⟩

lemma mul (h : Middle a u) (c : Calm v) : Middle a (v*u) :=
  ⟨h.supp.mul, h.norm.norm_mul c⟩

lemma test_norm (h : Middle a u) {m} (t : TestEnergy m) : m.norm u ≼ a :=
  (t.norm _).trans h.norm

lemma pair (h : Middle a u) (g : Middle b v) {m} (t : TestEnergy m) :
    m.read (u*v) ≼ a*b := m.pair (h.test_norm t) (g.test_norm t)

end Middle

namespace Plus

lemma middle (h : Plus a u) : Middle a (W*u) := h

lemma supp (h : Plus a u) : Supp u :=
  reshrink u ▸ h.middle.supp.mul

lemma zero : Plus a 0 := by rw [Plus, mul_zero]; exact .zero

lemma add (h : Plus a u) (g : Plus a v) : Plus a (u+v) := by
  rw [Plus, mul_add]; exact .add h g

lemma neg (h : Plus a u) : Plus a (-u) := by rw [Plus, mul_neg]; exact .neg h

lemma mul (h : Plus a u) (c : Calm v) : Plus a (v*u) := by
  rw [Plus, mul_left_comm]; exact .mul h c

lemma times (h : Plus a u) (c : First v) : Middle a (v*u) := by
  have m := h.middle.mul c.shrunk
  rwa [mul_comm shrink, mul_assoc, reshrink] at m

end Plus

namespace Minus

lemma supp (h : Minus a u) : Supp u := by
  obtain ⟨y, x, hy, hx, rfl⟩ := h
  exact hy.supp.mul.add (.sum fun i => (hx i).supp.dir _)

lemma mono (h : Minus a u) (e : a ≼ b) : Minus b u := by
  obtain ⟨y, x, hy, hx, rfl⟩ := h
  exact ⟨y, x, hy.mono e, fun i => (hx i).mono e, rfl⟩

lemma zero : Minus a 0 := ⟨0, fun _ => 0, .zero, fun _ => .zero, by simp⟩

lemma add (h : Minus a u) (g : Minus a v) : Minus a (u+v) := by
  obtain ⟨y, x, hy, hx, rfl⟩ := h
  obtain ⟨z, w, hz, hw, rfl⟩ := g
  refine ⟨y+z, fun i => x i + w i, hy.add hz, fun i => (hx i).add (hw i), ?_⟩
  simp only [mul_add, map_add, Finset.sum_add_distrib]; abel

lemma neg (h : Minus a u) : Minus a (-u) := by
  obtain ⟨y, x, hy, hx, rfl⟩ := h
  refine ⟨-y, fun i => -x i, hy.neg, fun i => (hx i).neg, ?_⟩
  simp only [mul_neg, map_neg, Finset.sum_neg_distrib]; abel

lemma sub (h : Minus a u) (g : Minus a v) : Minus a (u-v) := by
  rw [sub_eq_add_neg]; exact h.add g.neg

lemma sum {u : ι → Poly} (h : ∀ i, Minus a (u i)) : Minus a (∑ i, u i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero (fun i _ => h i)

end Minus

lemma Middle.e (h : Middle a u) (i) : Minus a (E i u) := by
  refine ⟨0, fun j => if i=j then u else 0, .zero, fun j => ?_, ?_⟩
  · dsimp only; split; assumption; exact .zero
  · simp [apply_ite (E _)]

lemma Middle.weight (h : Middle a u) : Minus a (W*u) :=
  ⟨u, fun _ => 0, h, fun _ => .zero, by simp⟩

lemma Minus.of_shrink (h : Middle a (shrink*u)) : Minus a u := unshrink u ▸ h.weight

lemma Middle.minus (h : Middle a u) : Minus a u :=
  .of_shrink (h.mul shrink_calm)

lemma Middle.times (h : Middle a u) (c : First v) : Minus a (v*u) :=
  .of_shrink (by rw [← mul_assoc]; exact h.mul c.shrunk)

lemma Plus.times_second (h : Plus a u) (c : Second v) : Minus a (v*u) :=
  .of_shrink (by rw [← mul_assoc]; exact h.times c.shrunk)

lemma Minus.mul (h : Minus a u) (c : Gentle v) : Minus a (v*u) := by
  obtain ⟨y, x, hy, hx, rfl⟩ := h
  rw [mul_add, mul_left_comm v W, Finset.mul_sum]
  refine (hy.mul c.calm).weight.add (.sum fun i => ?_)
  rw [eq_sub_of_add_eq' (product (E i) v (x i)).symm]
  exact (((hx i).mul c.calm).e _).sub ((hx i).times (c.deriv _))

/-! ### Transport gain on the three layers -/

variable {A : ι → ι → Poly} {q g : ι → Poly}

lemma Carries.middle (h : Carries A g q) (c : ∀ i j, Calm (A i j))
    (m : ∀ i, Middle a (g i)) (i) :
    Middle (lam⁻¹ * a) (q i) :=
  let ⟨j, e⟩ := transport h c i
  ⟨h.supp i, (e.trans (m j).norm).gain⟩

lemma relax_gain : lam⁻¹ * a ≼ a := lam_inv.mul_left .self

/-- Also for any weight with calm D-log derivative. -/
lemma Carries.weighted (h : Carries A g q) (c : ∀ i j, Calm (A i j))
    {r w : Poly} (e : D w = r*w) (k : Calm r)
    (m : ∀ i, Middle a (w * g i)) (i) :
    Middle (lam⁻¹ * a) (w * q i) := by
  classical
  let B := fun i j => (if i = j then r else 0) + A i j
  have calm (i j) : Calm (B i j) := by
    refine Small.add ?_ (c i j)
    split; exact k; exact Small.zero
  refine Carries.middle (q := fun j => w * q j) ?_ calm m i
  refine ⟨fun j => (h.supp j).mul, fun j => ?_⟩
  simp only [B, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  rw [product, e, mul_assoc, h.eq, mul_add, Finset.mul_sum, add_assoc]
  simp only [mul_left_comm w (A ..)]

end

/-! ### Negative transport

Write source as W times a middle field, plus a sum of screen derivatives.
For the latter, take the screen derivatives *outside* a coupled transport
solver: the connection correction is determined by the commutator of D
and E. This leaves errors of the first type, W times a middle field,
transported as such because the log drift of W is controlled.
-/

variable {A : ι → ι → Poly} {g q : ι → Poly} {a : N}

def conn (a b : Fin 2) := -br 0 (screen b) (screen a)

lemma gent_conn (a b) : Gentle (conn a b) := (gentle_DE b a).neg

def correction (A : ι → ι → Poly) (x : ι × Fin 2 → Poly) (i : ι) :=
  (∑ a, ∑ j, E a (A i j) * x (j, a)) + ∑ a, ∑ b, E a (conn a b) * x (i, b)

lemma divergence_transport {x f : ι × Fin 2 → Poly}
    (h : Carries (coupled A conn) f x) :
    Carries A (fun i => correction A x i + ∑ a, E a (f (i, a)))
      (fun i => ∑ a, E a (x (i, a))) := by
  refine ⟨fun _ => .sum fun _ => (h.supp _).dir _, fun i => ?_⟩
  simp only [map_sum, bracket_E, h.eq, coupled_eq, map_add, product,
    Finset.sum_add_distrib, correction, Finset.mul_sum]
  have e : (∑ a, ∑ b, conn a b * E a (x (i, b))) =
      -(∑ a, ∑ b, br 0 (screen a) (screen b) * E b (x (i, a))) := by
    rw [Finset.sum_comm]
    simp only [conn, neg_mul, Finset.sum_neg_distrib]
  have e' : (∑ j, ∑ a, A i j * E a (x (j, a))) = _ :=
    Finset.sum_comm
  rw [e, e']
  abel

lemma correction_mid {x : ι × Fin 2 → Poly} (c : ∀ i j, Gentle (A i j))
    (m : ∀ y, Middle a (x y)) (i) :
    Middle a (shrink * correction A x i) := by
  simp only [correction, mul_add, Finset.mul_sum, ← mul_assoc]
  exact .add
    (.sum fun _ => .sum fun _ => (m _).mul ((c _ _).deriv _).shrunk)
    (.sum fun _ => .sum fun _ => (m _).mul ((gent_conn _ _).deriv _).shrunk)

lemma Carries.minus (h : Carries A g q) (c : ∀ i j, Gentle (A i j))
    (m : ∀ i, Minus a (g i)) (i) :
    Minus (lam⁻¹ * a) (q i) := by
  choose y f my mf e using m
  obtain ⟨x, t⟩ := exists_carries (coupled A conn)
    (g := fun z => f z.1 z.2) (fun _ => (mf _ _).supp)
  have cm (i j) := (c i j).calm
  have mx := t.middle (coupled_calm cm (fun _ _ => (gent_conn _ _).calm))
    (fun _ => mf _ _)
  let d := ∑ k, E k (x (i, k))
  -- Minus representation: the differentiated solution and the
  -- W-times-middle remainder.
  refine ⟨shrink * (q i - d), _, ?_, fun k => mx (i, k), ?_⟩
  · refine (h.sub (divergence_transport t)).weighted cm D_shrink drift_calm.neg ?_ i
    intro j
    rw [e j, add_sub_add_right_eq_sub, mul_sub, reshrink]
    exact (my j).sub (correction_mid c (fun z => (mx z).mono relax_gain) j)
  · rw [unshrink]
    exact (sub_add_cancel _ _).symm

/-! ### Pairing -/

variable {b : N} {u v : Poly}

/-- Block input control: buys the Positive layer by Hardy, and has enough
additional control to test against the Minus layer. The D derivative
bound (in test norm only) helps pay some terms directly. -/
structure Band (a : N) (u : Poly) : Prop where
  mid : Middle a u
  scr (i) : Middle a (E i u)
  deriv : I.norm (D u) ≼ a

lemma Band.supp (h : Band a u) : Supp u := h.mid.supp

lemma Band.plus (h : Band a u) : Plus a u :=
  ⟨h.supp.mul, hardy h.supp h.mid.norm (fun i => (h.scr i).norm)⟩

lemma pair_screen {m} (t : TestEnergy m) (s : Supp u) (v : Poly) (i) :
    m.read (E i u * v) =
    -m.read (u * (traceP (screen i) * v)) - m.read (u * E i v) := by
  have e := t.ibp i (u := u * v) s.mul'
  rw [product, map_add, mul_left_comm (traceP _)] at e
  exact eq_sub_of_add_eq e

lemma Minus.pair (h : Minus a u) (g : Band b v) {m} (t : TestEnergy m) :
    m.read (u*v) ≼ a*b := by
  obtain ⟨y, x, hy, hx, rfl⟩ := h
  rw [add_mul, map_add, mul_comm W, mul_assoc, Finset.sum_mul, map_sum]
  refine (hy.pair g.plus.middle t).add (.sum fun i => ?_)
  rw [pair_screen t (hx i).supp]
  exact ((hx i).pair (g.mid.mul (calm_trace _)) t).neg.sub ((hx i).pair (g.scr i) t)

end Weak
end

/-! ## Diagram estimates

Apply the three-layer bounds to axial circuits. A longitudinal
integration gives a gain; on taking D, lose the gain but remain
in the same layer. `Trail` records exactly this behavior at the
negative layer.
-/

section
namespace Weak

open Axial
variable [Run]

section

variable {n : ℕ}

def mat (A : DMat n) (i j : Fin n) := liftCF (A.ent i j).val

/-- Implementation in the rectangle algebra. -/
def op : Ops Poly where
  mul c x := liftCF c.val * x
  reg i := std i
  der i := dir i
  sol A := carry (mat A)

lemma mat_soft (A : DMat n) (i j) : Gentle (mat A i j) := (Tag.coef (A.good ..)).gentle

lemma mat_calm (A : DMat n) (i j) : Calm (mat A i j) := (mat_soft A i j).calm

lemma mat_stable (A : DMat n) (i j) : Stable (mat A i j) := stable_coef _

lemma sol_ok (A : DMat n) {x} (s : ∀ j, Supp (x j)) :
    Carries (mat A) x (op.sol A x) := carry_ok _ s

end

structure Track (a : N) (u : Poly) : Prop where
  val : Middle (lam⁻¹ * a) u
  der : Middle a (D u)

structure Trail (a : N) (u : Poly) : Prop where
  val : Minus (lam⁻¹ * a) u
  der : Minus a (D u)

variable {a : N} {u v : Poly}

lemma Track.times (h : Track a u) (c : First v) (d : First (D v)) : Trail a (v*u) where
  val := h.val.times c
  der := by rw [product]; exact ((h.val.times d).mono relax_gain).add (h.der.times c)

lemma Trail.weak (h : Trail a u) : Minus a u := h.val.mono relax_gain

lemma Trail.mul (h : Trail a u) (c : Gentle v) (d : Gentle (D v)) : Trail a (v*u) where
  val := h.val.mul c
  der := by rw [product]; exact (h.weak.mul d).add (h.der.mul c)

lemma Track.zero : Track a 0 := ⟨.zero, by rw [map_zero]; exact .zero⟩

lemma Track.add (h : Track a u) (g : Track a v) : Track a (u+v) :=
  ⟨h.val.add g.val, by rw [map_add]; exact h.der.add g.der⟩

lemma Track.neg (h : Track a u) : Track a (-u) :=
  ⟨h.val.neg, by rw [map_neg]; exact h.der.neg⟩

lemma Trail.zero : Trail a 0 := ⟨.zero, by rw [map_zero]; exact .zero⟩

lemma Trail.add (h : Trail a u) (g : Trail a v) : Trail a (u+v) :=
  ⟨h.val.add g.val, by rw [map_add]; exact h.der.add g.der⟩

lemma Trail.neg (h : Trail a u) : Trail a (-u) :=
  ⟨h.val.neg, by rw [map_neg]; exact h.der.neg⟩

variable {n : ℕ}

lemma track_sol (A : DMat n) {x} (m : ∀ j, Middle a (x j)) (i) :
    Track a (op.sol A x i) := by
  have h := sol_ok A (fun j => (m j).supp)
  have z := h.middle (mat_calm A) m
  refine ⟨z i, ?_⟩
  rw [h.eq]
  exact .add (.sum fun j => ((z j).mul (mat_calm A _ _)).mono relax_gain) (m i)

lemma trail_sol (A : DMat n) {x} (m : ∀ j, Minus a (x j)) (i) :
    Trail a (op.sol A x i) := by
  have h := sol_ok A (fun j => (m j).supp)
  have z := h.minus (mat_soft A) m
  refine ⟨z i, ?_⟩
  rw [h.eq]
  exact .add (.sum fun j => ((z j).mul (mat_soft A _ _)).mono relax_gain) (m i)

lemma trail_int (m : Minus a u) : Trail a (op.int u) :=
  trail_sol (n := 1) 0 (fun _ => m) 0

lemma mat_zero (i j) : mat (0 : DMat n) i j = 0 := by
  apply (rep_coef (0 : Coef)).eq Rep.zero
  rw [Coef.val_zero]
  exact Ev.all fun _ => rfl

lemma D_int (s : Supp u) : D (op.int u) = u := by
  unfold Ops.int
  rw [(sol_ok (n := 1) 0 (fun _ => s)).eq]
  simp [mat_zero]

/-- Bounds interpreting the block grammar. In particular, Track and Trail
are the integrated-middle and integrated-minus bounds respectively. -/
def Tier (a : N) : Layer → Poly → Prop
  | .w0 => Plus a
  | .w1 | .mild => Middle a
  | .w2 => Minus a
  | .i1 => Track a
  | .i2 | .tail => Trail a

variable {l r : Layer}

lemma Tier.zero : Tier a l 0 := by cases l <;> unfold Tier <;> exact .zero

lemma Tier.add (h : Tier a l u) (g : Tier a l v) : Tier a l (u+v) := by
  cases l <;> unfold Tier <;> exact .add h g

lemma Tier.neg (h : Tier a l u) : Tier a l (-u) := by
  cases l <;> unfold Tier <;> exact .neg h
lemma Tier.mul {k} {c : Coef} (m : Layer.Mul k l r) (g : c.In k) (h : Tier a l u) :
    Tier a r (op.mul c u) := by
  have t := Tag.coef g
  cases m with
  | d0 => exact Plus.mul h t.gentle.calm
  | d1 => exact Middle.mul h t.gentle.calm
  | d2 => exact Minus.mul h t.gentle
  | B0 => exact Plus.times h t.first
  | B1 => exact Middle.times h t.first
  | S0 => exact Plus.times_second h t.second
  | mild0 => exact Plus.times h t.first'
  | mild1 => exact Middle.mul h t.calm
  | tail1 => exact Track.times h t.first t.d.first
  | tail2 => exact Trail.mul h t.gentle t.d.gentle

lemma Tier.sol (m : Layer.Sol l r) (A : DMat n) {x} (h : ∀ i, Tier a l (x i)) (i) :
    Tier a r (op.sol A x i) := by
  cases m with
  | w0 =>
    have t := sol_ok A (fun j => Plus.supp (h j))
    exact (t.weighted (mat_calm A) D_W drift_calm h i).mono relax_gain
  | w1 => exact (track_sol A h i).val.mono relax_gain
  | w2 => exact (trail_sol A h i).weak
  | i1 => exact track_sol A h i
  | i2 => exact trail_sol A h i

lemma tier {ι : Type} {q : ι → Poly} (p : ∀ i, Band a (q i))
    {e} (h : Fits l e) : Tier a l (op.eval q e) := by
  induction h with
  | var i => rw [Ops.eval_var]; exact (p i).plus
  | screen k i => simp only [Ops.E, Ops.eval_der, Ops.eval_var]; exact (p i).scr k
  | screen2 j k i =>
    simp only [Ops.E, Ops.eval_der, Ops.eval_var]
    exact ((p i).scr k).e j
  | zero => rw [Ops.eval_zero]; exact .zero
  | add _ _ ih ig => rw [Ops.eval_add]; exact ih.add ig
  | neg _ ih => rw [Ops.eval_neg]; exact ih.neg
  | mul m c _ ih => rw [Ops.eval_mul]; exact Tier.mul m c ih
  | sol m A _ i ih => rw [Ops.eval_sol]; exact Tier.sol m A ih i

/-! ## Block multiplier estimate

A source splits into a term paid directly in test energy and a
negative-layer trail (still containing at least one integration).
-/

def Split (a : N) (u : Poly) : Prop :=
  ∃ x y, I.norm x ≼ a ∧ Trail a y ∧ u = x+y

lemma Split.cheap (h : I.norm u ≼ a) : Split a u :=
  ⟨_, 0, h, .zero, (add_zero _).symm⟩

lemma Middle.split (h : Middle a u) : Split a u := .cheap (h.test_norm test_I)

lemma Trail.split (h : Trail a u) : Split a u :=
  ⟨0, _, .norm_zero, h, (zero_add _).symm⟩

lemma Split.add (h : Split a u) (g : Split a v) : Split a (u+v) := by
  obtain ⟨x, y, hx, hy, rfl⟩ := h
  obtain ⟨z, w, hz, hw, rfl⟩ := g
  exact ⟨_, _, hx.norm_add hz, hy.add hw, by abel⟩

lemma Split.neg (h : Split a u) : Split a (-u) := by
  obtain ⟨x, y, hx, hy, rfl⟩ := h
  exact ⟨_, _, hx.norm_neg, hy.neg, by abel⟩

lemma Split.sub (h : Split a u) (g : Split a v) : Split a (u-v) := by
  rw [sub_eq_add_neg]; exact h.add g.neg

lemma Split.mul (h : Split a u) (c : Gentle v) (d : Gentle (D v)) :
    Split a (v*u) := by
  obtain ⟨x, y, hx, hy, rfl⟩ := h
  exact ⟨_, _, hx.norm_mul c.calm, hy.mul c d, mul_add ..⟩

/-- Pay a trail by moving D onto it. When D hits the exponential,
its slope cancels the integration gain. -/
lemma Trail.pay (h : Trail a u) (g : Band a v) :
    I.read (u * D v) ≼ a^2 := by
  have e := ibp_D (u := u*v) g.supp.mul
  rw [product, map_add, ← mul_assoc] at e
  rw [eq_sub_of_add_eq' e, pow_two]
  refine (Costs.sub ?_ ((h.weak.mul gentle_trace).pair g test_I)).sub
    (h.der.pair g test_I)
  simpa only [← mul_assoc, mul_inv_cancel₀ lam_pos.ne', one_mul] using
    (Costs.refl lam).mul (h.val.pair g test_H)

lemma Split.pay (h : Split a u) (g : Band a v) :
    I.read (u * D v) ≼ a^2 := by
  obtain ⟨x, y, hx, hy, rfl⟩ := h
  rw [add_mul, map_add]
  refine Costs.add ?_ (hy.pay g)
  rw [pow_two]
  exact I.pair hx g.deriv

lemma Split.twice (h : Split a u) : Split a (2*u) := by rw [two_mul]; exact h.add h

/-- Price [D,L] terms using a Split estimate on 2L u itself. -/
lemma commute (w : Band a u) (l : Split a (2 * L u)) (y : Poly)
    (h : Split a (D (2 * L u) - y)) :
    Split a (2 * L (D u) - y) := by
  suffices k : Split a (2 * (D (L u) - L (D u))) by
    convert h.sub k using 1
    rw [two_mul, two_mul, two_mul, map_add]
    abel
  rw [D, L, bracket, sum_frame, mul_add, mul_add]
  refine .add (.add ?_ ?_) ?_
  · exact (Split.cheap (w.deriv.norm_mul (calm_D_br 1 0))).twice
  · rw [mul_left_comm]
    exact l.mul gentle_DL gentle_d_DL
  · exact (Middle.split (.sum fun i => (w.scr i).mul (calm_D_br _ _))).twice

/-- Screen integration by parts modulo acceptable errors. -/
lemma screen_test (w : Band a u) (i) :
    (I.read (D ((E i u)^2)) + 2 * I.read (E i (E i u) * D u)) ≼ a^2 := by
  rw [pair_screen test_I (w.scr i).supp, square, bracket_E]
  have herr := I.pair ((w.scr i).test_norm test_I)
    (w.deriv.norm_mul (calm_trace (screen i)))
  have hm : Middle a (∑ j, br 0 (screen i) (screen j) * E j u) :=
    .sum fun _ => (w.scr _).mul (calm_D_br _ _)
  rw [mul_assoc, I.read_two, mul_add (E i u), map_add, pow_two]
  convert Costs.two.mul_left (((w.scr i).pair hm test_I).sub herr) using 1
  ring

def gauge (u : Poly) : Option (Fin 2) → N
  | none => I.norm (D u)
  | some i => H.norm (E i u)

/-- Multiplier estimate: the equation in R1 form gives a coercivity
gain of lam on all the (squared) gauge sizes. Test against `2 D u`
in I; Split terms absorb at squared size a², and the screen-test
calculation handles the Laplacian. -/
lemma energy (w : Band a u)
    (h : Split a (2 * L (D u) - ∑ i, E i (E i u))) :
    ∀ k, lam * gauge u k ^ 2 ≼ a^2 := by
  let t := I.read (L ((D u)^2))
  let s := fun i => I.read (D ((E i u)^2))
  have b : 2 * t + (∑ i, s i) ≼ a^2 := by
    convert (Costs.two.mul_left (h.pay w)).add
      (Costs.sum (s := Finset.univ) (screen_test w)) using 1
    unfold t s
    have e : L ((D u)^2) = (2 * L (D u)) * D u := by rw [square]; ring
    rw [e, sub_mul, map_sub, Finset.sum_mul, map_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  -- Both boundary-coercive contributions are nonnegative; bound each.
  obtain ⟨ts, ct⟩ := coerce_L (u := (D u)^2) (w.supp.dir 0).sq .sq
  have cs i := coerce_D (w.scr i).supp.sq .sq
  have ss (i) : 0 ≤ s i := (cs i).1
  rintro (_|i)
  · rw [gauge, I.sq]
    refine ct.trans (b.smaller ts ?_)
    exact (le_mul_of_one_le_left ts one_le_two).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => ss i))
  · rw [gauge, H.sq]
    refine (cs i).2.trans (b.smaller (ss i) ?_)
    exact (Finset.single_le_sum (fun i _ => ss i) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left (mul_nonneg zero_le_two ts))

variable {q : Fin n → Poly} (B : Block n)

lemma direct_terms (w : ∀ i, Band a (q i)) (i) :
    Split a (B.direct.mv op q i) ∧ Split a (D (B.direct.mv op q i)) := by
  let b := fun j => liftCF (B.direct.ent i j).val
  have c (j) : Tag 2 .b (b j) := Tag.coef (B.direct.good i j)
  change Split a (∑ j, b j * q j) ∧ Split a (D (∑ j, b j * q j))
  refine ⟨Middle.split (.sum fun j => (w j).mid.mul (c j).calm), ?_⟩
  simp only [map_sum, product]
  exact .cheap (.norm_sum fun j =>
    (((w j).mid.mul (c j).d.calm).test_norm test_I).norm_add ((w j).deriv.norm_mul (c j).calm))

lemma lower_terms (w : ∀ i, Band a (q i)) (i) :
    Split a (B.lower op q i) ∧ Split a (D (B.lower op q i)) := by
  have m : Middle a _ := tier w (B.fits_mild i)
  have t : Trail a _ := tier w (B.fits_tail i)
  have g := m.minus.add t.weak
  rw [Block.lower, map_add, D_int g.supp]
  exact ⟨(direct_terms B w i).1.add (trail_int g).split,
    (direct_terms B w i).2.add (m.split.add t.split)⟩

lemma lap_minus (w : Band a u) : Minus a (op.lap u) :=
  .sum fun j => (w.scr j).e j

/-- Split the right side of the differentiated equation after commuting D. -/
lemma R1 (w : ∀ i, Band a (q i)) (i) (g : Split a (B.op op q i))
    (d : Split a (D (B.op op q i))) :
    Split a (2 * L (D (q i)) - op.lap (q i)) := by
  have l := lap_minus (w i)
  have e : 2 * L (q i) =
      B.op op q i + (op.int (op.lap (q i)) + B.lower op q i) := by
    rw [Block.op, Block.rhs, sub_add_cancel, two_mul]; rfl
  apply commute (w i)
  · rw [e]
    exact g.add ((trail_int l).split.add (lower_terms B w i).1)
  · rw [e, map_add, map_add, D_int l.supp]
    convert d.add (lower_terms B w i).2 using 1
    abel

/-! ### Absorb and test negligibility

Use the largest among the D test norm and both screen bulk norms.
If sources are tiny and this size is not, all bounds apply at this size,
and the coercive gain gives a contradiction.
-/

lemma band_of_gauge (s : Supp u) (h : ∀ l, gauge u l ≼ a) : Band a u where
  mid := ⟨s, (d_weight s).drop.trans (h none)⟩
  scr i := ⟨s.dir _, h (some i)⟩
  deriv := h none

lemma faint_split (ha : 1 ≼ₖ a) (h : Faint u) : Split a u :=
  .cheap ((I_norm _).trans ((faint_H.mp h).soft ha))

/-- A diagonal axial block has trivial kernel modulo negligible fields,
provided its defect and D derivative are negligible. -/
lemma block_faint (s : ∀ i, Supp (q i))
    (g : ∀ i, Faint (B.op op q i)) (d : ∀ i, Faint (D (B.op op q i))) (j) :
    Faint (q j) := by
  obtain ⟨⟨i, l⟩, hi⟩ := largest (fun x : Fin n × _ => gauge (q x.1) x.2) (j, none)
  let a := gauge (q i) l
  have w k : Band a (q k) := band_of_gauge (s k) fun t => hi (k, t)
  suffices h : Tiny a from faint_H.mpr (h.of_costs (w j).mid.norm.coarse)
  intro ha
  have e := energy (w i) (R1 B w i (faint_split ha (g i)) (faint_split ha (d i)))
  have z : a = 0 := sq_eq_zero_iff.mp (e l).absorb
  rw [z] at ha
  exact Tiny.zero ha

end Weak
end

/-! ## Compatibility calculus

We exploit axial reduction's certificates. To transfer its local
identities (`local_zero`), the external circuit evaluation is compared with evaluation
on representatives. Its inverse relations also hold exactly here.
The compatibility errors at finite accuracy remain, but are negligible
on regular inputs. This setting (supported moderate fields modulo
negligible ones) allows differentiation despite the use of negative
norms *inside* each diagonal block.
-/

section
namespace Weak

open Axial Set

variable [Run]

variable {ι : Type} {u : ι → Poly}

def instOp : ℋ (Ops (X 4 → ℝ)) := {
  mul c x := c.val box * x
  reg i := box.reg i
  der i := box.der i
  sol A := solver box rect zone fun i j => (A.ent i j).val box
}

lemma inst_on [Cur] (v : box.Valid) {U} (o : IsOpen U) (s : U ⊆ box.dom) :
    instOp.On box U :=
  ⟨v, o, s, fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩

/-- Regularity and compatibility with representatives persist through circuits. -/
lemma eval_rep {g : ℋ (ι → X 4 → ℝ)} (h : ∀ i, Regular (u i))
    (r : ∀ i, Rep (u i) (g i)) (e : Circuit ι) :
    Regular (op.eval u e) ∧ Rep (op.eval u e) (instOp.eval g e) := by
  induction e using Circuit.induction with
  | var i => simp only [Ops.eval_var]; exact ⟨h i, r i⟩
  | zero => simp only [Ops.eval_zero]; exact ⟨.zero, .zero⟩
  | add _ _ x y => simp only [Ops.eval_add]; exact ⟨x.1.add y.1, x.2.add y.2⟩
  | neg _ x => simp only [Ops.eval_neg]; exact ⟨x.1.neg, x.2.neg⟩
  | mul c _ x => simp only [Ops.eval_mul]; exact ⟨x.1.mul (stable_coef c), (rep_coef c).mul x.2⟩
  | reg i _ x => simp only [Ops.eval_reg]; exact ⟨x.1.std i, x.2.std i⟩
  | der i _ x => simp only [Ops.eval_der]; exact ⟨x.1.dir i, x.2.dir i⟩
  | sol A t i x =>
    simp only [Ops.eval_sol]
    have s j := (x j).1.supp
    refine ⟨.carry (sol_ok A s) (mat_calm _) (mat_stable _) (fun j => (x j).1) i, ?_⟩
    exact carry_rep (M := fun i j => (A.ent i j).val box) (f := fun j => instOp.eval g (t j))
      (fun _ _ => rep_coef _) (mat_calm A) (fun j => (x j).2) s i

lemma eval_reg (h : ∀ i, Regular (u i)) (e : Circuit ι) : Regular (op.eval u e) := by
  exact (eval_rep (g := fun i => raw (u i)) h (fun i => rep _) e).1

lemma eval_faint (f : ∀ i, Regular (u i) ∧ Faint (u i)) (e : Circuit ι) :
    Faint (op.eval u e) := by
  have h := fun i => (f i).1
  induction e using Circuit.induction with
  | var i => rw [Ops.eval_var]; exact (f i).2
  | zero => rw [Ops.eval_zero]; exact .zero
  | add _ _ x y => rw [Ops.eval_add]; exact x.add y
  | neg _ x => rw [Ops.eval_neg]; exact x.neg
  | mul c _ x => rw [Ops.eval_mul]; exact x.mul (stable_coef c).bound
  | reg i _ x => rw [Ops.eval_reg]; exact x.std (eval_reg h _) i
  | der i _ x => rw [Ops.eval_der]; exact x.dir (eval_reg h _) i
  | sol A t i x =>
    rw [Ops.eval_sol]
    exact (sol_ok A (fun j => (eval_reg h (t j)).supp)).faint (mat_calm _) x i

lemma local_zero (h : ∀ i, Regular (u i)) {e} (z : LocalZero e) :
    op.eval u e = 0 := by
  obtain ⟨s, z⟩ := z
  let g : ℋ (ι → X 4 → ℝ) := fun i => raw (u i)
  have r := fun e => (eval_rep (g := g) h (fun i => rep _) e).2
  have c : Ev (∀ i : ↥s, Near rect (instOp.eval g i)) :=
    Filter.eventually_all.mpr fun _ => (r _).reg
  refine (r e).eq Rep.zero ?_
  evt [box_valid, sub_box, c] with v m c
  let set := {x | ∀ i : ↥s, CAt ⊤ (instOp.eval g i) x}
  have sub : rect ⊆ box.dom ∩ interior set := fun x hx =>
    ⟨m hx, mem_interior_iff_mem_nhds.mpr (Filter.eventually_all.mpr fun i => c i x hx)⟩
  exact (z (inst_on v (v.open_dom.inter isOpen_interior) inter_subset_left) g
    (fun i hi x hx => ((show x ∈ set from interior_subset hx.2) ⟨i, hi⟩).lower le_top)).mono sub

lemma defect_bound {c} (hc : c ∈ defects) (p) :
    Tiny (atP p (liftCF c.val)) := by
  obtain ⟨i, e⟩ := hc
  apply Tiny.of_all
  intro n
  rw [(rep_coef _).eval]
  change _ ≤ (nx Run.K.val ^ n)⁻¹
  pointify
  evt [Run.funds.acc n, p.dom, p.enlarge, box_valid] with h d m v
  rw [e _ v d, ← Real.norm_eq_abs]
  exact (norm_le_pi_norm ..).trans (h _ m)

lemma left_inv {n} (A : DMat n) {x} (s : ∀ i, Supp (x i)) :
    op.sol A (op.long A x) = x := by
  have r i : Supp (op.long A x i) :=
    ((s i).dir 0).sub (.sum fun j => (s j).mul)
  apply (sol_ok A r).unique _ (mat_calm A)
  refine ⟨s, fun i => ?_⟩
  change _ = _ + (D (x i) - ∑ j, mat A i j * x j)
  abel

lemma right_inv {n} (A : DMat n) {x} (s : ∀ i, Supp (x i)) (i) :
    op.long A (op.sol A x) i = x i := by
  change D _ - (∑ j, mat A i j * _) = _
  rw [(sol_ok A s).eq]
  abel

/-- Hence Fault suffices: certifiably vanishing expressions are faint. -/
lemma fault (h : ∀ i, Regular (u i)) {e} (z : Fault defects ∅ e) : Faint (op.eval u e) := by
  induction z with
  | hyp m => cases m
  | exact z => rw [local_zero h z]; exact .zero
  | defect hc e =>
    rw [Ops.eval_mul]; exact .point_mul (defect_bound hc) (eval_reg h e).mild
  | left A x j =>
    simp only [Ops.eval_sub, Ops.eval_sol, Ops.eval_long]
    rw [left_inv A (fun i => (eval_reg h (x i)).supp), sub_self]
    exact .zero
  | right A x j =>
    simp only [Ops.eval_sub, Ops.eval_long, Ops.eval_sol]
    rw [right_inv A (fun i => (eval_reg h (x i)).supp), sub_self]
    exact .zero
  | sub _ _ x y => rw [Ops.eval_sub]; exact x.sub y
  | mul c _ t =>
    rw [Ops.eval_sub, Ops.eval_mul, Ops.eval_mul]
    simpa only [Ops.eval_sub, mul_sub] using! t.mul (stable_coef c).bound
  | reg i _ t =>
    rw [Ops.eval_sub, Ops.eval_reg, Ops.eval_reg]
    simpa only [Ops.eval_sub, map_sub] using! t.std (eval_reg h _) i
  | der i _ t =>
    rw [Ops.eval_sub, Ops.eval_der, Ops.eval_der]
    simpa only [Ops.eval_sub, map_sub] using! t.dir (eval_reg h _) i
  | @sol n A x y j _ t =>
    rw [Ops.eval_sub, Ops.eval_sol, Ops.eval_sol]
    simp only [Ops.eval_sub] at t
    exact ((sol_ok A (fun i => (eval_reg h (x i)).supp)).sub
      (sol_ok A (fun i => (eval_reg h (y i)).supp))).faint (mat_calm A) t j

lemma block_reg {n} (B : Block n) {q} (h : ∀ i, Regular (q i)) (i) :
    Regular (B.op op q i) := by
  simpa only [Ops.eval_op, Ops.eval_var] using
    (eval_reg h (B.op (Circuit.ops _) Circuit.var i))

/-- Trivial kernel modulo negligibles for a triangular block system. -/
lemma triangle {k} (P : Plan k) {q : Ax k Poly} (h : ∀ b i, Regular (q b i))
    {f : Physical k Poly} (r : ∀ i, Regular (f i) ∧ Faint (f i))
    (s : ∀ b i, Faint (P.resid op f q b i)) (b i) :
    Faint (q b i) := by
  induction b using WellFoundedLT.induction with
  | ind b ih =>
    have g j : Faint ((P.diag b).op op (q b) j) := by
      rw [← sub_add_cancel ((P.diag b).op op (q b) j) (P.feed op f q b j)]
      refine (s b j).add (eval_faint ?_ (P.feeder b j))
      rintro (_|⟨c, k⟩)
      · exact r _
      · change Regular (before b q c k) ∧ Faint (before b q c k)
        unfold before
        split
        · exact ⟨h c k, ih _ (by assumption) _⟩
        · exact ⟨.zero, .zero⟩
    exact block_faint _ (fun j => (h b j).supp) g
      (fun j => (g j).dir (block_reg _ (h b) j) 0) i

/-- Transfer this property to the physical system. Encode and decode up to
faint errors via the Fault certificates. -/
lemma transfer {k} (P : Plan k) (fw : P.Forward defects) {p : Physical k Poly}
    (h : ∀ i, Regular (p i)) (g : ∀ i, Faint (P.phys op p i)) (i) :
    Faint (p i) := by
  let f := P.phys op p
  let q := P.enc op p
  have r (i) : Regular (f i) ∧ Faint (f i) := ⟨eval_reg h (P.operator i), g i⟩
  have a (b j) : Regular (q b j) := eval_reg h (P.encoder b j)
  have t (b j) : Faint (P.resid op f q b j) := by
    simpa only [Ops.eval_resid, Ops.eval_phys, Ops.eval_enc, Ops.eval_var] using fault h (fw.1 b j)
  have d : Faint (P.dec op f q i - p i) := by
    simpa only [Ops.eval_sub, Ops.eval_dec, Ops.eval_phys, Ops.eval_enc, Ops.eval_var]
      using fault h (fw.2 i)
  have c : Faint (P.dec op f q i) := by
    refine eval_faint ?_ (P.decoder i)
    rintro (_|_)
    · exact r _
    · exact ⟨a _ _, triangle P a r t _ _⟩
  simpa only [sub_sub_cancel] using c.sub d

end Weak
end

/-! ## Closing the low estimate on every rectangular prefix -/

section
namespace Weak

open Set Run Axial

variable [Run] {k : Shape} {u f : ℋ (Field k)}

lemma inside : Ev (MapsTo box.y rect (c.inside bx.k)) :=
  slice.mono fun s _ m => ⟨_, s.sub m, rfl⟩

def pull (u : ℋ (Field k)) (w : List (Fin 4)) (i : k.Idx) :=
  inRing (fun x => pds w u (box.y x) i)

variable (h : LowData K Q bx Z f u)
include h

lemma solution_smooth :
    Ev (∀ x ∈ rect, CAt ⊤ u (box.y x)) := by
  evt [h.sol, inside] with e m
  obtain ⟨S, -, s, r⟩ := e.nice.smooth
  exact fun _ hx => r _ (s (m hx))

lemma rep_pull (w i) :
    Rep (pull u w i) (fun x => pds w u (box.y x) i) := by
  apply Reg.rep
  evt [h.sol, inside, box_valid, sub_box] with e m v d
  obtain ⟨S, o, s, r⟩ := e.nice.smooth
  intro x hx
  filter_upwards [v.open_dom.eventually_mem (d hx),
    (v.smooth_y _ (d hx)).continuousAt.eventually (o.eventually_mem (s (m hx)))]
    with z hz hz'
  exact CAt.pi_iff.mp (CAt.chain ((r _ hz').pds w le_top) (v.smooth_y _ hz)) _

lemma std_pull (w i j) : std j (pull u w i) = pull u (j :: w) i := by
  refine ((rep_pull h w i).std j).eq (rep_pull h (j::w) i) ?_
  evt [solution_smooth h, box_valid, sub_box] with r v d
  intro x hx
  have c : CAt ⊤ (pds w u) (box.y x) := (r _ hx).pds w le_top
  exact (reg_pull v (d hx) j ((CAt.pi_iff.mp c i).diff le_top)).trans
    (pd_apply j (c.diff le_top) i)

lemma pull_bounded (w i) : Bounded (pull u w i) := by
  obtain ⟨n, b⟩ := h.modt w.length
  intro p
  refine ⟨n, ?_⟩
  rw [(rep_pull h w i).eval, abs_one, mul_one]
  change _ ≤ nx K.val ^ n
  pointify
  evt [inside, p.mem, b] with m e b
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm ..).trans (b _ (m e) w le_rfl)

lemma pull_regular (i) : Regular (pull u [] i) := by
  refine Regular.seed (fun w => pull u w i) (fun w => .of_bounded (pull_bounded h w i))
    (fun w => std_pull h w i) [] ?_
  apply (rep_pull h [] i).supp.mpr
  evt [h.sol, inside] with e m
  exact fun _ hx hz => congrFun (e.nice.support _ (m hx) hz) i

/-- The experiment's forcing is negligible; we identify the operator at the
representative level using Axial's reduction. -/
lemma phys_faint (i) : Faint ((design k).phys op (pull u []) i) := by
  refine Faint.of_point fun p => Tiny.of_all fun n => ?_
  let g : ℋ (Family k.Idx) := fun j x => u (box.y x) j
  have r : Rep ((design k).phys op (pull u []) i) ((design k).phys instOp g i) :=
    (eval_rep (pull_regular h) (rep_pull h []) _).2
  rw [r.eval]
  change _ ≤ ((nx K.val)^n)⁻¹
  pointify
  evt [box_valid, p.dom, p.mem, solution_smooth h, h.sol, h.source n, inside, sub_rect]
    with v d m c0 e b y s
  have rr : Axial.Rel box p.pt u g :=
    ⟨(c0 _ m).lower le_top, fun _ => Filter.EventuallyEq.refl _ _⟩
  rw [reduction.phys (inst_on v v.open_dom subset_rfl) d rr, Twin.single,
    e.eqn _ (y m), ← Real.norm_eq_abs]
  exact (norm_le_pi_norm ..).trans (b _ ⟨_, s m, rfl⟩ [] le_rfl)

lemma pull_tiny (w i) (p) : Tiny (atP p (pull u w i)) := by
  have g : Regular (pull u w i) ∧ Faint (pull u w i) := by
    induction w with
    | nil =>
      exact ⟨pull_regular h i, transfer _ (reduction.forward k)
        (pull_regular h) (phys_faint h) i⟩
    | cons j w ih =>
      rw [← std_pull h]
      exact ⟨ih.1.std _, ih.2.std ih.1 _⟩
  exact pointwise (fun x => Regular x ∧ Faint x) (fun _ t => t.1.supp)
    (fun _ t _ => ⟨t.1.diff _, t.2.derivative t.1 _⟩) (fun _ t => t.2) p _ g

lemma test_word (p : Test) (w) : Ev (‖pds w u (box.y p.pt)‖ ≤ 1/2) := by
  simp only [pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2), Real.norm_eq_abs]
  apply Filter.eventually_all.mpr
  intro i
  have t := (pull_tiny h w i p).mul Costs.two
  have e := (t.lt Costs.self).le
  rw [abs_one, abs_mul, abs_of_pos two_pos, mul_comm, ← le_div_iff₀ two_pos,
    (rep_pull h w i).eval] at e
  pointify at e
  exact e

end Weak
end

open Weak Set

/-! ## Covering the slanted rectangle -/

lemma slice_covers (c : Corridor) {k : ℝ} (hk : 0 < k) (v : c.Valid [] 0 k) {x}
    (hx : x ∈ c.inner k) : ∃ b, Slice c k b ∧ x ∈ Icc c.lo b := by
  let r := k⁻¹ ^ 4
  have rp : 0 ≤ r := by unfold r; positivity
  have h : c.exit k x < 0 := hx.2
  obtain ⟨d, dp, dd⟩ := exists_between (show 0 < -(c.exit k x) / (1+r) by
    exact div_pos (neg_pos.mpr h) (by positivity))
  let b : X 4 := fun i =>
    if i = 0 ∨ i = 1 then min (x i + d) (c.hi i) else c.hi i
  have m : x ≤ b := by
    intro i; unfold b
    split
    · exact le_min (le_add_of_nonneg_right dp.le) (hx.1.2 i)
    · exact hx.1.2 i
  have u : b ≤ c.hi := by
    intro i; unfold b; split; exact min_le_right ..; exact le_rfl
  refine ⟨b, ⟨?_, ?_, ?_⟩, hx.1.1, m⟩
  · intro i
    have l : c.lo i < c.hi i := sub_pos.mp (v.width_pos hk i)
    unfold b; split
    · exact lt_min ((hx.1.1 i).trans_lt (lt_add_of_pos_right _ dp)) l
    · exact l
  · intro i; simp [b, screen.ne_zero, screen.ne_one]
  · intro y hy
    refine ⟨⟨hy.1, hy.2.trans u⟩, ?_⟩
    change c.exit k y < 0
    have e (i) (g : i = 0 ∨ i = 1) : y i ≤ x i + d :=
      (hy.2 i).trans (by simp [b, g])
    rw [lt_div_iff₀ (by positivity)] at dd
    unfold Corridor.exit at dd ⊢
    dsimp only [r] at dd rp
    linear_combination dd + e 0 (.inl rfl) + mul_le_mul_of_nonneg_right (e 1 (.inr rfl)) rp

/-- Low-order estimate at the diagonal stage. The rectangular prefixes studied cover
the slanted rectangle. No boundary conditions are needed at the slanted outlet. -/
public theorem low : Low := by
  intro s K Q p Z f u h
  let c : ℋ Corridor := p.c
  apply Ev.forall_imp.mpr
  intro y m
  have t : Ev (∃ x ∈ c.inner p.k, c.B.y x = y) := m
  obtain ⟨x, hx⟩ := Ev.exists_iff.mp t
  have g : Ev (∃ b, Slice c p.k b ∧ x ∈ Icc c.lo b) := by
    evt [h.ok, hx] with v a
    exact slice_covers c v.pos v.toValid a.1
  obtain ⟨b, hb⟩ := Ev.exists_iff.mp g
  let : Run :=
    ⟨K, Q, p, Z, b, h.toBank, h.adm, (Ev.and_iff.mp hb).1⟩
  have z : Ev (∀ w : List (Fin 4), w.length ≤ 1 → ‖pds w u (c.B.y x)‖ ≤ 1/2) :=
    Ev.forall_words fun w _ => test_word h ⟨x, (Ev.and_iff.mp hb).2⟩ w
  evt [hx, z]
  rw [← hx.2]
  exact z

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Rough
