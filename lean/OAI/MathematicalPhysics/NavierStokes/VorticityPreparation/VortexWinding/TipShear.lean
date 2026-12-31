module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Models
public import OAI.Analysis.IncompressibleFlow.VolumePreserving.Definition

import OAI.Analysis.Calculus.Gevrey.Calculus
import OAI.Analysis.Calculus.JetBounds.Basic
import OAI.Analysis.VectorCalculus.RayIntegrals
import OAI.Analysis.VectorCalculus.Identities
import OAI.Analysis.IncompressibleFlow.VolumePreserving.Flow
import OAI.Analysis.VectorCalculus.ScopedInstances
import OAI.Analysis.Calculus.JetBounds.VectorCalculus
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexWinding.SingleBasic
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic

/-! # Tip shear (Paper I: winding and return)

A small longitude-dependent translation of a winding room. The construction
is additive in the shear profile: a sequence with profiles summing to
zero returns to the identity **globally**. This device
will let us control the exterior even during a word of commutators.

In physical space one uses a cutoff axial vector field `u` with a solenoidal
correction transverse to the longitude. Namely for axial unit `e`, use
`u = curl(χ * (e/2 × x))`. Then the longitudinal variable is a first integral;
multiply the field by a profile in that variable for additive shears.

Manuscript context: at the end of winding we apply a small translation in
the cross-sectional plane keyed to the fast longitude, extended to a volume
motion supported in a fixed room here with Gevrey control and an exterior
cancellation law.
-/

open OAI.Analysis.Calculus.Gevrey OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.IncompressibleFlow.VolumePreserving OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace VorticityPreparation.VortexWinding

open scoped Real

/-- Read off transverse displacement between two points on the same
longitude. The difference form allows bounds via displacement jets. -/
@[expose] public def lateral (x y : R3) : R3 :=
  let d := y - x
  let s := d + (x + x)
  d 0 • unitVec 0 +
    (π * (d 1 * s 1 + d 2 * s 2)) • unitVec 1

namespace Tip

/-- Smooth periodic shear profiles. -/
structure Profile (a : ℝ → ℝ) : Prop where
  per : Function.Periodic a 1
  gev : LocallyGevrey a

open Set Function Filter
open scoped Topology Real ContDiff

open Clasp
open scoped FastVector

/-! ## Lifted profile -/

abbrev room := volumeCoordinates '' tube 1 1

/-- Arbitrary longitude representative in physical space. -/
def angle (x : R3) : ℝ := (exists_volumeCoordinates x).choose 2

variable {p x : R3} {a b : ℝ → ℝ}

theorem chart : TubeChart 1 1 volumeCoordinates := volumeCoordinates_chart one_lt_pi.le

theorem angle_same (hp : -π < p 1) : Same (angle (volumeCoordinates p)) (p 2) :=
  (rel_iff.mp (rel_volumeCoordinates_lift hp).symm).2.2

theorem lift_volumeCoordinates (hp : p ∈ tube 1 1) (ha : Periodic a 1) :
    a (angle (volumeCoordinates p)) = a (p 2) :=
  (angle_same (tube_radius one_lt_pi.le hp)).map_periodic ha

theorem local_angle (hx : x ∈ room) :
    ∃ z, GevreyAt z x ∧ ∀ᶠ y in 𝓝 x, ∀ a : ℝ → ℝ, Periodic a 1 → a (angle y) = a (z y) := by
  obtain ⟨p, hp, rfl⟩ := hx
  obtain ⟨g, hg, hL, hR⟩ := (chart.gev p hp).exists_inverse (invertible_det (chart.det_ne hp))
  refine ⟨_, hg.piLp_apply 2, ?_⟩
  filter_upwards [hR, hg.continuousAt.eventually (isOpen_tube.eventually_mem
    (by rwa [hL.self_of_nhds]))] with y hy hp
  exact fun a ha => by simpa only [hy] using lift_volumeCoordinates hp ha

theorem lift_gAt (ha : Profile a) (hx : x ∈ room) :
    GevreyAt (a ∘ angle) x := by
  obtain ⟨z, hz, h⟩ := local_angle hx
  exact ((ha.gev _).comp hz).congr (h.mono fun _ hy => hy a ha.per)

theorem lift_ker (ha : Profile a) (hx : x ∈ room) :
    fderiv ℝ (a ∘ angle) x ax = 0 ∧ fderiv ℝ (a ∘ angle) x x = 0 := by
  obtain ⟨p, hp, rfl⟩ := hx
  have flat (h) (hz : h 2 = 0) :
      fderiv ℝ (a ∘ angle) (volumeCoordinates p) (fderiv ℝ volumeCoordinates p h) = 0 := by
    let L : R3 →L[ℝ] ℝ := EuclideanSpace.proj 2
    have e : (a ∘ angle) ∘ volumeCoordinates =ᶠ[𝓝 p] a ∘ ⇑L :=
      (isOpen_tube.eventually_mem hp).mono fun q hq => lift_volumeCoordinates hq ha.per
    have k := (((lift_gAt ha ⟨p, hp, rfl⟩).hasFDerivAt.comp p
      (chart.gev p hp).hasFDerivAt).congr_of_eventuallyEq e.symm).unique
        ((ha.gev _).hasFDerivAt.comp p L.hasFDerivAt)
    rw [← ContinuousLinearMap.comp_apply, k, ContinuousLinearMap.comp_apply]
    change fderiv ℝ a _ (h 2) = 0
    rw [hz, map_zero]
  have hp' := tube_radius one_lt_pi.le hp
  have any (s t : ℝ) : fderiv ℝ (a ∘ angle)
    (volumeCoordinates p) (Coil.spin (p 2) (vec s t 0)) = 0 := by
    have e := flat (vec s (t / jacR (p 1)) 0) rfl
    rw [fderiv_volumeCoordinates hp', ← axes_eq, axes] at e
    simpa [mul_div_cancel₀ _ (jacR_pos hp').ne'] using e
  exact ⟨by simpa [spin_vec, ax] using any 1 0,
    by nth_rw 2 [volumeCoordinates_spin]; exact any _ _⟩

theorem ax_eq : ax = unitVec 0 := by
  apply vec_ext <;> simp [ax]

theorem room_size (hx : x ∈ room) : ‖x‖ ≤ 5 ∧ |x 0| ≤ 1 := by
  obtain ⟨p, hp, rfl⟩ := hx
  exact ⟨(norm_lt_two_of_mem_disk (volumeCoordinates_mem_disk (tube_subset_ctube hp))).le.trans
    (by norm_num), hp.1.le⟩

abbrev box := ctube (3 / 4) (1 / 2)

theorem box_sub : box ⊆ tube 1 1 :=
  ctube_subset_tube (by norm_num) (by norm_num)

/-! ## A solenoidal field with longitude as first integral -/

/-- A field pointing axially on the box, tapering incompressibly in
the room. It stays in the span of the axial and radial directions. -/
structure Shaft (u : R3 → R3) : Prop where
  gev : LocallyGevrey u
  supp : tsupport u ⊆ room
  compact : HasCompactSupport u
  core : ∀ p ∈ box, u (volumeCoordinates p) = ax
  divg : ∀ x, coordDivergence u x = 0
  annihilate : ∀ x (L : R3 →L[ℝ] ℝ), L ax = 0 → L x = 0 → L (u x) = 0

def fieldPot : R3 →L[ℝ] R3 := crossCLM ℝ ((1 / 2 : ℝ) • ax)

theorem curl_fieldPot (x : R3) : curl fieldPot x = ax := by
  simpa only [ofRealVec_real, smul_smul, show 2 * ((1 : ℝ) / 2) = 1 by norm_num, one_smul]
    using! curl_position ((1 / 2 : ℝ) • ax) x

theorem exists_shaft : ∃ u, Shaft u := by
  obtain ⟨χ, g, compact, supp, -, core⟩ :=
    exists_gev_cutoff (chart.image_compact (by norm_num) (by norm_num))
      chart.image_open (image_mono box_sub)
  let p := fun x => χ x • fieldPot x
  have gp : LocallyGevrey p := fun x => (g x).smul (continuousLinearMap_gevreyAt fieldPot)
  have s : tsupport (curl p) ⊆ tsupport χ :=
    curl_op.tsupport_subset.trans (tsupport_smul_subset_left ..)
  refine ⟨curl p, ?_, s.trans supp, compact.of_isClosed_subset (isClosed_tsupport _) s, ?_,
    fun x => coordDivergence_curl ((gp x).contDiffAt.of_le (nat_le_infty 2)), ?_⟩
  · intro x
    rw [show curl p = _ from funext (curl_op.apply p)]
    exact gevreyAt_sum (fun i _ => (continuousLinearMap_gevreyAt (curlCoeff i)).comp
      ((gp x).fderiv_right.clm_apply gevreyAt_const))
  · intro q hq
    rw [← curl_fieldPot (volumeCoordinates q)]
    apply curl_op.congr
    filter_upwards [core.filter_mono (nhds_le_nhdsSet (mem_image_of_mem _ hq))] with x hx
    simp [p, hx]
  · intro x L h k
    unfold p
    rw [curl_smul (g x).differentiableAt fieldPot.differentiableAt,
      curl_fieldPot, fieldPot, crossCLM_apply, cross_cross_right]
    simp only [map_add, map_smul, map_sub, h, k, smul_zero, sub_self, add_zero]

def u := exists_shaft.choose
theorem drives : Shaft u := exists_shaft.choose_spec

variable {t : ℝ}

theorem tangent (ha : Profile a) (hx : x ∈ room) :
    fderiv ℝ (a ∘ angle) x (u x) = 0 :=
  (lift_ker ha hx).elim (drives.annihilate x _)

/-! ## Shaft flow -/

theorem flow :
    ∃ U : Motion, U 0 = id ∧ U.velocity = (fun _ => u) ∧ U.SupportedIn room := by
  obtain ⟨U, h₀, v, s⟩ := Motion.exists_autonomous drives.gev.contDiff drives.divg drives.compact
  exact ⟨U, h₀, v, s.mono drives.supp⟩

def U := flow.choose
theorem U_zero : U 0 = id := flow.choose_spec.1
theorem U.velocity_eq : U.velocity = fun _ => u := flow.choose_spec.2.1
theorem U.supp : U.SupportedIn room := flow.choose_spec.2.2

theorem U.der (t : ℝ) (x : R3) :
    HasDerivAt (fun r => U r x) (u (U t x)) t := by
  simpa only [U.velocity_eq] using U.hasDerivAt t x

theorem U.invariant (ha : Profile a) (t : ℝ) (x : R3) :
    a (angle (U t x)) = a (angle x) := by
  by_cases hx : x ∈ room
  · have d r : HasDerivAt (fun r => a (angle (U r x))) 0 r := by
      have hr := U.supp.mapsTo r hx
      rw [← tangent ha hr]
      exact (lift_gAt ha hr).hasFDerivAt.comp_hasDerivAt _ (U.der r x)
    simpa only [U_zero, id_eq] using is_const_of_deriv_eq_zero
      (fun r => (d r).differentiableAt) (fun r => (d r).deriv) t 0
  · rw [U.supp t x hx]

theorem follows {F : Motion} (h : F 0 = id) (γ : ℝ → R3)
    (h0 : γ 0 = x)
    (hd : ∀ s ∈ uIcc 0 t, HasDerivAt γ (F.velocity s (γ s)) s) : F t x = γ t := by
  rw [Motion.eq_flow h, ← h0]
  exact (F.vc.mono_uIcc (mem_univ 0) (mem_univ t)).flow_eq left_mem_uIcc right_mem_uIcc
    (fun s hs => (hd s hs).hasDerivWithinAt)

theorem U.add (t s : ℝ) (x : R3) : U (t + s) x = U t (U s x) := by
  symm
  refine follows U_zero (fun t => U (t + s) x) (by simp) ?_
  rw [U.velocity_eq]
  exact fun r _ => (U.der (r + s) x).comp_add_const r s

theorem U.shift (hp : p ∈ ctube (1 / 2) (1 / 2)) (ht : |t| ≤ 1 / 4) :
    U t (volumeCoordinates p) = volumeCoordinates (p + t • unitVec 0) := by
  rw [← ax_eq]
  have eq (s : ℝ) : volumeCoordinates (p + s • ax) = volumeCoordinates p + s • ax := by
    apply vec_ext <;> simp [ax, volumeCoordinates]
  rw [eq]
  refine follows U_zero (fun s => volumeCoordinates p + s • ax) (by simp) ?_
  rw [U.velocity_eq]
  intro s hs
  have : |s| ≤ |t| := by simpa using abs_sub_le_of_uIcc_subset_uIcc (uIcc_subset_uIcc_left hs)
  have hs' : p + s • ax ∈ box := by
    constructor
    · simp [ax]
      exact (abs_add_le ..).trans ((add_le_add hp.1 (this.trans ht)).trans (by norm_num))
    · simpa [ax] using hp.2
  dsimp only
  rw [← eq s, drives.core _ hs']
  exact hasDerivAt_add_smul ..

/-! ## Tip motion from reweighting the velocity -/

open Real (smoothTransition)

def field (a : ℝ → ℝ) (x : R3) : R3 :=
  (a ∘ angle) x • u x

theorem field_supp : tsupport (field a) ⊆ tsupport u :=
  tsupport_smul_subset_right ..

def vel (a : ℝ → ℝ) (t : ℝ) (x : R3) : R3 :=
  deriv smoothTransition t • field a x

/-- Integrate the weighted shaft velocity. Since the weight is
invariant, we get exactly a shaft flow with a local time change. -/
theorem has_motion (a : ℝ → ℝ) :
    ∃ F : Motion, Profile a → F.velocity = vel a ∧
      ∀ t x, F t x = U (smoothTransition t * a (angle x)) x := by
  rcases em' (Profile a) with ha | ha
  · exact ⟨.refl, fun h => (ha h).elim⟩
  have g : LocallyGevrey (field a) :=
    GevreyOn.gev (fun x hx => (lift_gAt ha hx).smul (drives.gev x))
      (field_supp.trans drives.supp)
  have d x : coordDivergence (field a) x = 0 := by
    by_cases hx : x ∈ room
    · unfold field
      rw [coordDivergence_smul (lift_gAt ha hx).differentiableAt (drives.gev x).differentiableAt,
        advect_eq_fderiv, tangent ha hx, drives.divg x, mul_zero, add_zero]
    · exact image_eq_zero_of_notMem_tsupport (fun e =>
        hx (drives.supp (field_supp (coordDivergence_op.tsupport_subset e))))
  obtain ⟨F, h₀, v, -⟩ := Motion.exists_autonomous g.contDiff d
    (drives.compact.of_isClosed_subset (isClosed_tsupport _) field_supp)
  refine ⟨F.reparam _ Real.smoothTransition.contDiff, fun _ => ⟨?_, fun t x => ?_⟩⟩
  · funext t x; rw [F.velocity_reparam, v]; rfl
  rw [F.reparam_apply]
  refine follows h₀ (fun r => U (r * a (angle x)) x) (by simp [U_zero]) ?_
  intro r _
  rw [v]
  change HasDerivAt _ (field a _) r
  rw [field, Function.comp_apply, U.invariant ha]
  exact (U.der _ x).scomp r (hasDerivAt_mul_const _)

/-- Gevrey representative of longitude locally about each spacetime point,
uniform parameters on compact subsets. -/
theorem longitude_jet {K : Set (ℝ × R3)} (h : IsCompact K) (hk : ∀ p ∈ K, p.2 ∈ room) :
    ∀ᶠ A in atTop, ∀ p ∈ K, ∃ z : ℝ × R3 → ℝ, (∀ k, JetBoundAt k 2 A⁻¹ z p A) ∧
      ∀ᶠ q in 𝓝 p, ∀ a : ℝ → ℝ, Periodic a 1 → a (angle q.2) = a (z q) := by
  refine h.induction_on (by simp) ?_ ?_ ?_
  · intro _ _ sub g; exact g.mono fun _ j x hx => j x (sub hx)
  · intro _ _ g h
    exact (g.and h).mono fun _ gh x hx => hx.elim (gh.1 x) (gh.2 x)
  intro p hp
  obtain ⟨z, g, e⟩ := local_angle (hk p hp)
  obtain ⟨r, hr, B, j⟩ := g.comp (gevreyAt_snd (p := p))
  refine ⟨_, mem_nhdsWithin_of_mem_nhds (j.and (continuousAt_snd.eventually e).eventually_nhds), ?_⟩
  filter_upwards [eventually_ge_atTop B, tendsto_inv_atTop_zero.eventually (ge_mem_nhds hr)]
    with A large small q hq
  exact ⟨z ∘ Prod.snd, fun k => ((hq.1 k).shrink small).weaken large, hq.2⟩

/-- Hence quantitative jets of velocity with the two scale parameters
specified by the tip profile: its radius `r` and magnitude `δ`.
The patch loss is uniformly bounded. -/
def Tariff (A : ℝ) : Prop :=
  ∀ {a : ℝ → ℝ}, Periodic a 1 →
    ∀ {k r δ}, 0 < r → r ≤ 1 → (∀ z, JetBoundAt k 2 r a z δ) →
      JetBoundOn k 2 (r / A ^ 2) (uncurry (vel a)) (Icc 0 1 ×ˢ univ) (δ * A)

theorem vel_jet : ∀ᶠ A in atTop, Tariff A := by
  let f := fun p : ℝ × R3 => deriv smoothTransition p.1 • u p.2
  have g : LocallyGevrey f := fun _ =>
    (gevreyAt_id.smoothTransition.deriv_right.comp gevreyAt_fst).smul
      ((drives.gev _).comp gevreyAt_snd)
  have K := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod drives.compact
  filter_upwards [eventually_ge_atTop 1, g.gOn.eventually_jetOn K,
    longitude_jet K (fun _ hp => drives.supp hp.2)] with A hA pulse patch a ha k r δ hr small j p hp
  by_cases hx : p.2 ∈ tsupport u
  · obtain ⟨z, hz, eq⟩ := patch p ⟨hp.1, hx⟩
    have pos : 0 < r / A ^ 2 := by pay [hA, hr]
    have rad : r / A ^ 2 ≤ A⁻¹ := by pay [hA, hr, small]
    refine (((j _).comp' (hz k).smooth (((hz k).taper pos rad).trans (by pay [hA, hr]))).smul
      ((pulse k p ⟨hp.1, hx⟩).shrink rad)).congr ?_
    filter_upwards [eq] with q hq
    rw [uncurry, vel, field, Function.comp_apply, hq _ ha]
    exact smul_comm ..
  · refine (JetBoundAt.zero.weaken (mul_nonneg (j 0).nonneg (zero_le_one.trans hA))).congr ?_
    filter_upwards [continuousAt_snd.eventually
      (notMem_tsupport_iff_eventuallyEq.mp hx)] with q hq
    simp [uncurry, vel, field, hq]

/-! ## Displacement in coordinates -/

/-- Undo a physical displacement on the cylinder chart at a fixed
longitude, using the difference polynomial `lateral`.
This will apply even outside the room. -/
theorem adjust {q : R3} (hp : -π < p 1) (hq : -π < q 1)
    (hz : Same (q 2) (p 2)) :
    volumeCoordinates q = volumeCoordinates
      (p + lateral (volumeCoordinates p) (volumeCoordinates q)) := by
  let r := p + lateral (volumeCoordinates p) (volumeCoordinates q)
  have ey : q 1 = r 1 := by
    simp [r, lateral]
    have h := level_volumeCoordinates hp
    have h' := level_volumeCoordinates hq
    unfold level at h h'
    linear_combination h - h'
  refine (volumeCoordinates_eq_volumeCoordinates hq (ey ▸ hq : -π < r 1)).mpr
    (rel_iff.mpr ⟨?_, ey, ?_⟩)
  · simp [r, lateral]
  · change Same (q 2) (r 2)
    simpa [r, lateral] using hz

theorem U.longitude (hp : -π < p 1) (t : ℝ) :
    U t (volumeCoordinates p) = volumeCoordinates
      (p + lateral (volumeCoordinates p) (U t (volumeCoordinates p))) := by
  by_cases hx : volumeCoordinates p ∈ room
  · have hz : Same (angle (U t (volumeCoordinates p))) (angle (volumeCoordinates p)) := by
      refine .of_trig (U.invariant ⟨?_, ?_⟩ ..) (U.invariant ⟨?_, ?_⟩ ..)
      · intro z; simp [cs, mul_add]
      · exact fun _ => (gevreyAt_const.mul gevreyAt_id).cos
      · intro z; simp [sn, mul_add]
      · exact fun _ => (gevreyAt_const.mul gevreyAt_id).sin
    obtain ⟨q, hq, e⟩ := U.supp.mapsTo t hx
    rw [← e] at hz ⊢
    have hr := tube_radius one_lt_pi.le hq
    exact adjust hp hr <| (angle_same hr).symm.trans (hz.trans (angle_same hp))
  · simp [U.supp t _ hx, lateral]

/-! ## Tip motion API -/

open Metric

/-- The tip motion, a tool to place at the tip of various windings. -/
public def act (a : ℝ → ℝ) : Motion := (has_motion a).choose

lemma formula (ha : Profile a) (t) (x) :
    act a t x = U (smoothTransition t * a (angle x)) x :=
  ((has_motion a).choose_spec ha).2 t x

lemma end_formula (ha : Profile a) (x) :
    act a 1 x = U (a (angle x)) x := by
  rw [formula ha, Real.smoothTransition.one_of_one_le le_rfl, one_mul]

public lemma zero : act 0 1 = id := by
  have hp : Profile 0 := ⟨fun _ => rfl, fun _ => gevreyAt_const⟩
  funext x; simp [end_formula hp, U_zero]

theorem exists_A : ∃ A ≥ 16, Tariff A :=
  ((eventually_ge_atTop 16).and vel_jet).exists

def A := exists_A.choose
lemma large : 16 ≤ A := exists_A.choose_spec.1

/-- Fixed pricing constant. -/
public def C : ℝ := A ^ 4
public lemma le_C : 1 ≤ C := by unfold C; pay [large]

/-- Fit a transverse translation to the tip action. -/
public structure Cut (r δ : ℝ) (a : ℝ → ℝ) : Prop where
  jet (k : ℕ) (z : ℝ) : JetBoundAt k 2 r a z δ
  per : Periodic a 1
  pos : 0 < r
  room : r ≤ 1 / 4
  size : C * δ ≤ r

namespace Cut
variable {r δ : ℝ} (h : Cut r δ a)
include h

lemma nonneg : 0 ≤ δ := (h.jet 0 0).nonneg

lemma profile : Profile a :=
  ⟨h.per, fun _ => ⟨_, h.pos, _, Eventually.of_forall fun _ k => h.jet k _⟩⟩

public lemma move : (act a).IsMove where
  start t ht := by
    funext x; rw [formula h.profile, Real.smoothTransition.zero_of_nonpos ht, zero_mul, U_zero]
  stop t ht := by
    funext x; rw [formula h.profile, Real.smoothTransition.one_of_one_le ht,
      one_mul, end_formula h.profile]

public lemma add (g : Cut r δ b) : act (a + b) 1 = act a 1 ∘ act b 1 := by
  funext x
  have hp : Profile (a + b) :=
    ⟨h.per.add g.per, fun _ => (h.profile.gev _).add (g.profile.gev _)⟩
  rw [end_formula hp, Pi.add_apply, U.add, comp_apply, end_formula h.profile,
    end_formula g.profile, U.invariant h.profile]

public lemma narrow : (act a).SupportedIn {x | ‖x‖ ≤ 5 ∧ |x 0| ≤ 1} := by
  intro t x hx
  rw [formula h.profile]
  exact U.supp _ _ (fun hm => hx (room_size hm))

public lemma supp : (act a).SupportedIn (closedBall 0 5) :=
  h.narrow.mono (fun _ hx => mem_closedBall_zero_iff.mpr hx.1)

public lemma shift (p : R3) (hp : p ∈ ctube (1 / 2) (1 / 2)) :
    act a 1 (volumeCoordinates p) = volumeCoordinates (p + a (p 2) • unitVec 0) := by
  have ht : p ∈ tube 1 1 := ctube_subset_tube (by norm_num) (by norm_num) hp
  rw [end_formula h.profile, lift_volumeCoordinates ht h.per]
  exact U.shift hp ((h.jet 0 _).norm_le.trans (by pay [le_C, h.size, h.room, h.pos]))

public lemma longitude (hp : -π < p 1) :
    act a 1 (volumeCoordinates p) = volumeCoordinates
      (p + lateral (volumeCoordinates p) (act a 1 (volumeCoordinates p))) := by
  rw [end_formula h.profile]
  exact U.longitude hp _

lemma price (k : ℕ) (x : ℝ × R3) :
    JetBoundAt k 2 (r / C) (act a).disp x (C * δ) ∧
      JetBoundAt k 2 (r / C) (act a).symm.disp x (C * δ) := by
  have hv : Tariff A := exists_A.choose_spec.2
  have e : (act a).velocity = vel a := ((has_motion a).choose_spec h.profile).1
  have hs : A ^ 4 * δ ≤ r := h.size
  have both := h.move.jetNorm_disp_small (by pay [large, h.pos]) (by pay [large, h.pos, h.room])
    (by rw [e]; exact hv h.per h.pos (h.room.trans (by norm_num)) (h.jet k))
    (show δ * A < (r / A ^ 2) / 6 by pay [large, h.pos, hs]) x
  have rad : r / C ≤ (r / A ^ 2) / 2 := by unfold C; pay [large, h.pos]
  have cost : 3 * (δ * A) ≤ C * δ := by unfold C; pay [large, h.nonneg]
  exact ⟨(both.1.shrink rad).weaken cost, (both.2.shrink rad).weaken cost⟩

public lemma bound {Q : ℝ} (fee : C / r ≤ Q) : (act a).Bound Q := by
  have p : 1 ≤ Q := by pay [h.room, h.pos, le_C, fee]
  have b := h.size.trans (by pay [p, h.pos, h.room] : r ≤ Q)
  have s : 1 / Q ≤ r / C := by pay [p, h.pos, le_C, fee]
  exact ⟨p, fun _ _ => ((h.price ..).1.shrink s).weaken b,
    fun _ _ => ((h.price ..).2.shrink s).weaken b⟩

public lemma disp (k : ℕ) (x : R3) :
    JetBoundAt k 2 (r / C) (fun y => act a 1 y - y) x (C * δ) :=
  (h.price k (1, x)).1.slice_right

/-- Estimate the lateral size extracted in the longitude rule.
Here we need first-order control as well. -/
public lemma lateral_jet (x) :
    JetBoundAt 1 2 (r / C) (fun y => lateral y (act a 1 y)) x (128 * (C * δ)) := by
  have low : 0 ≤ C * δ := by pay [le_C, h.nonneg]
  by_cases hx : x ∈ closedBall (0 : R3) 5
  · have d := h.disp 1 x
    have z : JetBoundAt 1 2 (r / C) (fun y => y) x 6 :=
      JetBoundAt.id.weaken ((add_le_add (mem_closedBall_zero_iff.mp hx)
        (max_le zero_le_one (by pay [h.room, h.pos, le_C]))).trans (by norm_num))
    have p := (d.add (z.add z)).weaken (show C * δ + (6 + 6) ≤ 13 by linarith only [h.size, h.room])
    refine (((d.coord 0).smul (JetBoundAt.const (unitVec 0 : R3))).add
      (((JetBoundAt.const π).mul (((d.coord 1).mul (p.coord 1)).add
        ((d.coord 2).mul (p.coord 2)))).smul (JetBoundAt.const (unitVec 1 : R3)))).weaken ?_
    rw [norm_unitVec, norm_unitVec, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    linarith [mul_le_mul_of_nonneg_right Real.pi_le_four low]
  · refine (JetBoundAt.zero.weaken (mul_nonneg (by norm_num) low)).congr ?_
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
    simp [h.supp 1 y hy, lateral]

end Cut
end Tip
end VorticityPreparation.VortexWinding

end

end OAI.MathematicalPhysics.NavierStokes
