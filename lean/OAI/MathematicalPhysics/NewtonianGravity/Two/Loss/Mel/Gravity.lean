module

public import OAI.MathematicalPhysics.NewtonianGravity.Turn
public import OAI.MathematicalPhysics.NewtonianGravity.TripleDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Mel.Basis
import OAI.MathematicalPhysics.NewtonianGravity.AutoDiffSpecial
import OAI.MathematicalPhysics.NewtonianGravity.Remote
import OAI.MathematicalPhysics.NewtonianGravity.Triple.TripleSystem
import OAI.MathematicalPhysics.NewtonianGravity.Kepler.Orbit
import OAI.MathematicalPhysics.NewtonianGravity.RegSys.RegArc
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector

/-!
# Osculating elements and reconstruction identities

Background identities for both the early chart and the bound tail.
-/

@[expose] public section
noncomputable section

open Filter
open scoped Topology ContDiff RealInnerProductSpace
    OAI.MathematicalPhysics.NewtonianGravity.FastNormed OAI.MathematicalPhysics.NewtonianGravity.FastBox

/-!
## Identities of osculating elements

For outer free motion plus inner Kepler motion.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Mel

open Triple Symp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}

/-! ### Frame -/

lemma orth_rot (φ : ℝ) : IsOrth (azimuth 2 φ) :=
  (isRot_azimuth (.inl rfl) φ).isOrth

lemma norm_dir (φ : ℝ) : ‖dir φ‖ = 1 := by
  rw [dir, orth_rot]; simp

lemma norm_tans (φ : ℝ) : ‖tans φ‖ = 1 := by
  rw [tans, orth_rot]; simp

lemma inner_dir (φ : ℝ) : ⟪dir φ, dir φ⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_dir, one_pow]

lemma inner_tans (φ : ℝ) : ⟪tans φ, tans φ⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_tans, one_pow]

lemma inner_dir_tans (φ : ℝ) : ⟪dir φ, tans φ⟫ = 0 := by
  rw [dir, tans, (orth_rot _).inner_map_map]; simp

lemma wedge_dir_tans (φ : ℝ) : wedge (dir φ) (tans φ) = north 2 := by
  rw [dir, tans, ← wedgeMap_wedge]
  exact wedgeMap_azimuth_north (.inl rfl) φ

lemma dir_add (φ θ : ℝ) : dir (φ + θ) = azimuth 2 φ (dir θ) := by
  rw [dir, azimuth_add (.inl rfl)]; rfl

lemma tans_add (φ θ : ℝ) : tans (φ + θ) = azimuth 2 φ (tans θ) := by
  rw [tans, azimuth_add (.inl rfl)]; rfl

lemma flip_dir (φ : ℝ) : flipAxis 2 1 (dir φ) = dir (-φ) := by
  simp [dir, flipAxis_azimuth_one]

lemma flip_tans (φ : ℝ) : flipAxis 2 1 (tans φ) = -tans (-φ) := by
  simp [tans, flipAxis_azimuth_one]

lemma dir_zero : dir 0 = axis 2 0 := by simp [dir]

lemma tans_zero : tans 0 = axis 2 1 := by simp [tans]

lemma dir_eq : dir = fun φ => Real.cos φ • axis 2 0 + Real.sin φ • axis 2 1 :=
  funext (azimuth_axis_zero le_rfl)

lemma tans_eq : tans = fun φ => (-Real.sin φ) • axis 2 0 + Real.cos φ • axis 2 1 :=
  funext (azimuth_axis_one le_rfl)

lemma cd_dir : ContDiff ℝ ω dir := by rw [dir_eq]; cd

lemma cd_tans : ContDiff ℝ ω tans := by rw [tans_eq]; cd

lemma deriv_dir (φ : ℝ) : HasDerivAt dir (tans φ) φ := by
  rw [dir_eq, tans_eq]
  cd
  vector

lemma deriv_tans (φ : ℝ) : HasDerivAt tans (-dir φ) φ := by
  rw [dir_eq, tans_eq]
  cd
  vector

/-! ### Free motion -/

def mapPair (R : V 2 →L[ℝ] V 2) (p : Pair) : Pair := (R p.1, R p.2)

lemma free_rotate (φ θ u t L : ℝ) : free (φ + θ) u t L =
    mapPair (azimuth 2 φ) (free θ u t L) := by
  simp [free, dir_add, tans_add, mapPair]

lemma free_flip (φ u t L : ℝ) : free (-φ) u t (-L) =
    mapPair (flipAxis 2 1) (free φ u t L) := by
  simp [free, mapPair, flip_dir, flip_tans, neg_div]

lemma norm_free_snd (φ u t L : ℝ) : ‖(free φ u t L).2‖ = |u| := by
  simp [free, norm_smul, norm_dir]

lemma wedge_free (φ t L : ℝ) {u : ℝ} (hu : u ≠ 0) :
    wedge (free φ u t L).1 (free φ u t L).2 = L • north 2 := by
  unfold free
  vector [hu, wedge_swap (d := 2), wedge_dir_tans φ]

lemma cd_free (φ t L : ℝ) {u : ℝ} (hu : u ≠ 0) :
    ContDiffAt ℝ ω (fun p : ℝ × ℝ × ℝ × ℝ => free p.1 p.2.1 p.2.2.1 p.2.2.2)
      (φ, u, t, L) := by
  unfold free
  cd [cd_dir, cd_tans]
  exact hu

lemma pull_free {φ u t L : E → ℝ} (dφ : DifferentiableAt ℝ φ x)
    (du : DifferentiableAt ℝ u x) (dt : DifferentiableAt ℝ t x)
    (dL : DifferentiableAt ℝ L x) (hu : u x ≠ 0) (v w : E) :
    pull (canon (V 2)) (fderiv ℝ (fun y => free (φ y) (u y) (t y) (L y)) x) v w =
      fderiv ℝ t x v * (u x * fderiv ℝ u x w) - fderiv ℝ t x w * (u x * fderiv ℝ u x v) +
      (fderiv ℝ φ x v * fderiv ℝ L x w - fderiv ℝ φ x w * fderiv ℝ L x v) := by
  rw [pull_apply]
  unfold free
  fd lhs [dφ, du, dt, dL, deriv_dir (φ x), deriv_tans (φ x)] <;> try exact hu
  rw [canon_apply]
  vector [hu, inner_dir (φ x), inner_tans (φ x), inner_dir_tans (φ x)]

/-! ### Inner osculating elements -/

namespace Elem

def ecc (b : Elem) := √(1 - b.2 * b.1.2 ^ 2)

lemma norm_twist (b : Elem) : ‖b.twist‖ = |b.1.2| := by
  simp [twist, norm_smul, norm_tans]

lemma gamma_eq (b : Elem) : Kepler.gamma 1 b.energy b.twist = b.ecc := by
  rw [ecc, Kepler.gamma, norm_twist, sq_abs, energy]
  congr 1; ring

variable {b : Elem} {w : ℝ}

lemma Valid.ecc_pos (h : b.Valid) : 0 < b.ecc := Real.sqrt_pos.2 h

lemma Valid.kepler (h : b.Valid) : Kepler.Elem 1 b.energy b.axis b.twist := by
  refine ⟨one_pos, norm_dir _, ?_, ?_⟩
  · rw [twist, real_inner_smul_right, axis, inner_dir_tans, mul_zero]
  · rw [gamma_eq]; exact h.ecc_pos

lemma Valid.eventually (h : b.Valid) : ∀ᶠ a : Elem in 𝓝 b, a.Valid :=
  (show ContinuousAt (fun a : Elem => 1 - a.2 * a.1.2 ^ 2) b from by fun_prop).eventually
    (lt_mem_nhds h)

lemma valid_zero : Valid 0 := by simp [Valid]

lemma Valid.norm_pos (h : b.Valid) (w : ℝ) : ‖b.pos w‖ = b.rad w :=
  h.kepler.norm_pos _

lemma Valid.wedge (h : b.Valid) (w : ℝ) : wedge (b.pair w).1 (b.pair w).2 = b.1.2 • north 2 := by
  rw [pair, pos, h.kepler.wedge_pos_vel]
  rw [twist, map_smul, axis, wedge_dir_tans]

structure Regular (b : Elem) (w : ℝ) : Prop where
  valid : b.Valid
  rad : 0 < b.rad w

lemma regular_iff : b.Regular w ↔ b.Valid ∧ 0 < b.rad w :=
  ⟨fun h => ⟨h.valid, h.rad⟩, fun h => ⟨h.1, h.2⟩⟩

lemma Regular.pos_ne (h : b.Regular w) : b.pos w ≠ 0 := by
  rw [← norm_pos_iff, h.valid.norm_pos]
  exact h.rad

lemma Regular.energy (h : b.Regular w) : Kepler.energy 1 (b.pair w).1 (b.pair w).2 = -b.2 / 2 :=
  h.valid.kepler.energy_pos_vel h.rad

lemma cd_axis : ContDiff ℝ ω axis := by unfold axis; cd [cd_dir]

lemma cd_energy : ContDiff ℝ ω energy := by unfold energy; cd

lemma cd_twist : ContDiff ℝ ω twist := by unfold twist; cd [cd_tans]

lemma Valid.cd_rad (h : b.Valid) (w : ℝ) :
    ContDiffAt ℝ ω (fun p : Elem × ℝ => rad p.1 p.2) (b, w) := by
  apply AnalyticAt.contDiffAt
  unfold rad
  refine Kepler.analyticAt_rad ?_ ?_ ?_ ?_ one_pos h.kepler.gamma_pos <;>
    cd [cd_energy, cd_axis, cd_twist]

lemma Valid.cd_time (h : b.Valid) (w : ℝ) :
    ContDiffAt ℝ ω (fun p : Elem × ℝ => time p.1 p.2) (b, w) := by
  apply AnalyticAt.contDiffAt
  unfold time
  refine Kepler.analyticAt_time ?_ ?_ ?_ ?_ one_pos h.kepler.gamma_pos <;>
    cd [cd_energy, cd_axis, cd_twist]

lemma Valid.cd_pos (h : b.Valid) (w : ℝ) :
    ContDiffAt ℝ ω (fun p : Elem × ℝ => pos p.1 p.2) (b, w) := by
  apply AnalyticAt.contDiffAt
  unfold pos
  refine Kepler.analyticAt_pos ?_ ?_ ?_ ?_ ?_ one_pos h.kepler.gamma_pos <;>
    cd [cd_energy, cd_axis, cd_twist]

lemma Regular.cd_pair (h : b.Regular w) :
    ContDiffAt ℝ ω (fun p : Elem × ℝ => pair p.1 p.2) (b, w) := by
  refine (h.valid.cd_pos w).prodMk (AnalyticAt.contDiffAt ?_)
  refine Kepler.analyticAt_vel ?_ ?_ ?_ ?_ ?_ one_pos h.valid.kepler.gamma_pos h.rad <;>
    cd [cd_energy, cd_axis, cd_twist]

lemma Regular.eventually (h : b.Regular w) :
    ∀ᶠ p : Elem × ℝ in 𝓝 (b, w), Regular p.1 p.2 := by
  filter_upwards [continuous_fst.continuousAt.eventually h.valid.eventually,
    (h.valid.cd_rad w).continuousAt.eventually (lt_mem_nhds h.rad)] with p a r
  exact ⟨a, r⟩

lemma deriv_time (b : Elem) (w : ℝ) : HasDerivAt b.time (b.rad w) w :=
  Kepler.hasDerivAt_time ..

lemma pull_pair {B : E → Elem} {s : E → ℝ} (dB : DifferentiableAt ℝ B x)
    (ds : DifferentiableAt ℝ s x) (h : (B x).Regular (s x)) (v w : E) :
    pull (canon (V 2)) (fderiv ℝ (fun y => (B y).pair (s y)) x) v w =
      (fderiv ℝ B x v).1.1 * (fderiv ℝ B x w).1.2 -
      (fderiv ℝ B x w).1.1 * (fderiv ℝ B x v).1.2 -
      (fderiv ℝ (fun y => (B y).time (s y)) x v * (fderiv ℝ B x w).2 -
      fderiv ℝ (fun y => (B y).time (s y)) x w * (fderiv ℝ B x v).2) / 2 := by
  have hv : ∀ᶠ y in 𝓝 x, Kepler.Elem 1 (B y).energy (B y).axis (B y).twist :=
    (dB.continuousAt.eventually h.valid.eventually).mono fun _ h => h.kepler
  unfold pair pos time
  rw [Kepler.pull_pos_vel (by cd [cd_energy, dB]) (by cd [cd_axis, dB])
    (by cd [cd_twist, dB]) ds hv h.rad]
  simp only [add_apply, wedge1_apply, pull_apply]
  generalize fderiv ℝ (fun y => Kepler.time 1 (B y).energy (B y).twist (s y)) x = D
  unfold energy axis twist
  fd lhs [dB, deriv_dir (B x).1.1, deriv_tans (B x).1.1]
  rw [canon_apply]
  vector [inner_tans (B x).1.1]

/-! ### Rotations and reflections -/

structure Maps (R : V 2 →L[ℝ] V 2) (a b : Elem) : Prop where
  orth : IsOrth R
  energy : b.energy = a.energy
  axis : b.axis = R a.axis
  twist : b.twist = R a.twist

namespace Maps

variable {R : V 2 →L[ℝ] V 2} {a : Elem} (h : Maps R a b)
include h

lemma time (w : ℝ) : b.time w = a.time w := by
  simp only [Elem.time, h.energy, h.twist, Kepler.time, Kepler.peri, Kepler.gamma, h.orth.norm_map]

lemma rad (w : ℝ) : b.rad w = a.rad w := by
  simp only [Elem.rad, h.energy, h.twist, Kepler.rad, Kepler.peri, Kepler.gamma, h.orth.norm_map]

lemma pair (w : ℝ) : b.pair w = mapPair R (a.pair w) := by
  simp only [Elem.pair, Elem.pos, mapPair, h.energy, h.axis, h.twist, Kepler.pos, Kepler.vel,
    Kepler.rad, Kepler.dpos, Kepler.peri, Kepler.gamma, h.orth.norm_map, map_sub, map_smul]

end Maps

lemma maps_rot (φ θ l f : ℝ) :
    Maps (azimuth 2 φ) ((θ, l), f) ((φ + θ, l), f) := by
  refine ⟨orth_rot _, rfl, dir_add .., ?_⟩
  simp [twist, tans_add]

lemma maps_flip (θ l f : ℝ) :
    Maps (flipAxis 2 1) ((θ, l), f) ((-θ, -l), f) := by
  refine ⟨isOrth_flipAxis _ _, rfl, (flip_dir θ).symm, ?_⟩
  simp [twist, flip_tans]

/-! ### Scaling -/

def dil (b : Elem) (a : ℝ) : Elem :=
  ((b.1.1, a * b.1.2), (a ^ 2)⁻¹ * b.2)

lemma twist_dil (b : Elem) (a : ℝ) : (b.dil a).twist = a • b.twist := by
  simp [dil, twist, smul_smul]

variable {a : ℝ}

lemma energy_dil (ha : a ≠ 0) (b : Elem) : a ^ 2 * (b.dil a).energy = b.energy := by
  unfold dil energy
  vector [ha]

lemma time_dil (ha : a ≠ 0) (b : Elem) (w : ℝ) :
    (b.dil a).time (a * w) = a ^ 3 * b.time w := by
  rw [time, twist_dil, Kepler.time_scale, energy_dil ha]; rfl

lemma rad_dil (ha : a ≠ 0) (b : Elem) (w : ℝ) :
    (b.dil a).rad (a * w) = a ^ 2 * b.rad w := by
  rw [rad, twist_dil, Kepler.rad_scale, energy_dil ha]; rfl

lemma pair_dil (ha : a ≠ 0) (b : Elem) (w : ℝ) :
    (b.dil a).pair (a * w) = (a ^ 2 • (b.pair w).1, a⁻¹ • (b.pair w).2) := by
  rw [pair, pos, twist_dil, Kepler.pos_scale, Kepler.vel_scale, energy_dil ha]; rfl

lemma valid_dil (ha : a ≠ 0) (b : Elem) : (b.dil a).Valid ↔ b.Valid := by
  have : (b.dil a).2 * (b.dil a).1.2 ^ 2 = b.2 * b.1.2 ^ 2 := by unfold dil; vector [ha]
  rw [Valid, this]; rfl

lemma regular_dil (ha : a ≠ 0) (b : Elem) (w : ℝ) :
    (b.dil a).Regular (a * w) ↔ b.Regular w := by
  simp only [regular_iff, valid_dil ha, rad_dil ha,
    mul_pos_iff_of_pos_left (sq_pos_of_ne_zero ha)]

end Elem

/-! ### Symmetries of launch -/

lemma mapPt_state (R : V 2 →L[ℝ] V 2) (e : ℝ) (X Y : Pair) :
    mapPt R (state e X Y) = state e (mapPair R X) (mapPair R Y) := by
  simp [mapPt, mapQ, state, mapPair]

namespace Coords

lemma elem_zero (x : Coords) : x.elem 0 = (x.z.1, x.f) := by
  simp [elem, θ, l]

lemma maps_rot (x : Coords) (φ : ℝ) :
    Elem.Maps (azimuth 2 φ) (x.elem 0) (x.elem φ) := by
  rw [elem_zero]
  exact Elem.maps_rot ..

lemma maps_flip (x : Coords) :
    Elem.Maps (flipAxis 2 1) (x.elem 0) ((reflectAll x).elem 0) := by
  rw [elem_zero, elem_zero]
  exact Elem.maps_flip ..

lemma clock_reflect (x : Coords) (w : ℝ) :
    (reflectAll x).clock w = x.clock w := by
  rw [clock, x.maps_flip.time]; rfl

lemma impact_reflect (x : Coords) (e : ℝ) : (reflectAll x).impact e = -x.impact e := by
  simp [impact, j, l, z, reflectAll_apply, reflect_apply]
  vector

lemma elem_scale (x : Coords) (a φ : ℝ) : (δ a x).elem φ = (x.elem φ).dil a := rfl

lemma clock_scale {a : ℝ} (ha : a ≠ 0) (x : Coords) (w : ℝ) :
    (δ a x).clock (a * w) = a ^ 3 * x.clock w := by
  rw [clock, elem_scale, Elem.time_dil ha, clock, mul_sub]; rfl

lemma impact_scale (x : Coords) (a e : ℝ) :
    (δ a x).impact (a * e) = a ^ 3 * x.impact e := by
  simp only [impact, j, l, z, δ_apply, δZ_apply]
  vector

lemma elem_regular (x : Coords) (φ w : ℝ) :
    (x.elem φ).Regular w ↔ (x.elem 0).Regular w := by
  rw [Elem.regular_iff, Elem.regular_iff, (x.maps_rot φ).rad]
  rfl

end Coords

lemma launch_rotate (e φ u w : ℝ) (x : Coords) :
    launch e φ u w x = mapPt (azimuth 2 φ) (launch e 0 u w x) := by
  rw [launch, launch, mapPt_state, ← free_rotate, add_zero, (x.maps_rot φ).pair]

lemma launch_flip (e u w : ℝ) (x : Coords) :
    launch e 0 u w (reflectAll x) = mapPt (flipAxis 2 1) (launch e 0 u w x) := by
  rw [launch, launch, mapPt_state, ← free_flip, neg_zero, x.maps_flip.pair,
    Coords.clock_reflect, Coords.impact_reflect]

lemma free_scale (a φ u t L : ℝ) :
    free φ u (a * t) (a * L) = (a • (free φ u t L).1, (free φ u t L).2) := by
  unfold free; vector

theorem launch_scale : LaunchScale := by
  intro a ha e φ u w x
  rw [launch, launch, Coords.clock_scale ha.ne', Coords.impact_scale, free_scale,
    Coords.elem_scale, Elem.pair_dil ha.ne']
  unfold state
  vector [ha]

end OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Mel

/-!
## The two-scale Hamiltonian

Identities for the physical three-body state and Hamiltonian in scaled
coordinates with outer and inner distances like `e⁻³` and `e⁻²` respectively.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Mel

open Triple Symp

namespace Model

variable (m : Model)

def pot : ℝ → Q 2 → ℝ := m.s.outerU m.m

def mono (x : V 2) : ℝ := m.s.kappa m.m / ‖x‖

def tide : ℝ → Q 2 → ℝ := m.s.outerRem m.m

lemma pot_map {R : V 2 →L[ℝ] V 2} (hR : IsOrth R) (σ : ℝ) (q : Q 2) :
    m.pot σ (mapQ R q) = m.pot σ q :=
  m.s.outerU_mapQ _ hR _ _

lemma cd_mono {x : V 2} (hx : x ≠ 0) : ContDiffAt ℝ ω m.mono x := by
  unfold mono
  cd
  all_goals simp [hx]

structure Safe (σ : ℝ) (q : Q 2) : Prop where
  ne : q.1 ≠ 0
  mem : q ∈ m.s.outerDom m.m σ

lemma safe_zero {q : Q 2} (hx : q.1 ≠ 0) : m.Safe 0 q :=
  ⟨hx, (m.s.mem_outerDom_zero m.pos).2 hx⟩

namespace Safe

variable {m : Model} {σ : ℝ} {q : Q 2} (h : m.Safe σ q)
include h

lemma eventually : ∀ᶠ p : ℝ × Q 2 in 𝓝 (σ, q), m.Safe p.1 p.2 := by
  filter_upwards [continuous_snd.fst.continuousAt.eventually_ne h.ne,
    (continuous_const.prodMk continuous_id').continuousAt.eventually
      ((m.s.isOpen_outerDom_joint 2).mem_nhds (x := (m.m, σ, q)) ⟨m.pos, h.mem⟩)] with p h1 h2
  exact ⟨h1, h2.2⟩

lemma expand : m.pot σ q = m.mono q.1 + σ ^ 2 * m.tide σ q :=
  m.s.outerU_expansion m.pos h.ne h.mem

lemma cd_pot : ContDiffAt ℝ ω (fun p : ℝ × Q 2 => m.pot p.1 p.2) (σ, q) := by
  unfold pot
  cd [(m.s.ncAt_outerU m.pos h.mem).analyticAt]

lemma cd_tide : ContDiffAt ℝ ω (fun p : ℝ × Q 2 => m.tide p.1 p.2) (σ, q) := by
  unfold tide
  cd [(m.s.ncAt_outerRem m.pos h.ne h.mem).analyticAt]

end Safe

lemma pot_scale (σ : ℝ) {s : ℝ} (hs : 0 < s) (x y : V 2) :
    m.pot σ (x, y) = s * m.pot (σ * s) (s • x, y) := by
  rw [pot, m.s.outerU_eq m.pos, m.s.outerU_eq m.pos, Finset.mul_sum]
  have eq : (s • x, (σ * s) • y) = s • (x, σ • y) := by
    rw [mul_comm, mul_smul]; rfl
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eq, map_smul, Prod.smul_snd, norm_smul, Real.norm_of_nonneg hs.le,
    div_mul_eq_div_div_swap, mul_div_cancel₀ _ hs.ne']

lemma Safe.unscale {m : Model} {σ s : ℝ} {x y : V 2}
    (h : m.Safe (σ * s) (s • x, y)) : m.Safe σ (x, y) := by
  have eq : (s • x, (σ * s) • y) = s • (x, σ • y) := by
    rw [mul_comm, mul_smul]; rfl
  refine ⟨(smul_ne_zero_iff.mp h.ne).2, (m.s.mem_outerDom_iff m.pos).2 fun i hi => ?_⟩
  have a := (m.s.mem_outerDom_iff m.pos).1 h.mem i hi
  rw [eq, map_smul, Prod.smul_snd] at a
  exact (smul_ne_zero_iff.mp a).2

variable {e : ℝ}

private lemma ratio (x : V 2) :
    e ^ 3 • (e ^ 2)⁻¹ • x = e • x := by
  vector

lemma U_state (he : 0 < e) (X Y : Pair) :
    m.s.U m.m (state e X Y).1 = e ^ 2 * (1 / ‖Y.1‖) + e ^ 3 * m.pot e (X.1, Y.1) := by
  have h := pow_pos he 3
  rw [m.s.U_eq_outerU m.pos h, m.unit, state, m.s.outerU_eq m.pos, pot, m.s.outerU_eq m.pos]
  dsimp only
  rw [smul_inv_smul₀ h.ne', ratio, norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ (e ^ 2)⁻¹)]
  rw [one_div, mul_inv, inv_inv, one_div]

lemma H_state (he : 0 < e) (X Y : Pair) :
    m.s.H m.m (state e X Y) =
      ‖X.2‖ ^ 2 / 2 + e ^ 2 * Kepler.energy 1 Y.1 Y.2 - e ^ 3 * m.pot e (X.1, Y.1) := by
  rw [Split.H, m.U_state he, state, K, Kepler.energy]
  dsimp only
  rw [norm_smul, Real.norm_of_nonneg he.le]; vector

variable {m} {X Y : Pair}

lemma apart (he : 0 < e) (h : m.Safe e (X.1, Y.1)) :
    ∀ t, t ≠ m.s → (m.s.changeQ t m.m (state e X Y).1).2 ≠ 0 := by
  have he3 := (pow_pos he 3).ne'
  rw [← m.s.scaled_mem_outerDom m.pos he3, m.s.mem_outerDom_iff m.pos, state]
  dsimp only
  rw [smul_inv_smul₀ he3, ratio]
  exact (m.s.mem_outerDom_iff (q := (X.1, Y.1)) (σ := e) m.pos).1 h.mem

lemma mem_state (he : 0 < e) (h : m.Safe e (X.1, Y.1)) (hy : Y.1 ≠ 0) :
    state e X Y ∈ m.s.dom m.m := by
  intro t
  by_cases ht : t = m.s
  · rw [ht, m.s.changeQ_self m.pos, state]
    exact smul_ne_zero (by positivity) hy
  · exact apart he h t ht

end Model

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}

lemma pull_state {e : ℝ} (he : 0 < e) {X Y : E → Pair}
    (dX : DifferentiableAt ℝ X x) (dY : DifferentiableAt ℝ Y x) (v w : E) :
    e ^ 3 * pull (form 2) (fderiv ℝ (fun z => state e (X z) (Y z)) x) v w =
      pull (canon (V 2)) (fderiv ℝ X x) v w +
      e ^ 2 * pull (canon (V 2)) (fderiv ℝ Y x) v w := by
  simp only [state, pull_apply, form_apply, pairing_apply, canon_apply]
  fd lhs [dX, dY]
  vector [he]

/-- Transport Hamilton's equation from a full chart back to physical phase
space. Check nondegeneracy and the contraction identity in chart coordinates,
rescaled by `a`. The left hand side may be easier with `a` already multiplied. -/
lemma Model.transport [FiniteDimensional ℝ E] (m : Model)
    {P : E → Pt 2} {H : E → ℝ} {v : E} {a t : ℝ}
    (dim : Module.finrank ℝ E = 8) (ha : a ≠ 0)
    (dP : DifferentiableAt ℝ P x)
    (mem : P x ∈ m.s.dom m.m)
    (ham : m.s.H m.m ∘ P =ᶠ[𝓝 x] H)
    (ker : ∀ u, (∀ w, a * pull (form 2) (fderiv ℝ P x) u w = 0) → u = 0)
    (eqn : ∀ w, a * pull (form 2) (fderiv ℝ P x) v w = t * fderiv ℝ H x w) :
    fderiv ℝ P x v = (t / a) • m.s.vec m.m (P x) := by
  have surj : Function.Surjective (fderiv ℝ P x) := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ P x).toLinearMap) ?_).1 ?_
    · simp [dim, Pt, Q, Module.finrank_prod, V]
    · refine (injective_iff_map_eq_zero _).2 fun u hu => ker u (fun w => ?_)
      change fderiv ℝ P x u = 0 at hu
      simp [pull_apply, hu]
  apply (isSymp_form 2).ext_right
  intro y
  obtain ⟨w, rfl⟩ := surj y
  specialize eqn w
  rw [pull_apply, ← ham.fderiv_eq] at eqn
  fd rhs [m.s.hasFDerivAt_H m.pos mem, dP] at eqn
  vector [ha, eqn]

namespace Model

variable (m : Model)
open Set RegSys

abbrev sys := m.s.reg m.m 2

lemma valid : m.sys.Valid := m.s.valid m.pos _

variable {m}

lemma Feasible.ord {x : Pt 2} (h : m.Feasible x) : x ∈ m.sys.ordinary := by
  rw [sys, m.s.reg_ordinary]
  exact h.1

lemma Feasible.hval {x : Pt 2} (h : m.Feasible x) : m.sys.H x = 1 / 2 := by
  rw [sys, m.s.reg_H]
  exact h.2

variable {I : Set ℝ} {T : ℝ → ℝ} {f : ℝ → Pt 2} {a b : ℝ}

/-- Reparametrized path, possibly with isolated contacts. -/
lemma pass {g : ℝ → RegPoint Split (Pt 2)} {reg : ℝ → Prop}
    (hI : I.OrdConnected) (hT : ContinuousOn T I) (iT : InjOn T I)
    (hc : ContinuousOn g I)
    (ho : ∀ s ∈ I, reg s → m.Feasible (f s) ∧ g s = m.sys.ofOrd (f s))
    (hz : ∀ s ∈ I, ¬reg s → m.sys.Good (1 / 2) (g s) ∧ ¬(g s).Ordinary)
    (hi : ∀ s ∈ I, ∀ᶠ u in 𝓝[I] s, u ≠ s → reg u)
    (hd : ∀ s ∈ I, reg s → ∃ v ≠ 0, HasDerivWithinAt T v I s ∧
      HasDerivWithinAt f (v • m.s.vec m.m (f s)) I s)
    (ha : a ∈ I) (ra : reg a) (hb : b ∈ I) (rb : reg b) :
    m.s.Pass m.m (T b - T a) (f a) (f b) := by
  refine ⟨(ho a ha ra).1.ord, (ho b hb rb).1.ord, ?_⟩
  rw [← (ho a ha ra).2, ← (ho b hb rb).2, (ho a ha ra).1.hval]
  have r s (hs : s ∈ I) (rs : reg s) : (g s).read none = f s := by
    rw [(ho s hs rs).2, read_ofOrd (ho s hs rs).1.ord]
  refine pass_of_reparam hI hT iT hc ?_ ?_ ?_ ha hb
  · intro s hs
    by_cases rs : reg s
    · rw [(ho s hs rs).2, ← (ho s hs rs).1.hval]
      exact good_ofOrd (ho s hs rs).1.ord
    exact (hz s hs rs).1
  · intro s hs
    filter_upwards [self_mem_nhdsWithin, hi s hs] with u hu ru
    intro une
    rw [(ho u hu (ru une)).2]
    exact ordinary_ofOrd (ho u hu (ru une)).1.ord
  · intro s hs os
    have rs : reg s := Classical.byContradiction fun n => (hz s hs n).2 os
    rw [r s hs rs, m.s.reg_vec m.pos (ho s hs rs).1.1]
    obtain ⟨v, hv, dT, df⟩ := hd s hs rs
    refine ⟨v, hv, dT, df.congr_of_eventuallyEq ?_ (r s hs rs)⟩
    filter_upwards [self_mem_nhdsWithin, hi s hs] with u hu ru
    exact r u hu (if e : u = s then e ▸ rs else ru e)

lemma pass_regular (hI : I.OrdConnected) (hT : ContinuousOn T I) (iT : InjOn T I)
    (hf : ∀ s ∈ I, m.Feasible (f s))
    (hd : ∀ s ∈ I, ∃ v ≠ 0, HasDerivWithinAt T v I s ∧
      HasDerivWithinAt f (v • m.s.vec m.m (f s)) I s)
    (ha : a ∈ I) (hb : b ∈ I) :
    m.s.Pass m.m (T b - T a) (f a) (f b) := by
  refine pass (reg := fun _ => True) (g := m.sys.ofOrd ∘ f) hI hT iT ?_
    (fun s hs _ => ⟨hf s hs, rfl⟩) (by simp) (by simp) (fun s hs _ => hd s hs)
    ha trivial hb trivial
  intro s hs
  obtain ⟨_, _, _, df⟩ := hd s hs
  exact (m.valid.analyticAt_ofOrd (hf s hs).ord).continuousAt.comp_continuousWithinAt
    df.continuousWithinAt

end Model

end OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Mel
