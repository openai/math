module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Cavity.Signal
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CalculusInCylindricalCoordinates

/-!
# Radial equation in an axisymmetric harmonic branch; bore estimates

In arbitrary chart coordinates. Also reduces gradient control
to axial derivative control and radial-velocity gain.
Then apply to the raw solver in the wide collar: the axial
unit vector lifts to an affordable derivative. Also jump estimates.
Then integrate from the axis to get the bore estimates.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.Cavity
open Analysis.AsymptoticField Set MovingLoop LayerPotential Gap
open scoped Matrix FastCol

variable [Scale]

theorem revolved (x : AsymptoticVector3) : ∃ R z θ, 0 ≤ R ∧ rev θ (R, z) = x := by
  obtain ⟨θ, h⟩ := exists_polar x
  exact ⟨_, _, _, csqrt_nonneg _, h⟩

/-- Data at a point of radius R and angle θ. The three input vectors
map by the position differential to unit radial, R times
unit azimuthal, and unit axial vectors respectively. Also
assume the angular velocity derivative, as per no-swirl axisymmetry. -/
structure Wheel (P : AsymptoticVector3 → AsymptoticVector3)
    (φ : AsymptoticVector3 → 𝓡) (v : AsymptoticVector3 → AsymptoticVector3)
    (x dr da dz : AsymptoticVector3) (θ R : 𝓡) : Prop extends HarmonicAt P φ v x where
  d_radial : dirDerivWithin univ dr P x = spoke θ
  d_angle : dirDerivWithin univ da P x = R • az θ
  d_axial : dirDerivWithin univ dz P x = pole
  vel : dirDerivWithin univ da v x = (v x ⬝ᵥ spoke θ) • az θ

namespace Wheel

variable {P φ v x dr da dz θ R} (h : Wheel P φ v x dr da dz θ R)
include h

/-- Divergence in cylindrical coordinates; valid through the axis. -/
theorem radial_eq :
    v x ⬝ᵥ spoke θ + R * (dirDerivWithin univ dr v x ⬝ᵥ spoke θ) =
      -(R * dirDerivWithin univ dz v x 2) := by
  have hh := h.cyclic dr da dz
  simp only [h.d_radial, h.d_angle, h.d_axial, h.vel, map_smul, spoke_cross, dotProduct_smul,
    dot_pole, LinearMap.smul_apply, az_cross_pole, pole_cross, smul_dotProduct, az_dot,
    smul_eq_mul, mul_one] at hh
  rw [add_comm]
  exact eq_neg_of_add_eq_zero_left hh

theorem ode {A} (hz : ‖dirDerivWithin univ dz v x 2‖ ≤ A) :
    ‖v x ⬝ᵥ spoke θ + R * (dirDerivWithin univ dr v x ⬝ᵥ spoke θ)‖ ≤ ‖R‖ * A := by
  rw [h.radial_eq]
  trop [hz]

/-- Gradient bound. Symmetry controls axial and azimuthal
components; for radial component reduce to radial-radial entry
and use divergence. -/
theorem bound {A} (hr : R ≠ 0) (hv : ‖v x ⬝ᵥ spoke θ‖ ≤ ‖R‖ * A)
    (hz : ‖dirDerivWithin univ dz v x‖ ≤ A) (d) :
    ‖dirDerivWithin univ d v x‖ ≤ A * ‖dirDerivWithin univ d P x‖ := by
  have pos := norm_pos_iff.mpr hr
  have sz d : ‖dirDerivWithin univ d v x ⬝ᵥ pole‖ ≤ A * ‖dirDerivWithin univ d P x‖ := by
    rw [← h.d_axial, h.symm]
    apply (norm_dotProduct_le _ _).trans
    trop [hz]
  have sa d : ‖dirDerivWithin univ d v x ⬝ᵥ az θ‖ ≤ A * ‖dirDerivWithin univ d P x‖ := by
    apply le_of_mul_le_mul_left _ pos
    rw [← norm_mul, ← smul_eq_mul, ← dotProduct_smul, ← h.d_angle, h.symm, h.vel]
    apply (norm_dotProduct_le _ _).trans
    trop [hz, hv, az_norm θ]
  apply frame_bound θ _ (sa d) (sz d)
  rw [← h.d_radial, h.symm]
  refine (norm_dotProduct_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  specialize sa dr
  specialize sz dr
  rw [h.d_radial, norm_spoke, mul_one] at sa sz
  apply frame_bound θ _ sa sz
  apply le_of_mul_le_mul_left _ pos
  rw [← norm_mul, ← add_sub_cancel_left (v x ⬝ᵥ spoke θ) (R * _)]
  trop [hv, hz, h.ode ((norm_le_pi_norm _ _).trans hz)]

end Wheel

theorem dirDerivWithin_spin {v : AsymptoticVector3 → AsymptoticVector3}
    {θ} {a : 𝓡 → AsymptoticVector3} {da y}
    (hv : RegularAt v (a θ)) (ha : HasRegularDerivAlongAt θ 1 a da) (hs : ∀ α, v (a α) = rev α y) :
    dirDerivWithin univ da v (a θ) = (v (a θ) ⬝ᵥ spoke θ) • az θ := by
  rw [hs, spoke_proj, ← ((hv.cdat _).comp ha).2,
    funext hs, (cd_revolve θ y).2]

section
variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y]
  [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]

public theorem fee_mvt {a b : 𝓡} {f : 𝓡 → Y} {A : ℝ} (hf : RegularOn f (uIcc a b))
    (hd : ∀ x ∈ uIcc a b, ∃ y, HasRegularDerivAlongAt x 1 f y ∧ ‖y‖ ≤ A) :
    ‖f b - f a‖ ≤ ‖b - a‖ * A := by
  refine hf.ni.norm_sub_le (f' := dirDerivWithin univ 1 f) (fun x hx => ?_) (fun x hx => ?_)
  · exact hasDerivAt_dirDerivWithin (hd x (uIoo_subset_uIcc_self hx)).choose_spec.1.reg.diff
  · obtain ⟨_, hy, k⟩ := hd x (uIoo_subset_uIcc_self hx)
    rwa [hy.eqn]
end

/-- Integrate radial derivative of radius times radial velocity.
If initially quadratic in radius, and axial cost paid at A
(hence via the ODE its radial derivative bounded by A times radius),
we gain radius for radial velocity at b. -/
theorem wheel_line {a b : 𝓡} {v : AsymptoticVector3 → AsymptoticVector3}
    {θ} {p : 𝓡 → AsymptoticVector3} {dr} {A}
    (hb : b ≠ 0) (hs : ∀ t ∈ uIcc a b, ‖t‖ ≤ ‖b‖) (hA : 0 ≤ A)
    (hr : RegularOn (fun t => v (p t)) (uIcc a b)) (hp : ∀ t, HasRegularDerivAlongAt t 1 p dr)
    (h : ∀ t ∈ uIcc a b, RegularAt v (p t) ∧
      ‖v (p t) ⬝ᵥ spoke θ + t * (dirDerivWithin univ dr v (p t) ⬝ᵥ spoke θ)‖ ≤ ‖t‖ * A)
    (ha : ‖a * (v (p a) ⬝ᵥ spoke θ)‖ ≤ ‖a‖ * (‖a‖ * A)) :
    ‖v (p b) ⬝ᵥ spoke θ‖ ≤ ‖b‖ * A := by
  let f := fun t => t * (v (p t) ⬝ᵥ spoke θ)
  have hd : ‖f b - f a‖ ≤ ‖b - a‖ * (‖b‖ * A) := by
    apply fee_mvt (RegularOn.id.mul (hr.dot (by fun_prop)))
    intro t ht
    obtain ⟨hv, hd⟩ := h t ht
    refine ⟨_, HasRegularDerivAlongAt.id.mul (((hv.cdat _).comp (hp t)).dot (.const _)), ?_⟩
    simpa using hd.trans (mul_le_mul_of_nonneg_right (hs t ht) hA)
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hb)
  rw [← norm_mul]
  change ‖f b‖ ≤ _
  rw [← sub_add_cancel (f b) (f a)]
  change ‖f a‖ ≤ _ at ha
  trop [ha, hd, hs a left_mem_uIcc, hA]

/-!
## Raw branches at a fixed time

Velocity jump on the reference meridian; estimates for differentiation in branch coordinates.
-/

/-- Physical velocity. -/
def pools (w : Site) (x : AsymptoticVector3) := (w.1 x).2

/-- Velocity on the branch. -/
@[expose] public def water (w : Site) (i : Side) (x : AsymptoticVector3) := (w.2 i x).2

/-- Reference jump in velocity. -/
@[expose] public def delta (w : Site) (z : Coord) :=
  water w .outer (coord z 0) - water w .inner (coord z 0)

variable [MovingLoop] [Wind]
namespace Raw

variable {b : Batch} {σ} {w} (h : Raw b σ w) {p : Sheet} (hp : p ∈ b.base)
include h hp

/-- Unpack jump formulas. -/
public theorem split (z) :
    ((w p).2 .outer (coord z 0)).1 - ((w p).2 .inner (coord z 0)).1 = (σ p).j z.1 ∧
    r (p.1, z.1) * (delta (w p) z ⬝ᵥ face (p.1, z.1) z.2) = (σ p).f z.1 ∧
    delta (w p) z ⬝ᵥ along (p.1, z.1) z.2 = (σ p).c z.1 := by
  have hh := h.jumps hp z
  dsimp [Signal.D] at hh
  rw [surface_normal, surface_x, dotProduct_smul, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, mul_assoc, mul_right_inj' (g_pos _).ne', mul_right_inj' (g_pos _).ne'] at hh
  exact hh

public theorem water_rev (i) {x} (hx : Wide p.1 x) :
    ∃ y, water (w p) i x = rev (x 1) y := by
  obtain ⟨_, y, k⟩ := h.spins hp i (x 0) (x 2) hx
  specialize k (x 1)
  rw [show ![x 0, x 1, x 2] = x from coord_label x] at k
  exact ⟨y, congrArg Prod.snd k⟩

public theorem water_az (i) {x} (hx : Wide p.1 x) : water (w p) i x ⬝ᵥ az (x 1) = 0 := by
  obtain ⟨_, hy⟩ := h.water_rev hp i hx
  rw [hy, rev_dot_az]

theorem water_bound (i) {x} (hx : Wide p.1 x) :
    ‖water (w p) i x‖ ≤ fee / ‖r (p.1, x 0)‖ := (h.vel i (s := (p, x)) ⟨hp, hx⟩).norm

public theorem water_axial (i) {x} (hx : Wide p.1 x) : ‖water (w p) i x 2‖ ≤ fee :=
  h.axial i (s := (p, x)) ⟨hp, hx⟩

variable [Params] [Room]

omit [Params] [Room] in
theorem water_reg (i) {x} (hx : Wide p.1 x) : RegularAt (water (w p) i) x :=
  (h.brine.reg b.isOpen hp i hx).snd

/-- Thus the full velocity jump. -/
theorem delta_eq (z) :
    delta (w p) z = (σ p).c z.1 • along (p.1, z.1) z.2 +
      ((σ p).f z.1 / r (p.1, z.1)) • face (p.1, z.1) z.2 := by
  have hw := (thin_zero p.1 z).wide
  have ha : delta (w p) z ⬝ᵥ az (coord z 0 1) = 0 := by
    rw [delta, sub_dotProduct, h.water_az hp .outer hw, h.water_az hp .inner hw, sub_self]
  change _ ⬝ᵥ az z.2 = _ at ha
  rw [← (h.split hp z).2.2, ← (h.split hp z).2.1, mul_div_cancel_left₀ _ (Room.r_pos _).ne']
  simpa [ha, face] using orthogonal_decomp (delta (w p) z) (az_dot z.2)
    (along_dot (p.1, z.1) z.2) (along_dot_az _ _)

public theorem delta_bound (z) {A : ℝ} (ha : fee ≤ A)
    (hf : ‖(σ p).f z.1‖ ≤ weight (p.1, z.1) * ‖r (p.1, z.1)‖ * A) :
    ‖delta (w p) z‖ ≤ weight (p.1, z.1) * A := by
  have hc : ‖(σ p).c z.1‖ ≤ weight (p.1, z.1) * fee :=
    (h.ready.c.jet (u := (p, z.1)) hp).norm
  have hn : ‖along (p.1, z.1) z.2‖ ≤ 1 := by rw [along, Gap.rev_norm]; exact (jet_tangent _).norm
  have hf' : ‖face (p.1, z.1) z.2‖ ≤ 1 :=
    (norm_crossProduct_le _ _).trans (ProductBound.le_one (az_norm _) (norm_nonneg _) hn)
  rw [h.delta_eq hp z]
  trop [hc, hn, ha, hf, hf', MovingLoop.weight_pos (p.1, z.1), r_norm_pos (p.1, z.1), fee_pos]

/-- Radial jump: use tightness for normal part; geometry for tangential part. -/
theorem delta_radial (z) (ht : Tight p.1 (σ p)) :
    ‖delta (w p) z ⬝ᵥ spoke z.2‖ ≤ ‖r (p.1, z.1)‖ * bound := by
  have hc : ‖(σ p).c z.1‖ ≤ weight (p.1, z.1) * fee :=
    (h.ready.c.jet (u := (p, z.1)) hp).norm
  let q := (p.1, z.1)
  have ha : ‖(tangent q).1‖ ≤ ‖r q‖ := (jet_tangent_r _).norm
  have hb : ‖(tangent q).2‖ ≤ 1 := (jet_tangent q).snd.norm
  rw [h.delta_eq hp, add_dotProduct, along, face_eq, smul_dotProduct, smul_dotProduct,
    spoke_proj, spoke_proj]
  dsimp [q] at *
  trop [ha, hb, hc, ht z.1, fee_pos, fee_le, MovingLoop.weight_pos (p.1, z.1),
    MovingLoop.weight_le (p.1, z.1), r_norm_pos (p.1, z.1)]

end Raw

/-! ## The axial lift -/

variable [Params] [Room]
open Meridian (wedge)

theorem shear_small (p h) : ‖shear p h - tangent p‖ ≤ ‖h‖ := by
  rw [shear, add_sub_cancel_left]
  have hd := (jet_dirDerivWithin_label_dir (Room.jet_nu p)).norm
  trop [hd, one_le_g p]

/-- Rescaled determinant of meridian Jacobian in height, parameter. -/
def volume (p h) := wedge (nu p) (shear p h)

theorem volume_lower (p) {h} (hh : ‖h‖ < 1) : 1 ≤ ‖volume p h‖ := by
  unfold volume
  rw [← sub_add_cancel (shear p h) (tangent p), Meridian.wedge_add_right, um_add_eq_right,
    norm_wedge_nu_tangent]
  rw [norm_wedge_nu_tangent]
  exact (Meridian.norm_wedge_le ..).trans_lt (by trop [nu_le p, shear_small p h, hh])

/-- Solving for height and parameter variation realizing meridian variation y. -/
def liftMer (p : 𝓡 × 𝓡) (h : 𝓡) (y : 𝓡 × 𝓡) : AsymptoticVector3 :=
  ![wedge (nu p) y / volume p h / g p, 0, wedge y (shear p h) / volume p h]

theorem liftMer_id (p) {h} (hh : ‖h‖ < 1) (y) :
    (liftMer p h y 0 * g p) • shear p h + liftMer p h y 2 • nu p = y := by
  have hv := (norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (volume_lower p hh)))
  change (wedge (nu p) y / _ / _ * _) • _ + (wedge y (shear p h) / volume p h) • _ = _
  rw [div_mul_cancel₀ _ (g_pos p).ne']
  rw [div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul, ← smul_add, add_comm,
    Meridian.wedge_coords]
  exact inv_smul_smul₀ hv _

theorem Wide.lift {t x} (hx : Wide t x) (y) :
    dirDerivWithin univ (liftMer (t, x 0) (x 2) y) (world t) x = rev (x 1) y := by
  rw [dirDerivWithin_world, dirDerivWithin_mer, liftMer_id _ (hx.small.trans_le (Room.r_upper _)),
    show liftMer (t, x 0) (x 2) y 1 = 0 from rfl, mul_zero, zero_smul, add_zero]

theorem shear_first (p) {h} (hh : ‖h‖ ≤ ‖r p‖) : ‖(shear p h).1‖ ≤ ‖r p‖ := by
  have hd := shear_small p h
  rw [Prod.norm_def, Prod.fst_sub, max_le_iff] at hd
  rw [← sub_add_cancel (shear p h).1 (tangent p).1]
  trop [hd.1, hh, show ‖(tangent p).1‖ ≤ _ from (jet_tangent_r p).norm]

/-- Cost for physical axial unit direction: height component gains radius. -/
theorem lift_axial (p) {h} (hh : ‖h‖ < ‖r p‖) :
    let d := liftMer p h (0, 1)
    ‖d 0‖ ≤ ‖g p‖⁻¹ ∧ ‖d 1‖ ≤ 1 ∧ ‖d 2‖ ≤ ‖r p‖ := by
  have hv := volume_lower p (hh.trans_le (Room.r_upper _))
  have hn : ‖(nu p).1‖ ≤ 1 := by
    exact le_trans (by rw [Prod.norm_def]; exact le_max_left ..) (nu_le p)
  simp [liftMer, Meridian.wedge]
  constructor <;> trop [hv, hn, shear_first p hh.le]

/-- Chart direction mapping to pole. -/
abbrev lifting (t : 𝓡) (x : AsymptoticVector3) := liftMer (t, x 0) (x 2) (0, 1)

section
omit [MovingLoop] [Wind] [Params] [Room]

variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y]
  [NormedSpace 𝓡 Y]

theorem slice_bound {v : Spot → Y} {P p x A d}
    (h : JetBound P v (p, x) A) (hd : (0, d) ∈ P) :
    ‖dirDerivWithin univ d (slice v p) x‖ ≤ A := by
  unfold slice
  rw [h.reg.dirDerivWithin_right]
  exact (h.cd hd).norm
end

namespace Raw
variable {b : Batch} {σ} {w} (h : Raw b σ w) {p : Sheet} (hp : p ∈ b.base)
include h hp

theorem lift_bound (hf : Funded b σ p bound) (i) {x} (hx : Wide p.1 x) :
    ‖dirDerivWithin univ (lifting p.1 x) (water (w p) i) x‖ ≤ bound :=
  slice_bound (h.funded i (s := (p, x)) ⟨hp, hx⟩ hf)
    (d := lifting p.1 x) ⟨Batch.zero hp, lift_axial _ hx.small⟩

theorem wheel (i) {x dr} (hx : Wide p.1 x)
    (hd : dirDerivWithin univ dr (world p.1) x = spoke (x 1)) :
    Wheel (world p.1) (fun y => ((w p).2 i y).1) (water (w p) i)
      x dr (coord Adir 0) (lifting p.1 x) (x 1) (mer p.1 x).1 := by
  refine ⟨h.brine.harm hp i hx, hd, world_angle .., ?_, ?_⟩
  · simp [lifting, hx.lift, rev_eq]
  obtain ⟨_, y, k⟩ := h.spins hp i (x 0) (x 2) hx
  let a := fun θ => coord (x 0, θ) (x 2)
  have e : a (x 1) = x := coord_label x
  have ha : HasRegularDerivAlongAt (x 1) 1 a (coord Adir 0) := cd_coord (by jets; rfl) (.const _)
  simpa only [e] using dirDerivWithin_spin (h.water_reg hp i (x := a (x 1)) hx) ha
    (y := y) (fun α => congrArg Prod.snd (k α))

end Raw

end HarmonicTransfer.Cavity

end

/-!
# Bore estimates

Use the axial-derivative control to gain a radius factor on radial velocity
(and thus angular derivatives); recover full gradient control.
Applies to the raw solver on the reference surface.

1. Geometry: unique hit on radial segments near the axis.
2. Radial ODE in physical vacuum gives the gain for the **inner** trace.
   Hence also on its normal velocity (`inner_face`).
3. Under funding and tightness, the gain holds globally.
   Conclude `Raw.gentle`, including strong gradient bounds.
-/

namespace HarmonicTransfer.Cavity
open Analysis.AsymptoticField Set MovingLoop LayerPotential Gap
open scoped Matrix FastCol

open Filter Topology

variable [Scale] [MovingLoop] [Wind] [Params] [Room]

/-- Height separates labels within the same pass of narrow radius, by upward tangents. -/
theorem z_inj {t x y}
    (hx : ‖r (t, x)‖ < 1) (hd : ‖x - y‖ < ‖g (t, x)‖⁻¹)
    (hz : (MovingLoop.Y (t, x)).2 = (MovingLoop.Y (t, y)).2) : x = y := by
  let f := fun u => (MovingLoop.Y (t, u)).2
  let f' := fun u => g (t, u) * (tangent (t, u)).2
  have hf : RegularOn f (uIcc x y) :=
    (regular_Y.comp (f := fun u => (t, u)) (by fun_prop) (mapsTo_univ _ _)).snd
  have dh (u) : HasDerivAt f (f' u) u := by
    have c := hasDerivAt_dirDerivWithin_right (Room.jet_Y (t, u)).reg.diff
    rw [deriv_Y] at c
    exact c.snd
  obtain ⟨u, hu, he⟩ := hf.ni.mvt (fun u _ => dh u)
  rw [norm_sub_rev] at hd
  have hn := MovingLoop.norm_r_eq (p := (t, x)) (q := (t, u)) (by simp)
    ((col_step hu).trans_lt hd)
  have hne : f' u ≠ 0 := (mul_pos (g_pos _) (Room.upward (hn.trans_lt hx))).ne'
  exact (sub_eq_zero.mp ((mul_eq_zero.mp
    (he.symm.trans (sub_eq_zero.mpr hz.symm))).resolve_left hne)).symm

/-- For fixed height and narrow radii, if we have a surface hit, it's the only one. -/
theorem single_hit {t z x R}
    (hx : ‖r (t, x)‖ < 1) (hz : z = (MovingLoop.Y (t, x)).2)
    (hr : 0 ≤ R) (hs : ‖R‖ < 1) (hne : R ≠ r (t, x)) (θ) :
    exterior t (rev θ (R, z)) := by
  intro y he
  have h : MovingLoop.Y (t, y.1) = (R, z) := ((rev_eq_iff (Room.r_pos _) hr).mp he).1
  have hd : ‖MovingLoop.Y (t, x) - MovingLoop.Y (t, y.1)‖ < 1 := by
    rw [h, hz, Prod.norm_def]
    simpa [r] using show ‖r (t, x) - R‖ < 1 by trop [hx, hs]
  obtain ⟨x', hx', e⟩ := same_pass (neck hx) hd
  rw [e] at h
  have u := z_inj hx hx' (by rw [h, hz])
  rw [← u] at h
  exact hne (congrArg Prod.fst h).symm

theorem narrow_mer {t} (z : Coord) (hx : ‖r (t, z.1)‖ < 1) (s) :
    mer t (coord z s) = (r (t, z.1) + s, (MovingLoop.Y (t, z.1)).2) := by
  change MovingLoop.Y (t, z.1) + s • nu (t, z.1) = _
  rw [Room.nu_narrow hx]
  ext <;> simp [r]

namespace Raw
variable {b : Batch} {σ} {w} (h : Raw b σ w) {p : Sheet} (hp : p ∈ b.base)
include h hp

theorem pools_reg {x} (hx : exterior p.1 x) : RegularAt (pools (w p)) x :=
  (reg_slice (h.brine.physical.reg.regAt ((open_sea b.isOpen).mem_nhds
    (show (p, x) ∈ _ from ⟨hp, hx⟩)))).snd

theorem pools_wheel {θ R z} (hx : exterior p.1 (rev θ (R, z))) :
    Wheel id (fun y => ((w p).1 y).1) (pools (w p)) (rev θ (R, z))
      (spoke θ) (R • az θ) pole θ R := by
  obtain ⟨_, y, k⟩ := h.spinsFree hp (R, z) θ hx
  exact ⟨h.brine.physical.harm (p := p) (x := rev θ (R, z)) ⟨hp, hx⟩,
    HasRegularDerivAlongAt.id.eqn, HasRegularDerivAlongAt.id.eqn, HasRegularDerivAlongAt.id.eqn,
    dirDerivWithin_spin (a := fun α => rev α (R, z)) (h.pools_reg hp hx)
      (cd_revolve ..) (y := y) (fun α => congrArg Prod.snd (k α))⟩

omit [Params] [Room] h [MovingLoop] [Wind] in
theorem pole_mem (x) : (0, pole) ∈ b.physical (p, x) 0 :=
  ⟨Batch.zero hp, norm_pole.le, by simp [pole], by simp [pole]⟩

theorem axis_fee {x} (hx : exterior p.1 x) :
    ‖dirDerivWithin univ pole (pools (w p)) x 2‖ ≤ fee := by
  rw [← (((h.pools_reg hp hx).cdat pole).apply 2).eqn]
  exact slice_bound (h.fresh.axial (s := (p, x)) ⟨hp, hx⟩
    (Batch.focus hp le_rfl (.inl (fun _ => norm_nonneg _)))) (pole_mem hp x)

/-- Propagate radial bound on a segment in physical vacuum (can start at axis). -/
theorem inside {a R θ z} (ha : 0 ≤ a) (hab : a ≤ R) (hr : 0 < R)
    {A} (hf : fee ≤ A)
    (hl : ∀ s ∈ Icc a R, exterior p.1 (rev θ (s, z)))
    (h0 : a = 0 ∨ ‖pools (w p) (rev θ (a, z)) ⬝ᵥ spoke θ‖ ≤ ‖a‖ * A) :
    ‖pools (w p) (rev θ (R, z)) ⬝ᵥ spoke θ‖ ≤ ‖R‖ * A := by
  rw [← uIcc_of_le hab] at hl
  apply wheel_line (p := fun s => rev θ (s, z)) (dr := spoke θ) (a := a)
    hr.ne' _ (fee_pos.le.trans hf)
  · exact (h.brine.physical.reg.comp (f := fun s => (p, rev θ (s, z)))
      (by simp_rw [rev_eq]; fun_prop) (fun s hs => ⟨hp, hl s hs⟩)).snd
  · intro t
    simp_rw [rev_eq]
    jets; simp
  · intro t ht
    have hx := hl t ht
    exact ⟨h.pools_reg hp hx, (h.pools_wheel hp hx).ode ((h.axis_fee hp hx).trans hf)⟩
  · rcases h0 with h | h
    · simp [h]
    · trop [hf, h, fee_pos]
  · rw [uIcc_of_le hab]
    exact fun t ht => norm_mono (ha.trans ht.1) ht.2

theorem thin_eq (z : Coord) (hx : ‖r (p.1, z.1)‖ < 1) {s i}
    (ht : Thin p.1 (coord z s)) (hs : onSide i 0 s) :
    pools (w p) (rev z.2 (r (p.1, z.1) + s, (MovingLoop.Y (p.1, z.1)).2)) =
      water (w p) i (coord z s) := by
  rw [← narrow_mer z hx]
  exact (congrArg Prod.snd (h.brine.agree hp ht hs) :)

/-- **Key bore estimate**: radial velocity on the reference inner side.
For narrow radius, apply `inside` from the axis then take the trace. -/
theorem inner (z : Coord) :
    ‖water (w p) .inner (coord z 0) ⬝ᵥ spoke z.2‖ ≤ ‖r (p.1, z.1)‖ * fee := by
  have h0 := (thin_zero p.1 z).wide
  by_cases hx : ‖r (p.1, z.1)‖ < 1
  swap
  · replace hx := le_of_not_gt hx
    apply (norm_dotProduct_le _ _).trans
    have hh := h.water_bound hp .inner h0
    change _ ≤ fee / ‖r (p.1, z.1)‖ at hh
    trop [hx, hh, fee_pos, norm_spoke z.2]
  have hc : RegularAt (coord z) 0 :=
    (cd_coord (HasRegularDerivAlongAt.const z) (HasRegularDerivAlongAt.id (v := 1))).reg
  have hd := (((h.water_reg hp .inner h0).comp (f := coord z) hc).dot (.const (spoke z.2)))
  apply le_of_tendsto (x := 𝓝[<] 0) hd.diff.continuousAt.norm.continuousWithinAt
  have ht := Gap.width_pos (p.1, z.1)
  filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr ht)] with s hs
  have hw : Thin p.1 (coord z s) := abs_lt.mpr ⟨hs.1, hs.2.trans ht⟩
  rw [← h.thin_eq hp z hx hw (i := .inner) hs.2]
  have hR := hw.wide.r_positive
  have he := hw.wide.r_eq
  rw [narrow_mer z hx] at hR he
  change ‖r (p.1, z.1) + s‖ = ‖r (p.1, z.1)‖ at he
  conv_rhs => rw [← he]
  apply h.inside hp le_rfl hR.le hR le_rfl _ (.inl rfl)
  intro a ha
  have hu : a < r (p.1, z.1) := ha.2.trans_lt (add_lt_of_neg_right _ hs.2)
  exact single_hit hx rfl ha.1 ((norm_mono ha.1 hu.le).trans_lt hx) hu.ne _

/-- Transfer to normal velocity: the axial part is cheap by geometry. -/
public theorem inner_face (z : Coord) :
    ‖water (w p) .inner (coord z 0) ⬝ᵥ face (p.1, z.1) z.2‖ ≤ ‖r (p.1, z.1)‖ * fee := by
  let q := (p.1, z.1)
  have ha : ‖(tangent q).1‖ ≤ ‖r q‖ := (jet_tangent_r _).norm
  have hb : ‖(tangent q).2‖ ≤ 1 := (jet_tangent q).snd.norm
  rw [face_eq, rev_eq, dotProduct_add, dotProduct_smul, dotProduct_smul, dot_pole]
  dsimp [q] at *
  trop [ha, hb, h.inner hp z, fee_pos, h.water_axial hp .inner (thin_zero p.1 z).wide]

/-! ## Gradient estimate -/

variable (hf : Funded b σ p bound) (ht : Tight p.1 (σ p))
include ht

-- Both radial traces with tightness. Use velocity jump control.
theorem bothTraces (i z) :
    ‖water (w p) i (coord z 0) ⬝ᵥ spoke z.2‖ ≤ ‖r (p.1, z.1)‖ * bound := by
  cases i with
  | inner => exact (h.inner hp z).trans (by trop [fee_le, fee_pos])
  | outer =>
    rw [← sub_add_cancel (water _ _ _) (water (w p) .inner (coord z 0)), add_dotProduct]
    change ‖delta (w p) z ⬝ᵥ _ + _‖ ≤ _
    trop [h.delta_radial hp z ht, h.inner hp z, fee_le, fee_pos]

include hf

/-- Propagate along height on a branch, in the narrow region where the
transversal is radial. Axial control now uses the cheap lift and funding. -/
theorem narrow (i) (z : Coord) (hr : ‖r (p.1, z.1)‖ < 1)
    {s} (hx : Wide p.1 (coord z s)) :
    ‖water (w p) i (coord z s) ⬝ᵥ spoke z.2‖ ≤ ‖r (p.1, z.1)‖ * bound := by
  let a := r (p.1, z.1)
  let R := a + s
  let x := fun t => coord z (t - a)
  have xe : x R = coord z s := congrArg (coord z) (add_sub_cancel_left a s)
  rw [← xe] at hx ⊢
  have hm t : (mer p.1 (x t)).1 = t := by
    rw [narrow_mer z hr]
    exact add_sub_cancel a t
  have hw t (ht : t ∈ uIcc a R) : Wide p.1 (x t) :=
    (abs_sub_left_of_mem_uIcc ht).trans_lt hx
  have he t (hu : Wide p.1 (x t)) : ‖t‖ = ‖r (p.1, z.1)‖ :=
    (congrArg norm (hm t)).symm.trans hu.r_eq
  rw [← he R hx]
  refine wheel_line (dr := coord 0 1) (a := a) ((hm R) ▸ hx.r_positive).ne'
    (fun t ht => ((he t (hw t ht)).trans (he R hx).symm).le) bound_pos.le ?_ ?_ ?_ ?_
  · have xr : RegularOn x (uIcc a R) := reg_coord (by fun_prop) (by fun_prop)
    exact ((h.brine.branch i).reg.comp (f := fun t => (p, x t)) (by fun_prop)
      (fun t ht => ⟨hp, hw t ht⟩)).snd
  · exact fun t => cd_coord (.const _) (by jets; simp)
  · intro t ht
    have he := hw t ht
    have hd : dirDerivWithin univ (coord 0 1) (world p.1) (x t) = spoke (x t 1) := by
      have hν : nu (p.1, x t 0) = (1, 0) := Room.nu_narrow hr
      simp [world_height, hν, rev_eq]
    have e := h.wheel hp i he hd
    rw [hm] at e
    exact ⟨h.water_reg hp i he, e.ode ((norm_le_pi_norm _ _).trans (h.lift_bound hp hf i he))⟩
  · rw [show x a = coord z 0 from congrArg (coord z) (sub_self a), norm_mul]
    exact mul_le_mul_of_nonneg_left (h.bothTraces hp ht i z) (norm_nonneg _)

theorem tube_axis (i) {x} (hx : Wide p.1 x) :
    ‖water (w p) i x ⬝ᵥ spoke (x 1)‖ ≤ ‖r (p.1, x 0)‖ * bound := by
  rcases lt_or_ge ‖r (p.1, x 0)‖ 1 with hr | hr
  · rw [← coord_label x]
    exact h.narrow hp hf ht i (label x) hr (by rw [coord_label]; exact hx)
  · apply (norm_dotProduct_le _ _).trans
    trop [h.water_bound hp i hx, norm_spoke (x 1), fee_le, fee_pos, hr]

section
omit ht [Params] [Room]

theorem funded_all {x} (hx : exterior p.1 x) :
    JetBound (b.physical (p, x) 0) (fun s => pools (w s.1) s.2) (p, x) bound :=
  (h.fresh.funded (s := (p, x)) ⟨hp, hx⟩
    (Batch.focus hp le_rfl (.inl (fun _ => norm_nonneg _))) hf).mono (by
      have : 1 ≤ rangeFee (p, x) := le_max_left _ _
      trop [this, bound_pos])
end

/-- In physical vacuum. If integrating out from the axis hits
the surface, restart slightly outside where we have agreement
with the outer branch. -/
theorem spoke_bound {R z θ} (hx : exterior p.1 (rev θ (R, z))) (hr : 0 < R) :
    ‖pools (w p) (rev θ (R, z)) ⬝ᵥ spoke θ‖ ≤ ‖R‖ * bound := by
  rcases le_or_gt 1 ‖R‖ with hs | hs
  · have hv : ‖pools (w p) (rev θ (R, z))‖ ≤ bound := (h.funded_all hp hf hx).norm
    apply (norm_dotProduct_le _ _).trans
    trop [hv, hs, norm_spoke θ, bound_pos]
  by_cases hd : ∀ s ∈ Icc 0 R, exterior p.1 (rev θ (s, z))
  · exact h.inside hp le_rfl hr.le hr fee_le hd (.inl rfl)
  unfold exterior at hd
  push Not at hd
  obtain ⟨s, hs', j, hj⟩ := hd
  have hsR : s < R := hs'.2.lt_of_ne (fun e => hx j (by rw [← e]; exact hj))
  have he : MovingLoop.Y (p.1, j.1) = (s, z) := ((rev_eq_iff (Room.r_pos _) hs'.1).mp hj).1
  have hrs : r (p.1, j.1) = s := congrArg Prod.fst he
  have hz : (MovingLoop.Y (p.1, j.1)).2 = z := congrArg Prod.snd he
  subst s z
  let s := r (p.1, j.1)
  have hn := (norm_mono hs'.1 hs'.2).trans_lt hs
  obtain ⟨e, he, he'⟩ := exists_between
    (lt_min (sub_pos.mpr hsR) (Gap.width_pos (p.1, j.1)))
  have h0 : Thin p.1 (coord (j.1, θ) e) :=
    show |e| < width _ from (abs_of_pos he).trans_lt (lt_min_iff.mp he').2
  have ha : s < s + e := lt_add_of_pos_right _ he
  have haR : s + e ≤ R := (lt_sub_iff_add_lt'.mp (lt_min_iff.mp he').1).le
  apply h.inside hp (hs'.1.trans ha.le) haR hr fee_le
  · intro u hu
    have hu0 := hs'.1.trans (ha.le.trans hu.1)
    exact single_hit hn rfl hu0 ((norm_mono hu0 hu.2).trans_lt hs)
      (ha.trans_le hu.1).ne' _
  · right
    rw [h.thin_eq hp (j.1, θ) hn h0 (i := .outer) he]
    have heq := h0.wide.r_eq
    rw [narrow_mer (j.1, θ) hn] at heq
    rw [show ‖r (p.1, j.1) + e‖ = _ from heq]
    exact h.tube_axis hp hf ht .outer h0.wide

/-- Use the wheel bound off-axis; pass to axis by continuity. -/
theorem physical_bound {R z θ} (hx : exterior p.1 (rev θ (R, z))) (hr : 0 ≤ R) (d) :
    ‖dirDerivWithin univ d (pools (w p)) (rev θ (R, z))‖ ≤ bound * ‖d‖ := by
  let f := fun u => rev θ (u, z)
  have hf' : Tendsto f (𝓝[>] R) (𝓝 (rev θ (R, z))) := by
    have : ContinuousAt f R := by unfold f; simp_rw [rev_eq]; fun_prop
    exact this.continuousWithinAt
  apply le_of_tendsto (((h.pools_reg hp hx).cd d).diff.continuousAt.norm.tendsto.comp hf')
  have he : ∀ᶠ u in 𝓝[>] R, (p, f u) ∈ sea b.base :=
    (tendsto_const_nhds.prodMk_nhds hf').eventually ((open_sea b.isOpen).mem_nhds ⟨hp, hx⟩)
  filter_upwards [he, self_mem_nhdsWithin] with u hue hur
  have hu : exterior p.1 (rev θ (u, z)) := hue.2
  have hs : 0 < u := hr.trans_lt hur
  have e := (h.pools_wheel hp hu).bound hs.ne' (h.spoke_bound hp hf ht hu hs)
    (slice_bound (h.funded_all hp hf hu) (pole_mem hp _)) d
  rw [show dirDerivWithin univ d id _ = d from HasRegularDerivAlongAt.id.eqn] at e
  exact e

/-- Global radial and gradient bounds. -/
public theorem gentle : Gentle (w p) p.1 where
  physical {x} hx := by
    obtain ⟨R, z, θ, hr, rfl⟩ := revolved x
    exact h.physical_bound hp hf ht hx hr
  branch i {x} hx d := by
    have hl := hx.lift (1, 0)
    simp [rev_eq] at hl
    refine (h.wheel hp i hx hl).bound hx.r_positive.ne' ?_ (h.lift_bound hp hf i hx) d
    rw [hx.r_eq]
    exact h.tube_axis hp hf ht i hx
  axis {x} hx := by
    obtain ⟨R, z, θ, hr, rfl⟩ := revolved x
    obtain ⟨_, y, k⟩ := h.spinsFree hp (R, z) θ hx
    have e : pools (w p) (rev θ (R, z)) = rev θ y := congrArg Prod.snd (k θ)
    change radial (pools _ _) ≤ _
    unfold radial
    rw [e, radial_rev, radial_rev, mul_comm, ← spoke_proj θ y, ← e]
    rcases hr.eq_or_lt with rfl | hr
    · simpa using (h.pools_wheel hp hx).radial_eq
    exact h.spoke_bound hp hf ht hx hr
  tube_axis i {x} hx := by
    obtain ⟨y, e⟩ := h.water_rev hp i hx
    change radial (water _ _ _) ≤ _ * radial (rev _ (mer p.1 x))
    unfold radial
    rw [e, radial_rev, radial_rev, hx.r_eq, mul_comm, ← spoke_proj (x 1) y, ← e]
    exact h.tube_axis hp hf ht i hx

end Raw
end HarmonicTransfer.Cavity

end OAI.MathematicalPhysics.NavierStokes
