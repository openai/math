module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhysicalExtension.Tiles
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FldBasic
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TrigonometricField
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CalculusInCylindricalCoordinates
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PackPacket

/-!
# Cartesian differentiation

First-order calculus with plane rotation and dilation generators. We
use this both for constructing single Fourier modes and for continuation
of a general harmonic germ at the wall.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.PhysicalExtension

open Analysis.AsymptoticField Set Filter TrigonometricField
open scoped Topology FastCol FastPack

variable [Scale]

namespace SpaceNotation

abbrev DX {b : Tile AsymptoticVector3} := pd (b := b) (asymptoticUnitVec 0)
abbrev DY {b : Tile AsymptoticVector3} := pd (b := b) (asymptoticUnitVec 1)
abbrev DZ {b : Tile AsymptoticVector3} := pd (b := b) (asymptoticUnitVec 2)
abbrev Dρ {b : Tile (𝓡 × 𝓡)} := pd (b := b) (0, 1)
abbrev Dz {b : Tile (𝓡 × 𝓡)} := pd (b := b) (1, 0)

end SpaceNotation

open SpaceNotation

theorem depth_le_z : depth ≤ ‖K‖⁻¹ := by
  rw [K, norm_cpowN, ← Real.exp_neg, depth, Real.exp_le_exp]
  norm_num [Ex.K]

section

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  {b : Tile X}

/-- Repeated differentiation with an affine factor. -/
lemma pdn_affine {v : X} {w : TrigonometricField b}
    (hw : pd v (pd v w) = 0) (f : TrigonometricField b) (n : ℕ) :
    pdn v (n + 1) (w * f) =
      w * pdn v (n + 1) f + (n + 1 : 𝓒) • (pd v w * pdn v n f) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_add, zero_add, one_smul, pdn_one, pdn_one, pdn_zero, pd_mul, add_comm]
  | succ n ih =>
    rw [pdn_succ', ih, map_add, map_smul, pd_mul, pd_mul, hw, zero_mul, zero_add,
        ← pdn_succ', ← pdn_succ', Nat.cast_succ, add_smul (_ + _), one_smul]
    rw [add_assoc, add_comm _ (_ + _), add_assoc]

end

/-- Transversely bounded domain. -/
class Bounded (b : Tile AsymptoticVector3) : Prop where
  bound (i : Fin 3) (hi : i ≠ 2) : ∃ R, ∀ x ∈ b.dom, ‖x i‖ ≤ R

variable {b : Tile AsymptoticVector3}

section
variable [Bounded b]

def axisCoord (i : Fin 3) (hi : i ≠ 2) : TrigonometricField b :=
  of _ (Tile.fits_linear (l := ContinuousLinearMap.proj i) (Bounded.bound i hi))

def X : TrigonometricField b := axisCoord 0 (by decide)
def Y : TrigonometricField b := axisCoord 1 (by decide)

theorem axisCoord_apply (i hi) {x} (hx : x ∈ b.dom) :
    (axisCoord i hi : TrigonometricField b) x = x i :=
  of_apply _ _ hx

theorem pd_coord (i hi) (j) :
    pd (asymptoticUnitVec j) (axisCoord i hi : TrigonometricField b) = if i = j then 1 else 0 := by
  rw [pd_linear _ (ContinuousLinearMap.proj i) (fun _ => axisCoord_apply i hi)]
  simp only [ContinuousLinearMap.proj_apply, asymptoticUnitVec, Pi.single_apply]
  split <;> simp <;> rfl

theorem X_apply {x} (hx : x ∈ b.dom) : (X : TrigonometricField b) x = x 0 := axisCoord_apply _ _ hx
theorem Y_apply {x} (hx : x ∈ b.dom) : (Y : TrigonometricField b) x = x 1 := axisCoord_apply _ _ hx
theorem dx_X : DX (X : TrigonometricField b) = 1 := pd_coord 0 (by decide) 0
theorem dy_X : DY (X : TrigonometricField b) = 0 := pd_coord 0 (by decide) 1
theorem dz_X : DZ (X : TrigonometricField b) = 0 := pd_coord 0 (by decide) 2
theorem dx_Y : DX (Y : TrigonometricField b) = 0 := pd_coord 1 (by decide) 0
theorem dy_Y : DY (Y : TrigonometricField b) = 1 := pd_coord 1 (by decide) 1
theorem dz_Y : DZ (Y : TrigonometricField b) = 0 := pd_coord 1 (by decide) 2

/-- Generators of planar dilation and rotation. -/
def dilation (f : TrigonometricField b) : TrigonometricField b := X * DX f + Y * DY f
def rotation (f : TrigonometricField b) : TrigonometricField b := X * DY f - Y * DX f

lemma dilation_apply (f : TrigonometricField b) {x} (hx : x ∈ b.dom) :
    dilation f x = x 0 * DX f x + x 1 * DY f x := by
  rw [dilation, TrigonometricField.add_apply, TrigonometricField.mul_apply,
    TrigonometricField.mul_apply, X_apply hx, Y_apply hx]

lemma rotation_apply (f : TrigonometricField b) {x} (hx : x ∈ b.dom) :
    rotation f x = x 0 * DY f x - x 1 * DX f x := by
  rw [rotation, TrigonometricField.sub_apply, TrigonometricField.mul_apply,
    TrigonometricField.mul_apply, X_apply hx, Y_apply hx]

theorem rotation_smul (z : 𝓒) (f : TrigonometricField b) :
    rotation (z • f) = z • rotation f := by
  rw [rotation, map_smul, map_smul, rotation, smul_sub, mul_smul_comm, mul_smul_comm]

theorem dil_rot (f : TrigonometricField b) :
    dilation (dilation f) + rotation (rotation f) =
      (X ^ 2 + Y ^ 2) * (DX (DX f) + DY (DY f)) := by
  simp only [dilation, rotation, map_add, map_sub, pd_mul, dx_X, dy_Y, dy_X, dx_Y, zero_mul,
             one_mul, zero_add]
  ring

theorem quad_apply {x} (hx : x ∈ b.dom) :
    (X ^ 2 + Y ^ 2 : TrigonometricField b) x = (2 * area x : 𝓡) := by
  rw [TrigonometricField.add_apply, TrigonometricField.pow_apply,
    TrigonometricField.pow_apply, X_apply hx, Y_apply hx, two_mul_area]
  simp

/-- Variables in an annular profile. -/
abbrev Orbit := (𝓡 × 𝓡) × 𝓡

def point (q : Orbit) := polar q.1.1 q.1.2 q.2

def axial : Orbit := ((1, 0), 0)
def azimuth : Orbit := ((0, 1), 0)
/-- Area direction, not radius. -/
def radial : Orbit := ((0, 0), 1)

omit [Bounded b] in
theorem reg_point {S : Set Orbit} (hp : ∀ q ∈ S, 0 < q.2) :
    RegularOn point S :=
  Asymptotic.RegOn.polar RegularOn.id.fst.fst RegularOn.id.fst.snd RegularOn.id.snd hp

theorem pd_polarVec (f : TrigonometricField b) {x} (hx : x ∈ b.dom) (z a w : 𝓡) :
    pd (polarVec x z a w) f x =
      z * (DZ f x) + a * rotation f x + w * dilation f x := by
  rw [rotation_apply f hx, dilation_apply f hx,
    pd_apply _ _ hx, dirDerivWithin_eq_sum_asymptoticUnitVec,
      Fin.sum_univ_three, polarVec_zero, polarVec_one, polarVec_two]
  simp only [pd_apply _ _ hx, Algebra.smul_def, map_add, map_sub, map_mul]
  ring

variable (f : TrigonometricField b) {q : Orbit}

/-- Chain rule in cylindrical coordinates. -/
theorem dirDerivWithin_point (hq : point q ∈ b.dom) (hp : 0 < q.2) (v : Orbit) :
    dirDerivWithin univ v (fun q => f (point q)) q =
      v.1.1 * DZ f (point q) + v.1.2 * rotation f (point q)
        + (v.2 / (2 * q.2) : 𝓡) * dilation f (point q) := by
  have he : HasRegularDerivAlongAt q v point (polarVec (point q) v.1.1 v.1.2 (v.2 / (2 * q.2))) :=
    Asymptotic.CDAt.polar HasRegularDerivAlongAt.id.fst.fst
      HasRegularDerivAlongAt.id.fst.snd HasRegularDerivAlongAt.id.snd hp
  rw [(he.after f (f.jet hq).reg).eqn, ← pd_apply _ _ hq, pd_polarVec _ hq]

theorem dirDerivWithin_azimuth (hq : point q ∈ b.dom) (hp : 0 < q.2) :
    dirDerivWithin univ azimuth (fun q => f (point q)) q = rotation f (point q) := by
  rw [dirDerivWithin_point _ hq hp]
  simp [azimuth]

theorem dirDerivWithin_axial (hq : point q ∈ b.dom) (hp : 0 < q.2) :
    dirDerivWithin univ axial (fun q => f (point q)) q = DZ f (point q) := by
  rw [dirDerivWithin_point _ hq hp]
  simp [axial]

theorem dirDerivWithin_radial (hq : point q ∈ b.dom) (hp : 0 < q.2) :
    (2 * q.2 : 𝓡) * dirDerivWithin univ radial (fun q => f (point q)) q = dilation f (point q) := by
  rw [dirDerivWithin_point _ hq hp]
  simp only [radial, map_zero, zero_mul, zero_add]
  rw [← mul_assoc, ← map_mul, one_div, mul_inv_cancel₀ (mul_pos zero_lt_two hp).ne',
      map_one, one_mul]

end

lemma decode_mul (x : AsymptoticVector3) {d e a b : 𝓒}
    (ha : x 0 * d + x 1 * e = a) (hb : x 0 * e - x 1 * d = b) :
    (2 * area x : 𝓡) * d = a * x 0 - b * x 1 ∧
    (2 * area x : 𝓡) * e = a * x 1 + b * x 0 := by
  rw [← ha, ← hb, two_mul_area, map_add, map_pow, map_pow]
  constructor <;> ring

lemma cgrad_eq (f : TrigonometricField b) {φ : AsymptoticVector3 → 𝓒} {x}
    (hx : x ∈ b.dom) (h : f =ᶠ[𝓝 x] φ) (i) :
    cgrad univ φ x i = pd (asymptoticUnitVec i) f x :=
  (pd_germ hx h (asymptoticUnitVec i)).symm

/-- Laplacian in the field algebra. -/
def lap : TrigonometricField b →L[𝓒] TrigonometricField b := DX ∘L DX + DY ∘L DY + DZ ∘L DZ

lemma lap_eq (f : TrigonometricField b) :
    lap f = DX (DX f) + DY (DY f) + DZ (DZ f) := rfl

theorem lap_apply (f : TrigonometricField b) {φ : AsymptoticVector3 → 𝓒} {x}
    (hx : x ∈ b.dom) (h : f =ᶠ[𝓝 x] φ) :
    lap f x = clap univ φ x := by
  have d (v : AsymptoticVector3) : pd v (pd v f) x =
    dirDerivWithin univ v (dirDerivWithin univ v φ) x :=
    (pds_apply [v, v] f hx).trans (cds_congr_nhds h _)
  rw [lap_eq, TrigonometricField.add_apply,
    TrigonometricField.add_apply, d, d, d, clap, Fin.sum_univ_three]

theorem weighted_div [Bounded b] (f g : TrigonometricField b) :
    dilation (dilation f) + rotation (rotation f) + (X ^ 2 + Y ^ 2) * DZ g =
      (X ^ 2 + Y ^ 2) * (DX (DX f) + DY (DY f) + DZ g) := by rw [dil_rot, ← mul_add]

theorem dil_rot_lap [Bounded b] (f : TrigonometricField b) :
    dilation (dilation f) + rotation (rotation f) + (X ^ 2 + Y ^ 2) * DZ (DZ f)
      = (X ^ 2 + Y ^ 2) * lap f := by
  exact weighted_div ..

instance [ExRad] (s : Side) : Bounded (cartTile s) where
  bound i hi := by
    refine ⟨‖ExRad.R‖ ^ 2, fun x hx => (coord_le_area x hi).trans ?_⟩
    have h := (one_lt_pow₀ ExRad.big (by decide : 2 ≠ 0)).le
    refine max_le h ?_
    cases s with
    | inner => exact (norm_mem_inner hx).trans h
    | outer => exact hx.2.le

/-!
## Radial modes

Matrix-free intertwining with Cartesian Laplacian. We compare radial
field profiles (with an optional power of the radius removed) to
Cartesian ones by sampling both at common points; no identification of
the two field spaces needed. In particular our estimates can use larger
Cartesian caps at large radius than pullback alone would give.
-/

/-- The bore angular mean is special. -/
abbrev Stream (s : Side) (m : ℤ) := s = .inner ∧ m = 0

/-- Power of radius extracted from the potential; bore regularity. -/
def power (s : Side) (m : ℤ) : ℕ := match s with
  | .inner => m.natAbs
  | .outer => 0

/-- Azimuthal factor and any extracted power. -/
def factorAt (s : Side) (m : ℤ) (q : Orbit) : 𝓒 :=
  wave (m * q.1.2) * (Polar.rad q.2 : 𝓒) ^ power s m

lemma factorAt_half (s : Side) (m : ℤ) (z θ : 𝓡) :
    factorAt s m ((z, θ), 1 / 2) = wave (m * θ) := by
  rw [factorAt, Polar.rad_wall, map_one, one_pow, mul_one]

lemma factorAt_zero (s : Side) (q : Orbit) : factorAt s 0 q = 1 := by
  cases s <;> simp [factorAt, power]

lemma factorAt_neg (s : Side) (m : ℤ) (q : Orbit) :
    factorAt s (-m) q = star (factorAt s m q) := by
  have he : power s (-m) = power s m := by cases s <;> simp [power]
  rw [factorAt, factorAt, star_mul', star_wave, star_pow, he, Int.cast_neg, neg_mul]
  simp

private def weight (s : Side) (m : ℤ) (q v : Orbit) : 𝓒 :=
  cI * m * v.1.2 + (v.2 / (2 * q.2) : 𝓡) * (power s m : 𝓒)

private lemma factorAt_cd (s : Side) (m : ℤ) {q : Orbit} (hp : 0 < q.2) (v : Orbit) :
    HasRegularDerivAlongAt q v (factorAt s m) (factorAt s m q * weight s m q v) := by
  have ha : HasRegularDerivAlongAt q v (fun q => m * q.1.2) (m * v.1.2) :=
    ((HasRegularDerivAlongAt.const (m : 𝓡)).mul HasRegularDerivAlongAt.id.fst.snd).of_eq
      (by rw [zero_mul, zero_add])
  have hr : HasRegularDerivAlongAt q v (fun q => Polar.rad q.2) (v.2 / (2 * q.2) * Polar.rad q.2) :=
    Asymptotic.CDAt.radial HasRegularDerivAlongAt.id.snd hp
  refine (ha.wave.mul (hr.ofReal.pow (power s m))).of_eq ?_
  rw [factorAt, weight, map_mul, map_intCast, map_mul]
  cases power s m with
  | zero => rw [Nat.cast_zero]; ring
  | succ n => rw [Nat.succ_sub_one, pow_succ]; ring

variable [ExRad]

abbrev ringTile (s : Side) : Tile (𝓡 × 𝓡) := zTile.prod (areaTile s)

variable {s : Side}

lemma norm_factorAt (m : ℤ) {q : Orbit} (hq : q.2 ∈ strip s) (hp : 0 ≤ q.2) :
    ‖factorAt s m q‖ ≤ 1 ∧
    (¬ Stream s m → ‖factorAt s m q‖ ≤ Real.sqrt ‖q.2‖) := by
  rw [factorAt, norm_mul, norm_wave, one_mul, norm_pow, norm_algebraMap', Polar.norm_rad hp]
  cases s with
  | outer =>
    rw [power, pow_zero]
    exact ⟨le_rfl, fun _ => Real.one_le_sqrt.mpr (norm_ge_of_half_before hq.1)⟩
  | inner =>
    have h : Real.sqrt ‖q.2‖ ≤ 1 := Real.sqrt_le_one.mpr (norm_mem_inner hq)
    refine ⟨pow_le_one₀ (Real.sqrt_nonneg _) h, fun hm =>
      pow_le_of_le_one (Real.sqrt_nonneg _) h ?_⟩
    exact (Int.natAbs_pos.mpr (fun e => hm ⟨rfl, e⟩)).ne'

/-- Area coordinate (physical squared radius over two). -/
def rho : TrigonometricField (ringTile s) :=
  of _ (Tile.fits_linear (l := ContinuousLinearMap.snd 𝓡 𝓡 𝓡) (by
    cases s with
    | outer => exact ⟨_, fun _ hx => hx.2.2.le⟩
    | inner => exact ⟨_, fun _ hx => norm_mem_inner hx.2⟩))

lemma rho_apply {p} (hp : p ∈ (ringTile s).dom) : (rho (s := s)) p = p.2 := by
  rw [rho, of_apply _ _ hp]
  rfl

lemma dρ_rho : Dρ (rho (s := s)) = 1 := by
  rw [pd_linear rho (ContinuousLinearMap.snd 𝓡 𝓡 𝓡) (fun _ hp => rho_apply hp)]
  simp
  rfl

lemma dz_rho : Dz (rho (s := s)) = 0 := by
  rw [pd_linear rho (ContinuousLinearMap.snd 𝓡 𝓡 𝓡) (fun _ hp => rho_apply hp)]
  simp
  rfl

/-- Euler operator in the profile convention. -/
def euler (m : ℤ) (f : TrigonometricField (ringTile s)) : TrigonometricField (ringTile s) :=
  2 * rho * Dρ f + (power s m : TrigonometricField (ringTile s)) * f

/-- Mode correspondence tested at positive radii. -/
def Tracks (m : ℤ) (f : TrigonometricField (cartTile s))
    (g : TrigonometricField (ringTile s)) : Prop :=
  ∀ (q : Orbit), q.2 ∈ strip s → 0 < q.2 →
    f (point q) = factorAt s m q * g (q.1.1, q.2)

lemma polar_mem {y} (hy : y ∈ strip s) (hp : 0 ≤ y) (z θ : 𝓡) :
    polar z θ y ∈ (cartTile s).dom := by
  change area _ ∈ strip s
  rwa [area_polar _ _ hp]

omit [ExRad] in
lemma area_point (q : Orbit) (hp : 0 ≤ q.2) : area (point q) = q.2 := area_polar _ _ hp

/-- Cylindrical sampling away from the axis norms a field. -/
lemma norm_orbit_le {f : TrigonometricField (cartTile s)} {A : ℝ}
    (h : ∀ q : Orbit, q.2 ∈ strip s → 0 < q.2 → ‖f (point q)‖ ≤ A) :
    ‖f‖ ≤ A := by
  refine TrigonometricField.norm_le fun x hx => ?_
  obtain ⟨θ, hθ⟩ := exists_polar x
  rw [← hθ]
  have hv := continuous_polar_area (z := x 2) (θ := θ)
  have hc : ContinuousAt (fun y => f (polar (x 2) θ y)) (area x) :=
    (f.diff (x := polar _ _ (area x)) (by rwa [hθ])).continuousAt.comp hv.continuousAt
  refine le_of_tendsto (hc.norm.continuousWithinAt (s := Ioi (area x))) ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds ((areaTile s).isOpen.mem_nhds hx),
    self_mem_nhdsWithin] with y hy hy'
  exact h ((x 2, θ), y) hy ((area_nonneg x).trans_lt hy')

lemma ext_orbit {f g : TrigonometricField (cartTile s)}
    (h : ∀ (q : Orbit), q.2 ∈ strip s → 0 < q.2 → f (point q) = g (point q)) :
    f = g := by
  refine sub_eq_zero.mp (norm_le_zero_iff.mp (norm_orbit_le fun q hq hp => ?_))
  rw [TrigonometricField.sub_apply, h q hq hp, sub_self, norm_zero]

namespace Tracks

variable {m : ℤ} {f f' : TrigonometricField (cartTile s)} {g g' : TrigonometricField (ringTile s)}

lemma unique (h : Tracks m f g) (h' : Tracks m f' g) : f = f' :=
  ext_orbit fun q hq hp => (h q hq hp).trans (h' q hq hp).symm

lemma add (h : Tracks m f g) (h' : Tracks m f' g') :
    Tracks m (f + f') (g + g') :=
  fun q hq hp => by rw [TrigonometricField.add_apply, h q hq hp,
    h' q hq hp, TrigonometricField.add_apply, mul_add]

lemma star (h : Tracks m f g) : Tracks (-m) (star f) (star g) :=
  fun q hq hp => by rw [TrigonometricField.star_apply, h q hq hp,
    star_mul', factorAt_neg, TrigonometricField.star_apply]

lemma half (h : Tracks m f g) (z θ : 𝓡) :
    f (polar z θ (1 / 2)) = wave (m * θ) * g (z, 1 / 2) := by
  change f (point ((z, θ), 1 / 2)) = _
  rw [h _ (half_mem_strip _) (by norm_num), factorAt_half]

lemma norm_le (h : Tracks m f g) : ‖f‖ ≤ ‖g‖ := by
  refine norm_orbit_le fun q hq hp => ?_
  rw [h q hq hp]
  exact um_mul_left (norm_factorAt m hq hp.le).1 (norm_apply_le _ _)

private lemma dirDerivWithin_point_eq (h : Tracks m f g) {q : Orbit} (hq : q.2 ∈ strip s)
    (hp : 0 < q.2) (v : Orbit) :
    dirDerivWithin univ v (fun q => f (point q)) q =
      factorAt s m q * weight s m q v * g (q.1.1, q.2) +
        factorAt s m q * pd (v.1.1, v.2) g (q.1.1, q.2) := by
  have he : (fun q => f (point q)) =ᶠ[𝓝 q] (fun q => factorAt s m q * g (q.1.1, q.2)) := by
    have hq' : (areaTile s).dom ∩ Ioi 0 ∈ 𝓝 q.2 :=
      inter_mem ((areaTile s).isOpen.mem_nhds hq) (lt_mem_nhds hp)
    filter_upwards [(continuous_snd.tendsto q) hq'] with _ h' using h _ h'.1 h'.2
  refine (cds_congr_nhds he [v]).trans ?_
  have hm : (q.1.1, q.2) ∈ (ringTile s).dom := ⟨trivial, hq⟩
  rw [pd_apply _ _ hm]
  exact ((factorAt_cd s m hp v).mul
    ((HasRegularDerivAlongAt.id.fst.fst.prod HasRegularDerivAlongAt.id.snd).after g
      (g.jet hm).reg)).eqn

lemma axial_deriv (h : Tracks m f g) : Tracks m (DZ f) (Dz g) := by
  intro q hq hp
  rw [← dirDerivWithin_axial f (polar_mem hq hp.le ..) hp, h.dirDerivWithin_point_eq hq hp]
  simp [weight, axial]

lemma azimuth_deriv (h : Tracks m f g) :
    rotation f = (cI * m : 𝓒) • f := by
  refine ext_orbit fun q hq hp => ?_
  rw [← dirDerivWithin_azimuth f (polar_mem hq hp.le ..) hp,
    h.dirDerivWithin_point_eq hq hp, TrigonometricField.smul_apply,
      smul_eq_mul, h q hq hp]
  have he : pd (azimuth.1.1, azimuth.2) g = 0 := TrigonometricField.pd_zero_dir _
  rw [he, TrigonometricField.zero_apply, mul_zero, add_zero]
  have hw : weight s m q azimuth = cI * m := by simp [weight, azimuth]
  rw [hw, mul_comm (factorAt ..), mul_assoc]

lemma radial_deriv (h : Tracks m f g) : Tracks m (dilation f) (euler m g) := by
  intro q hq hp
  rw [← dirDerivWithin_radial f (polar_mem hq hp.le ..) hp, h.dirDerivWithin_point_eq hq hp]
  have hw : (2 * q.2 : 𝓡) * weight s m q radial = power s m := by
    simp only [weight, radial, map_zero, mul_zero, zero_add]
    rw [← mul_assoc, ← map_mul, one_div, mul_inv_cancel₀ (mul_pos zero_lt_two hp).ne',
        map_one, one_mul]
  rw [euler, TrigonometricField.add_apply, TrigonometricField.mul_apply,
    TrigonometricField.mul_apply, TrigonometricField.mul_apply, ofNat_apply,
      rho_apply (show (q.1.1, q.2) ∈ (ringTile s).dom from ⟨trivial, hq⟩),
        TrigonometricField.natCast_apply, ← hw,
      map_mul, map_ofNat]
  simp only [radial]
  ring

lemma rot_rot (h : Tracks m f g) :
    rotation (rotation f) = -((m : 𝓒) ^ 2) • f := by
  rw [h.azimuth_deriv, rotation_smul, h.azimuth_deriv, smul_smul, ←sq, mul_pow, cI_sq, neg_one_mul]

lemma azimuth_twice (h : Tracks m f g) :
    Tracks m (rotation (rotation f)) (-((m : TrigonometricField (ringTile s)) ^ 2 * g)) := by
  intro q hq hp
  rw [h.rot_rot, TrigonometricField.smul_apply, smul_eq_mul, h q hq hp,
      TrigonometricField.neg_apply, TrigonometricField.mul_apply,
        TrigonometricField.pow_apply, TrigonometricField.intCast_apply]
  ring

lemma quadratic (h : Tracks m f g) :
    Tracks m ((X ^ 2 + Y ^ 2) * f) (2 * rho * g) := by
  intro q hq hp
  have hx : point q ∈ (cartTile s).dom := polar_mem hq hp.le ..
  have hy : (q.1.1, q.2) ∈ (ringTile s).dom := ⟨trivial, hq⟩
  rw [TrigonometricField.mul_apply, quad_apply hx, area_point q hp.le, h q hq hp, mul_left_comm,
      TrigonometricField.mul_apply, TrigonometricField.mul_apply,
        rho_apply hy, ofNat_apply, map_mul, map_ofNat]

/-- Divergence in terms of a potential for transverse velocity. -/
lemma divergence (h : Tracks m f g) (h' : Tracks m f' g')
    (eqn : euler m (euler m g) -
      (m : TrigonometricField (ringTile s)) ^ 2 * g + 2 * rho * Dz g' = 0) :
    DX (DX f) + DY (DY f) + DZ f' = 0 := by
  have he := (h.radial_deriv.radial_deriv.add h.azimuth_twice).add h'.axial_deriv.quadratic
  rw [← sub_eq_add_neg, eqn, weighted_div] at he
  refine ext_orbit fun q hq hp => ?_
  have hx : point q ∈ (cartTile s).dom := polar_mem hq hp.le ..
  specialize he q hq hp
  rw [TrigonometricField.mul_apply, quad_apply hx,
    area_point q hp.le, TrigonometricField.zero_apply, mul_zero] at he
  exact (mul_eq_zero.mp he).resolve_left ((map_ne_zero _).mpr (mul_pos zero_lt_two hp).ne')

end Tracks

end HarmonicTransfer.PhysicalExtension

end

end OAI.MathematicalPhysics.NavierStokes
