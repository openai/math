module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Lantern.Launch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Round
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.Probe
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KRing

/-!
# Bridge bearings — launch

Cf. ADS rgeo, bridge and mate pencils.

For a lantern, solve at launch and then follow the ray to a given
affine parameter. We'll know the point and velocity in polar
coordinates, even close to the edge of the plot, on either wing.

Coordinate reminders (`k : Keel K`, plate `k.g`, wing sign σ):

* `q` = (t, φ, R, u): physical time, longitude and scaled radius
  R = (r−3)/spin at launch; u = affine parameter.
* The coordinate is `k.label q`: cylinder coordinates
  (σ t/√27, σ φ, spin R/√3), then affine parameter.
* Launch point: `k.pier q` in (t, φ, r, y); oriented latitude σ y
  = `k.lat`. `anchor` = Cartesian position, `bow` = matrix from
  cylinder basis (fourth coordinate σ y) to Cartesian.
* `k.z` = normalized launch phase: rate of t/√27 exactly one;
  `k.time` = corresponding normalized parameter; `hop` = phase then.
* Endpoint: `plot` in (t, φ, R, y). Need a consistent unwrapping of φ.

Here we go as far as the initial normalized radial velocity.
Second part of the file: endpoint readings, using the round
approximation. Key results include `Keel.Wet` lemmas:
`valid` (socket validity); `planted` (`Round.Seed`); `ride` (actual
vs normalized phase); `target` (longitude branch); `position`
and `column_near` (the sharp estimates).

## Scales

Per geodesic environment we use a uniform bound `ballast` and scale
`drop`. This is enough to work numerically with the round limit.
All through this part, the calculation will charge powers of the
drop scale (the parameter called m in Round, not to be confused
with m in the hall). We need estimates in actual units, not just
valuation prices, for operation even in late years.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Lantern

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped ZoomCalc.KRing KArith TrigBox
section
open scoped Arch.Probe

open DSL Ultra ZoomCalc
open Silo Stave Stage
open scoped Matrix ZoomCalc.Fast.Table ZoomCalc.Fast
open Geod

open scoped ZoomCalc.Ferry
open ZoomCalc.Cart (size)
open Set hiding diagonal

lemma atFour {P : Fin 4 → Prop} (a : P 0) (b : P 1) (c : P 2) (d : P 3) :
    ∀ i, P i := by
  intro i
  fin_cases i <;> assumption

variable [Zoom] [Request] [Design] [Block] [Grain]

/-- Price-zero allowance from the reciprocal of the fixed grain. -/
def canopy : K := (K.real Grain.p)⁻¹

/-- Per-year parameters. Use one instance locally to carry through
the scale assumptions. -/
class Lake where
  scale : K
  drop : K
  ballast : K
  controls : Arch.Probe.Scale scale drop
  limit : Arch.Probe.Flare scale canopy
  load : ballast ∈ Icc 1 canopy

variable [Lake]
open Lake

def tide (r : ℚ) : K := scale ^ s r

/-- Apply the Probe interval arithmetic tactic with `Lake` scales.
In particular `drop`, `canopy`, and `tide r` (slot literals)
will be known scales. As with Probe, hints for bound propagation only;
optional `with` expressions to supply extra nodes, `aux h` for an
extra factor, `+scalar` to suppress vector rules; optional `via [...]`
to unfold definitions.
-/
scoped syntax "dip" ("+show")? (atomic("+" &"scalar"))? (ppSpace &"aux " term:max)?
    (ppSpace &"via " "[" ident,* "]")?
    (ppSpace "[" term,* "]")? (" with " "[" term,* "]")? : tactic

macro_rules
| `(tactic| dip $[+show%$sh]? $[+scalar%$scalar]? $[aux $aux]? $[via [$us,*]]?
     $[[$hs,*]]? $[with [$ls,*]]?) => do
  let ns := #[← `(ident|tide)] ++ (us.map (·.getElems)).getD #[]
  `(tactic| rodprobe $[+show%$sh]? $[+scalar%$scalar]? (unfold := [$ns,*])
     (flare := Lake.limit) $[(aux := $aux)]? Lake.controls $[[$hs,*]]? $[with [$ls,*]]?)

lemma drop_tiny : 0 < drop ∧ drop < 1e-100 := by dip

section
omit [Request] [Design] [Block] [Lake]

lemma canopy_exact : ExactPrice 0 canopy := by
  unfold canopy; zprice [ExactPrice.real Grain.pos.ne']

lemma grain_eq : K.real Grain.p = canopy⁻¹ := (inv_inv _).symm

lemma reserve_eq : reserve = canopy⁻¹ ^ 30 := by
  rw [← grain_eq, ← map_pow]
  rfl

omit [Grain] in
lemma beta_mem : (beta : K) ∈ Icc 1e-5 2e-5 := by
  change K.sqrt 3 / _ ∈ _
  have h := K.sq_sqrt (by karith : (0:K) ≤ 3)
  constructor
  · have l : (1:K) ≤ K.sqrt 3 := le_of_sq_le_sq (by karith [h]) (K.sqrt_nonneg _)
    karith [l]
  · karith [h, sq_nonneg (K.sqrt 3 - 1)]

end

namespace Keel

/-- Per chart assumptions, before calibration. Spin and radius scale
come with the profile. Yaw can be nearly constant. -/
structure Floats (k : Keel K) (l : Ledger K) : Prop where
  ready : k.g.Ready
  wind : k.spin = drop^1000 / K.sqrt (tide 300)
  profile : Round.Profile drop k.spin (tide 295) l.nom
  service : Round.Service ballast drop k.spin (tide 295) l.nom
  yaw_hol : ∀ q, HolAt (k.yaw l) q
  yard (q : K4) : |k.yaw l q - -k.spin * k.vel / K.sqrt 3| ≤ tide 700
  steady (q r : K4) : |k.yaw l q - k.yaw l r| ≤ tide 700 * size (q-r)

/-- Through a slightly larger slab than the intended rectangle. -/
structure Wet (k : Keel K) (l : Ledger K) (q : K4) : Prop extends k.Floats l where
  slab : q ∈ k.g.slab (-5e-4)

section
omit [Request] [Design] [Block] [Lake] [Grain]
variable (k : Keel K)

/-- Target angular data. -/
def cos0 := K.cos k.lat
def maxZ := K.sqrt (1 - k.pitch ^ 2)
def north0 := K.sqrt (1 - k.pitch ^ 2 / k.cos0 ^ 2)

lemma sign_cases : k.σ = 1 ∨ k.σ = -1 := by unfold σ; cases k.e <;> simp [Wing.sign]

lemma cos (t : K) : K.cos (k.σ*t) = K.cos t := by
  rcases k.sign_cases with e|e <;> simp [e, K.cos_neg]

lemma sin (t : K) : K.sin (k.σ*t) = k.σ*K.sin t := by
  rcases k.sign_cases with e|e <;> simp [e, K.sin_neg]

lemma pier_cos (q : K4) : K.cos (k.pier q 3) = k.cos0 := k.cos _

end

omit [Request] [Design] [Block] [Lake] in
lemma diff_band (k : Keel K) :
    k.diff ∈ Icc (canopy⁻¹ ^ 30) (2 * canopy⁻¹ ^ 30) := reserve_eq ▸ k.diff_mem

namespace Floats
variable {k : Keel K} {l : Ledger K} (h : k.Floats l)
include h

lemma pitch : k.pitch ∈ Icc 0.499 0.501 := h.ready.pitchK
lemma lat : k.lat ∈ Icc 0 0.65 := h.ready.latK
lemma start : k.start ∈ Icc 0 0.78 := h.ready.startK
lemma vel : k.vel ∈ Icc (-1) 1 := h.ready.velK
lemma spin : k.spin ∈ Icc (drop^1000) (drop^999) := ⟨h.profile.s_lo, h.profile.s_hi⟩
lemma pos : 0 < k.spin := by dip [h.spin]

lemma cos0 : k.cos0 ∈ Icc 0.78 1 := by
  have : |k.lat| < 0.66 := by dip [h.lat]
  unfold Keel.cos0
  revert this
  generalize k.lat = y
  ferry [y]
  intro y g
  refine ⟨?_, Real.cos_le_one _⟩
  trigbox [show y ∈ Icc (-0.66) 0.66 from abs_le.mp g.le]

lemma maxZ : k.maxZ ∈ Icc 0.86 0.87 := by unfold Keel.maxZ; dip [h.pitch]
lemma north0 : k.north0 ∈ Icc 0.75 1 := by unfold Keel.north0; dip [h.pitch, h.cos0]

lemma start_eq : k.start = lapK k.pitch k.lat :=
  (lap_reads (Reads.real k.g.pitch) (Reads.real k.g.lat) h.ready.pitchNear).eq
    (Reads.real k.g.start) (.of_forall rfl) |>.symm

lemma maxZ_sq : k.maxZ^2 = 1 - k.pitch^2 := K.sq_sqrt (by dip [h.pitch])
lemma north0_sq : k.north0^2 = 1 - k.pitch^2 / k.cos0^2 := K.sq_sqrt (by dip [h.pitch, h.cos0])

lemma maxZ_sin : k.maxZ * K.sin k.start = K.sin k.lat := by
  rw [h.start_eq, lapK, K.sin_arcsin]
  · exact mul_div_cancel₀ _ (by dip [h.maxZ])
  · exact (h.ready.lapArgK (by dip [h.lat])).2.1.le

lemma cos_start : 0.56 ≤ K.cos k.start :=
  (h.ready.cos_gap (by dip [h.start])).1

lemma maxZ_cos : k.maxZ * K.cos k.start = k.cos0 * k.north0 := by
  apply (sq_eq_sq₀ (by dip [h.maxZ, h.cos_start]) (by dip [h.cos0, h.north0])).mp
  rw [mul_pow, mul_pow,
    show K.cos k.start ^ 2 = 1 - K.sin k.start ^ 2 by karith [K.sin_sq_add_cos_sq k.start],
    mul_sub, ← mul_pow _ (K.sin _), h.maxZ_sin,
    show K.sin k.lat ^ 2 = 1 - k.cos0 ^ 2 by unfold Keel.cos0; karith [K.sin_sq_add_cos_sq k.lat],
    h.maxZ_sq, h.north0_sq, mul_sub (k.cos0^2), mul_div_cancel₀ _ (by dip [h.cos0])]
  karith

lemma deck : k.deck ∈ Icc 0.49 0.51 := by dip via [Keel.diff] [h.pitch, k.diff_band]

lemma yaw (q : K4) : |k.yaw l q| ≤ 2 * drop ^ 999 := by dip [h.yard q, h.vel, h.spin]

lemma wet {q} (s : q ∈ k.g.slab (-1e-5)) : k.Wet l q :=
  ⟨h, by dip [s]⟩

end Floats

omit [Request] [Design] [Block] [Grain] [Lake] in
lemma pi_bounds : K.pi ∈ Icc 2 4 :=
  ⟨by simpa only [map_ofNat] using! K.real_strictMono.monotone Real.two_le_pi,
   by simpa only [map_ofNat] using! K.real_strictMono.monotone Real.pi_le_four⟩

namespace Wet
variable {k : Keel K} {l : Ledger K} {q : K4} (h : k.Wet l q)
include h

lemma rad : q 2 ∈ Icc 0.05 0.26 := by dip [h.slab.1]
lemma span : |k.start + q 3| ≤ 1.2495 := h.slab.2.trans (by dip)
lemma step : |q 3| ≤ 2.1 := by dip [h.span, h.start]

lemma rho : |(k.label q).1 2| ≤ reserve / 2 := by
  change |k.spin * q 2 / K.sqrt 3| ≤ _
  dip [h.spin, h.rad, reserve_eq]

lemma clear : clear (k.label q).1 := clear_of_small h.rho

lemma aim : |k.aim q - k.pitch| ≤ drop ^ 999 := by dip via [Keel.aim] [h.rad, h.spin]

lemma gap : k.gap (k.label q).1 = k.diff + k.spin * q 2 / 10^5 := k.gap_aim h.clear

lemma gap_mem : k.gap (k.label q).1 ∈ Icc (canopy⁻¹ ^ 30 / 2) (3 * canopy⁻¹ ^ 30) := by
  dip [h.gap, h.spin, h.rad, k.diff_band]

lemma ratio : |k.ratio q - 9| ≤ canopy^30 * drop ^ 999 := by
  have e : k.ratio q - 9 =
      -(9 * (k.spin * q 2 / 10^5)) / k.gap (k.label q).1 := by
    rw [Keel.ratio, tilt, div_sub' (k.gap_pos _).ne', h.gap]
    karith
  rw [e]
  dip [h.gap_mem, h.spin, h.rad]

lemma radius : |k.pier q 2 - 3| ≤ drop ^ 999 := by
  change |3 + k.spin * q 2 - 3| ≤ _
  dip [h.rad, h.spin]

lemma polar : k.pier q ∈ AxK.polarDom :=
  ⟨by dip [h.radius], by change |k.σ * k.lat| < _; dip [k.σ_abs, h.lat, pi_bounds]⟩

variable [AxK.Theory]

lemma srad : AxK.srad (k.anchor q) = k.pier q 2 := AxK.srad_polar h.polar

lemma band : k.anchor q ∈ Round.band := by
  change |AxK.srad (k.anchor q) - 3| ≤ _
  rw [h.srad]; dip [h.radius]

lemma R : Round.R k.spin (k.anchor q) = q 2 := by
  rw [Round.R, h.srad]
  change (3 + k.spin * q 2 - 3) / k.spin = _
  rw [add_sub_cancel_left, mul_div_cancel_left₀ _ h.pos.ne']

lemma slate : Round.Slate ballast drop k.spin l.nom (k.anchor q) :=
  h.service.slate _ h.band

end Wet
end Keel

/-! ## The cylinder metric exactly for Schwarzschild -/

open Matrix

section
omit [Request] [Design] [Block] [Grain] [Lake]
open AxK

lemma polar_gram (x : K4) :
    (polarJac x)ᵀ * polarJac x =
      diagonal (vec4 1 (x 2 ^ 2 * K.cos (x 3) ^ 2) 1 (x 2 ^ 2)) := by
  have yy := K.sin_sq_add_cos_sq (x 3)
  have z := K.sin_sq_add_cos_sq (x 1)
  ext i j
  have gram (A : Mat4 K) (u v) :
      (Aᵀ * A) u v = ∑ b, A b u * A b v := rfl
  rw [gram, Fin.sum_univ_four]
  revert i j
  apply atFour <;> apply atFour <;> dsimp [polarJac, diagonal_apply] <;> kring +merge [yy, z]

lemma polar_time (x : K4) (v : K4) :
    (polarJac x *ᵥ v) 0 = v 0 := by
  rw [mulVec, dotProduct, Fin.sum_univ_four]
  dsimp [polarJac]
  karith

variable [AxK.Theory]

lemma pull_time (x : K4) :
    (polarJac x)ᵀ *ᵥ AxK.dt = Pi.single 0 1 := by
  rw [dt_eq, mulVec_single_one]
  exact ext4 rfl rfl rfl rfl

lemma polar_radial {x : K4} (hx : x ∈ polarDom) :
    polarJac x *ᵥ Pi.single 2 1 = dr (polar x) := by
  rw [dr, srad_polar hx, polar_eq, mulVec_single_one]
  apply ext4
  · rfl
  all_goals exact (inv_mul_cancel_left₀ hx.1.ne' _).symm

lemma pull_radial {x : K4} (hx : x ∈ polarDom) :
    (polarJac x)ᵀ *ᵥ dr (polar x) = Pi.single 2 1 := by
  rw [← polar_radial hx, mulVec_mulVec, polar_gram]
  ext i
  rw [mulVec_diagonal, Pi.single_apply]
  split
  · rename_i h; subst i; exact mul_one _
  · rw [mul_zero]

omit [AxK.Theory] in
lemma pull_square {P : Mat4 K} {u : K4} {j : Fin 4} (h : Pᵀ *ᵥ u = Pi.single j 1) :
    Pᵀ * KerrK.square u * P = diagonal (Pi.single j 1) := by
  rw [KerrK.square, mul_vecMulVec, vecMulVec_mul, ← mulVec_transpose, h, diagonal_single]
  ext i l
  simp [vecMulVec, single_apply, Pi.single_apply, eq_comm, ← ite_and, and_comm]

lemma polar_schwarz {x : K4} (hx : x ∈ polarDom) :
    (polarJac x)ᵀ * Round.schwarz (polar x) * polarJac x =
      diagonal (vec4 (2/x 2 - 1) (x 2 ^ 2 * K.cos (x 3) ^ 2) (1 + 2/(x 2 - 2)) (x 2 ^ 2)) := by
  rw [Round.schwarz, srad_polar hx]
  simp only [mul_sub, mul_add, sub_mul, add_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul,
    pull_square (pull_time x), pull_square (pull_radial hx), polar_gram, ← diagonal_smul]
  rw [Matrix.diagonal_add, Matrix.diagonal_sub]
  congr 1
  apply ext4 <;> dsimp [Pi.single, Function.update] <;> karith

end

namespace Keel

/-- Schwarzschild cylinder metric entries on the plate, as a function of radius. -/
def mirror (k : Keel K) (r : K) :=
  vec4 (27 * (2/r-1)) (r^2*k.cos0^2) (3*(1+2/(r-2))) (r^2)

def flat (k : Keel K) := diagonal (vec4 (-9) (9*k.cos0^2) 9 9)

def base (k : Keel K) (q : K4) := diagonal (k.mirror (k.pier q 2))

section
omit [Request] [Design] [Block] [Grain] [Lake]

lemma mirror_flat (k : Keel K) : k.flat = diagonal (k.mirror 3) := by
  unfold mirror flat
  congr 2 <;> karith

lemma bow_time (k : Keel K) (q v : K4) :
    (k.bow q *ᵥ v) 0 = k.σ * K.sqrt 27 * v 0 := by
  rw [bow, ← mulVec_mulVec, polar_time, mulVec_diagonal]
  rfl

end

namespace Wet

variable {k : Keel K} {l : Ledger K} {q : K4} (h : k.Wet l q)
include h

section
variable [AxK.Theory]

lemma bow_det : |(k.bow q).det| ∈ Icc 50 100 := by
  rw [bow, det_mul, AxK.det_polarJac, k.pier_cos, k.det_units, abs_mul, abs_mul k.σ, k.σ_abs]
  dip [h.cos0, h.radius]

lemma bow_ne : (k.bow q).det ≠ 0 :=
  abs_ne_zero.mp (by dip [h.bow_det])

lemma bow_r (v : K4) :
    AxK.dr (k.anchor q) ⬝ᵥ k.bow q *ᵥ v = K.sqrt 3 * v 2 := by
  rw [bow, anchor, ← mulVec_mulVec, ← pullDot, pull_radial h.polar, single_dotProduct,
    one_mul, mulVec_diagonal]
  rfl

lemma bow_rad :
    k.bow q *ᵥ Pi.single 2 1 = K.sqrt 3 • AxK.dr (k.anchor q) := by
  rw [bow, anchor, ← polar_radial h.polar, ← mulVec_smul, ← mulVec_mulVec]
  congr 1
  ext i
  rw [mulVec_diagonal, Pi.smul_apply, Pi.single_apply]
  split; subst i; rfl
  rw [mul_zero, smul_zero]

lemma base_eq :
    (k.bow q)ᵀ * Round.schwarz (k.anchor q) * k.bow q = k.base q := by
  rw [anchor, bow, transpose_mul, mul_assoc, mul_assoc, ← mul_assoc _ (AxK.polarJac _),
    ← mul_assoc (AxK.polarJac _)ᵀ, ← mul_assoc (AxK.polarJac _)ᵀ, polar_schwarz h.polar, k.pier_cos,
    diagonal_transpose, diagonal_mul_diagonal, diagonal_mul_diagonal, base]
  congr 1
  apply ext4 <;> dsimp [mirror, units] <;>
    kring +merge [k.σ_sq, K.sq_sqrt (by karith : (0:K) ≤ 27), K.sq_sqrt (by karith : (0:K) ≤ 3)]

lemma gram_sub_base :
    k.gram l q - k.base q =
      (k.bow q)ᵀ * (l.nom (k.anchor q) - Round.schwarz (k.anchor q)) * k.bow q := by
  rw [mul_sub, sub_mul, gram, h.base_eq]

lemma gram_det : (k.gram l q).det ≤ -100 := by
  rw [gram, det_mul, det_mul, det_transpose, mul_comm _ (k.bow q).det, mul_comm _ (l.nom _).det,
    mul_left_comm, ← sq, ← sq_abs]
  dip [h.bow_det, h.slate.det]

lemma gram_ne : (k.gram l q).det ≠ 0 := by dip [h.gram_det]

end

end Wet

end Keel
variable [GenericTheory]

section
omit [Request] [Design] [Block] [Grain] [Lake]

def fourLe (x : K4) (r : K) := |x 0| ≤ r ∧ |x 1| ≤ r ∧ |x 2| ≤ r ∧ |x 3| ≤ r
def threeLe (x : KV 3) (r : K) := |x 0| ≤ r ∧ |x 1| ≤ r ∧ |x 2| ≤ r

lemma four {x : K4} {r} (h : fourLe x r) : size x ≤ r := by
  apply BigZ.size_pi_le ((abs_nonneg _).trans h.1)
  simp only [Cart.size_k]
  exact atFour h.1 h.2.1 h.2.2.1 h.2.2.2

lemma three {x : KV 3} {r} (h : threeLe x r) : size x ≤ r := by
  apply BigZ.size_pi_le ((abs_nonneg _).trans h.1)
  intro i; rw [Cart.size_k]; rcases h with ⟨a, b, c⟩; fin_cases i <;> assumption

lemma rows {x : Mat4 K} {r}
    (h : fourLe (x 0) r ∧ fourLe (x 1) r ∧ fourLe (x 2) r ∧ fourLe (x 3) r) :
    size x ≤ r := by
  apply BigZ.size_pi_le ((abs_nonneg _).trans h.1.1) (F := fun _ => K4) (x := fun i => x i)
  exact atFour (four h.1) (four h.2.1) (four h.2.2.1) (four h.2.2.2)

lemma diag_small {x : K4} {r} (h : fourLe x r) : size (diagonal x) ≤ r := by
  have hr := (abs_nonneg _).trans h.1
  apply BigZ.size_matrixK_le hr
  intro i j; rw [diagonal_apply]; split
  · exact (BigZ.abs_apply_le_size _ _).trans (four h)
  · rwa [abs_zero]

lemma diag_diff {x y : K4} {r} (h : fourLe (x-y) r) :
    size (diagonal x - diagonal y) ≤ r := by
  rw [Matrix.diagonal_sub]
  exact diag_small h

end

lemma polar_bound {x : K4} (hx : |x 2| ≤ 4) : size (AxK.polarJac x) ≤ 4 := by
  apply rows
  dsimp [AxK.polarJac, fourLe]
  dip +scalar [hx]

lemma polarJac_diff {x y : K4} {a : K} (ha : 0 < a ∧ a ≤ 1)
    (hx : |x 2| ≤ 4) (h : size (x-y) ≤ a) :
    size (AxK.polarJac x - AxK.polarJac y) ≤ 20*a := by
  apply rows
  dsimp [AxK.polarJac, fourLe]
  dip aux ha [hx, h]

namespace Keel

lemma units_diag (k : Keel K) : size (diagonal k.units) ≤ 6 := by
  apply diag_small; dsimp [units, fourLe]; dip [k.σ_abs]

lemma mirror_lip (k : Keel K) (he : |k.cos0| ≤ 1) {x y a : K} (ha : 0 < a ∧ a ≤ drop)
    (hx : |x-3| ≤ 0.1) (hy : |y-3| ≤ 0.1) (h : |x-y| ≤ a) :
    size (diagonal (k.mirror x) - diagonal (k.mirror y)) ≤ 100*a := by
  apply diag_diff; dsimp [mirror, fourLe]
  have b : 0 < a/drop ∧ a/drop ≤ 1 :=
    ⟨div_pos ha.1 drop_tiny.1, (div_le_one drop_tiny.1).mpr ha.2⟩
  dip +scalar aux b [hx, hy, h, he, div_mul_cancel₀ a drop_tiny.1.ne']

namespace Wet
variable {k : Keel K} {l : Ledger K} {q : K4} (h : k.Wet l q)
include h

lemma bow : size (k.bow q) ≤ 100 := by
  dip via [Keel.bow] [k.units_diag, polar_bound (x := k.pier q) (by dip [h.radius])]

lemma base_flat : size (k.base q - k.flat) ≤ 100 * drop ^ 999 := by
  rw [k.mirror_flat]
  exact k.mirror_lip (by dip [h.cos0]) (by dip) (by dip [h.radius]) (by dip) h.radius

variable [AxK.Theory]

lemma gram_flat : size (k.gram l q - k.flat) ≤ 1e10 * drop^999 := by
  rw [← sub_add_sub_cancel _ (k.base q), h.gram_sub_base]
  dip [h.base_flat, h.bow, h.slate.close, h.spin]

lemma radial : |k.gram l q 2 2 - 9| ≤ 1e10 * drop^999 := by
  have : k.flat 2 2 = 9 := by rw [Keel.flat, diagonal_apply_eq]; rfl
  rw [← this]
  dip [h.gram_flat]

end Wet

/-- Mixed radial entries. -/
def stray (A : Mat4 K) : K4 :=
  fun i => if i = 2 then 0 else A 2 i

section
omit [Request] [Design] [Block] [Grain] [Lake]

omit [GenericTheory] in
lemma stray_dot (A : Mat4 K) (v : K4) :
    stray A ⬝ᵥ v + A 2 2 * v 2 = (A *ᵥ v) 2 := by
  rw [mulVec, dotProduct, dotProduct, Fin.sum_univ_four, Fin.sum_univ_four]
  dsimp [stray]
  karith

lemma stray_diff (A B : Mat4 K) (x y : K4) :
    size (stray A - stray B) ≤ size ((A-diagonal x)-(B-diagonal y)) := by
  apply BigZ.size_pi_le (Cart.size_nonneg _)
  intro i; rw [Cart.size_k, Pi.sub_apply, stray, stray]
  split
  · rw [sub_self, abs_zero]; exact Cart.size_nonneg _
  · have hi : (2:Fin 4) ≠ i := Ne.symm ‹_›
    simpa only [Matrix.sub_apply, diagonal_apply_ne _ hi, sub_zero] using
      BigZ.abs_entry_le_size ((A-diagonal x)-(B-diagonal y)) 2 i

end

namespace Wet
variable {k : Keel K} {l : Ledger K} {q : K4} (h : k.Wet l q)
include h

variable [AxK.Theory]

lemma off (i : Fin 4) (hi : i ≠ 2) :
    |k.gram l q 2 i| ≤ 20000 * drop^1998 := by
  let v : K4 := Pi.single i 1
  have vs : size v ≤ 1 := by unfold v; dip
  let w := (10^3:K)⁻¹ • (k.bow q *ᵥ v)
  have ws : size w ≤ 1 := by unfold w; dip [vs, h.bow]
  have wo : AxK.dr (k.anchor q) ⬝ᵥ w = 0 := by
    unfold w v; rw [dotProduct_smul, h.bow_r, Pi.single_eq_of_ne hi.symm, mul_zero, smul_zero]

  have e : k.gram l q 2 i =
      K.sqrt 3 * (10^3 * Geod.bil (l.nom (k.anchor q)) (AxK.dr (k.anchor q)) w) := by
    rw [← col_apply (A := k.gram l q), ← mulVec_single_one, ← one_mul ((k.gram l q *ᵥ v) 2),
      ← single_dotProduct, Keel.gram, ← mulVec_mulVec, ← mulVec_mulVec,
      dotProduct_comm _ (_ *ᵥ _), pullDot, h.bow_rad, dotProduct_comm, smul_dotProduct]
    unfold Geod.bil w
    rw [mulVec_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, mul_inv_cancel_left₀ (by dip)]
  rw [e]
  dip [h.slate.offradial w ws wo]

lemma stray_bound : size (stray (k.gram l q)) ≤ 20000 * drop^1998 := by
  apply BigZ.size_pi_le (by dip)
  intro i; rw [Cart.size_k, stray]; split
  · dip
  · exact h.off _ ‹_›

end Wet
end Keel

/-! ## Solving for velocity

Use near-diagonality of `gram` and a better estimate on its
mixed radial entries (`stray`, above). First estimate the
whole velocity (`w_close`); then the radial component much
better, needed even to get leading order in R-speed.
-/

namespace Cylinder

def Neat (f : Cylinder) : Prop :=
  size f.H ≤ 1 ∧ size f.stem ≤ 20 ∧ 0.9 ≤ f.b ∧ 0.5 ≤ f.delta

/-- Stability for a cylinder near a neat model. -/
lemma Neat.near {f : Cylinder} (h : f.Neat) {e : K} (he : e ∈ Ioc 0 drop) {g : Cylinder}
    (a : size (g.H - f.H) ≤ e) (b : size (g.stem - f.stem) ≤ e) :
    (|g.b - f.b| ≤ 1e10*e ∧ |g.delta - f.delta| ≤ 1e10*e) ∧
    size (g.p - f.p) ≤ 1e20*e ∧ size (g.w - f.w) ≤ 1e20*e := by
  have q : 0 < e/drop ∧ e/drop ≤ 1 :=
    ⟨div_pos he.1 drop_tiny.1, (div_le_one drop_tiny.1).mpr he.2⟩
  dip aux q via [p, fix, w, c, Cylinder.b, delta]
    [h.1, h.2.1, h.2.2, a, b, div_mul_cancel₀ e drop_tiny.1.ne']

lemma Neat.bounds {f : Cylinder} (h : f.Neat) : size f.p ≤ 1e6 ∧ size f.w ≤ 1e6 := by
  dip via [p, fix, w, c] [h]

end Cylinder

namespace Keel

def ideal (k : Keel K) : Cylinder where
  H := k.flat⁻¹
  j := vec3 9 (9*k.pitch) 0

section
omit [Request] [Design] [Block] [Grain] [Lake] [GenericTheory]
variable (k : Keel K)

lemma ideal_stem : k.ideal.stem = vec4 9 (9*k.pitch) 0 (-9) := by
  exact ext4 rfl rfl rfl rfl

end

namespace Floats
variable {k : Keel K} {l : Ledger K} (h : k.Floats l)
include h

section
omit [GenericTheory]

lemma ideal_inv :
    k.ideal.H = diagonal (vec4 ((-9)⁻¹) (9*k.cos0^2)⁻¹ 9⁻¹ 9⁻¹) := by
  apply inv_eq_right_inv
  rw [flat, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  apply ext4 <;> dsimp <;> exact mul_inv_cancel₀ (by dip [h.cos0])

lemma lift : k.ideal.H *ᵥ k.ideal.stem = vec4 (-1) (k.pitch / k.cos0^2) 0 (-1) := by
  rw [h.ideal_inv, k.ideal_stem]
  ext i; rw [mulVec_diagonal]
  revert i
  apply atFour <;> dsimp <;> kring +merge

lemma ideal_b : k.ideal.b = 1 := by rw [Cylinder.b, h.lift]; exact neg_neg 1

lemma ideal_delta : k.ideal.delta = k.north0^2 := by
  rw [Cylinder.delta, h.ideal_b, Cylinder.c, h.lift, k.ideal_stem, h.ideal_inv, diagonal_apply_eq,
    h.north0_sq]
  rw [dotProduct, Fin.sum_univ_four]
  dsimp
  kring +merge

lemma ideal_w : k.ideal.w = vec4 1 (-(k.pitch / k.cos0^2)) 0 k.north0 := by
  have a : k.ideal.w 3 = k.north0 := by
    rw [k.ideal.transverse (by dip [h.ideal_b]) (by dip [h.ideal_delta]), h.ideal_delta,
      K.sqrt_sq (by dip [h.north0])]
  ext i
  by_cases hi : i = 3
  · subst i; exact a
  rw [Cylinder.w, Cylinder.p, mulVec_add, h.lift, h.ideal_inv, Pi.neg_apply, Pi.add_apply,
    mulVec_diagonal, Pi.smul_apply, Pi.single_eq_of_ne hi, smul_zero, mul_zero, add_zero]
  revert i
  apply atFour
  · intro; exact neg_neg 1
  · intro; rfl
  · intro; exact neg_zero
  · intro g; exact (g rfl).elim

lemma floor_det : k.flat.det ≤ -100 := by
  rw [flat, det_diagonal, Fin.prod_univ_four]; dsimp
  dip [h.cos0]

end

lemma floor_size : size k.flat ≤ 10 := by
  apply diag_small; dsimp [fourLe]; dip [h.cos0]

lemma ideal_H : size k.ideal.H ≤ 0.2 := by
  rw [h.ideal_inv]; apply diag_small; dsimp [fourLe]; dip [h.cos0]

lemma ideal_low : size k.ideal.stem ≤ 10 := by
  rw [k.ideal_stem]; apply four; dsimp [fourLe]; dip [h.pitch]

lemma ideal_neat : k.ideal.Neat := by
  dip [h.ideal_H, h.ideal_low, h.ideal_b, h.ideal_delta, h.north0]

end Floats

namespace Wet

variable {k : Keel K} {l : Ledger K} {q : K4} (h : k.Wet l q)
include h

omit [GenericTheory] in
lemma stem :
    (k.cylinder l q).stem =
      vec4 (k.ratio q) (k.ratio q * k.aim q) (k.ratio q * k.yaw l q) (-(k.ratio q)) := by
  rw [Cylinder.stem, k.cylinder_j l h.clear]
  exact ext4 (mul_one _) rfl rfl (congrArg Neg.neg (mul_one _))

lemma stem_close :
    size ((k.cylinder l q).stem - k.ideal.stem) ≤ drop^998 := by
  rw [h.stem, k.ideal_stem]
  apply four; dsimp [fourLe]
  dip [h.ratio, h.aim, h.pitch, h.yaw q]

variable [AxK.Theory]

lemma H_close : size ((k.cylinder l q).H - k.ideal.H) ≤ drop^998 := by
  change size ((k.gram l q)⁻¹ - k.flat⁻¹) ≤ _
  dip [h.gram_flat, h.gram_det, h.floor_size, h.floor_det]

lemma neat : (k.cylinder l q).Neat := by
  dip [h.ideal_H, h.ideal_low, h.ideal_b, h.ideal_delta, h.north0, h.stem_close, h.H_close,
    h.ideal_neat.near (by dip) h.H_close h.stem_close]

lemma w_close : size ((k.cylinder l q).w - k.ideal.w) ≤ drop^997 :=
  (h.ideal_neat.near (by dip) h.H_close h.stem_close).2.2.trans (by dip)

lemma w0 : |(k.cylinder l q).w 0 - 1| ≤ drop^997 := by
  have := h.w_close; rw [h.ideal_w] at this
  exact (BigZ.abs_apply_le_size _ 0).trans this

lemma w1 : |(k.cylinder l q).w 1 - -(k.pitch/k.cos0^2)| ≤ drop^997 := by
  have := h.w_close; rw [h.ideal_w] at this
  exact (BigZ.abs_apply_le_size _ 1).trans this

lemma w3 : |(k.cylinder l q).w 3 - k.north0| ≤ drop^997 := by
  have := h.w_close; rw [h.ideal_w] at this
  exact (BigZ.abs_apply_le_size _ 3).trans this

lemma valid [ArcTheory] : (k.socket l q).Valid where
  section_ne := by rw [(k.port l q).det]; exact h.bow_ne
  regular := by rw [k.socket_metric]; dip [h.slate.det]
  symm := by rw [k.socket_metric]; exact h.profile.symm _ h.band
  pos_b := by rw [(k.port l q).b]; dip [h.neat.2.2]
  pos_delta := by rw [(k.port l q).delta]; dip [h.neat.2.2]

/-- Radial component: use the exact equation for velocity before
scaling this component. -/
lemma w2 :
    let w := (k.cylinder l q).w
    w 2 = (- (k.ratio q * k.yaw l q) - stray (k.gram l q) ⬝ᵥ w) / k.gram l q 2 2 := by
  intro w
  have j : (k.cylinder l q).p 2 = k.ratio q * k.yaw l q := by
    have := (k.cylinder l q).restrict 2
    rw [k.cylinder_j l h.clear] at this
    exact this
  rw [eq_div_iff (by dip [h.radial]), eq_sub_iff_add_eq', mul_comm (w _), stray_dot,
    (k.cylinder l q).send rfl h.gram_ne, Pi.neg_apply, j]

lemma w2_close :
    |(k.cylinder l q).w 2 - k.spin*k.vel / K.sqrt 3| ≤ drop ^ 1990 := by
  rw [h.w2]
  have e : k.spin*k.vel / K.sqrt 3 =
      (- (9 * (-k.spin*k.vel / K.sqrt 3)) - 0) / 9 := by karith
  rw [e]
  dip [h.yard q, h.vel, h.spin, h.ratio, h.stray_bound, h.radial, h.neat.bounds.2]

end Wet

/-! ## Normalization -/

section
omit [Request] [Design] [Block] [Grain] [Lake] [GenericTheory]

lemma vel_rescale (g : Background K) (a : K) (z : Phase K) :
    Geod.vel g (Round.rescale a z) = a • Geod.vel g z := by
  simp [Geod.vel, Round.rescale, mulVec_smul]

end

def lam (k : Keel K) (l : Ledger K) (q : K4) := k.σ * (k.cylinder l q).w 0

def z (k : Keel K) (l : Ledger K) (q : K4) :=
  Round.rescale (k.lam l q)⁻¹ (k.seed l q)

def time (k : Keel K) (l : Ledger K) (q : K4) := k.lam l q * q 3

def hop (k : Keel K) (l : Ledger K) (q : K4) := sail l.nom (k.z l q) (k.time l q)

omit [Request] [Design] [Block] [Lake] [GenericTheory] in
lemma z_anchor (k : Keel K) (l : Ledger K) (q : K4) :
    (k.z l q).1 = k.anchor q := k.seed_anchor l q

namespace Wet

variable [AxK.Theory] {k : Keel K} {l : Ledger K} {q : K4} (h : k.Wet l q)
include h

lemma lam : |k.lam l q - k.σ| ≤ drop ^ 997 ∧ |k.lam l q| ∈ Icc 0.99 1.01 := by
  rw [Keel.lam, abs_mul, ← mul_sub_one, abs_mul]
  dip [k.σ_abs, h.w0]

lemma lam_ne : k.lam l q ≠ 0 := abs_ne_zero.mp (by dip [h.lam])

lemma time : |k.time l q - k.σ*(q 3)| ≤ drop ^ 996 := by
  dip via [Keel.time] [h.lam, h.step]

lemma t : |k.time l q| ≤ 4 := by dip [h.time, k.σ_abs, h.step]

lemma seed : k.seed l q = Round.rescale (k.lam l q) (k.z l q) :=
  Prod.ext rfl (smul_inv_smul₀ h.lam_ne _).symm

variable [ArcTheory]

lemma null [ShootAPI] : energy l.nom (k.z l q) = 0 := by
  have n : (k.seed l q).2 ⬝ᵥ Geod.vel l.nom (k.seed l q) = 0 := by
    rw [Geod.vel, dotProduct_neg, neg_eq_zero]
    exact h.valid.correct.null
  rw [energy, z, vel_rescale, dotProduct_smul, Round.rescale, smul_dotProduct, n]
  simp

omit [GenericTheory] in
lemma sail_vel : Geod.vel l.nom (k.z l q) =
    (k.lam l q)⁻¹ • (k.bow q *ᵥ (k.cylinder l q).w) := by
  rw [z, vel_rescale, k.seed_vel l h.bow_ne]

lemma pace : Round.pace l.nom (k.z l q) = 1 := by
  rw [Round.pace, Round.T, h.sail_vel, Pi.smul_apply, k.bow_time, mul_right_comm k.σ,
    ← Keel.lam, smul_eq_mul, inv_mul_cancel_left₀ h.lam_ne, div_self s27.ne']

omit [GenericTheory] in
lemma V : Round.V k.spin l.nom (k.z l q) =
    (k.lam l q)⁻¹ * (K.sqrt 3 * (k.cylinder l q).w 2) / k.spin := by
  rw [Round.V, h.sail_vel, k.z_anchor, dotProduct_smul, h.bow_r, smul_eq_mul]

lemma V_close : |Round.V k.spin l.nom (k.z l q) - k.σ * k.vel| ≤ drop^980 := by
  have e : k.σ * k.vel =
      k.σ⁻¹ * (K.sqrt 3 * (k.spin*k.vel / K.sqrt 3)) / k.spin := by
    rw [mul_div_cancel₀ _ s3.ne', mul_left_comm k.σ⁻¹, mul_div_cancel_left₀ _ h.pos.ne']
    rcases k.sign_cases with a|a <;> simp [a]
  rw [h.V, e]
  dip [h.w2_close, h.lam, k.σ_abs, h.spin, h.vel]

end Wet
end Keel
end

/-!
# Bridge bearings — following the ray

Follow in the corotating frame (`Sky.mer` = corotating longitude).
The oriented latitude stays in bounds, the physical longitude
displacement has cosine positive, and the rates are close to
the plate rates.

In particular take spherical velocity components `vEast`,
`vNorth` at launch (normalized parameter); normalize that pair
to get E, N. `east0`, `north0` are the *ideal* components
from the plate; `front0` the corresponding tangent vector (unit).
`maxZ` is the amplitude in the vertical, z-direction in ℝ³,
for spherical motion with that velocity.

-/

open DSL Ultra ZoomCalc
open Silo Stave Stage
open scoped Matrix ZoomCalc.Fast.Table ZoomCalc.Fast
open Geod

open ZoomCalc.Cart (size)
open Set Lake Matrix
open scoped ZoomCalc.Ferry

variable [Zoom]

/-! ## Sky algebra -/

namespace Sky
open Ext.Round Geod.Round AxK

def face (z : K) := vec3 (K.cos z) (K.sin z) 0
def east (z : K) := vec3 (-(K.sin z)) (K.cos z) 0
def north (z y : K) := vec3 (-K.sin y * K.cos z) (-K.sin y * K.sin z) (K.cos y)
def arrow (z y a b : K) := a • east z + b • north z y

def mer (s : K) (x : K4) := x 1 + -s/3 * T x

variable (z y a b : K)

lemma face_unit : face z ⬝ᵥ unit z y = K.cos y := by
  rw [dotProduct, Fin.sum_univ_three]
  dsimp [face, unit]
  kring +merge [K.sin_sq_add_cos_sq z]

lemma face_arrow : face z ⬝ᵥ arrow z y a b = -K.sin y * b := by
  rw [dotProduct, Fin.sum_univ_three]
  dsimp [face, arrow, east, north]
  kring +merge [K.sin_sq_add_cos_sq z]

lemma arrow_dot (c d : K) : arrow z y a b ⬝ᵥ arrow z y c d = a*c+b*d := by
  rw [dotProduct, Fin.sum_univ_three]
  dsimp [arrow, east, north]
  kring +merge [K.sin_sq_add_cos_sq z, K.sin_sq_add_cos_sq y]

lemma level : arrow z y a b 2 = K.cos y * b := by dsimp [arrow, east, north]; karith

lemma axle : axial (unit z y) = K.cos y • east z := by
  apply vecExt3 <;> dsimp [axial, unit, east] <;> karith

lemma axial_arrow : axial (unit z y) ⬝ᵥ arrow z y a b = K.cos y * a := by
  rw [axle, dotProduct, Fin.sum_univ_three]
  dsimp [arrow, east, north]
  kring +merge [K.sin_sq_add_cos_sq z]

lemma arrow_scale (c : K) : c • arrow z y a b = arrow z y (c*a) (c*b) := by
  rw [arrow, arrow, smul_add, mul_smul, mul_smul]

/-- Side tangent by cross product. -/
def cross (v w : KV 3) :=
  vec3 (v 1*w 2 - v 2*w 1) (v 2*w 0 - v 0*w 2) (v 0*w 1 - v 1*w 0)

lemma unit_cross : cross (unit z y) (arrow z y a b) = arrow z y (-b) a := by
  apply vecExt3 <;> dsimp [cross, unit, arrow, east, north] <;>
    kring +merge [K.sin_sq_add_cos_sq y, K.sin_sq_add_cos_sq z]

lemma turn_eq (r : K) (v : KV 3) : turn r v =
    vec3 (K.cos r * v 0 - K.sin r * v 1) (K.sin r * v 0 + K.cos r * v 1) (v 2) := by
  exact vecExt3 rfl rfl rfl

lemma face_turn (r : K) (v : KV 3) :
    face (z+r) ⬝ᵥ turn r v = face z ⬝ᵥ v := by
  simp only [turn_eq, dotProduct, Fin.sum_univ_three]
  dsimp [face]
  kring +merge [K.sin_add z r, K.cos_add z r, K.sin_sq_add_cos_sq r]

lemma turn_unit (r : K) : turn r (unit z y) = unit (z+r) y := by
  rw [turn_eq]
  apply vecExt3 <;> dsimp [unit] <;> kring +merge [K.sin_add z r, K.cos_add z r]

lemma turn_arrow (r : K) : turn r (arrow z y a b) = arrow (z+r) y a b := by
  rw [turn_eq]
  apply vecExt3 <;> dsimp [arrow, east, north] <;>
    kring +merge [K.sin_add z r, K.cos_add z r]

lemma turn_add (r : K) (v w : KV 3) : turn r (v+w) = turn r v + turn r w := by
  simp only [turn_eq]
  apply vecExt3 <;> dsimp <;> karith

lemma turn_scale (r a : K) (v : KV 3) : turn r (a • v) = a • turn r v := by
  simp only [turn_eq]
  apply vecExt3 <;> dsimp <;> karith

lemma spatial (x v : K4) :
    ksp (polarJac x *ᵥ v) =
      v 2 • unit (x 1) (x 3) + x 2 • arrow (x 1) (x 3) (K.cos (x 3)*v 1) (v 3) := by
  unfold ksp Matrix.mulVec dotProduct
  simp only [Fin.sum_univ_four]
  apply vecExt3 <;> dsimp [polarJac, unit, arrow, east, north] <;> kring +merge

lemma face_n (s : K) (x : K4) (h : srad x ≠ 0) :
    rot (-z) x 1 = srad x * (face (z + -s/3*T x) ⬝ᵥ n s x) := by
  rw [n, face_turn, sdir, dotProduct_smul, smul_eq_mul, mul_inv_cancel_left₀ h]
  rw [dotProduct, Fin.sum_univ_three]
  dsimp [rot, ksp, face]
  kring +merge [K.cos_neg z, K.sin_neg z]

variable [AxK.Theory]

lemma radial {x : K4} (h : x ∈ polarDom) (v : K4) :
    dr (polar x) ⬝ᵥ polarJac x *ᵥ v = v 2 := by
  rw [← pullDot, pull_radial h, single_dotProduct, one_mul]

lemma polar_n (s : K) {x : K4} (h : x ∈ polarDom) :
    n s (polar x) = unit (mer s x) (x 3) := by
  rw [n, sdir, srad_polar h, polar]
  change turn (-s/3*T x) ((x 2)⁻¹ • ksp _) = _
  rw [ksp_ktx, inv_smul_smul₀ h.1.ne', turn_unit]
  rfl

lemma polar_dn (s : K) {x : K4} (h : x ∈ polarDom) (v : K4) :
    dn s (polar x) (polarJac x *ᵥ v) =
      arrow (mer s x) (x 3) (K.cos (x 3) * mer s v) (v 3) := by
  rw [dn, srad_polar h, polar_n _ h, radial h, axle,
    show T (polarJac x *ᵥ v) = T v by rw [T, polar_time]; rfl,
    show T (polar x) = T x from rfl,
    spatial, turn_add, turn_scale, turn_unit, turn_scale, turn_arrow, ← mer,
    add_sub_cancel_left, inv_smul_smul₀ h.1.ne', arrow, arrow, add_sub_right_comm,
    ← mul_smul, ← sub_smul,
    show K.cos (x 3) * v 1 - s/3*T v * K.cos (x 3) = K.cos (x 3) * mer s v
      by unfold mer; karith]

end Sky

/-- Axial momentum at a trial pair. -/
lemma axial_orbit (v w : KV 3) (t : K) :
    Round.axial (K.cos t • v + K.sin t • w) ⬝ᵥ ((-K.sin t) • v + K.cos t • w) =
      Round.axial v ⬝ᵥ w := by
  simp only [dotProduct, Fin.sum_univ_three]
  dsimp [Round.axial]
  kring +merge [K.sin_sq_add_cos_sq t]

variable [Request] [Design] [Block] [Grain] [Lake]

namespace Sky
variable [GenericTheory]

lemma axes (z y : K) :
    size (AxK.unit z y) ≤ 1 ∧ size (east z) ≤ 1 ∧ size (north z y) ≤ 1 := by
  refine ⟨three ?_, three ?_, three ?_⟩
  all_goals dsimp [threeLe, AxK.unit, east, north]; dip +scalar

lemma face_bound (z : K) : size (face z) ≤ 1 := by
  apply three; dsimp [threeLe, face]; dip +scalar

omit [Request] [Design] [Block] [Grain] [Lake] in
lemma face_diff (z w : K) : size (face z - face w) ≤ |z - w| := by
  apply three; dsimp [threeLe, face]
  simp only [sub_self, abs_zero]
  exact ⟨K.abs_cos_sub_cos_le _ _, K.abs_sin_sub_sin_le _ _, abs_nonneg _⟩

omit [Request] [Design] [Block] [Grain] [Lake] in
lemma axial (v : KV 3) : size (Round.axial v) ≤ size v := by
  apply three
  dsimp [Round.axial, threeLe]; rw [abs_neg, abs_zero]
  exact ⟨BigZ.abs_apply_le_size .., BigZ.abs_apply_le_size .., Cart.size_nonneg _⟩

omit [Request] [Design] [Block] [Grain] [Lake] in
lemma axial_diff (v w : KV 3) : size (Round.axial v - Round.axial w) ≤ size (v-w) := by
  rw [show Round.axial v - Round.axial w = Round.axial (v-w) by
    apply vecExt3 <;> dsimp [Round.axial] <;> karith]
  apply axial

end Sky

/-! ## Placing the starting frame -/

namespace Keel

variable (k : Keel K) (l : Ledger K) (q : K4)

def mer0 := Sky.mer k.spin (k.pier q)

/-- Starting sky basis and unit vector. -/
def arrow := Sky.arrow (k.mer0 q) (k.σ*k.lat)
def spot := AxK.unit (k.mer0 q) (k.σ*k.lat)

/-- Components of angular velocity at normalized launch. -/
def vEast := k.cos0 * ((k.lam l q)⁻¹ * (k.σ * (k.cylinder l q).w 1) + -k.spin/3 * 1)
def vNorth := (k.lam l q)⁻¹ * (k.σ * (k.cylinder l q).w 3)
def length := K.sqrt (k.vEast l q ^ 2 + k.vNorth l q ^ 2)

def E := (k.length l q)⁻¹ * k.vEast l q
def N := (k.length l q)⁻¹ * k.vNorth l q

def east0 := k.cos0 * (-(k.pitch / k.cos0^2))
def front0 := k.arrow q k.east0 k.north0

omit [Request] [Design] [Block] [Grain] [Lake] in
lemma spot_axial (a b : K) :
    Round.axial (k.spot q) ⬝ᵥ k.arrow q a b = k.cos0 * a := by
  rw [spot, arrow, Sky.axial_arrow, k.cos]
  rfl

namespace Floats
variable {k l} (h : k.Floats l)
include h

lemma east0 : |k.east0| ≤ 1 := by dip via [Keel.east0] [h.cos0, h.pitch]

lemma east0_mul : -(k.cos0*k.east0) = k.pitch := by
  rw [Keel.east0, ← mul_assoc, ← sq, mul_neg, neg_neg, mul_div_cancel₀ _ (by dip [h.cos0])]

lemma east0_sq : k.east0^2 + k.north0^2 = 1 := by
  have ne : k.cos0 ≠ 0 := by dip [h.cos0]
  rw [h.north0_sq, Keel.east0]
  kring +merge [ne]

lemma front0 [GenericTheory] : size (k.front0 q) ≤ 2 := by
  dip via [Keel.front0, arrow, Sky.arrow] [h.east0, h.north0, Sky.axes (k.mer0 q) (k.σ*k.lat)]

end Floats

namespace Wet
variable [AxK.Theory] {k l q} (h : k.Wet l q)
include h

lemma n : Round.n k.spin (k.z l q).1 = k.spot q := by
  rw [k.z_anchor, anchor, Sky.polar_n _ h.polar]
  rfl

/-- Screen differential at launch in bow coordinates. -/
lemma dn (v : K4) :
    Round.dn k.spin (k.z l q).1 (k.bow q *ᵥ v) =
      k.arrow q (k.cos0 * (k.σ*v 1 + -k.spin/3 * (k.σ*v 0))) (k.σ*v 3) := by
  rw [k.z_anchor, anchor, Keel.bow, ← mulVec_mulVec, Sky.polar_dn _ h.polar, k.pier_cos,
    Sky.mer, Sky.mer, Round.T, Round.T]
  simp only [mulVec_diagonal, units]
  dsimp
  rw [mul_right_comm k.σ, mul_div_cancel_right₀ _ s27.ne']
  rfl

variable [GenericTheory]

lemma vEast : |k.vEast l q - k.east0| ≤ drop^996 := by
  have e : k.east0 =
      k.cos0 * (k.σ⁻¹ * (k.σ * (-(k.pitch/k.cos0^2))) + 0) := by
    rw [inv_mul_cancel_left₀ (abs_ne_zero.mp (by dip [k.σ_abs])), add_zero]
    rfl
  rw [Keel.vEast, e]
  dip [h.cos0, h.pitch, h.w1, h.lam, k.σ_abs, h.spin]

lemma vNorth : |k.vNorth l q - k.north0| ≤ drop^996 := by
  have s : k.σ ≠ 0 := abs_ne_zero.mp (by dip [k.σ_abs])
  rw [Keel.vNorth, ← inv_mul_cancel_left₀ s k.north0]
  dip [h.north0, h.w3, h.lam, k.σ_abs]

lemma length : |k.length l q - 1| ≤ drop^995 := by
  rw [Keel.length, ← K.sqrt_one, ← h.east0_sq]
  dip [h.east0, h.north0, h.vEast, h.vNorth, h.east0_sq]

lemma front_coeff : |k.E l q - k.east0| ≤ drop^994 ∧ |k.N l q - k.north0| ≤ drop^994 := by
  have e (x : K) : x = 1⁻¹ * x := by simp
  rw [e k.east0, e k.north0]
  dip via [E, N] [h.east0, h.north0, h.vEast, h.vNorth, h.length]

variable [ArcTheory]

lemma W : Round.W k.spin l.nom (k.z l q) = k.arrow q (k.vEast l q) (k.vNorth l q) := by
  rw [Round.W, h.sail_vel, ← mulVec_smul, h.dn]
  simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm k.σ (k.lam l q)⁻¹]
  rw [← Keel.lam, inv_mul_cancel₀ h.lam_ne]
  rfl

lemma front :
    Round.front k.spin l.nom (k.z l q) = k.arrow q (k.E l q) (k.N l q) := by
  simp only [Round.front, h.W, arrow, Sky.arrow_dot, ← pow_two, Sky.arrow_scale]
  rfl

lemma side :
    Round.side k.spin l.nom (k.z l q) = k.arrow q (-k.N l q) (k.E l q) := by
  change Sky.cross _ _ = _
  rw [h.n, h.front, spot, arrow, Sky.unit_cross]

lemma front_close : size (Round.front k.spin l.nom (k.z l q) - k.front0 q) ≤ drop^993 := by
  rw [h.front]
  dip via [Keel.front0, arrow, Sky.arrow]
    [h.front_coeff, h.east0, h.north0, Sky.axes (k.mer0 q) (k.σ*k.lat)]

lemma pitch_eq : Round.pitch k.spin l.nom (k.z l q) = -(k.cos0*k.E l q) := by
  rw [Round.pitch, h.n, h.front, k.spot_axial]

lemma pitch_close : |Round.pitch k.spin l.nom (k.z l q) - k.pitch| ≤ drop^994 := by
  rw [h.pitch_eq, ← h.east0_mul]
  dip [h.cos0, h.front_coeff, h.east0]

variable [Geod.Theory]

lemma planted : Round.Seed k.spin l.nom (k.z l q) where
  pace := h.pace
  null := h.null
  rad := by rw [k.z_anchor, h.R]; dip [h.rad]
  vel := by dip [h.V_close, k.σ_abs, h.vel]
  pitch := by dip [h.pitch_close, h.pitch]
  good := by left; rw [k.z_anchor, h.R]; dip [h.rad]

lemma read : Round.Reading ballast drop k.spin (tide 295) l.nom (k.z l q) (k.time l q) :=
  h.service.read h.planted h.t

lemma fuel : Round.Fuel l.nom (k.z l q) (k.time l q) ballast (1e-5*k.spin) :=
  (h.service.fuel h.planted h.t).1

lemma halo : Round.Halo ballast drop l.nom (k.z l q, k.time l q) :=
  h.service.halo h.planted h.t (by rw [sub_self]; dip)

lemma ride : (k.guide l).ride (k.label q) =
    Round.rescale (k.lam l q) (k.hop l q) := by
  change sail l.nom (k.seed l q) (q 3) = _
  have e := h.fuel.scale _ h.lam_ne
  rw [Keel.time, mul_div_cancel_left₀ _ h.lam_ne] at e
  rw [h.seed]
  exact e

lemma Z : (k.guide l).Z (k.label q) = (k.hop l q).1 := by rw [Guide.Z, h.ride]; rfl

lemma frame : Round.Frame k.spin l.nom (k.hop l q) := h.read.frame

end Wet
end Keel

/-! ## Endpoint readings -/

variable [AxK.Theory] [GenericTheory] [ArcTheory] [Geod.Theory]

namespace Keel

variable (k : Keel K) (l : Ledger K) (q : K4)

/-- Elapsed t/√27; also the angle to use in the round trial. -/
def clock := Round.tau l.nom (k.z l q) (k.time l q)
def speed := Round.pace l.nom (k.hop l q)

namespace Wet
variable {k l q} (h : k.Wet l q)
include h

lemma swing : HasDifZ (sail l.nom (k.z l q)) (k.time l q) 1
    (ham l.nom (k.hop l q)) := by
  obtain ⟨_, g⟩ := h.halo.safe
  have a : HolAt (sail l.nom (k.z l q)) (k.time l q) :=
    h.read.wide.comp (f := fun t => (_, t)) ((HolAt.const _).pair .id)
  rw [hop, ← g.ode.2]
  exact a.hasDifZ _

lemma tick : HasDifZ (Round.tau l.nom (k.z l q)) (k.time l q) 1 (k.speed l q) :=
  by rw [← sub_zero (k.speed l q)]; exact (ddiv _ (h.swing.fst.apply 0)).sub (.const _)

lemma clock : |k.clock l q - k.σ*(q 3)| ≤ drop^995 := by
  have b : |k.clock l q - k.time l q| ≤ ballast*k.spin :=
    Cart.size_k _ ▸ h.read.tau_err.1
  karith [(abs_sub_le (k.clock l q) (k.time l q) (k.σ*q 3)), b, h.time,
    (by dip [load, h.spin] : ballast*k.spin + drop^996 ≤ drop^995)]

lemma speed : |k.speed l q - 1| ≤ drop^998 := by
  have b := h.read.tau_err.2
  rw [Cart.size_k, (h.tick.sub .id).difZ] at b
  exact b.trans (by dip [load, h.spin])

end Wet

/-- Predicted sky pair at parameter endpoint, using the plate pitch exactly. -/
def goal := K.cos (k.σ*q 3) • k.spot q + K.sin (k.σ*q 3) • k.front0 q
def tangent := (-K.sin (k.σ*q 3)) • k.spot q + K.cos (k.σ*q 3) • k.front0 q

def skyEnd := Round.n k.spin (k.hop l q).1
def WEnd := Round.W k.spin l.nom (k.hop l q)

omit [AxK.Theory] [ArcTheory] [Geod.Theory] in
lemma spot_bound : size (k.spot q) ≤ 1 := (Sky.axes ..).1

namespace Wet
variable {k l q} (h : k.Wet l q)
include h

omit [AxK.Theory] [ArcTheory] [Geod.Theory] in
lemma goals : size (k.goal q) ≤ 3 ∧ size (k.tangent q) ≤ 3 := by
  dip via [goal, tangent] [k.spot_bound q, h.front0 q]

lemma sky_close : size (k.skyEnd l q - k.goal q) ≤ drop^992 := by
  have b := h.read.ang.1
  rw [Round.errN, Round.trialN, h.n] at b
  change size (k.skyEnd l q -
    (K.cos (k.clock l q) • _ + K.sin (k.clock l q) • _)) ≤ _ at b
  rw [← sub_add_sub_cancel (k.skyEnd l q)
    (K.cos (k.clock l q) • k.spot q +
     K.sin (k.clock l q) • Round.front k.spin l.nom (k.z l q))]
  dip via [goal] [b, h.clock, h.front_close, k.spot_bound q, h.front0 q]

variable [ElemTheory]

lemma W_error :
    size (k.WEnd l q -
      ((-K.sin (k.clock l q) * k.speed l q) • k.spot q +
       (K.cos (k.clock l q) * k.speed l q) • Round.front k.spin l.nom (k.z l q))) ≤
    drop^1990 := by
  have a := h.swing.fst.comp h.read.frame.hol_n
  rw [h.read.frame.dn_eq] at a
  have b := h.read.ang.2
  unfold Round.errN Round.trialN at b
  rw [(a.sub ((h.tick.cos.smul (.const _)).add (h.tick.sin.smul (.const _)))).difZ,
    h.n] at b
  simp only [smul_zero, add_zero] at b
  exact b

lemma W_close : size (k.WEnd l q - k.tangent q) ≤ drop^992 := by
  rw [← sub_add_sub_cancel (k.WEnd l q)
    ((-K.sin (k.clock l q) * k.speed l q) • k.spot q +
     (K.cos (k.clock l q) * k.speed l q) • Round.front k.spin l.nom (k.z l q)),
    tangent, ← mul_one (-K.sin (k.σ*q 3)), ← mul_one (K.cos (k.σ*q 3))]
  dip [h.W_error, h.clock, h.speed, h.front_close, k.spot_bound q, h.front0 q]

lemma axial_close :
    |Round.axial (k.skyEnd l q) ⬝ᵥ k.WEnd l q - -k.pitch| ≤ drop^991 := by
  have e : -k.pitch = Round.axial (k.goal q) ⬝ᵥ k.tangent q := by
    rw [goal, tangent, axial_orbit, Keel.front0, k.spot_axial, ← h.east0_mul, neg_neg]
  rw [e]
  dip [h.sky_close, h.W_close, h.goals, Sky.axial (k.goal q),
    Sky.axial_diff (k.skyEnd l q) (k.goal q)]

end Wet

/-! ## Ahead: choosing the longitude branch

View the ray on the corotating sky. It stays on the same
side of the plane with normal `Sky.face` at the starting
meridian, with room to spare. Thus a cosine is positive
in physical coordinates: in comparing to that sky face we
only lose a rotation by a small angle (depending on the
*elapsed* time, not the absolute time).
-/

def spell := k.start + q 3
def latTrial := k.g.latAtK (k.spell q)

/-- The plotted point, not including clipping. -/
def plot := k.view (q 1) (k.hop l q).1

/-- Latitude positive to wing, as in the plate model. -/
def wingLat := k.σ * k.plot l q 3

variable [ElemTheory]

namespace Wet
variable {k l q} (h : k.Wet l q)
include h

-- Thread the same instances throughout our readings.

set_option linter.unusedSectionVars false

lemma spell : |k.spell q| < 1.25 := h.span.trans_lt (by dip)

lemma face : 0.04 ≤ Sky.face (k.mer0 q) ⬝ᵥ k.goal q := by
  have lo := h.ready.longitudeK h.spell
  change 0.04 ≤ k.cos0 * K.cos (k.start + q 3 - k.start) -
    K.sin k.lat * (k.maxZ * K.cos k.start / k.cos0) *
      K.sin (k.start + q 3 - k.start) at lo
  rw [add_sub_cancel_left, h.maxZ_cos, mul_div_cancel_left₀ _ (show k.cos0 ≠ 0 by dip [h.cos0])] at lo
  rw [goal, spot, Keel.front0, arrow, dotProduct_add, dotProduct_smul, dotProduct_smul,
    Sky.face_unit, Sky.face_arrow, k.cos, k.cos, k.sin, k.sin, smul_eq_mul, smul_eq_mul]
  unfold cos0 at lo
  apply lo.trans_eq
  kring +merge [k.σ_sq]

lemma ahead : 0.1 ≤ AxK.rot (-(q 1)) (k.hop l q).1 1 := by
  have r := h.frame.band
  rw [Sky.face_n _ k.spin _ (by dip [r])]
  let a := q 1 + -k.spin/3 * Round.T (k.hop l q).1
  have e : a - k.mer0 q = -k.spin/3 * k.clock l q := by
    unfold a
    change _ - (q 1 + -k.spin/3 * Round.T (k.anchor q)) = _
    rw [add_sub_add_left_eq_sub, ← mul_sub, ← k.z_anchor l]
    rfl
  have d : |a - k.mer0 q| ≤ drop^998 := by dip [e, h.spin, h.clock, h.step, k.σ_abs]
  change 0.1 ≤ _ * (Sky.face a ⬝ᵥ k.skyEnd l q)
  dip [(Sky.face_diff a (k.mer0 q)).trans d, Sky.face_bound (k.mer0 q), h.face, h.sky_close, h.goals, r]
    with [Sky.face a ⬝ᵥ k.skyEnd l q - Sky.face (k.mer0 q) ⬝ᵥ k.goal q]

lemma target : (k.hop l q).1 ∈ AxK.polarTarget (q 1) := (by dip : (0:K)<0.1).trans_le h.ahead

lemma physical : Bridge.physical k.spin (k.plot l q) =
    AxK.polarInv (q 1) (k.hop l q).1 := by
  refine ext4 rfl rfl ?_ rfl
  change 3 + k.spin * ((_ - 3) / k.spin) = _
  rw [mul_div_cancel₀ _ h.pos.ne', add_sub_cancel]
  rfl

lemma patch : Bridge.physical k.spin (k.plot l q) ∈ AxK.polarPatch (q 1) :=
  h.physical.symm ▸ AxK.polarInv_maps h.target

lemma polar_plot : AxK.polar (Bridge.physical k.spin (k.plot l q)) = (k.hop l q).1 := by
  rw [h.physical, AxK.polar_polarInv h.target]

end Wet

section
open scoped RealLinear
omit [Request] [Design] [Block] [Grain] [Lake] [AxK.Theory] [GenericTheory]
  [ArcTheory] [Geod.Theory] [ElemTheory]

omit [Zoom] in
lemma mean {f f' : ℝ → ℝ} (d : ∀ t, HasDerivAt f (f' t) t) {r x y : ℝ}
    (hx : |x| ≤ r) (hy : |y| ≤ r) :
    ∃ t ∈ Icc (-r) r, f x - f y = f' t * (x-y) := by
  wlog e : y ≤ x generalizing x y
  · obtain ⟨t, ht, k⟩ := this hy hx (le_of_not_ge e)
    exact ⟨t, ht, by rw [← neg_sub y, mul_neg, ← k, neg_sub]⟩
  obtain ⟨t, h, k⟩ := secant e fun _ _ => d _
  exact ⟨t, Icc_subset_Icc (abs_le.mp hy).1 (abs_le.mp hx).2 h, k⟩

lemma sin_coercive {x y : K} (hx : |x| < 2) (hy : |y| < 0.97) :
    |x-y| ≤ 1000 * |K.sin x - K.sin y| := by
  revert hx hy
  ferry [x, y]
  intro x y hx hy
  have b : |(x-y)/2| ≤ 1.49 := by rlinear [hx, hy]
  obtain ⟨t, h, k⟩ := mean Real.hasDerivAt_sin b (y := 0) (by norm_num)
  rw [Real.sin_zero, sub_zero, sub_zero] at k

  rw [Real.sin_sub_sin, k, show 2 * _ * _ =
    (Real.cos t * Real.cos ((x+y)/2)) * (x-y) by ring,
    abs_mul, ← mul_assoc]
  refine le_mul_of_one_le_left (abs_nonneg _) ?_
  have u : (x+y)/2 ∈ Icc (-1.49) 1.49 := by rlinear [hx, hy]
  trigbox [h, u]

end

namespace Wet
variable {k l q} (h : k.Wet l q)
include h

-- More readings.

set_option linter.unusedSectionVars false

lemma latTrial : |k.latTrial q| ≤ 0.966 := h.ready.latAtK h.spell

lemma latTrial_sin : K.sin (k.latTrial q) = k.maxZ * K.sin (k.spell q) :=
  K.sin_arcsin (show |k.maxZ * K.sin (k.spell q)| ≤ 1 by dip [h.maxZ])

lemma span_lat : k.g.spanK (k.latTrial q) = q 3 := by
  rw [Plate.spanK, Keel.latTrial, h.ready.lap_latAtK h.spell]
  exact add_sub_cancel_left (k.start) _

lemma spot_vertical : k.spot q 2 = k.σ * (k.maxZ * K.sin k.start) := by
  rw [h.maxZ_sin, ← k.sin]; rfl

lemma front0_vertical : k.front0 q 2 = k.maxZ * K.cos k.start := by
  rw [Keel.front0, arrow, Sky.level, k.cos, h.maxZ_cos]
  rfl

lemma goal_vertical : k.goal q 2 = k.σ * K.sin (k.latTrial q) := by
  simp only [goal, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h.spot_vertical, h.front0_vertical,
    h.latTrial_sin, k.sin, k.cos, Keel.spell, K.sin_add]
  karith

lemma tangent_vertical : k.tangent q 2 = k.maxZ * K.cos (k.spell q) := by
  simp only [tangent, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h.spot_vertical, h.front0_vertical,
    k.sin, k.cos, Keel.spell, K.cos_add]
  kring +merge [k.σ_sq]

lemma sky_vertical : k.skyEnd l q 2 = k.σ * K.sin (k.wingLat l q) := by
  rw [skyEnd, ← h.polar_plot, Sky.polar_n _ h.patch.1,
    wingLat, k.sin, ← mul_assoc, ← sq, k.σ_sq, one_mul]
  rfl

lemma lat_close : |k.wingLat l q - k.latTrial q| ≤ drop^991 := by
  have a : |K.sin (k.wingLat l q) - K.sin (k.latTrial q)| ≤ drop^992 := by
    rw [← one_mul (|_ - _|), ← k.σ_abs, ← abs_mul, mul_sub, ← h.sky_vertical, ← h.goal_vertical]
    dip [h.sky_close]
  refine (sin_coercive ?_ (by dip [h.latTrial])).trans (by dip [a])
  rw [wingLat, abs_mul, k.σ_abs, one_mul]
  exact h.patch.1.2.trans_le (by dip [Keel.pi_bounds])

lemma lat_ok : |k.wingLat l q| < 0.97 := by dip [h.latTrial, h.lat_close]

lemma lat_cos : K.cos (k.plot l q 3) = K.cos (k.wingLat l q) := (k.cos _).symm

lemma span_close : |k.g.spanK (k.wingLat l q) - q 3| ≤ drop^990 := by
  conv_lhs => arg 1; rhs; rw [← h.span_lat]
  exact (h.ready.secLap h.lat_ok (by dip [h.latTrial])).2.trans (by dip [h.lat_close])

/-- Vertical speed on the sky: evaluate the trial rate at current latitude. -/
lemma vertical_speed :
    |k.WEnd l q 2 - K.sqrt (K.cos (k.wingLat l q)^2 - k.pitch^2)| ≤ drop^989 := by
  have e : k.maxZ * K.cos (lapK k.pitch (k.wingLat l q)) =
      K.sqrt (K.cos (k.wingLat l q)^2 - k.pitch^2) := by
    obtain ⟨g, p, c⟩ := h.ready.lapArgK h.lat_ok
    rw [lapK, K.cos_arcsin]
    exact (congrArg (_ * ·) c).trans (mul_div_cancel₀ _ g.ne')
  rw [← e]

  have hw : |lapK k.pitch (k.wingLat l q) - k.spell q| ≤ drop^990 := by
    rw [Keel.spell, ← sub_sub]
    exact h.span_close
  rw [← sub_add_sub_cancel _ (k.tangent q 2)]
  nth_rw 2 [h.tangent_vertical]
  dip [h.W_close, id hw, h.maxZ]

end Wet
end Keel

/-! ## Radial reading

We can infer putative launch data/time from a plot point just by
inverting a model: `lag` estimates u from latitude, then `mark`
estimates launch R from current R. Need this model both to
efface the forward drift at value level (`position`) and
to describe rates. E.g., compare the endpoint radial velocity
to what that same model would predict (`slope` at `mark`).
-/

section
omit [Request] [Design] [Block] [Grain] [Lake] [AxK.Theory] [GenericTheory]
  [ArcTheory] [Geod.Theory]

namespace Keel

lemma hyper {x : K} (h : |x| < 3) :
    coshK x ∈ Icc 1 20 ∧ |sinhK x| ≤ 20 := by
  have b : |x| ≤ 100 := by karith [h]
  revert h
  ferry [x] via [cosh_reads, sinh_reads]
  · intro x h
    refine ⟨⟨Real.one_le_cosh _, ?_⟩, ?_⟩ <;> trigbox [show x ∈ Icc (-3) 3 from abs_le.mp h.le]
  all_goals exact b

lemma hyper_diff {x y : K} (hx : |x| < 3) (hy : |y| < 3) :
    |coshK x - coshK y| ≤ 20 * |x-y| ∧ |sinhK x - sinhK y| ≤ 20 * |x-y| := by
  have b : |x| ≤ 100 := by karith [hx]
  have c : |y| ≤ 100 := by karith [hy]
  revert hx hy
  ferry [x, y] via [cosh_reads, sinh_reads]
  · intro x y hx hy
    obtain ⟨t, h, k⟩ := mean Real.hasDerivAt_cosh hx.le hy.le
    obtain ⟨s, g, l⟩ := mean Real.hasDerivAt_sinh hx.le hy.le
    rw [k, l, abs_mul, abs_mul]
    exact ⟨mul_le_mul_of_nonneg_right (by trigbox [h]) (abs_nonneg _),
           mul_le_mul_of_nonneg_right (by trigbox [g]) (abs_nonneg _)⟩
  all_goals assumption

lemma cosh (k : Keel K) (t : K) : coshK (k.σ*t) = coshK t := by
  rcases k.sign_cases with e|e <;> simp [e, coshK, add_comm]

lemma sinh (k : Keel K) (t : K) : sinhK (k.σ*t) = k.σ*sinhK t := by
  rcases k.sign_cases with e|e <;> simp [e, sinhK, ← neg_div]

end Keel
end

section
omit [Request] [Design] [Block] [Grain] [Lake] [GenericTheory] [Geod.Theory]
variable {X : Type} [Add X] [SMul K X] {f : X → K4} {x v : X} {w : K4}

omit [AxK.Theory] [ArcTheory] in
lemma has_T (a : HasDifZ f x v w) :
    HasDifZ (fun t => Round.T (f t)) x v (Round.T w) := ddiv _ (a.apply 0)

lemma has_R (s : K) (h : 0 < AxK.srad (f x)) (a : HasDifZ f x v w) :
    HasDifZ (fun t => Round.R s (f t)) x v ((AxK.dr (f x) ⬝ᵥ w) / s) := by
  obtain ⟨_, b⟩ := exists_low h.ne'
  have d := a.comp ((AxK.hol_srad b).at_disc mem_disc_self)
  rw [AxK.difZ_srad h] at d
  simpa only [sub_zero] using! ddiv s (d.sub (.const 3))

end

variable [ElemTheory]

namespace Keel
variable (k : Keel K) (l : Ledger K) (q : K4)

def lag := k.g.spanK (k.wingLat l q)

def mark := k.g.labelK (k.plot l q 2) (k.wingLat l q)

def rayPitch := Round.pitch k.spin l.nom (k.z l q)
def V0 := Round.V k.spin l.nom (k.z l q)

def slope (a : K) := (a-k.pitch)*sinhK (k.lag l q) + k.vel*coshK (k.lag l q)

def VEnd := Round.V k.spin l.nom (k.hop l q)

namespace Wet
variable {k l q} (h : k.Wet l q)
include h

-- More readings.

set_option linter.unusedSectionVars false

lemma rayPitch : |k.rayPitch l q - k.pitch| ≤ drop^994 := h.pitch_close
lemma V0 : |k.V0 l q - k.σ*k.vel| ≤ drop^980 := h.V_close
lemma lag : |k.lag l q - q 3| ≤ drop^990 := h.span_close
lemma lag_short : |k.lag l q| < 3 := by dip [h.lag, h.step]
lemma clock_short : |k.clock l q| < 3 := by dip [h.clock, h.step, k.σ_abs]

lemma clock_lag : |k.clock l q - k.σ*k.lag l q| ≤ drop^989 := by
  rw [← sub_add_sub_cancel _ (k.σ*q 3)]
  dip [h.clock, h.lag, h.step, k.σ_abs]

lemma ch_sh :
    coshK (k.lag l q) ∈ Icc 1 20 ∧ |sinhK (k.lag l q)| ≤ 20 :=
  hyper h.lag_short

lemma hyper_lag :
    |coshK (k.clock l q) - coshK (k.lag l q)| ≤ drop^988 ∧
    |sinhK (k.clock l q) - k.σ*sinhK (k.lag l q)| ≤ drop^988 := by
  have b : |k.σ*k.lag l q| < 3 := by rw [abs_mul, k.σ_abs, one_mul]; exact h.lag_short
  rw [← k.sinh, ← k.cosh (k.lag l q)]
  dip [hyper_diff h.clock_short b, h.clock_lag]

lemma rad_err :
    |k.plot l q 2 - (k.rayPitch l q + (q 2 - k.rayPitch l q)*coshK (k.clock l q)
      + k.V0 l q*sinhK (k.clock l q))| ≤ drop^993 := by
  have b := h.read.rad.1
  simp only [Cart.size_k, Round.errR, Round.trialR, k.z_anchor, h.R] at b
  exact b

lemma orbit_err : |k.plot l q 2 - k.g.orbitK (q 2) (k.wingLat l q)| ≤ drop^979 := by
  have e : k.g.orbitK (q 2) (k.wingLat l q) =
      k.pitch + (q 2 - k.pitch)*coshK (k.lag l q) + k.σ*k.vel*(k.σ*sinhK (k.lag l q)) := by
    rw [mul_mul_mul_comm k.σ, ← sq, k.σ_sq, one_mul]
    rfl
  rw [e, ← sub_add_sub_cancel _ (k.rayPitch l q + (q 2 - k.rayPitch l q)*coshK (k.clock l q)
      + k.V0 l q*sinhK (k.clock l q))]
  dip [h.rad_err, h.rayPitch, h.V0, h.hyper_lag, h.ch_sh, h.pitch, h.vel, h.rad, k.σ_abs]

lemma mark : |k.mark l q - q 2| ≤ drop^979 := by
  have b := h.orbit_err
  rw [← h.ready.orbit_label (k.plot l q 2) (k.wingLat l q), h.ready.orbit_sub, abs_mul] at b
  exact (le_mul_of_one_le_right (abs_nonneg _) (h.ch_sh.1.1.trans (le_abs_self _))).trans b

lemma clock_plot : k.clock l q = k.plot l q 0 / K.sqrt 27 - q 0 / K.sqrt 27 := by
  rw [Keel.clock, Round.tau, k.z_anchor]
  rfl

lemma time_mark : |k.plot l q 0 - k.σ * K.sqrt 27 * k.lag l q - q 0| ≤ drop^988 := by
  have e : k.plot l q 0 - k.σ * K.sqrt 27 * k.lag l q - q 0 =
      K.sqrt 27 * (k.clock l q - k.σ*k.lag l q) := by
    rw [h.clock_plot]
    kring +merge [s27.ne']
  rw [e]
  dip [h.clock_lag]

lemma position : k.g.Position k.σ (tide 280) q (k.plot l q) where
  latitude := by rw [← one_mul (|_|), ← k.σ_abs, ← abs_mul, ← wingLat]; dip [h.latTrial, h.lat_close]
  longitude := h.patch.2.le.trans (by dip [Keel.pi_bounds])
  near := by
    apply atFour
    · intro; exact h.time_mark.trans (by dip)
    · intro e; exact (e rfl).elim
    · intro; exact h.mark.trans (by dip)
    · intro; exact h.lag.trans (by dip)

lemma endpoint_pos : 0 < AxK.srad (k.hop l q).1 := by dip [h.frame.band]

lemma VEnd_error : |k.VEnd l q -
    ((q 2 - k.rayPitch l q)*(sinhK (k.clock l q)*k.speed l q) +
     k.V0 l q*(coshK (k.clock l q)*k.speed l q))| ≤ drop^993 := by
  have c : |k.clock l q| ≤ 100 := by dip [h.clock_short]
  have d := h.read.rad.2
  unfold Round.errR Round.trialR at d
  rw [k.z_anchor, h.R] at d
  have a : HasDifZ (fun t => Round.R k.spin (Geod.sail l.nom (k.z l q) t).1) (k.time l q) 1
      (k.VEnd l q) :=
    has_R (f := fun t => (Geod.sail l.nom (k.z l q) t).1) (x := k.time l q)
      (w := (ham l.nom (k.hop l q)).1) k.spin h.endpoint_pos h.swing.fst
  have b := (dshift (k.rayPitch l q) (dmul (q 2 - k.rayPitch l q) (cosh_dif h.tick c))).add
    (dmul (k.V0 l q) (sinh_dif h.tick c))
  rw [Keel.clock, ← Cart.size_k, ← (a.sub b).difZ]
  exact d

lemma VEnd : |k.VEnd l q - k.σ*k.slope l q (k.mark l q)| ≤ drop^978 := by
  have e : k.σ*k.slope l q (k.mark l q) =
      (k.mark l q - k.pitch)*(k.σ*sinhK (k.lag l q)*1) +
      k.σ*k.vel*(coshK (k.lag l q)*1) := by unfold slope; karith
  rw [e, ← sub_add_sub_cancel _
    ((q 2 - k.rayPitch l q)*(sinhK (k.clock l q)*k.speed l q) +
     k.V0 l q*(coshK (k.clock l q)*k.speed l q))]
  dip [h.VEnd_error, h.mark, h.pitch, h.vel, h.rad, h.V0, h.rayPitch, h.hyper_lag, h.ch_sh,
    h.speed, k.σ_abs]

lemma slope : |k.slope l q (k.mark l q)| ≤ 100 := by
  dip via [Keel.slope] [h.mark, h.rad, h.pitch, h.vel, h.ch_sh]

end Wet

/-! ## The affine column

Let `w` represent the affine velocity in plotted units (including radius).
-/

/-- Latitude cosine. -/
def cosine := K.cos (k.wingLat l q)

def root := K.sqrt (k.cosine l q ^ 2 - k.pitch^2)

def climb := k.root l q / k.cosine l q

def rate := lapRateK k.pitch (k.wingLat l q)

def long := k.g.longitudeRate k.σ (k.plot l q)

def push := Bridge.tangent k.spin (k.plot l q)

def azMoment := Round.axial (k.skyEnd l q) ⬝ᵥ k.WEnd l q

def IsColumn (w : K4) : Prop :=
  k.push l q w = k.lam l q • Geod.vel l.nom (k.hop l q)

namespace Wet
variable {k l q} (h : k.Wet l q)
include h

-- More readings; as above, keep shared hypotheses.

set_option linter.unusedSectionVars false

lemma cosine : k.cosine l q ∈ Icc 0.56 1 :=
  ⟨(h.ready.cos_gap h.lat_ok).1, by dip via [Keel.cosine]⟩

lemma root : k.root l q ∈ Icc 0.2 1 := by dip via [Keel.root] [h.cosine, h.pitch]
lemma climb : k.climb l q ∈ Icc 0.2 2 := by dip via [Keel.climb] [h.root, h.cosine]
lemma rate : k.rate l q ∈ Icc 1 4 := h.ready.lapRateBoxK h.lat_ok

lemma reciprocal : k.rate l q * k.climb l q = 1 :=
  calc
    _ = k.cosine l q / k.cosine l q := div_mul_div_cancel₀
      (show k.root l q ≠ 0 by dip [h.root]) ..
    _ = 1 := div_self (by dip [h.cosine])

lemma course : k.long l q = -(k.σ * k.pitch / k.cosine l q ^ 2) := by
  rw [long, Plate.longitudeRate, h.lat_cos]
  rfl

lemma long : |k.long l q| ≤ 2 := by dip [h.course, h.cosine, h.pitch, k.σ_abs]

lemma push_time (v : K4) : k.push l q v 0 = v 0 := polar_time _ _

lemma push_dr (v : K4) :
    AxK.dr (k.hop l q).1 ⬝ᵥ k.push l q v = k.spin * v 2 := by
  rw [← h.polar_plot]; exact Sky.radial h.patch.1 _

lemma push_dn (v : K4) :
    Round.dn k.spin (k.hop l q).1 (k.push l q v) =
    Sky.arrow (Sky.mer k.spin (k.plot l q)) (k.plot l q 3)
      (k.cosine l q * Sky.mer k.spin v) (v 3) := by
  rw [← h.polar_plot, push, Bridge.tangent, Sky.polar_dn _ h.patch.1, Keel.cosine, ← h.lat_cos]
  rfl

lemma end_n :
    k.skyEnd l q = AxK.unit (Sky.mer k.spin (k.plot l q)) (k.plot l q 3) := by
  rw [skyEnd, ← h.polar_plot]
  exact Sky.polar_n _ h.patch.1

lemma dn_scale (a : K) (v : K4) :
    Round.dn k.spin (k.hop l q).1 (a • v) =
      a • Round.dn k.spin (k.hop l q).1 v := by
  rw [← h.frame.dn_eq]
  exact h.frame.hol_n.difZ_dir_smul _ _

variable {w : K4} (p : k.IsColumn l q w)
include p

lemma col_dn :
    k.lam l q • k.WEnd l q =
    Sky.arrow (Sky.mer k.spin (k.plot l q)) (k.plot l q 3)
      (k.cosine l q * Sky.mer k.spin w) (w 3) := by
  rw [← h.push_dn, p, h.dn_scale]
  rfl

lemma col_time : w 0 = k.lam l q * (K.sqrt 27 * k.speed l q) := by
  rw [← h.push_time w, p, Keel.speed, Round.pace, Round.T, mul_div_cancel₀ _ s27.ne']
  rfl

lemma col_rad : w 2 = k.lam l q * k.VEnd l q := by
  apply mul_left_cancel₀ h.pos.ne'
  rw [← h.push_dr w, p, dotProduct_smul, Keel.VEnd, Round.V,
    mul_left_comm k.spin, mul_div_cancel₀ _ h.pos.ne']
  rfl

lemma col_lat : w 3 = k.lam l q * k.WEnd l q 2 / k.cosine l q := by
  rw [eq_div_iff (by dip [h.cosine]), mul_comm]
  have a := congrFun (h.col_dn p).symm 2
  rw [Sky.level, h.lat_cos] at a
  exact a

lemma col_long :
    Sky.mer k.spin w = k.lam l q * k.azMoment l q / k.cosine l q ^ 2 := by
  rw [eq_div_iff (by dip [h.cosine]), azMoment, ← smul_eq_mul (k.lam l q),
    ← dotProduct_smul, h.col_dn p, h.end_n, Sky.axial_arrow, h.lat_cos, ← Keel.cosine]
  karith

lemma col_time_near : |w 0 - k.σ * K.sqrt 27| ≤ drop^996 := by
  rw [h.col_time p]
  conv_lhs => arg 1; rhs; rhs; rw [← mul_one (K.sqrt 27)]
  dip [h.lam, h.speed, k.σ_abs]

lemma col_rad_near : |w 2 - k.slope l q (k.mark l q)| ≤ drop^977 := by
  rw [h.col_rad p]
  conv_lhs => arg 1; rhs; rw [← one_mul (k.slope ..), ← k.σ_sq, pow_two, mul_assoc]
  dip [h.lam, h.VEnd, h.slope, k.σ_abs]

lemma col_lat_near : |w 3 - k.σ * k.climb l q| ≤ drop^988 := by
  rw [h.col_lat p, Keel.climb, mul_div_assoc' k.σ]
  have e : |k.WEnd l q 2 - k.root l q| ≤ drop^989 := h.vertical_speed
  dip [h.lam, h.root, h.cosine, k.σ_abs, id e]

lemma col_long_near : |w 1 - k.long l q| ≤ drop^990 := by
  have e : |k.azMoment l q - -k.pitch| ≤ drop^991 := h.axial_close
  have r := h.col_long p
  rw [Sky.mer, ← eq_sub_iff_add_eq, Round.T] at r
  rw [r, h.course, ← neg_div, ← mul_neg, sub_right_comm]
  dip [h.lam, h.cosine, k.σ_abs, h.col_time_near p, h.spin, id e, h.pitch]

end Wet

/-- Leading model for the affine column. -/
def stepModel :=
  vec4 (k.σ*K.sqrt 27) (k.long l q) (k.slope l q (k.mark l q)) (k.σ*k.climb l q)

namespace Wet
variable {k l q} (h : k.Wet l q)
include h

lemma column_near {w : K4} (p : k.IsColumn l q w) :
    size (w - k.stepModel l q) ≤ drop^977 :=
  four ⟨(h.col_time_near p).trans (by dip),
    (h.col_long_near p).trans (by dip), h.col_rad_near p,
    (h.col_lat_near p).trans (by dip)⟩

lemma step_bound : size (k.stepModel l q) ≤ 100 := by
  apply four
  dsimp [stepModel, fourLe]
  dip [h.long, h.slope, h.climb, k.σ_abs]

end Wet
end Keel

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Lantern
