module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Round.Proof.Jets
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Instantaneous near-circular data

First, algebra and geometry on space, in particular using lab
(nonrotating) directions to minimize dependence on the value of
time (which can be very large). Then calculations for Kerr and
instantaneous flight data, with estimates through derivatives.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Round.Proof

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped ZoomCalc.KRing

open Ultra Set ZoomCalc DSL AxK ZoomCalc.Cloud
open ZoomCalc.Cart (size)
open scoped Matrix ZoomCalc.Fast.Table ZoomCalc.Fast

set_option genSizeOf false
set_option genInjectivity false

/-!
## Coordinates, rotations and the unit angular frame
-/

section

variable [Zoom]

theorem dot_space (x y : KV 4) :
    x ⬝ᵥ y = x 0 * y 0 + ksp x ⬝ᵥ ksp y := by
  rw [dotProduct, Fin.sum_univ_succ]
  rfl

theorem dr_dot (x y : KV 4) :
    dr x ⬝ᵥ y = sdir x ⬝ᵥ ksp y := by
  rw [dot_space, dr, ktx_zero, ksp_ktx, zero_mul, zero_add]
  rfl

theorem dr_write (x : KV 4) : dr x = ktx 0 (sdir x) := rfl

theorem dt_write : dt = ktx 1 0 := by ext i; fin_cases i <;> rfl

theorem axis_write (x : KV 4) : axis x = ktx 0 (axial (ksp x)) := by
  ext i
  fin_cases i <;> rfl

theorem turn_write (a : K) (u : KV 3) :
    turn a u = vec3 (K.cos a * u 0 - K.sin a * u 1) (K.sin a * u 0 + K.cos a * u 1) (u 2) := by
  ext i
  fin_cases i <;> rfl

def cross (u v : KV 3) : KV 3 :=
  vec3 (u 1 * v 2 - u 2 * v 1) (u 2 * v 0 - u 0 * v 2) (u 0 * v 1 - u 1 * v 0)

theorem ext3 {u v : KV 3}
    (a : u 0 = v 0) (b : u 1 = v 1) (c : u 2 = v 2) : u = v := by
  ext i
  fin_cases i
  · exact a
  · exact b
  · exact c

local macro "three_coords " "[" h:term,* "]" : tactic =>
  `(tactic| (
    try apply ext3
    all_goals
      simp only [dotProduct, Fin.sum_univ_three, axial, cross, turn_write,
        Pi.add_apply, Pi.zero_apply, Pi.neg_apply, Pi.smul_apply, Pi.sub_apply,
        vec3_0, vec3_1, vec3_2]
    all_goals kring +merge [$h,*]))

variable (a b : K) (u v : KV 3)

theorem axial_skew : axial u ⬝ᵥ v = -(axial v ⬝ᵥ u) := by three_coords []

theorem axial_self : axial u ⬝ᵥ u = 0 := by three_coords []

theorem axial_sub : axial (u - v) = axial u - axial v := by three_coords []

theorem axial_smul : axial (a • u) = a • axial u := by three_coords []

theorem axial_turn : axial (turn a u) = turn a (axial u) := by three_coords []

theorem turn_dot : turn a u ⬝ᵥ turn a v = u ⬝ᵥ v := by
  three_coords [K.sin_sq_add_cos_sq a]

theorem turn_add : turn (a + b) u = turn a (turn b u) := by
  three_coords [K.sin_add a b, K.cos_add a b]

theorem turn_zero : turn 0 u = u := by three_coords [K.sin_zero, K.cos_zero]

theorem turn_addv : turn a (u + v) = turn a u + turn a v := by three_coords []

theorem turn_subv : turn a (u - v) = turn a u - turn a v := by three_coords []

theorem turn_smul : turn a (b • u) = b • turn a u := by three_coords []

theorem turn_pos : turn a (turn (-a) u) = u := by
  rw [← turn_add, add_neg_cancel, turn_zero]

theorem turn_neg : turn (-a) (turn a u) = u := by
  rw [← turn_add, neg_add_cancel, turn_zero]

theorem cross_turn : cross (turn a u) (turn a v) = turn a (cross u v) := by
  three_coords [K.sin_sq_add_cos_sq a]

theorem cross_last : cross u v 2 = axial u ⬝ᵥ v := by three_coords []

theorem cross_dot₁ : cross u v ⬝ᵥ u = 0 := by three_coords []

theorem cross_dot₂ : cross u v ⬝ᵥ v = 0 := by three_coords []

theorem cross_sq : cross u v ⬝ᵥ cross u v = (u ⬝ᵥ u) * (v ⬝ᵥ v) - (u ⬝ᵥ v)^2 := by
  three_coords []

theorem latitude_sq :
    (axial u ⬝ᵥ v)^2 = ((u ⬝ᵥ u) - (u 2)^2) * ((v ⬝ᵥ v) - (v 2)^2) -
      ((u ⬝ᵥ v) - u 2 * v 2)^2 := by
  three_coords []

theorem cross_linear (c d : K) :
    cross (a • u + b • v) (c • u + d • v) = (a * d - b * c) • cross u v := by three_coords []

variable {x : KV 4}

theorem space_d (hd : srad x ≠ 0) : ksp x = srad x • sdir x :=
  (smul_inv_smul₀ hd _).symm

theorem dot_nonneg {n : ℕ} (v : KV n) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem radial_sq (x : KV 4) : srad x^2 = ksp x ⬝ᵥ ksp x :=
  K.sq_sqrt (dot_nonneg _)

theorem dd (hd : srad x ≠ 0) : sdir x ⬝ᵥ sdir x = 1 := by
  rw [sdir, smul_dotProduct, dotProduct_smul, ← radial_sq]
  kring +merge [hd]

def φ (s : K) (x : KV 4) : K := s / 3 * T x

theorem n_write (s : K) (x : KV 4) : n s x = turn (-φ s x) (sdir x) := by
  rw [φ, n, neg_div, neg_mul]

theorem dn_back (s : K) (xd : KV 4) :
    turn (φ s x) (dn s x xd) = (srad x)⁻¹ • (ksp xd - (dr x ⬝ᵥ xd) • sdir x) -
      φ s xd • axial (sdir x) := by
  rw [dn, n_write, neg_div, neg_mul, turn_subv, turn_smul, turn_subv,
    turn_smul, turn_smul, ← axial_turn, turn_pos, φ, turn_pos]
  rfl

theorem sqrt27_ne : K.sqrt 27 ≠ 0 := (K.sqrt_pos.mpr (by norm_num)).ne'

theorem sqrt27_sq : (K.sqrt 27)^2 = 27 := K.sq_sqrt (by norm_num)

theorem sqrt27_id : K.sqrt 27 = 3 * K.sqrt 3 := by
  rw [show (27 : K) = 3^2 * 3 by norm_num, K.sqrt_mul (sq_nonneg _), K.sqrt_sq (by norm_num)]

theorem t_zero (x : KV 4) : K.sqrt 27 * T x = x 0 :=
  mul_div_cancel₀ _ sqrt27_ne

/-- Angular velocity transferred back to the lab axes. -/
def rel (s : K) (x xd : KV 4) : KV 3 :=
  (srad x)⁻¹ • (ksp xd - (dr x ⬝ᵥ xd) • sdir x) - φ s xd • axial (sdir x)

def len (u : KV 3) : K := K.sqrt (u ⬝ᵥ u)

def normalize3 (u : KV 3) : KV 3 := (len u)⁻¹ • u

def star (s : K) (g : Background K) (z : Phase K) : KV 3 :=
  normalize3 (rel s z.1 (vel g z))

theorem rel_dir (s : K) (hd : srad x ≠ 0) (xd : KV 4) :
    rel s x xd ⬝ᵥ sdir x = 0 := by
  rw [rel, sub_dotProduct, smul_dotProduct, smul_dotProduct, sub_dotProduct, axial_self,
    smul_dotProduct, dd hd, dr_dot, dotProduct_comm]
  kring +merge

theorem dn_write (s : K) (x xd : KV 4) : dn s x xd = turn (-φ s x) (rel s x xd) := by
  rw [rel, ← dn_back, turn_neg]

theorem len_sq : len u^2 = u ⬝ᵥ u := K.sq_sqrt (dot_nonneg u)

theorem len_turn : len (turn a u) = len u := by rw [len, turn_dot]; rfl

theorem unit_unit (h : len u ≠ 0) : normalize3 u ⬝ᵥ normalize3 u = 1 := by
  rw [normalize3, smul_dotProduct, dotProduct_smul, ← len_sq]
  kring +merge [h]

theorem scale_unit (h : len u ≠ 0) : len u • normalize3 u = u := smul_inv_smul₀ h _

theorem unit_turn : normalize3 (turn a u) = turn a (normalize3 u) := by
  rw [normalize3, normalize3, len_turn, turn_smul]

variable (s : K) (g : Background K) (z : Phase K)

def speed : K := len (rel s z.1 (vel g z))

theorem speed_write : K.sqrt (W s g z ⬝ᵥ W s g z) = speed s g z := by
  rw [W, dn_write, turn_dot]
  rfl

theorem front_write : front s g z = turn (-φ s z.1) (star s g z) := by
  change normalize3 _ = _
  rw [W, dn_write, unit_turn]
  rfl

theorem side_write : side s g z =
    turn (-φ s z.1) (cross (sdir z.1) (star s g z)) := by
  change cross (n s z.1) (front s g z) = _
  rw [n_write, front_write, cross_turn]

theorem pitch_write : pitch s g z = -(axial (sdir z.1) ⬝ᵥ star s g z) := by
  rw [pitch, n_write, front_write, axial_turn, turn_dot]

theorem trialN_write (t : K) :
    trialN s g z t = turn (-φ s z.1) (K.cos t • sdir z.1 + K.sin t • star s g z) := by
  rw [trialN, n_write, front_write, turn_addv, turn_smul, turn_smul]

/-- Unit orthogonal pair in space. -/
structure Duo (u v : KV 3) : Prop where
  dd : u ⬝ᵥ u = 1
  de : u ⬝ᵥ v = 0
  ee : v ⬝ᵥ v = 1

variable {u v s g z}

theorem Duo.ed (h : Duo u v) : v ⬝ᵥ u = 0 := (dotProduct_comm ..).trans h.de

theorem Duo.rot (h : Duo u v) : Duo (turn a u) (turn a v) :=
  ⟨(turn_dot ..).trans h.dd, (turn_dot ..).trans h.de, (turn_dot ..).trans h.ee⟩

theorem Duo.ff (h : Duo u v) : cross u v ⬝ᵥ cross u v = 1 := by
  rw [cross_sq, h.dd, h.ee, h.de]; kring

theorem Duo.height (h : Duo u v) :
    (u 2)^2 + (v 2)^2 = 1 - (axial u ⬝ᵥ v)^2 := by
  rw [latitude_sq, h.dd, h.ee, h.de]; kring

theorem Duo.travel (h : Duo u v) :
    Duo (K.cos a • u + K.sin a • v) (-K.sin a • u + K.cos a • v) := by
  constructor
  all_goals
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, h.dd, h.ee, h.de, h.ed]
    kring +merge [K.sin_sq_add_cos_sq a]

theorem duo_star (hd : srad z.1 ≠ 0) (hs : speed s g z ≠ 0) :
    Duo (sdir z.1) (star s g z) := by
  refine ⟨dd hd, ?_, unit_unit _ hs⟩
  rw [dotProduct_comm, star, normalize3, smul_dotProduct, rel_dir s hd, smul_zero]

end

section

variable [Overcast] [GenericTheory] [ArcTheory]
variable {A : [Drop] → Type}
    [∀ [Drop], AddCommGroup A] [∀ [Drop], Module K A]
    [∀ [Drop], Prices A] [∀ [Drop], Arcs A] [∀ [Drop], Cart A]
variable {w : Spot A} {r : HK}
  {a b a' b' a'' b'' : [Drop] → A → K}
  {u v u' v' : [Drop] → A → KV 3}
  {x y x' y' : [Drop] → A → KV 4}

namespace Like

theorem vector (h : Like w r a b) (k : Like w r a' b') (l : Like w r a'' b'') :
    Like w r (fun z => vec3 (a z) (a' z) (a'' z))
      (fun z => vec3 (b z) (b' z) (b'' z)) := by
  apply pi
  intro i
  fin_cases i
  · exact h
  · exact k
  · exact l

theorem axial3 (h : Like w r u v) :
    Like w r (fun z => axial (u z)) (fun z => axial (v z)) :=
  (h.apply 1).neg.vector (h.apply 0) zero

theorem cross3 (h : Like w r u v) (k : Like w r u' v') :
    Like w r (fun z => cross (u z) (u' z)) (fun z => cross (v z) (v' z)) :=
  vector (((h.apply 1).mul (k.apply 2)).sub ((h.apply 2).mul (k.apply 1)))
    (((h.apply 2).mul (k.apply 0)).sub ((h.apply 0).mul (k.apply 2)))
    (((h.apply 0).mul (k.apply 1)).sub ((h.apply 1).mul (k.apply 0)))

theorem turnAux (h : Like w r u v)
    (c : Like w r (fun z => K.cos (a z)) (fun z => K.cos (b z)))
    (s : Like w r (fun z => K.sin (a z)) (fun z => K.sin (b z))) :
    Like w r (fun z => turn (a z) (u z)) (fun z => turn (b z) (v z)) := by
  simp only [turn_write]
  exact vector ((c.mul (h.apply 0)).sub (s.mul (h.apply 1)))
    ((s.mul (h.apply 0)).add (c.mul (h.apply 1))) (h.apply 2)

theorem rotate [ElemTheory] (p : Like w r a b) (h : Like w r u v) :
    Like w r (fun z => turn (a z) (u z)) (fun z => turn (b z) (v z)) :=
  h.turnAux p.trig.1 p.trig.2

theorem rotateShift [ElemTheory] (c : HK)
    (p : Like w r (fun z => a z - c) (fun z => b z - c)) (h : Like w r u v) :
    Like w r (fun z => turn (a z) (u z)) (fun z => turn (b z) (v z)) := by
  have k : Like w r (fun z => turn c (u z)) (fun z => turn c (v z)) :=
    h.turnAux (.constK _ (by cost! [])) (.constK _ (by cost! []))
  simpa only [← turn_add, sub_add_cancel] using p.rotate k

theorem div_const (h : Like w r a b) (c : HK) (hc : c⁻¹ ≲ᶜ 1) :
    Like w r (fun z => a z / c) (fun z => b z / c) := by
  simp only [div_eq_mul_inv]
  exact h.mul (.constK _ hc)

theorem time (h : Like w r x y) :
    Like w r (fun z => T (x z)) (fun z => T (y z)) :=
  (h.apply 0).div_const _ (by cost [])

theorem third (h : Like w r a b) : Like w r (fun z => a z / 3) (fun z => b z / 3) :=
  h.div_const _ (by cost [])

theorem half (h : Like w r a b) : Like w r (fun z => a z / 2) (fun z => b z / 2) :=
  h.div_const _ (by cost [])

theorem ph (a₁ : Like w r a b) (h : Like w r x y) :
    Like w r (fun z => φ (a z) (x z)) (fun z => φ (b z) (y z)) :=
  a₁.third.mul h.time

theorem dt4 : Like w r (fun _ => dt) (fun _ => dt) := by
  simp only [dt_write]
  exact .tx one zero

variable [ElemTheory]

theorem length (h : Like w r u v) (l : 1 ≲ᶜ len (u w.x)) (k : 1 ≲ᶜ len (v w.x)) :
    Like w r (fun z => len (u z)) (fun z => len (v z)) := by
  unfold len at *
  apply (h.dot h).sqrt
  · cost [l]
  · cost [k]
  · cost [l]
  · cost [k]

theorem normalize (h : Like w r u v) (l : 1 ≲ᶜ len (u w.x)) (k : 1 ≲ᶜ len (v w.x)) :
    Like w r (fun z => normalize3 (u z)) (fun z => normalize3 (v z)) :=
  ((h.length l k).inv l k).smul h

end Like

/-- Comparable jets of positions in the photon shell band.
Time can be arbitrarily large; this condition doesn't see it at all. -/
structure View (w : Spot A) (r : HK) (x y : [Drop] → A → KV 4) : Prop where
  sp : Like w r (fun z => ksp (x z)) (fun z => ksp (y z))
  here : Fell (x w.x ∈ band)
  there : Fell (y w.x ∈ band)

omit [ArcTheory] in
theorem Tiny.view (h : Tame w (fun z => ksp (x z))) (k : Fell (x w.x ∈ band)) (r : HK) :
    View w r x x :=
  ⟨h.like r, k, k⟩

section

omit [ArcTheory] [GenericTheory]
variable {q : [Drop] → KV 4}

theorem band_val (hq : Fell (q ∈ band)) :
    Fell (|srad q - 3| ≤ 0.01) := hq

theorem band_rad (hq : Fell (q ∈ band)) : 1 ≲ᶜ srad q := by cost! [band_val hq]

theorem band_shift (hq : Fell (q ∈ band)) : 1 ≲ᶜ srad q - 2 := by cost! [band_val hq]

theorem band_pos (hq : Fell (q ∈ band)) : Fell (2 < srad q) := by cost! [band_val hq]

end

namespace View

theorem axis4 (p : View w r x y) :
    Like w r (fun z => axis (x z)) (fun z => axis (y z)) := by
  simp only [axis_write]
  exact .tx .zero p.sp.axial3

variable [ElemTheory]

theorem rad (p : View w r x y) :
    Like w r (fun z => srad (x z)) (fun z => srad (y z)) :=
  p.sp.length (band_rad p.here) (band_rad p.there)

theorem irad (p : View w r x y) :
    Like w r (fun z => (srad (x z))⁻¹) (fun z => (srad (y z))⁻¹) :=
  p.rad.inv (band_rad p.here) (band_rad p.there)

theorem dir (p : View w r x y) :
    Like w r (fun z => sdir (x z)) (fun z => sdir (y z)) :=
  p.irad.smul p.sp

theorem dr4 (p : View w r x y) :
    Like w r (fun z => dr (x z)) (fun z => dr (y z)) :=
  .tx .zero p.dir

theorem rel3 (p : View w r x y) (h : Like w r a b) (v : Like w r x' y') :
    Like w r (fun z => rel (a z) (x z) (x' z)) (fun z => rel (b z) (y z) (y' z)) :=
  (p.irad.smul (v.sp.sub ((p.dr4.dot v).smul p.dir))).sub ((h.ph v).smul p.dir.axial3)

theorem angle (p : View w r x y) (s c : HK) (hs : s ≲ᶜ 1)
    (t : Like w r (fun z => T (x z) - c) (fun z => T (y z) - c)) :
    Like w r (fun z => n s (x z)) (fun z => n s (y z)) := by
  refine Like.rotateShift (-s / 3 * c) ?_ p.dir
  simp only [← mul_sub]
  exact (Like.constK s hs).neg.third.mul t

end View

end

/-!
## Kerr and its linear model on the round band
-/

open Matrix (vecMulVec)
open KerrK

section

variable [Zoom]

def drag (x : KV 4) : Mat4 K :=
  (-(K.sqrt 3 / srad x^3)) • (vecMulVec dt (axis x) + vecMulVec (axis x) dt)

/-- Linearization in the spin scale s at Schwarzschild. -/
def model (s : K) (x : KV 4) : Mat4 K := schwarz x + s • drag x

theorem dyad_apply (x y v : KV 4) : vecMulVec x y *ᵥ v = (y ⬝ᵥ v) • x := by
  rw [Matrix.vecMulVec_mulVec]
  exact funext fun i => mul_comm _ _

theorem dyad_scale₁ (a : K) (x y : KV 4) :
    vecMulVec (a • x) y = a • vecMulVec x y := by
  ext i j
  exact mul_assoc _ _ _

theorem dyad_scale₂ (a : K) (x y : KV 4) :
    vecMulVec x (a • y) = a • vecMulVec x y := by
  ext i j
  exact mul_left_comm _ _ _

theorem dt_dot (x : KV 4) : dt ⬝ᵥ x = x 0 := by
  rw [dot_space, dt_write, ktx_zero, ksp_ktx, one_mul, zero_dotProduct, add_zero]

theorem axis_dr (x : KV 4) : dr x ⬝ᵥ axis x = 0 := by
  rw [dr_dot, axis_write, ksp_ktx, sdir, smul_dotProduct, dotProduct_comm, axial_self, smul_zero]

theorem unitAngular_left (x : KV 4) :
    unitAngular x * vecMulVec (axis x) dt = (srad x^2)⁻¹ • vecMulVec (axis x) dt := by
  rw [Matrix.mul_vecMulVec, unitAngular, Matrix.smul_mulVec, dyad_scale₁]
  have at₀ : dt ⬝ᵥ axis x = 0 := dt_dot (axis x)
  simp only [Matrix.sub_mulVec, Matrix.one_mulVec, square, dyad_apply, at₀, axis_dr, zero_smul, sub_zero]

theorem unitAngular_right (x : KV 4) :
    vecMulVec dt (axis x) * unitAngular x = (srad x^2)⁻¹ • vecMulVec dt (axis x) := by
  have h : (unitAngular x)ᵀ = unitAngular x := by
    simp only [unitAngular, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_one,
      square, Matrix.transpose_vecMulVec]
  simpa only [Matrix.transpose_mul, Matrix.transpose_smul, h, Matrix.transpose_vecMulVec] using
    congrArg Matrix.transpose (unitAngular_left x)

end

section

variable [Overcast] [GenericTheory] [ArcTheory] [ElemTheory]
variable {A : [Drop] → Type}
    [∀ [Drop], AddCommGroup A] [∀ [Drop], Module K A]
    [∀ [Drop], Prices A] [∀ [Drop], Arcs A] [∀ [Drop], Cart A]
  {w : Spot A} {s r : HK} {x y : [Drop] → A → KV 4}

namespace View

theorem black (p : View w r x y) :
    Like w r (fun z => schwarz (x z)) (fun z => schwarz (y z)) := by
  have d := Like.two.div (p.rad.sub .two) (band_shift p.here) (band_shift p.there)
  have t := Like.two.sub (Like.two.div p.rad (band_rad p.here) (band_rad p.there))
  exact (Like.idmat.add (d.smul (p.dr4.dyad p.dr4))).sub (t.smul (Like.dt4.dyad .dt4))

theorem twist (p : View w r x y) :
    Like w r (fun z => drag (x z)) (fun z => drag (y z)) :=
  (Like.sqrt3.div (p.rad.pow 3) (by cost [band_rad p.here]) (by cost [band_rad p.there])).neg.smul
    ((Like.dt4.dyad p.axis4).add (p.axis4.dyad .dt4))

theorem lin (p : View w r x y) (hs : s ≲ᶜ 1) :
    Like w r (fun z => model s (x z)) (fun z => model s (y z)) :=
  p.black.add ((Like.constK s hs).smul p.twist)

end View

omit [ElemTheory] in
theorem Split.low {a b c : [Drop] → A → K} (p : Split w s a b c) (hs : s ≺ᶜ 1)
    (l : 1 ≲ᶜ b w.x) : 1 ≲ᶜ a w.x := by
  cost [l, (p.constant hs.bound).diff.val, hs]

/-- The Kerr discrepancy is quadratic in spin through all bounded
jets. Expand KerrK.bl directly; this also handles points on the axis. -/
theorem kerr_split (h : Tame w (fun z => ksp (x z))) (hx : Fell (x w.x ∈ band))
    (hs : s ≺ᶜ 1) :
    Split w s (fun z => bl (spin s) (x z))
      (fun z => schwarz (x z)) (fun z => drag (x z)) := by
  have p := h.view hx s
  have R := band_rad hx
  have R' := band_shift hx
  have R2 : 1 ≲ᶜ srad (x w.x)^2 := by cost [R]
  have D : 1 ≲ᶜ srad (x w.x)^2 - 2 * srad (x w.x) := by
    simp only [pow_two, ← sub_mul]
    cost [R, R']
  have hs' : Split w s (fun _ => spin s) (fun _ => 0) (fun _ => K.sqrt 3 / 2) := by
    refine (((Split.constK (K.sqrt 3) ?_).mul (.self hs.bound)).div_const 2 ?_).coeffs
      (.of_forall ?_)
    · cost []
    · cost []
    · exact fun _ => by constructor <;> kring +merge
  have rad2 := (p.rad.pow 2).fstT.split s
  have sd : Split w s (fun z => delta (spin s) (srad (x z)))
      (fun z => srad (x z)^2 - 2 * srad (x z)) (fun _ => 0) :=
    (((p.rad.pow 2).sub (Like.two.mul p.rad)).fstT.split s |>.add hs'.square).coeffs
      (.of_forall fun _ => by constructor <;> kring +merge)
  have st : Split w s (fun z => sigma (spin s) (x z))
      (fun z => srad (x z)^2) (fun _ => 0) :=
    (rad2.add (hs'.square.mul ((((p.sp.apply 2).div p.rad R R).pow 2).fstT.split s))).coeffs
      (.of_forall fun _ => by constructor <;> kring +merge)
  have d := sd.low hs D
  have t := st.low hs R2
  have dt₁ : Split w s (fun _ => dt) (fun _ => dt) (fun _ => 0) :=
    (Like.dt4 (r := s)).fstT.split s
  have a₁ := p.axis4.fstT.split s
  have inv₂ := (p.rad.pow 2).inv R2 R2
  let k : [Drop] → KV 4 → K := fun x => -(K.sqrt 3 / 2 / srad x^2)
  have G : Split w s (fun z => gamma (spin s) (x z))
      (fun _ => dt) (fun z => k (x z) • axis (x z)) := by
    refine (dt₁.sub (hs'.smul ((inv₂.smul p.axis4).fstT.split s))).coeffs (.of_forall ?_)
    intro _ z
    simp only [zero_mul, zero_smul, sub_zero, add_zero, zero_sub, true_and, smul_smul, k,
      div_eq_mul_inv, neg_smul]
  have I : Split w s (fun _ => (1 : Mat4 K)) (fun _ => 1) (fun _ => 0) :=
    (Like.idmat (s := s)).fstT.split s
  have C : Split w s (fun z => adjust (spin s) (x z))
      (fun _ => 1) (fun z => k (x z) • vecMulVec (axis (x z)) dt) := by
    refine (I.sub ((hs'.div st t R2).smul (a₁.dyad G))).coeffs (.of_forall ?_)
    intro _ z
    simp only [zero_div, zero_mul, add_zero, zero_smul, sub_zero, zero_sub, k, neg_smul, true_and]
  have rr := p.dr4.dyad p.dr4
  have rr₁ := rr.fstT.split s
  have Ua : Like w s (fun z => unitAngular (x z)) (fun z => unitAngular (x z)) :=
    inv₂.smul ((Like.idmat.sub (Like.dt4.dyad .dt4)).sub rr)
  refine (((st.div sd d D).smul rr₁).sub ((sd.div st t R2).smul (G.dyad G)) |>.add
    (st.smul ((C.tr.mm (Ua.fstT.split s)).mm C))).coeffs ?_
  hereof [p.rad.fstT.nz R, (p.rad.sub .two).fstT.nz R']
  intro _ z hr hr'
  simp only [zero_div, mul_zero, add_zero, zero_add, zero_smul, smul_zero, Matrix.transpose_one,
    Matrix.transpose_smul, Matrix.transpose_vecMulVec, mul_one, one_mul]
  constructor
  · ext i j
    simp only [unitAngular, square, schwarz, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply]
    kring +merge [hr, hr']
  · rw [dyad_scale₁, dyad_scale₂, smul_mul_assoc, mul_smul_comm, unitAngular_left, unitAngular_right]
    ext i j
    simp only [k, drag, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply]
    kring +merge [hr]

end

section

variable [Zoom] {x : KV 4}

theorem schwarz_facts (hx : 2 < srad x) :
    (schwarz x).det = -1 ∧ (schwarz x)⁻¹ = schwarzInv x := by
  have hr : srad x ≠ 0 := (zero_lt_two.trans hx).ne'
  have hr' : srad x - 2 ≠ 0 := (sub_pos.mpr hx).ne'
  have td : dt ⬝ᵥ dr x = 0 := dt_dot _
  have td' := (dotProduct_comm ..).trans td
  have tt : dt ⬝ᵥ dt = 1 := dt_dot _
  have rr : dr x ⬝ᵥ dr x = 1 := by rw [dr_dot, dr_write, ksp_ktx, dd hr]
  constructor
  · have one (a : K) (v : KV 4) (hv : v ⬝ᵥ v = 1) :
        (1 + a • square v).det = 1 + a := by
      rw [square, ← dyad_scale₁, Matrix.vecMulVec_eq Unit,
        Matrix.det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, hv, smul_eq_mul, mul_one]
    have eqn : schwarz x = (1 + (2 / (srad x - 2)) • square (dr x)) *
        (1 + (-(2 - 2 / srad x)) • square dt) := by
      rw [schwarz, mul_add, mul_one, add_mul, one_mul, smul_mul_assoc, mul_smul_comm, square, square,
        Matrix.vecMulVec_mul_vecMulVec, td', zero_smul, Matrix.vecMulVec_zero, smul_zero, smul_zero,
        add_zero, neg_smul, ← sub_eq_add_neg]
    rw [eqn, Matrix.det_mul, one _ _ rr, one _ _ tt]
    kring +merge [hr, hr']
  · apply Matrix.inv_eq_right_inv
    simp only [schwarz, schwarzInv, sub_mul, add_mul, mul_sub, one_mul, mul_one,
      square, smul_mul_assoc, mul_smul_comm, Matrix.vecMulVec_mul_vecMulVec,
      rr, tt, td, td', zero_smul, one_smul, Matrix.vecMulVec_zero]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply]
    kring +merge [hr, hr']

/-- Velocity given by time rate k and spatial velocity v. -/
def vec (k : K) (v : KV 3) : KV 4 := ktx (K.sqrt 27 * k) v

theorem vec_time (k : K) (v : KV 3) : T (vec k v) = k :=
  mul_div_cancel_left₀ k sqrt27_ne

theorem vec_eq (w : KV 4) : vec (T w) (ksp w) = w := by rw [vec, t_zero, ktx_ksp]

/-- Phase momentum for the model metric, given radius, radial direction,
T-rate and spatial velocity. -/
def moment (s r : K) (d : KV 3) (k : K) (v : KV 3) : KV 4 :=
  ktx ((27 * (1 - 2 / r) * k + s * (9 / r^2) * (axial d ⬝ᵥ v)) / K.sqrt 27)
    (-v - (2 / (r - 2) * (d ⬝ᵥ v)) • d + (s * (9 / r^2) * k) • axial d)

def quadratic (s r : K) (d : KV 3) (k : K) (v : KV 3) : K :=
  -27 * (1 - 2 / r) * k^2 + (v ⬝ᵥ v) + 2 / (r - 2) * (d ⬝ᵥ v)^2
    - 2 * s * (9 / r^2) * k * (axial d ⬝ᵥ v)

/-- Spatial part of minus half the metric gradient contracted with
velocity twice. Verified by differentiating `quadratic` (in Trial). -/
def force (s r : K) (d : KV 3) (k : K) (v : KV 3) : KV 3 :=
  (27 / r^2 * k^2 + (d ⬝ᵥ v)^2 / (r - 2)^2) • d
    - (2 / (r - 2) * (d ⬝ᵥ v) / r) • (v - (d ⬝ᵥ v) • d)
    + (s * (9 / r^3) * k) • (-axial v - (3 * (axial d ⬝ᵥ v)) • d)

variable (s k : K) (v : KV 3)

theorem model_moment (h : srad x ≠ 0) :
    -(model s x *ᵥ vec k v) = moment s (srad x) (sdir x) k v := by
  have ax : axis x = ktx 0 (srad x • axial (sdir x)) := by
    rw [axis_write, space_d h, axial_smul]
  simp only [model, schwarz, drag, square, Matrix.add_mulVec, Matrix.sub_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, dyad_apply, vec, ax, dt_write, dr_write, ktx_dotProduct,
    smul_dotProduct, zero_dotProduct, moment]
  apply ktx_ext
  · simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, ktx_zero]
    kring +merge [h, sqrt27_sq, sqrt27_id]
  · simp only [ksp_neg, ksp_add, ksp_sub, ksp_smul, ksp_ktx]
    funext i
    simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply]
    kring +merge [h, sqrt27_sq, sqrt27_id]

theorem model_quad (h : srad x ≠ 0) :
    Geod.bil (model s x) (vec k v) (vec k v) = quadratic s (srad x) (sdir x) k v := by
  rw [Geod.bil, dotProduct_comm, ← neg_neg (model s x *ᵥ _), model_moment s k v h,
    vec, moment, neg_dotProduct, ktx_dotProduct, add_dotProduct, sub_dotProduct, neg_dotProduct,
    smul_dotProduct, smul_dotProduct, quadratic]
  kring +merge [sqrt27_ne]

end

/-! ## Instantaneous data in the lab frame -/

section

variable [Zoom]

/-- Scaled near-circular data, with corotating angular tangent u
(referred to lab axes). In paths we intend
    r = 3 + s R, R' = b, T' = k, d' = k (u + (s/3) axial d).

Instantaneously we don't require unit length of u; this helps when
working with launch data and the null condition. -/
structure Flight where
  R : K
  b : K
  κ : K
  d : KV 3
  u : KV 3

namespace Flight

variable (f : Flight) (s : K)

def k : K := 1 + s * f.κ

def radius : K := 3 + s * f.R

def v : KV 3 :=
  (s * f.b) • f.d + (f.radius s * f.k s) • (f.u + (s / 3) • axial f.d)

def vel4 : KV 4 := vec (f.k s) (f.v s)

def c : K := -(axial f.d ⬝ᵥ f.u)

/-- Momentum through first order. -/
def p : KV 4 :=
  ktx ((9 + s * (6 * f.R + 9 * f.κ - 3 * f.c)) / K.sqrt 27)
    ((-3 * s * f.b) • f.d - (3 + s * (f.R + 3 * f.κ)) • f.u)

def dDot : KV 3 := f.k s • (f.u + (s / 3) • axial f.d)

def uDot : KV 3 := f.k s • (-f.d + (s / 3) • axial f.u)

/-- Rate of spatial momentum on trial paths:
b' = R - c, κ' = -2 b / 3, u' = uDot. -/
def pDot : KV 3 :=
  (-3 * s * (f.R - f.c)) • f.d + (-3 * s * f.b) • f.dDot s
    + (s * f.b) • f.u - (3 + s * (f.R + 3 * f.κ)) • f.uDot s

/-- Force through first order. -/
def kick : KV 3 :=
  (3 + s * (6 * f.κ - 2 * f.R + 3 * f.c)) • f.d -
    s • ((2 * f.b) • f.u + axial f.u)

def amp : K := 9 + s * (6 * f.R + 18 * f.κ)

end Flight

end

variable [Overcast]
variable {A : [Drop] → Type}
    [∀ [Drop], AddCommGroup A] [∀ [Drop], Module K A]
    [∀ [Drop], Prices A] [∀ [Drop], Arcs A] [∀ [Drop], Cart A]
  {w : Spot A} {s : HK} {f : [Drop] → A → Flight}

structure Flyer (w : Spot A) (s : HK) (f : [Drop] → A → Flight) : Prop where
  small : s ≺ᶜ 1
  R : Tame w (fun z => (f z).R)
  b : Tame w (fun z => (f z).b)
  κ : Tame w (fun z => (f z).κ)
  d : Tame w (fun z => (f z).d)
  u : Tame w (fun z => (f z).u)
  perp : Local w.x (fun z => (f z).d ⬝ᵥ (f z).d = 1 ∧ (f z).d ⬝ᵥ (f z).u = 0)

variable [GenericTheory] [ArcTheory]

theorem split_linear {a b : [Drop] → A → K} (hs : s ≲ᶜ 1) (h : Tame w a) (k : Tame w b) :
    Split w s (fun z => a z + s * b z) a b :=
  ⟨h, k, (h.add ((Tiny.constK s hs).smulL k)).like _⟩

theorem Split.axial3 {u v j : [Drop] → A → KV 3} (h : Split w s u v j) :
    Split w s (fun z => axial (u z)) (fun z => axial (v z)) (fun z => axial (j z)) := by
  apply Split.pi
  intro i
  fin_cases i
  · exact (h.apply 1).neg
  · exact h.apply 0
  · exact Tiny.zero.split s

namespace Split

omit [ArcTheory]

theorem one : Split w s (fun _ => (1 : K)) (fun _ => 1) (fun _ => 0) :=
  .constK _ (by cost [])

theorem two : Split w s (fun _ => (2 : K)) (fun _ => 2) (fun _ => 0) :=
  .constK _ (by cost [])

theorem three : Split w s (fun _ => (3 : K)) (fun _ => 3) (fun _ => 0) :=
  .constK _ (by cost [])

theorem nine : Split w s (fun _ => (9 : K)) (fun _ => 9) (fun _ => 0) :=
  .constK _ (by cost [])

end Split

namespace Flyer
open scoped KArith.Vector

variable (h : Flyer w s f)
include h

omit [ArcTheory] in
theorem s₁ : Split w s (fun _ => s) (fun _ => 0) (fun _ => 1) := .self h.small.bound

theorem K₁ : Split w s (fun z => (f z).k s) (fun _ => 1) (fun z => (f z).κ) :=
  split_linear h.small.bound (.constK _ (by cost [])) h.κ

theorem r₁ : Split w s (fun z => (f z).radius s) (fun _ => 3) (fun z => (f z).R) :=
  split_linear h.small.bound (.constK _ (by cost [])) h.R

theorem band_r : (f w.x).radius s - 3 ≺ᶜ 1 :=
  ((h.r₁.constant h.small.bound).diff.val).trans_strict h.small

theorem low : 1 ≲ᶜ (f w.x).radius s := by cost [h.band_r]

theorem low' : 1 ≲ᶜ (f w.x).radius s - 2 := by cost! [h.band_r]

theorem v₁ : Split w s (fun z => (f z).v s) (fun z => (3 : K) • (f z).u)
    (fun z => (f z).b • (f z).d + ((f z).R + 3 * (f z).κ) • (f z).u + axial (f z).d) := by
  have d := h.d.split s
  refine (((h.s₁.mul (h.b.split s)).smul d).add ((h.r₁.mul h.K₁).smul
    ((h.u.split s).add ((h.s₁.div_const 3 ?_).smul d.axial3)))).coeffs (.of_forall ?_)
  · cost []
  · intro _ z
    constructor <;> kmodule K

theorem dv : Split w s (fun z => (f z).d ⬝ᵥ (f z).v s) (fun _ => 0)
    (fun z => (f z).b) := by
  refine ((h.d.split s).dot h.v₁).coeffs ?_
  hereof [h.perp]
  intro _ z p
  simp only [zero_dotProduct, dotProduct_add, dotProduct_smul, p.1, p.2,
    (dotProduct_comm ..).trans (axial_self _)]
  constructor <;> kring +merge

theorem f₁ : Split w s (fun z => 1 - 2 / (f z).radius s) (fun _ => 1 / 3)
    (fun z => 2 * (f z).R / 9) :=
  (Split.one.sub (Split.two.div h.r₁ h.low (by cost []))).coeffs
    (.of_forall fun _ => by constructor <;> kring +merge)

theorem g₁ : Split w s (fun z => 2 / ((f z).radius s - 2)) (fun _ => 2)
    (fun z => -2 * (f z).R) :=
  (Split.two.div (h.r₁.sub .two) h.low' (by cost! [])).coeffs
    (.of_forall fun _ => by constructor <;> kring +merge)

theorem j₁ : Split w s (fun z => 9 / (f z).radius s^2) (fun _ => 1)
    (fun z => -2 * (f z).R / 3) :=
  (Split.nine.div h.r₁.square (by cost [h.low]) (by cost [])).coeffs
    (.of_forall fun _ => by constructor <;> kring +merge)

theorem moment_like :
    Like w (s^2) (fun z => moment s ((f z).radius s) (f z).d ((f z).k s) ((f z).v s))
      (fun z => (f z).p s) := by
  have d := h.d.split s
  have a := h.s₁.mul h.j₁
  have t := (((Split.constK 27 (by cost [])).mul h.f₁).mul h.K₁).add
    (a.mul (d.axial3.dot h.v₁))
  have e := (h.v₁.neg.sub ((h.g₁.mul h.dv).smul d)).add ((a.mul h.K₁).smul d.axial3)
  refine ((t.div_const (K.sqrt 27) (by cost [])).tx e).like.congrRight ?_
  intro _ z
  rw [Flight.p, Flight.c, ← ktx_smul, ← ktx_add]
  apply congrArg₂
  · rw [dotProduct_smul]
    kring +merge
  · kmodule K

theorem quadratic_like :
    Like w (s^2) (fun z => quadratic s ((f z).radius s) (f z).d ((f z).k s) ((f z).v s))
      (fun z => (f z).amp s * (((f z).u ⬝ᵥ (f z).u) - 1)) := by
  have q := ((Split.constK (-27) (by cost [])).mul h.f₁).mul h.K₁.square
  have r := (((Split.two.mul h.s₁).mul h.j₁).mul h.K₁).mul ((h.d.split s).axial3.dot h.v₁)
  refine ((((q.add (h.v₁.dot h.v₁)).add (h.g₁.mul h.dv.square)).sub r).like.congr
    (.of_forall fun _ => rfl) ?_)
  hereof [h.perp]
  intro _ z p
  simp only [smul_dotProduct, dotProduct_smul, dotProduct_add, add_dotProduct, Flight.amp]
  kring +merge [p.2, (dotProduct_comm ..).trans p.2, dotProduct_comm (axial (f z).d) (f z).u]

theorem force_like :
    Like w (s^2) (fun z => force s ((f z).radius s) (f z).d ((f z).k s) ((f z).v s))
      (fun z => (f z).kick s) := by
  have d := h.d.split s
  have r := h.r₁
  have q := ((((Split.constK 27 (by cost [])).div r.square (by cost [h.low]) (by cost [])
    ).mul h.K₁.square).add (h.dv.square.div (r.sub .two).square
      (by cost [h.low']) (by cost! []))).smul d
  have p := ((h.g₁.mul h.dv).div r h.low (by cost [])).smul (h.v₁.sub (h.dv.smul d))
  have l := Split.nine.div (r.square.mul r) (by cost [h.low]) (by cost [])
  have y := h.v₁.axial3.neg.sub ((Split.three.mul (d.axial3.dot h.v₁)).smul d)
  have cube : ∀ [Drop] (x : K), x^3 = x^2 * x := fun x => pow_succ x 2
  simp only [force, cube]
  refine ((q.sub p).add (((h.s₁.mul l).mul h.K₁).smul y)).like.congrRight ?_
  intro _ z
  rw [axial_smul, dotProduct_smul, smul_eq_mul, Flight.kick, Flight.c]
  kmodule K

theorem vel₁ : Like w s (fun z => (f z).vel4 s)
    (fun z => ktx (K.sqrt 27) ((3 : K) • (f z).u)) := by
  have t := Like.sqrt27.mul (h.K₁.constant h.small.bound)
  simp only [mul_one] at t
  exact t.tx (h.v₁.constant h.small.bound)

theorem c : Tame w (fun z => (f z).c) :=
  (((h.d.like s).axial3.dot (h.u.like s)).neg).fstT

theorem amp₁ : Like w s (fun z => (f z).amp s) (fun _ => 9) := by
  have k := ((Like.constK 6 (by cost [])).mul (h.R.like s)).add
    ((Like.constK 18 (by cost [])).mul (h.κ.like s))
  exact (split_linear h.small.bound (.constK 9 (by cost [])) k.fstT).constant h.small.bound

theorem amp_low : 1 ≲ᶜ (f w.x).amp s := by cost [h.small, h.amp₁.diff.val]

theorem kick_like :
    Like w (s^2) (fun z => (f z).pDot s) (fun z => (f z).kick s) := by
  have d := h.d.split s
  have u := h.u.split s
  have A := Split.three.neg.mul h.s₁
  have B := h.s₁.div_const 3 (by cost [])
  have D := h.K₁.smul (u.add (B.smul d.axial3))
  have U := h.K₁.smul (d.neg.add (B.smul u.axial3))
  have L := Split.three.add (h.s₁.mul ((h.R.split s).add (Split.three.mul (h.κ.split s))))
  have p := (A.mul ((h.R.sub h.c).split s)).smul d
  have b := h.b.split s
  refine (((p.add ((A.mul b).smul D)).add ((h.s₁.mul b).smul u)).sub
    (L.smul U)).like.congrRight ?_
  intro _ z
  rw [Flight.kick]
  kmodule K

theorem bend :
    Like w (s^2) (fun z => (f z).pDot s)
      (fun z => force s ((f z).radius s) (f z).d ((f z).k s) ((f z).v s)) :=
  h.kick_like.trans h.force_like.symm

theorem p_like :
    Like w s (fun z => (f z).p s) (fun z => ktx (9 / K.sqrt 27) ((-3 : K) • (f z).u)) := by
  have S := h.s₁.constant h.small.bound
  have r := h.R.like s
  have k := h.κ.like s
  have n : Like w s (fun _ => (9 : K)) (fun _ => 9) := .constK _ (by cost [])
  have t := n.add (S.mul ((((Like.constK 6 (by cost [])).mul r).add
    (n.mul k)).sub (Like.three.mul (h.c.like s))))
  have e := (((Like.three.neg.mul S).mul (h.b.like s)).smul (h.d.like s)).sub
    ((Like.three.add (S.mul (r.add (Like.three.mul k)))).smul (h.u.like s))
  refine ((t.div_const (K.sqrt 27) (by cost [])).tx e).congrRight ?_
  intro _ z
  simp only [zero_mul, mul_zero, zero_smul, zero_sub, add_zero, neg_smul]

end Flyer

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Round.Proof
