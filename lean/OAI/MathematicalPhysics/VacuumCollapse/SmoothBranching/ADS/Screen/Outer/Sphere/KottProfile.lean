module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Outer.Sphere.KottArea
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseActionFGTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.OuterKott
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Collar.CommonEmptyGeoShiftAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyGeoZoomAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanAPI

/-!
# The radial Kottler mass field

Use a radial gauge change near the wall. Here we study the resulting
field including its extension across the wall; the radius-scaled field
has the required regularity also on the blowup at the spatial origin.

-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Outer.Sphere

set_option autoImplicit false

noncomputable section

section

open ZoomCalc AxK
open scoped Matrix

open Wave Wave.Lab Echo Hear
open Cal Ext Filter Matrix
open Ext.EE.Spot

variable [Request] [Design] [Block] [Loom]

-- We keep this file's dependencies together for convenience.

set_option linter.unusedSectionVars false
variable [ArcTheory] [ElemTheory] [KCartDiff] [Cal.ZoomTheory]

/-! ### Radial profiles and gauge -/

def finiteR : Set K := {r | Price 0 r}

structure Profile (f : K → K) : Prop where
  reg : RegularZ 0 f finiteR
  price : ∀ {x}, Price 0 x → Price 0 (f x)

namespace Profile

variable {a b : K → K}

lemma const {x : K} (hx : Price 0 x) : Profile (fun _ => x) := ⟨.const x, fun _ => hx⟩

lemma one : Profile (fun _ => 1) := const .one
lemma two : Profile (fun _ => 2) := const (.ofNat _)

lemma id : Profile (fun r => r) := ⟨RegularZ.id', fun h => h⟩

lemma add (p : Profile a) (q : Profile b) : Profile (fun r => a r + b r) :=
  ⟨p.reg.add q.reg, fun h => (p.price h).add (q.price h)⟩

lemma neg (p : Profile a) : Profile (fun r => -a r) :=
  ⟨p.reg.neg, fun h => (p.price h).neg⟩

lemma sub (p : Profile a) (q : Profile b) : Profile (fun r => a r - b r) :=
  ⟨p.reg.sub q.reg, fun h => (p.price h).sub (q.price h)⟩

lemma mul (p : Profile a) (q : Profile b) : Profile (fun r => a r * b r) :=
  ⟨p.reg.mul q.reg, fun h => by simpa using (p.price h).mul (q.price h)⟩

lemma pow (p : Profile a) (n : ℕ) : Profile (fun r => a r ^ n) :=
  ⟨p.reg.pow n, fun h => by simpa using (p.price h).pow n⟩

lemma finite {x y : K} (h : Price 0 x) (k : y ∈ disc 0 x) : Price 0 y := by
  change High 0 (y - x) at k
  simpa using k.price.add h

lemma thick {x} (h : x ∈ kThick 0 finiteR) : Price 0 x := by
  obtain ⟨y,hy,h⟩ := h
  rw [kBall_eq_disc] at h
  exact finite hy h

lemma div (p : Profile a) (q : Profile b) (l : ∀ {x}, Price 0 x → Low 0 (b x)) :
    Profile (fun r => a r / b r) :=
  ⟨p.reg.div q.reg (fun _ h => ⟨q.price (thick h), l (thick h)⟩),
    fun h => by simpa using (p.price h).div (l h)⟩

lemma hol (p : Profile a) {x} (h : Price 0 x) : Hol a (disc 0 x) := by
  rw [← kBall_eq_disc]
  exact p.reg.hol _ h

lemma nice (p : Profile a) {x} (h : Price 0 x) : niceAt a x :=
  niceAt_zoom.mpr ⟨_, p.hol h⟩

lemma slope (p : Profile a) : Profile (dot a) := by
  rw [show dot a = fun r => difZ a r 1 by ext; exact dot_zoom ..]
  refine ⟨p.reg.difZ_self (.const _), fun {x} h => ?_⟩
  simpa using (p.hol h).price_difZ_disc (fun _ k => p.price (finite h k)) (y := x) (by simp) Price.one

lemma maps (p : Profile a) (x) (h : x ∈ finiteR) :
    Set.MapsTo a (kBall 0 x) (kBall 0 (a x)) := by
  rw [kBall_eq_disc, kBall_eq_disc]
  exact (p.hol h).mapsTo_disc (fun _ k => p.price (finite h k))

lemma comp (p : Profile a) (q : Profile b) : Profile (fun r => a (b r)) :=
  ⟨p.reg.comp q.reg (fun _ h => q.price h) q.maps, fun h => p.price (q.price h)⟩

lemma transition (p : Profile a) : Profile (fun r => K.smoothTransition (a r)) :=
  ⟨regularZ_smoothTransition.comp p.reg (fun _ _ => trivial) p.maps,
    fun _ => Price.smoothTransition _⟩

lemma log (p : Profile a) (l : ∀ r, Low 0 (a r)) : Profile (fun r => K.log (a r)) :=
  ⟨(regularZ_log 0).comp p.reg (fun x _ => l x) p.maps, fun _ => Price.log _⟩

end Profile

def mask (r : K) := K.smoothTransition (4*r - 1)
def arg (r : K) := mask r * r + (1 - mask r)

/-- Gauge profile: zero near center, `-log r - Z` near the wall. -/
def gauge (r : K) := mask r * (- K.log (arg r) - Z r)

lemma low_two : Low 0 (2 : K) :=
  ExactPrice.one.low.of_abs_le (by norm_num)

lemma profileA : Profile A :=
  Profile.two.div (.add .one (Profile.id.pow 2)) fun {x} _ =>
    ExactPrice.one.low.of_abs_le (by rw [abs_one]; exact (le_add_of_nonneg_right (sq_nonneg _)).trans (le_abs_self _))

lemma lowA {r} (h : Price 0 r) : Low 0 (A r) := by
  have z := ((Profile.one.add (Profile.id.pow 2)).price h)
  unfold A
  simpa using low_two.div z (by positivity)

lemma profileZ : Profile Z := profileA.sub .one

variable {r : K}

lemma mask_zero (h : r ≤ 1/4) : mask r = 0 :=
  K.smoothTransition.zero_of_nonpos (by linarith)
lemma mask_one (h : 1/2 ≤ r) : mask r = 1 :=
  K.smoothTransition.one_of_one_le (by linarith)

lemma profile : Profile gauge := by
  have c : Profile mask :=
    ((Profile.const (.ofNat 4)).mul .id |>.sub .one).transition
  have b : Profile arg := (c.mul .id).add (.sub .one c)
  have l : Low 0 ((1:K)/4) := by
    simpa using ExactPrice.one.low.div (show Price 0 (4 : K) from Price.ofNat 4) (by norm_num)
  refine c.mul ((b.log ?_).neg.sub profileZ)
  intro r
  refine l.of_abs_le ((abs_of_pos (by norm_num : 0 < (1:K)/4)).le.trans
    (le_trans ?_ (le_abs_self _)))
  unfold arg
  rcases le_total r (1/4) with h|h
  · rw [mask_zero h]; norm_num
  · have a : 0 ≤ mask r := K.smoothTransition.nonneg _
    have d : mask r ≤ 1 := K.smoothTransition.le_one _
    linarith only [mul_le_mul_of_nonneg_left h a, d]

lemma profileT : Profile (T gauge) :=
  ((Profile.two.mul (profileZ.pow 3)).div profileA lowA).sub
    (((Profile.two.mul (Profile.id.pow 2)).mul profileA).mul profile)
lemma profileB : Profile (B gauge) :=
  ((Profile.two.mul profileA).mul (profileZ.pow 3)).add
    ((((Profile.two.mul .id).mul profileA).mul profileZ).mul profile.slope)
lemma profileU : Profile (U gauge) :=
  (Profile.two.mul profileA).mul profile

lemma core (h : r < 1/4) : gauge r = 0 := by rw [gauge, mask_zero h.le, zero_mul]

lemma core' (h : r < 1/4) : dot gauge r = 0 := by
  have a : (fun _ => 0) =ᶠ[hoodAt r] gauge := by
    filter_upwards [((niceAt.const (1/4)).sub niceAt.id).eventually_pos (sub_pos.mpr h)]
      with x hx
    exact (core (sub_pos.mp hx)).symm
  rw [← dot_congr (.const _) a, dot_const]

lemma rim (h : 1/2 < r) : gauge r = -K.log r - Z r := by
  simp [gauge, arg, mask_one h.le]

lemma rim' (h : 1/2 < r) : B gauge r = 0 := by
  have hr : r ≠ 0 := by linarith
  have a : (fun x => -K.log x - Z x) =ᶠ[hoodAt r] gauge := by
    filter_upwards [(niceAt.id.sub (.const _)).eventually_pos (sub_pos.mpr h)] with x hx
    exact (rim (sub_pos.mp hx)).symm
  have l : Low 0 (1/2 : K) := by
    simpa using ExactPrice.one.low.div (show Price 0 (2:K) from Price.ofNat 2) (by norm_num)
  have n : niceAt K.log r := niceAt_zoom.mpr
    ⟨0, hol_log (l.of_abs_le (by rw [abs_of_pos (by norm_num : 0 < (1/2:K))]; exact h.le.trans (le_abs_self _)))⟩
  rw [B, ← dot_congr (n.neg.sub (niceZ r)) a, dot_sub n.neg (niceZ r), dotZ, dot_neg n,
    dot_zoom, (hasDifZ_log hr _).difZ]
  unfold Z A
  field_simp; ring

/-! ### Tilted solution and its symmetries -/

open Collar

variable [AxK.Theory]

lemma radius_eq (x) : srad x = krad (tail x) := (krad_def _).symm
lemma rho_eq (x) : rhoDisk x = 2 * srad x := by rw [radius_eq]; rfl

lemma z_eq (x) : Z (srad x) = z x := by rw [Z, A, radius_eq, krad_sq]; rfl
lemma kz_eq (x) : kZ x = z x := by rfl

lemma dt_eq : dt = put 1 0 := by funext i; fin_cases i <;> rfl
lemma put_eq (t) (x : KV 3) : put t x = ktx t x := by rfl
lemma dr_eq (x) : dr x = put 0 ((srad x)⁻¹ • tail x) := by rw [put_eq]; rfl

lemma round_eq (x) : round (srad x) (dr x) = g x := by
  rw [round, tensor, sub_self, zero_smul, add_zero, AxK.dt_eq, sqr_single]
  unfold A g; rw [radius_eq, krad_sq]
  ext i j
  simp only [factor, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, diagonal_apply, one_apply]
  split
  · by_cases h : i = 0 <;> simp [h]
  · simp

def seed (x) := mass gauge (srad x) (dr x)

def field (d : K) (a : KV 3) (x : KV 4) :=
  (srad x)⁻¹ • EE.pull (tilt d a (tail x)) (seed x)

def sample (L : K) (a : KV 3) : LabTen := fun _ => field (L - 1) (-a)

variable {M : KMat 3 3} {x y : KV 4}

lemma radius_rot (h : Mᵀ * M = 1) (e : tail y = M *ᵥ tail x) : srad y = srad x := by
  rw [radius_eq, radius_eq, krad_def, krad_def, e, dotProduct_mulVec, vecMul_mulVec, h,
    vecMul_one]

lemma pull_tensor (h : Mᵀ * M = 1) (e : tail y = M *ᵥ tail x) (t b u) :
    EE.pull (border M) (tensor t b u (dr y)) = tensor t b u (dr x) := by
  have r : (border M)ᵀ *ᵥ dr y = dr x := by
    rw [border_transpose, border, dr_eq, block_mulVec, dr_eq, radius_rot h e, e]
    simp [mulVec_smul, mulVec_mulVec, h]
  have a : (border M)ᵀ *ᵥ dt = dt := by
    rw [border_transpose, border, dt_eq, block_mulVec]
    simp
  rw [EE.pull, tensor, tensor]
  simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, pull_sqr, r, a,
    mul_one]
  rw [border_transpose, border_mul, h, border_one]

lemma pull_seed (h : Mᵀ * M = 1) (e : tail y = M *ᵥ tail x) :
    EE.pull (border M) (seed y) = seed x := by
  rw [seed, seed, mass, mass, radius_rot h e, pull_tensor h e]

lemma spin_zero (q : KV 3) : spin 0 q = 0 := by ext; simp [spin]
lemma tilt_zero (q : KV 3) : tilt 0 0 q = 1 := by
  simpa [tilt, spin_zero, border] using (border_one (F := K))

lemma raw (x) : field 0 0 x = (srad x)⁻¹ • seed x := by simp [field, tilt_zero, EE.pull]

lemma spherical (h : Mᵀ * M = 1) (e : tail y = M *ᵥ tail x) :
    EE.pull (border M) (field 0 0 y) = field 0 0 x := by
  rw [raw, raw x, radius_rot h e, pull_scale, pull_seed h e]

lemma nest (P Q H : KMat 4 4) :
    EE.pull P (EE.pull Q H) = EE.pull (Q * P) H := by simp [EE.pull, mul_assoc]

lemma invt (d : K) (a : KV 3) (e : tail y = -tail x) :
    EE.pull (border (-1)) (field d a y) = field d a x := by
  have h : (-1 : KMat 3 3)ᵀ * -1 = 1 := by simp
  have k : tail y = (-1 : KMat 3 3) *ᵥ tail x := by simp [e, neg_mulVec]
  have q : tilt d a (tail y) * border (-1) = border (-1) * tilt d a (tail x) := by
    have p : spin a (tail y) = -spin a (tail x) := by
      ext i
      rw [spin, Pi.neg_apply, spin, e]
      simp
      split_ifs <;> ring
    simp [tilt, border, block_mul, p, neg_mulVec]
  rw [field, field, pull_scale, nest, q, ← nest, pull_seed h k, radius_rot h k]

lemma symm (d a x) : (field d a x).IsSymm := by
  simp [Matrix.IsSymm, field, EE.pull, seed, mass, tensor, sqr, mul_assoc]

lemma wall (h : z x = 0) (d a) : field d a x = 0 := by
  have ze : Z (srad x) = 0 := (z_eq x).trans h
  have one : srad x = 1 := by
    rw [Z, A, sub_eq_zero, div_eq_one_iff_eq (by positivity)] at ze
    nlinarith only [ze, srad_nonneg x]
  have gv : gauge (srad x) = 0 := by rw [rim (by rw [one]; norm_num), ze, one, K.log_one]; simp
  simp [field, EE.pull, seed, mass, T, B, U, gv, ze, tensor]

lemma radial (h : 1/2 < srad x) (d a) : FG.RadialVar (field d a) x := by
  have n : srad x ≠ 0 := by linarith
  have q : dt ⬝ᵥ dr x = 0 := by rw [dt_dotProduct, dr_eq]; rfl
  have cut : seed x *ᵥ dr x = 0 := by
    simp [seed, mass, rim' h, tensor, sqr, add_mulVec, smul_mulVec, neg_mulVec, vecMulVec_mulVec,
      q, dr_dot_self (by linarith : 0 < srad x)]
  have same : tilt d a (tail x) *ᵥ put 0 (tail x) = srad x • dr x := by
    rw [tilt, block_mulVec, dr_eq, put_eq, put_eq]
    simp [← ktx_smul, smul_inv_smul₀ n]
  rw [FG.RadialVar, Algebra.algebraMap_self]
  change field d a x *ᵥ put 0 (tail x) = 0
  rw [field, EE.pull,
    smul_mulVec, ← mulVec_mulVec, same, ← mulVec_mulVec]
  simp [mulVec_smul, cut]

/-! ### Jacobi in the disk -/

variable [Hyp.ZoomAPI] [ADS.Collar.ShiftAPI] [ADS.Collar.Theory]

lemma tail_screw (d : K) (a) (x) :
    tail (screw d a x) = rotation a (-x 0) *ᵥ tail x :=
  by rw [screw, tail_put]

lemma srad_screw (d a) (x) : srad (screw d a x) = srad x :=
  radius_rot (rotation_orth ..) (tail_screw d a x)

lemma pull_field (d a) (x) :
    EE.Spot.pull (screw d a) (field 0 0) x = field d a x := by
  rw [EE.Spot.pull, jac_self, jac_screw, ← nest, spherical (rotation_orth ..) (tail_screw d a x),
    raw, pull_scale]
  rfl

lemma nice_raw (hr : 0 < srad x) (hp : Price 0 (srad x)) : niceM (field 0 0) x := by
  obtain ⟨p,hp'⟩ := exists_low hr.ne'
  have r : nice srad x := nice_zoom.mpr ⟨_, hol_srad hp'⟩
  have d : niceV dr x := niceV_zoom.mpr ⟨_, hol_dr hp'⟩
  have w : niceM (fun y => sqr (dr y)) x := fun i j => (d i).mul (d j)
  have t := (profileT.nice hp).comp_spatial r
  have b := (profileB.nice hp).comp_spatial r
  have u := (profileU.nice hp).comp_spatial r
  rw [show field 0 0 = _ from funext raw]
  exact ((((niceM.const _).smul (t.sub u)).add (w.smul (b.sub u))).add
    ((niceM.const _).smul u)).smul (r.inv hr.ne')

lemma reg (d a) (hr : 0 < srad x) (hp : Price 0 (srad x)) :
    IsSymmAt (field d a) x := by
  rw [← show EE.Spot.pull (screw d a) (field 0 0) = field d a from funext (pull_field d a)]
  apply IsSymmAt.pull _ (nice_screw d a x)
  exact ⟨nice_raw (by rwa [srad_screw]) (by rwa [srad_screw]), Eventually.of_forall (symm _ _)⟩

lemma disk_eq (x) : disk x = (z x ^ 2)⁻¹ • g x := by rw [disk, round_eq, z_eq]

lemma disk_metric (hz : z x ≠ 0) : IsMetricAt disk x := by
  have e := metric_shift (by norm_num : (1:K) + 0 ≠ 0) 0 x
  rw [shift_zero] at e
  rw [show disk = _ from funext disk_eq]
  exact e.smul (((nice_z x).pow 2).inv (pow_ne_zero _ hz))
    (inv_ne_zero (pow_ne_zero _ hz))

lemma var_eq (x) :
    variationDisk gauge x = (z x ^ 2)⁻¹ • field 0 0 x := by rw [variationDisk, z_eq, raw]; rfl

lemma var_nice (hz : z x ≠ 0) (hr : 0 < srad x) (hp : Price 0 (srad x)) :
    IsSymmAt (variationDisk gauge) x := by
  rw [show variationDisk gauge = _ from funext var_eq]
  refine ⟨(nice_raw hr hp).smul (((nice_z x).pow 2).inv (pow_ne_zero _ hz)), ?_⟩
  exact Eventually.of_forall fun y => (symm _ _ y).smul _

lemma rotate {v w : KV 3} (h : krad v = krad w) :
    ∃ M : KMat 3 3, Mᵀ * M = 1 ∧ M *ᵥ v = w := by
  by_cases e : v = w
  · exact ⟨1, by simp [e]⟩
  let u := v - w
  let r := u ⬝ᵥ u
  have n : r ≠ 0 := by
    rw [show r = _ from (krad_sq u).symm]
    exact pow_ne_zero _ (krad_pos_iff.mpr (sub_ne_zero.mpr e)).ne'
  have s : 2 * (u ⬝ᵥ v) = r := by
    have a : w ⬝ᵥ w = v ⬝ᵥ v := by rw [← krad_sq, ← krad_sq, h]
    unfold r u
    simp only [sub_dotProduct, dotProduct_sub, a, dotProduct_comm w v]
    ring
  let X := vecMulVec u u
  have i : X *ᵥ v = (u ⬝ᵥ v) • u := by
    rw [show X = _ from rfl, vecMulVec_mulVec, op_smul_eq_smul]
  let P := (2 / r) • X
  have p : P *ᵥ v = u := by
    rw [smul_mulVec, i, smul_smul, div_mul_eq_mul_div, s, div_self n, one_smul]
  have q : P * P = P + P := by
    unfold P X
    rw [Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec, vecMulVec_smul,
        smul_smul (2/r) r, div_mul_cancel₀ _ n, two_smul, smul_add]
  refine ⟨1 - P, ?_, ?_⟩
  · rw [transpose_sub, transpose_one, show Pᵀ = P by simp [P, X],
      sub_mul, mul_sub P, q, one_mul, mul_one]; abel
  · rw [sub_mulVec, p, one_mulVec]; exact sub_sub_cancel ..

def turnBy (M : KMat 3 3) (x) := border M *ᵥ x
lemma turnBy_eq (M x) :
    turnBy M x = put (x 0) (M *ᵥ tail x) := by
  unfold turnBy border; conv => lhs; rw [← put_tail x]
  simp [block_mulVec]

lemma jac_turnBy (M x) : Jac (turnBy M) x = border M := by
  have nice (i) (j) := (nice_const (border M i j)).mul (nice_proj (x := x) j)
  ext i j
  change D j (fun y => ∑ k, border M i k * y k) x = _
  rw [D_sum (nice i)]
  simp [D_const_mul _ (nice_proj _), D_proj]

lemma chart (h : Mᵀ * M = 1) (x) : IsChartAt (turnBy M) x := by
  have n : (border M)ᵀ * border M = 1 := by rw [border_transpose, border_mul, h, border_one]
  refine ⟨(niceM.const _).mulVec (fun i => nice_proj i), ?_⟩
  rw [jac_turnBy]
  exact right_ne_zero_of_mul (by rw [←det_mul, n, det_one]; norm_num)

lemma turn_disk (h : Mᵀ * M = 1) (x) :
    EE.Spot.pull (turnBy M) disk x = disk x := by
  have e : tail (turnBy M x) = M *ᵥ tail x := by rw [turnBy_eq, tail_put]
  rw [EE.Spot.pull, jac_self, jac_turnBy, disk, disk, round, round, radius_rot h e,
    pull_scale, pull_tensor h e]

lemma turn_variation (h : Mᵀ * M = 1) (x) :
    EE.Spot.pull (turnBy M) (variationDisk gauge) x = variationDisk gauge x := by
  have e : tail (turnBy M x) = M *ᵥ tail x := by rw [turnBy_eq, tail_put]
  rw [EE.Spot.pull, jac_self, jac_turnBy, variationDisk, variationDisk, radius_rot h e,
    mass, mass, pull_scale, pull_scale, pull_tensor h e]

variable [EE.Theory]

lemma synchronized (hr : 0 < srad x) (hp : Price 0 (srad x)) (hz : z x ≠ 0) :
    EqJac disk (variationDisk gauge) x := by
  -- Turn x to the equator.
  let y : KV 4 := ![x 0, 0, srad x, 0]
  have hy : y ∈ polarDom := ⟨hr, by simpa [y] using half_pos K.pi_pos⟩
  have r : srad (polar y) = srad x := srad_polar hy
  obtain ⟨M, h, e⟩ := rotate (v := tail x) (w := tail (polar y))
    (by rw [← radius_eq, ← radius_eq, r])
  have d : turnBy M x = polar y := by
    rw [turnBy_eq, e]
    convert put_tail (polar y)
    rw [polar_zero]; rfl
  have zy : z (polar y) ≠ 0 := by rwa [← z_eq, r, z_eq]
  have m := disk_metric zy
  have n := var_nice zy (by rwa [r]) (by rwa [r])
  have q := under_chart (chart h x)
    (show IsMetricAt disk _ from d ▸ m)
    (show IsSymmAt (variationDisk gauge) _ from d ▸ n)
    (Eventually.of_forall (turn_disk h)) (Eventually.of_forall (turn_variation h))
  rw [d] at q
  exact q.mp (equator (by rw [show y 2 = srad x from rfl, z_eq]; exact hz)
    hr (profile.nice hp) rfl m n)

lemma tilted {d} (hd : 1 + d ≠ 0) (a)
    (hr : 0 < srad x) (hp : Price 0 (srad x)) (hz : z x ≠ 0) :
    EqJac (fun y => (z y ^ 2)⁻¹ • ADS.Collar.shift d a y)
      (fun y => (z y ^ 2)⁻¹ • field d a y) x := by
  have c : IsChartAt (screw d a) x := ⟨nice_screw d a x, by rwa [det_screw]⟩
  have r : 0 < srad (screw d a x) := by rwa [srad_screw]
  have p : Price 0 (srad (screw d a x)) := by rwa [srad_screw]
  have e : z (screw d a x) ≠ 0 := by rwa [z_screw]
  refine (under_chart c (disk_metric e) (var_nice e r p)
    (Eventually.of_forall ?_) (Eventually.of_forall ?_)).mp (synchronized r p e)
  · intro y; rw [EE.Spot.pull, disk_eq, pull_scale, jac_self, z_screw, EE.pull, pull_screw]
  · intro y; rw [EE.Spot.pull, var_eq, pull_scale, z_screw, ← EE.Spot.pull, pull_field]

/-! ### Weights and parameter dependence -/

def cap (d : K) (a : KV 3) (x : KV 4) :=
  (2 : K) • EE.pull (tilt d a (tail x)) (seed x)

lemma cap_eq (d a) (hr : 0 < srad x) : rhoDisk x • field d a x = cap d a x := by
  rw [rho_eq, field, smul_smul, mul_inv_cancel_right₀ hr.ne']
  rfl

namespace Polynomial

variable {Y : Type}

structure Closed (P : (Y → K) → Prop) : Prop where
  const {c} : Price 0 c → P (fun _ => c)
  add {u v} : P u → P v → P (fun y => u y + v y)
  mul {u v} : P u → P v → P (fun y => u y * v y)
  neg {u} : P u → P (fun y => -u y)

variable {P : (Y → K) → Prop}

lemma Closed.sub (h : Closed P) {u v} (p : P u) (q : P v) :
    P (fun y => u y - v y) := by
  simp only [sub_eq_add_neg]
  exact h.add p (h.neg q)

lemma Closed.mat (h : Closed P) {m n : Y → KMat 4 4}
    (a : ∀ i j, P (fun y => m y i j)) (b : ∀ i j, P (fun y => n y i j))
    (i j) : P (fun y => (m y * n y) i j) := by
  simp only [mul_apply, Fin.sum_univ_four]
  have c k := h.mul (a i k) (b k j)
  exact h.add (h.add (h.add (c _) (c _)) (c _)) (c _)

lemma Closed.form (h : Closed P) {x : Y → KV 4} {d : Y → K} {a : Y → KV 3}
    (s : P d)
    (t : ∀ i, P (fun y => a y i))
    (n : ∀ i, P (fun y => dr (x y) i))
    (b : ∀ {u}, Profile u → P (fun y => u (srad (x y))))
    (i j) : P (fun y => cap (d y) (a y) (x y) i j) := by
  have z (i) : P (fun y => tail (x y) i) := by
    have e y : tail (x y) i = srad (x y) * dr (x y) i.succ := by
      rw [dr_eq, put_succ, Pi.smul_apply, smul_eq_mul]
      by_cases q : srad (x y) = 0
      · rw [q, zero_mul]
        rw [radius_eq, krad_eq_zero] at q
        rw [q]; rfl
      rw [mul_inv_cancel_left₀ q]
    simp only [e]
    exact h.mul (b Profile.id) (n i.succ)
  have u (i j) : P (fun y => tilt (d y) (a y) (tail (x y)) i j) := by
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact h.add (h.const .one) s
    · simp only [tilt, block_zero, put_succ, Pi.zero_apply]; exact h.const .zero
    · simp only [tilt, block_succ, put_zero, Pi.neg_apply]
      apply h.neg
      unfold spin
      split_ifs <;> exact h.sub (h.mul (t _) (z _)) (h.mul (t _) (z _))
    · simp only [tilt, block_succ, put_succ, one_apply]
      split; exact h.const .one
      exact h.const .zero
  have v (i j) : P (fun y => seed (x y) i j) := by
    have a0 := b profileT
    have a1 := b profileB
    have a2 := b profileU
    have f (i) : P (fun _ => dt i) := h.const (price_dt.apply i)
    have g : P (fun _ => (1 : KMat 4 4) i j) := by
      rw [one_apply]; split; exact h.const .one
      exact h.const .zero
    exact h.add (h.add
      (h.mul (h.sub a0 a2) (h.mul (f i) (f j)))
      (h.mul (h.sub a1 a2) (h.mul (n i) (n j)))) (h.mul a2 g)
  unfold cap EE.pull
  simp only [Matrix.smul_apply, smul_eq_mul]
  refine h.mul (h.const (.ofNat _)) ?_
  apply h.mat _ u
  apply h.mat _ v
  exact fun i j => u j i

lemma error {w : ℝ} :
    Closed (fun f : Bool → K => EE.MatchPrice w 0 (f true) (f false)) where
  const := EE.MatchPrice.refl
  add := EE.MatchPrice.add
  mul p q := by simpa only [add_zero] using p.mul q
  neg := EE.MatchPrice.neg

end Polynomial

lemma priced (hx : x ∈ fieldSet 0) : 0 < srad x ∧ Price 0 (srad x) := by
  refine ⟨by simpa [rho_eq] using hx.1, ?_⟩
  rw [radius_eq]
  refine Price.one.of_abs_le ?_
  rw [abs_of_nonneg (krad_nonneg _), abs_one]
  have b : tail x ⬝ᵥ tail x ≤ 1 := hx.2.2
  rw [← krad_sq] at b
  nlinarith only [b]

lemma angle {w : ℝ} {L a} (hw : 0 < w) (p : Price w (L - 1)) (q : Price w a)
    (θ) (hx : x ∈ fieldSet 0) :
    Price w (rhoDisk x • (sample L a θ x - sample 1 0 θ x)) := by
  obtain ⟨r,e⟩ := priced hx
  have s : EE.MatchPrice w 0 (cap (L - 1) (-a) x) (cap 0 0 x) := by
    refine .mat fun i j =>
      Polynomial.error.form (x := fun _ => x)
        (d := fun t => if t then L - 1 else 0)
        (a := fun t => if t then -a else 0)
        ⟨p.mono hw.le, Price.zero, by simpa using p⟩
        (fun k => ⟨(q.neg.mono hw.le).apply k, Price.zero, by simpa using q.neg.apply k⟩)
        (fun k => .refl ((price_dr x).apply k))
        (fun b => .refl (b.price e)) i j
  rw [sample, sample, smul_sub, cap_eq _ _ r, cap_eq _ _ r, sub_self, neg_zero]
  simpa using s.diff

variable [HearTheory] [HearMatchTheory]
variable {X R : Type} [Reps X R] {S : Scope X} {j : ℝ}

lemma regular (h : S.Valid j) {u} (p : Profile u) :
    S.FieldOK 0 j 0 (fun _ _ x => u (srad x)) := by
  have s := p.comp (Profile.id.div .two (fun _ => low_two))
  have small : Set.Icc 0 2 ⊆ finiteR := by
    intro x hx
    apply (show Price 0 (2:K) from Price.ofNat 2).of_abs_le
    rw [abs_of_nonneg hx.1]
    exact hx.2.trans (le_abs_self _)
  have r := Scope.FieldOK.radial h (.inr rfl)
    (s.reg.mono small).lifts
    (fun _ k => s.price (Profile.thick (kThick_mono small k)))
    (fun _ k => s.hol (small k))
  simpa [rho_eq] using r

lemma regular_dr (h : S.Valid j) (i) :
    S.FieldOK 0 j 0 (fun _ _ x => dr x i) := by
  have m : Mass 0 := .inr rfl
  cases i using Fin.cases with
  | zero => exact .const h m Price.zero
  | succ i =>
    have s : S.FieldOK 0 j 0 (fun _ _ x => (rhoDisk x)⁻¹ • space x i) :=
      (Scope.FieldOK.dir h m).coord h m ⟨i,()⟩
    have t := (Scope.FieldOK.const h m (show Price 0 (2:K) from Price.ofNat 2)).smul s h m
    rw [zero_add] at t
    refine t.congr h m fun _ _ _ x _ => ?_
    rw [dr_eq, put_succ, rho_eq, mul_inv, smul_smul, mul_inv_cancel_left₀ (by norm_num)]
    rfl

theorem lyric {L : X → K} {a : X → KV 3}
    (h : S.Valid j) (p : S.Item 1 (fun u => L u - 1)) (q : S.Item 1 a) :
    S.Lyric 0 j 1 0 (fun u => sample (L u) (a u)) := by
  have m : Mass 0 := .inr rfl
  let P := fun f : X × KV 4 → K => S.FieldOK 0 j 0 (fun u _ x => f (u,x))
  have c : Polynomial.Closed P := by
    refine ⟨fun r => .const h m r, fun r t => ?_, fun r t => ?_, fun r => ?_⟩
    · exact Scope.FieldOK.add r t h m
    · have z := Scope.FieldOK.smul r t h m
      rw [zero_add] at z
      exact z
    · exact Scope.FieldOK.neg r h m
  have k : S.FieldOK 0 j 0 (fun u _ => cap (L u - 1) (-a u)) := by
    have d := (Scope.FieldOK.of_item h m p).mono zero_le_one
    have g := ((Scope.FieldOK.of_item h m q).mono zero_le_one).neg h m
    apply Scope.FieldOK.of_coord h m
    rintro ⟨i,l,_⟩
    exact c.form (d := fun y => L y.1 - 1) (a := fun y => -a y.1) (x := Prod.snd) d
      (fun i => g.coord h m ⟨i,()⟩) (regular_dr h) (regular h) i l
  refine ⟨k.congr h m ?_, (fun _ _ _ x _ => symm _ _ x), fun u _ θ t x _ => ?_⟩
  · intro u _ θ x hx
    have r : 0 < srad x := by simpa [rho_eq] using hx.1.1
    rw [pitch, sample, pow_one, cap_eq _ _ r]
  · unfold sample
    rw [← invt (x := ktx t (-x)) (y := ktx t x) _ _ (by simp [← put_eq]),
      EE.pull, border_transpose, transpose_neg, transpose_one]
    have e : mirDisk = border (-1) := by
      ext i j
      cases i using Fin.cases <;> cases j using Fin.cases <;>
        simp [mirDisk, diagonal_apply, border, put_succ, block_succ,
          one_apply, Ne.symm (Fin.succ_ne_zero _)]
      split <;> simp
    rw [e]

/-! ### Area gauge expansion -/

lemma tilt_time (L : K) (a x : KV 3) : (tilt (L-1) a x)ᵀ *ᵥ dt = L • dt := by
  rw [tilt, block_transpose, dt_eq, block_mulVec]
  simp
  simp [put_eq, ← ktx_smul]

lemma tilt_space (d a) (x : KV 4) :
    (tilt d a (tail x))ᵀ *ᵥ dr x = dr x := by
  have q (b c : KV 3) : spin b c ⬝ᵥ c = 0 := by
    simp [spin, dotProduct, Fin.sum_univ_succ]; ring
  rw [tilt, block_transpose, dr_eq, block_mulVec]
  simp [dotProduct_smul, q]

lemma sqr_scale (k : K) (v) : sqr (k • v) = k^2 • sqr v := by
  ext i j
  simp [sqr, vecMulVec_apply]; ring

lemma inner_field (L a x) (hx : srad x < 1/4) :
    field (L - 1) a x = (srad x)⁻¹ •
      ((2 * Z (srad x)^3 / A (srad x)) • (L^2 • sqr dt) +
       (2 * A (srad x) * Z (srad x)^3) • sqr (dr x)) := by
  simp [field, EE.pull, seed, mass, tensor, U, T, B, core hx, core' hx, add_mul, mul_add,
    pull_sqr, tilt_time, tilt_space, sqr_scale]

open Kin

lemma cabin_border (Q) : cabinMat Q = border ((2 : K)⁻¹ • Q) := by
  ext i
  cases i using Fin.cases
  · rw [border, block_zero]
    change dt _ = _
    rw [dt_eq]
  · simp [cabinMat, border, block_succ, put_eq]
    rfl

lemma cabin_time (Q) : (cabinMat Q)ᵀ *ᵥ dt = dt := by
  rw [cabin_border, border_transpose, border, dt_eq, block_mulVec]
  simp

variable {Q : KMat 3 3}

lemma cabin_space (h : Qᵀ * Q = 1) {y : KV 4} {k : K} (hk : 0 < k)
    (e : tail x = k • Q *ᵥ tail y) (r : srad x = k * srad y) :
    (cabinMat Q)ᵀ *ᵥ dr x = (2 : K)⁻¹ • dr y := by
  rw [cabin_border, border_transpose, border, transpose_smul, dr_eq, block_mulVec, dr_eq, e, r,
    smul_mulVec, mulVec_smul, mulVec_smul, mulVec_mulVec, h, one_mulVec,
    zero_dotProduct, _root_.mul_inv_rev, mul_smul, inv_smul_smul₀ hk.ne']
  simp [put_eq, ← ktx_smul]

lemma shape {m : K} (hm : 0 < m) (h : Qᵀ * Q = 1) (y) :
    let x := toLab m Q y
    tail x = (m/2) • Q *ᵥ tail y ∧ srad x = (m/2) * srad y := by
  have e : tail (toLab m Q y) = (m/2) • Q *ᵥ tail y := by
    rw [toLab, cabin_border, ← turnBy, turnBy_eq, smul_mulVec]
    rw [put_eq, ← ktx_smul, ← put_eq, tail_put, div_eq_mul_inv, mul_smul]
  refine ⟨e, ?_⟩
  rw [radius_eq, radius_eq, e, krad_smul, abs_of_pos (half_pos hm), krad_def, krad_def,
    dotProduct_mulVec, vecMul_mulVec, h, vecMul_one]

lemma difference (r : K) (hr : r ≠ 0) (_hz : Z r ≠ 0) (X Y : KMat 4 4) :
    (2*r)⁻¹ •
      ((Z r ^ 2)⁻¹ • r⁻¹ •
        ((2 * Z r ^ 3 / A r) • X + (2 * A r * Z r ^ 3) • ((2 : K)⁻¹ ^ 2 • Y)) -
      (2/(2*r)) • (X + Y)) =
    (-(1/2) : K) • X + (- (3 + r^2) / (2*(1+r^2)^2)) • Y := by
  have a := (Apos r).ne'
  rw [smul_add (r⁻¹), smul_add, smul_add, add_sub_add_comm, smul_add]
  simp only [smul_smul, ← sub_smul]
  congr 2
  · field_simp; unfold Z A; field_simp; ring
  · field_simp; unfold Z A; field_simp; ring

lemma price_sqr {v} (hv : Price 0 v) : Price 0 (sqr v) := by
  apply price_matrix_iff.mpr
  intro i j
  rw [sqr, vecMulVec_apply]
  simpa using (hv.apply i).mul (hv.apply j)

theorem expansion {L} (hp : Price 0 L) (a) (h : Qᵀ * Q = 1) (y) (hy : y ∈ punctured) :
    let x := toLab ftn Q y
    High 0 (rhoDisk x) → Price 0
      ((rhoDisk x)⁻¹ • (inner ftn Q (sample L a) y - Jhead L 0 y)) := by
  intro x he
  have f : 0 < ftn := mon_pos _
  have g := shape f h y
  have r : srad x = ftn / 2 * srad y := g.2
  have k : 0 < srad x := r.symm ▸ mul_pos (half_pos f) hy
  rw [rho_eq] at he ⊢
  have s : srad x < 1/4 := by
    have l : Low 0 (1/2 : K) := by
      simpa using ExactPrice.one.low.div (show Price 0 (2:K) from Price.ofNat 2) (by norm_num)
    have i := he.abs_lt l
    rw [abs_of_pos (by positivity), abs_of_pos (by positivity)] at i
    linarith
  have z : Z (srad x) ≠ 0 := by
    rw [Z, A, Ne, sub_eq_zero, div_eq_one_iff_eq (by positivity)]
    nlinarith only [s, k]
  have head : Jhead L 0 y =
      (2/(2*srad x)) • (L^2 • sqr dt + sqr (dr y)) := by
    rw [show 2*srad x = ftn*srad y by rw [r]; ring]
    simp [Jhead, sqr]
  rw [head]
  change Price 0 (_ • ((kZ x ^ 2)⁻¹ •
    ((cabinMat Q)ᵀ * field (L - 1) (-a) x * cabinMat Q) - _))
  have c := cabin_space h (half_pos f) g.1 g.2
  change (cabinMat Q)ᵀ *ᵥ dr x = _ at c
  rw [inner_field _ _ _ s, kz_eq, ← z_eq]
  simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, pull_sqr,
    c, cabin_time, sqr_scale]
  rw [difference _ k.ne' z]
  have r0 : Price 0 ((srad x)^2) := by
    apply Price.one.of_abs_le
    rw [abs_one, abs_of_nonneg (sq_nonneg _)]
    nlinarith only [s, k]
  have b : Low 0 (2*(1+(srad x)^2)^2) := by
    refine low_two.of_abs_le ?_
    rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]
    have i : 1 ≤ (1+(srad x)^2)^2 := one_le_pow₀ (le_add_of_nonneg_right (sq_nonneg _))
    linarith only [i]
  apply Price.add
  · simpa using (Price.one.div low_two).neg.smul ((hp.pow 2).smul (price_sqr price_dt))
  · simpa using (((Price.ofNat 3).add r0).neg.div b).smul (price_sqr (price_dr y))

/-! ### Jacobi and FG through the wall -/

variable [FG.Theory] [WAction.Theory]

local notation "base" => ADS.Collar.shift

section
open WAction
variable {d : K} (hd : 1 + d ≠ 0) (a : KV 3)
include hd

lemma exactN (r : 0 < srad x) (p : Price 0 (srad x)) :
    WAction.dN z (base d a) (field d a) x = 0 := by
  by_cases h : z x = 0
  · have w : wjet z (field d a) x = 0 := by
      ext <;> simp [wjet, Raw.weight, jet, h, wall h]
    rw [WAction.dN, dT, w, (Raw.dT_linear ..).map_zero]
  rw [(WAction.Theory.interior (by simp) (nice_z _) (metric_shift hd a x) h).phys_dN
    (reg d a r p).nice]
  have e : linRicci (WAction.phys z (base d a)) (WAction.phys z (field d a)) x =
      (-3:K) • WAction.phys z (field d a) x := tilted hd a r p h
  rw [e, neg_smul, neg_add_cancel, smul_zero]

omit hd in
lemma around {c} (r : 0 ≤ c) (l : c < srad x) (p : Price 0 (srad x)) :
    ∀ᶠ y in hood x, c < srad y ∧ Price 0 (srad y) := by
  obtain ⟨e,he⟩ := exists_low (r.trans_lt l).ne'
  have h : nice srad x := nice_zoom.mpr ⟨_, hol_srad he⟩
  filter_upwards [(h.sub (nice_const _)).eventually_pos (sub_pos.mpr l),
    ((nice_const (srad x + 1)).sub h).eventually_pos (by simp)] with y h1 h2
  refine ⟨sub_pos.mp h1, (p.add .one).of_abs_le ?_⟩
  rw [abs_of_nonneg (srad_nonneg y)]
  exact (sub_pos.mp h2).le.trans (le_abs_self _)

lemma exactRes (ν θ) (hx : x ∈ fieldSet 0) :
    linRes ν (fun _ => base d a) (fun _ => field d a) θ x = 0 := by
  change FG.stripM 4 (WAction.dS z (vol _) (base d a) (field d a)) x = 0
  refine FG.stripM_factor (niceM.const 0) ?_
  obtain ⟨r,p⟩ := priced hx
  filter_upwards [around le_rfl r p] with y hy
  rw [WAction.dS, convert_dT _ _ _ (by simp) (metric_shift hd a y).isMetric
    (symm d a y) (N_shift hd a y), exactN hd a hy.1 hy.2, Raw.convertOut_zero, smul_zero]

omit hd in
lemma at_rim {w : KV 3} (h : w ⬝ᵥ w = 1) (t : K) :
    1/2 < srad (put t w) ∧ Price 0 (srad (put t w)) := by
  rw [radius_eq, tail_put, krad_eq_one.mpr h]
  exact ⟨by norm_num, Price.one⟩

lemma clean (t) {w : KV 3} (hw : w ⬝ᵥ w = 1) :
    FG.CleanVar (base d a) (field d a) t w := by
  have hs {t w} (h : w ⬝ᵥ w = 1) : IsSymmAt (field d a) (put t w) :=
    reg _ _ (lt_trans (by norm_num) (at_rim h _).1) (at_rim h _).2
  have s := hs (t := t) hw
  have m := FG.MetricSide.of_metric (metric_shift hd a (put t w))
  have r : FG.Here t w (FG.Radial3 (base d a)) :=
    .of_forall fun _ _ h => FG.radial3_side h (metric_shift hd a _).nice
      (Eventually.of_forall (radial_shift d a))
  have c := (FG.order_N hw m r).mp (by
    rw [show WAction.N z (base d a) = 0 from funext (N_shift hd a)]
    exact fun _ _ => FG.Order.zero ..)
  have v : FG.Here t w (FG.RadialVar3 (field d a)) := by
    refine .of_forall fun t w h => FG.radialVar3_side h (hs h).nice (FG.side_le ?_)
    exact (around (by norm_num) (at_rim h t).1 (at_rim h t).2).mono
      fun _ k => radial k.1 d a
  refine FG.Here.self ((FG.order_dN hw m r c (.of_sym ⟨s.nice,s.2⟩) v).mp ?_) hw
  refine FG.OrderM.of_factor (niceM.const 0) ?_
  filter_upwards [around le_rfl (lt_trans (by norm_num) (at_rim hw t).1) (at_rim hw t).2]
    with y hy
  rw [exactN hd a hy.1 hy.2, smul_zero]

end

lemma silent (σ L a) : Lab.dDrive σ (sample L a) = 0 := by
  funext θ x
  simp [dDrive, sample, inert, coef, FG.coef_zero, FG.wall, FG.gamma,
    FG.pack, FG.pt_zero, wall (FG.z_put x.2.2)]

lemma steady (σ d a) :
    Lab.dmom σ (fun _ => base d a) (fun _ => field d a) = 0 := by
  funext θ x
  unfold Lab.dmom oddW
  refine (congrArg ((2 : K)⁻¹ • ·) (sub_eq_zero.mpr ?_)).trans (smul_zero _)
  rfl

lemma in_rim {s : Strip} {k} (ok : s.OK k) (h : s.Collar x) : 1/2 < srad x := by
  have z0 := ok.fringe_depth (x := x) (by rw [h.fringe_eq_one]; exact one_ne_zero)
  rw [kz_eq, ← z_eq, Z, A] at z0
  have l : Low 0 (1/2 : K) := by
    simpa using ExactPrice.one.low.div (show Price 0 (2:K) from Price.ofNat 2) (by norm_num)
  have i := le_abs_self _ |>.trans_lt ((z0.high (by unfold Jj; positivity)).abs_lt l)
  rw [abs_of_pos (by positivity), sub_lt_iff_lt_add, div_lt_iff₀ (by positivity)] at i
  nlinarith only [srad_nonneg x, i]

theorem family_spec {L : X → K} {a : X → KV 3}
    (h : S.Strike j) (p : S.Item 1 (fun u => L u - 1)) (q : S.Item 1 a) :
    Static S j L a (fun u => sample (L u) (a u)) := by
  have l (u) (hu : u ∈ S.F.dom) := ExactPrice.one.add ((p.item.price u hu).high zero_lt_one)
  have d (u) (hu : u ∈ S.F.dom) := (l u hu).low.ne_zero
  refine ⟨⟨lyric h.toValid p q, fun u hu θ x _ hc =>
    radial (in_rim (h.family.plan u hu).strip hc) .., ?_, ?_, ?_⟩,
    (fun _ _ => silent ..), fun u hu _ t v => clean (d u hu) _ t v.2,
    (fun _ _ => steady ..), fun u hu _ x hx => exactRes (d u hu) _ _ _ hx, ?_⟩
  · intro u hu; funext θ x; exact (clean (d u hu) _ x.1 x.2.2).one
  · intro u _; rw [silent]; simp [ATFW, Matrix.IsSymm]
  · intro u _; rw [silent]; simp [OddW]
  · intro u hu
    exact expansion (by simpa using (l u hu).price) (a u) (h.range u hu).axes.1

lemma sample_spec : Kott sample := by
  refine ⟨family_spec, fun hw p q θ x hx => angle hw p q θ hx, ?_⟩
  intro θ θ' t M h x _
  simp only [sample, sub_self, neg_zero]
  exact (spherical h (by rw [← put_eq, tail_put]; rfl)).symm

omit [KCartDiff] in
theorem kottTheory [KmanTheory] : KottTheory where
  spec := Classical.epsilon_spec (p := Kott) ⟨sample, sample_spec⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Screen.Outer.Sphere.kottTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Outer.Sphere
