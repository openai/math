module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveLongitude
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyKmanBridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.WaveCircle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonPatchZAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyPeterKDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Dens.Edge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Tone.Cyl
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDisc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKPolar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Stress on the sphere: setup in cylinder coordinates

For ADS `hcell`, stress row of the cells construction. Here we prepare
the coordinates: longitude and rescaled height, so the clumps are away
from the poles. In particular we express the Casimir in these coordinates.
For distance stretching towards the poles all factors are explicit;
on clumps the cylinder is almost flat to the orders we will need.

See ADS for the two stresses and for the
leading horizontal asymmetry test. Besides coordinates (`north_tide` is
the Laplacian identity) we prove slice energy lemmas, introduce the test
data `Test` and `Copy`, and show how the asymmetry estimate reduces to
a Lipschitz-profile thin-screen estimate at each height
(`Copy.compare_trace`; this height estimate is the part that still needs
singular integral analysis). All price gains and losses are explicit.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Cylinder

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped ZPatch KArith

section
open Ultra ZoomCalc Set
open scoped ZFast

variable [Zoom] {ell y φ : K} {f : KS2 → K}

def loc (ell y φ : K) : KS2 := KS2.longitude φ (ell*y)

/-- Circle radius. -/
def rim (ell y : K) : K := K.sqrt (1-(ell*y)^2)

/-- Height domain away from poles. -/
def aisle (ell : K) : Set K := { y | |ell*y| < 1 }

/-- Vertical compression. -/
def rate (ell y : K) := ell / rim ell y ^ 2

/-- Trace on horizontal circles. -/
def slice (f : KS2 → K) (ell y φ : K) := f (loc ell y φ)

/-- The vertical derivative in conformal coordinates. -/
def tide (f : KS2 → K) (x : KS2) := KS2.grad f x 2

/-! ## Radii -/

lemma rim_inner (hy : y ∈ aisle ell) : 0 < 1-(ell*y)^2 :=
  sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).mpr hy)

lemma rim_pos (hy : y ∈ aisle ell) : 0 < rim ell y := K.sqrt_pos.mpr (rim_inner hy)

lemma rim_sq (hy : y ∈ aisle ell) : rim ell y ^ 2 = 1-(ell*y)^2 :=
  K.sq_sqrt (rim_inner hy).le

lemma rate_mul (hy : y ∈ aisle ell) : rate ell y * rim ell y ^ 2 = ell :=
  div_mul_cancel₀ _ (pow_ne_zero _ (rim_pos hy).ne')

lemma rate_pos (h : 0 < ell) (hy : y ∈ aisle ell) : 0 < rate ell y :=
  div_pos h (pow_pos (rim_pos hy) _)

lemma aisle_mem (hy : y ∈ aisle ell) : aisle ell ∈ nhdsZ y := by
  have h := sub_pos.mpr (show |ell*y| < 1 from hy)
  obtain ⟨p, hp⟩ := exists_low h.ne'
  obtain ⟨q, hq⟩ := exists_price ell
  filter_upwards [eventually_high_nhdsZ (p-q)] with z hz
  have h' : High p (ell*z - ell*y) := by
    rw [← mul_sub, mul_comm]
    exact sub_add_cancel p q ▸ hz.mul_price hq
  have h'' := h'.abs_lt hp
  rw [abs_of_pos h] at h''
  have g := abs_add_le (ell*z - ell*y) (ell*y)
  rw [sub_add_cancel] at g
  exact g.trans_lt (by karith [h''])

/-! ## Location -/

lemma x_loc (hy : y ∈ aisle ell) (φ : K) :
    (loc ell y φ).1 0 = rim ell y * K.cos φ := by
  rw [loc, KS2.longitude_val _ _ (le_of_lt hy)]; rfl

lemma y_loc (hy : y ∈ aisle ell) (φ : K) :
    (loc ell y φ).1 1 = rim ell y * K.sin φ := by
  rw [loc, KS2.longitude_val _ _ (le_of_lt hy)]; rfl

lemma z_loc (hy : y ∈ aisle ell) (φ : K) :
    (loc ell y φ).1 2 = ell*y := KS2.longitude_z _ (le_of_lt hy)

private lemma clamp (z : K) :
    min 1 (max (-1) z) = (|z+1|-|z-1|)/2 := by
  rcases le_total z (-1) with h|h
  · rw [max_eq_left h, min_eq_right (by karith), abs_of_nonpos (by karith [h]),
      abs_of_nonpos (by karith [h])]
    karith
  rw [max_eq_right h, abs_of_nonneg (by karith [h])]
  rcases le_total z 1 with k|k
  · rw [min_eq_right k, abs_of_nonpos (by karith [k])]; karith
  · rw [min_eq_left k, abs_of_nonneg (by karith [k])]; karith

section
variable [GenericTheory] [ElemTheory]

lemma patch_rim (ell : K) : PatchZ (rim ell) (aisle ell) := by
  unfold rim
  zpatch
  exact fun _ hy => (rim_inner hy).ne'

variable [ArcTheory]
lemma patch_rate (ell : K) : PatchZ (rate ell) (aisle ell) := by
  zpatch [patch_rim ell] unfolding [rate]
  exact fun _ hy => pow_ne_zero _ (rim_pos hy).ne'

lemma patch_loc (ell : K) :
    PatchZ (Function.uncurry (loc ell)) (aisle ell ×ˢ univ) := by
  apply PatchZ.ksph
  simp only [Function.uncurry, loc, KS2.longitude_val', clamp]
  zpatch
  · exact fun _ hx => (rim_inner hx.1).ne'
  · exact fun x hx => (show 0 < ell*x.1+1 by karith [(abs_lt.mp hx.1).1]).ne'
  · exact fun _ hx => (sub_neg.mpr (abs_lt.mp hx.1).2).ne
  · exact fun _ _ => two_ne_zero

lemma patch_slice (hf : PatchZ f univ) (ell : K) :
    PatchZ (Function.uncurry (slice f ell)) (aisle ell ×ˢ univ) := by
  zpatch [hf, patch_loc ell] unfolding [slice]
end
/-! ## Tangency -/

lemma tide_val (f : KS2 → K) (x : KS2) :
    tide f x = x.1 1 * kRderiv 0 f x - x.1 0 * kRderiv 1 f x := by
  change kRderiv 0 f x * x.1 1 - kRderiv 1 f x * x.1 0 = _
  karith

lemma frame₀ (x : KS2) : kRframe 0 x = arr3 0 (-x.1 2) (x.1 1) := by
  ext i; fin_cases i
  · change 0*x.1 2 - 0*x.1 1 = 0; karith
  · change 0*x.1 0 - 1*x.1 2 = -x.1 2; karith
  · change 1*x.1 1 - 0*x.1 0 = x.1 1; karith

lemma frame₁ (x : KS2) : kRframe 1 x = arr3 (x.1 2) 0 (-x.1 0) := by
  ext i; fin_cases i
  · change 1*x.1 2 - 0*x.1 1 = x.1 2; karith
  · change 0*x.1 0 - 0*x.1 2 = 0; karith
  · change 0*x.1 1 - 1*x.1 0 = -x.1 0; karith

lemma frame₂ (x : KS2) : kRframe 2 x = arr3 (-x.1 1) (x.1 0) 0 := by
  ext i; fin_cases i
  · change 0*x.1 2 - 1*x.1 1 = -x.1 1; karith
  · change 1*x.1 0 - 0*x.1 2 = x.1 0; karith
  · change 0*x.1 1 - 0*x.1 0 = 0; karith

omit [Zoom] in
private lemma triple {P : Fin 3 → Prop} (h₀ : P 0) (h₁ : P 1) (h₂ : P 2) (i) : P i := by
  fin_cases i <;> assumption

lemma frame_tangent (x : KS2) :
    x.1 0 • kRframe 0 x + x.1 1 • kRframe 1 x + x.1 2 • kRframe 2 x = 0 := by
  rw [frame₀, frame₁, frame₂]
  ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  revert i
  apply triple <;> simp only [arr3_0, arr3_1, arr3_2] <;> karith

section
variable [ArcTheory] [GenericTheory] [KmanTheory]

omit [ArcTheory] in
lemma hol_pull (hf : PatchZ f univ) (x : KS2) :
    HolAt (fun a => f (KSph.toSph a)) x.1 :=
  let ⟨_, h⟩ := hf.hol (mem_univ x)
  h.pull_ksph_at

lemma tangent (hf : PatchZ f univ) (x : KS2) :
    x.1 0 * kRderiv 0 f x + x.1 1 * kRderiv 1 f x + x.1 2 * kRderiv 2 f x = 0 := by
  have h := hol_pull hf x
  have e := congrArg (difZ (fun a => f (KSph.toSph a)) x.1) (frame_tangent x)
  simp only [h.difZ_dir_add, h.difZ_dir_smul, difZ_dir_zero] at e
  exact e

lemma patch_rotate (hf : PatchZ f univ) (i : Fin 3) :
    PatchZ (kRderiv i f) univ := by
  zpatch [hf]

lemma patch_tide (hf : PatchZ f univ) : PatchZ (tide f) univ := by
  unfold tide KS2.grad
  change PatchZ (fun x => kRderiv 0 f x * x.1 1 - kRderiv 1 f x * x.1 0) _
  zpatch [hf]

/-! ## Longitude derivatives -/

lemma has_pull (hf : PatchZ f univ) {c : K → KS2} {t : K} {v}
    (hc : HasDifZ (fun s => (c s).1) t 1 v) :
    HasDifZ (fun s => f (c s)) t 1 (difZ (fun a => f (KSph.toSph a)) (c t).1 v) := by
  simpa only [KSph.toSph_val_self] using hc.comp (hol_pull hf _)

end

section
variable [ElemTheory]

lemma has_sin (φ : K) : HasDifZ K.sin φ 1 (K.cos φ) :=
  by simpa only [mul_one] using hasDifZ_sin φ 1
lemma has_cos (φ : K) : HasDifZ K.cos φ 1 (-K.sin φ) :=
  by simpa only [mul_one] using hasDifZ_cos φ 1

lemma has_loc_east (hy : y ∈ aisle ell) (φ : K) :
    HasDifZ (fun t => (loc ell y t).1) φ 1 (kRframe 2 (loc ell y φ)) := by
  rw [frame₂]
  refine hasDifZ_pi_iff.mpr ?_
  apply triple
  · simp only [arr3_0, x_loc hy, y_loc hy]
    exact ((HasDifZ.const (rim ell y)).mul (has_cos φ)).congr_value (by karith)
  · simp only [arr3_1, x_loc hy, y_loc hy]
    exact ((HasDifZ.const (rim ell y)).mul (has_sin φ)).congr_value (by karith)
  · simp only [arr3_2, z_loc hy]
    exact HasDifZ.const _

omit [ElemTheory] in
lemma has_height (ell y : K) : HasDifZ (fun z => ell*z) y 1 ell :=
  ((HasDifZ.const ell (x := y) (v := 1)).mul .id).congr_value (by karith)

lemma has_rim (hy : y ∈ aisle ell) :
    HasDifZ (rim ell) y 1 (-rate ell y * (ell*y) * rim ell y) := by
  have g := ((HasDifZ.const 1).sub ((has_height ell y).pow 2)).sqrt (rim_inner hy)
  refine g.congr_value ?_
  rw [← rim, div_eq_iff (mul_ne_zero two_ne_zero (rim_pos hy).ne')]
  norm_num
  karith [rate_mul hy * (2*(ell*y))]

omit [ElemTheory] in
lemma xy_loc (hy : y ∈ aisle ell) (φ : K) :
    (loc ell y φ).1 0 ^ 2 + (loc ell y φ).1 1 ^ 2 = rim ell y ^ 2 := by
  rw [x_loc hy, y_loc hy]
  karith [K.sin_sq_add_cos_sq φ * (rim ell y ^ 2)]

lemma has_loc_north (hy : y ∈ aisle ell) (φ : K) :
    let x := loc ell y φ
    HasDifZ (fun t => (loc ell t φ).1) y 1
      (rate ell y • (x.1 1 • kRframe 0 x - x.1 0 • kRframe 1 x)) := by
  dsimp only
  rw [frame₀, frame₁]
  refine hasDifZ_pi_iff.mpr ?_
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  apply triple
  · rw [arr3_0, arr3_0, z_loc hy, x_loc hy]
    exact (((has_rim hy).mul (.const (K.cos φ))).congr
      (Filter.eventuallyEq_of_mem (aisle_mem hy) fun _ ht => (x_loc ht _).symm)).congr_value
      (by karith)
  · rw [arr3_1, arr3_1, z_loc hy, y_loc hy]
    exact (((has_rim hy).mul (.const (K.sin φ))).congr
      (Filter.eventuallyEq_of_mem (aisle_mem hy) fun _ ht => (y_loc ht _).symm)).congr_value
      (by karith)
  · rw [arr3_2, arr3_2]
    exact ((has_height ell y).congr
      (Filter.eventuallyEq_of_mem (aisle_mem hy) fun _ ht => (z_loc ht _).symm)).congr_value
      (by karith [xy_loc hy φ * (rate ell y), rate_mul hy])

variable [ArcTheory] [GenericTheory] [KmanTheory]

lemma east (hf : PatchZ f univ) (hy : y ∈ aisle ell) (φ : K) :
    HasDifZ (slice f ell y) φ 1 (slice (kRderiv 2 f) ell y φ) :=
  has_pull hf (has_loc_east hy φ)

lemma north (hf : PatchZ f univ) (hy : y ∈ aisle ell) (φ : K) :
    HasDifZ (fun z => slice f ell z φ) y 1 (rate ell y * slice (tide f) ell y φ) := by
  have h := hol_pull hf (loc ell y φ)
  apply (has_pull hf (has_loc_north hy φ)).congr_value
  simp only [h.difZ_dir_smul, h.difZ_dir_sub, slice, tide_val]
  rfl

/-! ## Sphere Laplacian in the conformal vertical coordinate -/

private lemma tangent_east (hf : PatchZ f univ) (hy : y ∈ aisle ell) (φ : K) :
    let x := loc ell y φ
    x.1 0 * kRderiv 2 (kRderiv 0 f) x + x.1 1 * kRderiv 2 (kRderiv 1 f) x +
      x.1 2 * kRderiv 2 (kRderiv 2 f) x = tide f x := by
  have h := has_loc_east hy φ
  have w (i) := (h.apply i).mul (east (patch_rotate hf i) hy φ)
  have t := ((w 0).add (w 1)).add (w 2)
  simp only [slice, tangent hf, frame₂, arr3_0, arr3_1, arr3_2] at t
  dsimp only
  rw [tide_val]
  karith [t.uniq (.const _)]

private lemma lap_split (hf : PatchZ f univ) (hy : y ∈ aisle ell) (φ : K) :
    let x := loc ell y φ
    x.1 1 * tide (kRderiv 0 f) x - x.1 0 * tide (kRderiv 1 f) x - x.1 2 * tide f x =
      rim ell y ^ 2 * KS2.lap f x - kRderiv 2 (kRderiv 2 f) x := by
  intro x
  have tx : x.1 0 ^ 2 + x.1 1 ^ 2 = rim ell y ^ 2 := xy_loc hy φ
  have tz : x.1 2 ^ 2 + rim ell y ^ 2 = 1 := by
    dsimp only [x]
    rw [z_loc hy, rim_sq hy]
    karith
  rw [tide_val (kRderiv 0 f), tide_val (kRderiv 1 f),
    KS2.lap, Fin.sum_univ_three, Pi.add_apply, Pi.add_apply]
  have t (i) := tangent (patch_rotate hf i) x
  have e := tangent_east hf hy φ
  dsimp only at e
  karith [tx * (kRderiv 0 (kRderiv 0 f) x + kRderiv 1 (kRderiv 1 f) x),
    tz * (kRderiv 2 (kRderiv 2 f) x), t 0 * (x.1 0), t 1 * (x.1 1), e * (x.1 2)]

/-- The sphere equation expressed on circles: conformal vertical Hessian
plus horizontal Hessian equals squared radius times the Laplacian.
Here we differentiate the conformal vertical derivative (`tide`) with
respect to the actual vertical coordinate, so there is a factor of `rate`. -/
lemma north_tide (hf : PatchZ f univ) (hy : y ∈ aisle ell) (φ : K) :
    HasDifZ (fun z => slice (tide f) ell z φ) y 1
      (ell * slice (KS2.lap f) ell y φ - rate ell y * slice (kRderiv 2 (kRderiv 2 f)) ell y φ) := by
  have h := has_loc_north hy φ
  simp only [slice, tide_val]
  apply (((h.apply 1).mul (north (patch_rotate hf 0) hy φ)).sub
    ((h.apply 0).mul (north (patch_rotate hf 1) hy φ))).congr_value
  have e := lap_split hf hy φ
  simp only [tide_val f] at e
  simp only [slice, frame₀, frame₁, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, arr3_0, arr3_1]
  karith [e * (rate ell y), rate_mul hy * (KS2.lap f (loc ell y φ))]

end

/-! ## Rotation derivatives in stress -/

lemma difZ₁ (f : K × K → K) (x y : K) :
    difZ f (x, y) (1, 0) = difZ (fun a => f (a, y)) x 1 :=
  difZ_congr_line (.of_forall fun t => by
    change f (x+t • 1, y+t • 0) = _
    rw [smul_zero, add_zero])

lemma difZ₂ (f : K × K → K) (x y : K) :
    difZ f (x, y) (0, 1) = difZ (fun b => f (x, b)) y 1 :=
  difZ_congr_line (.of_forall fun t => by
    change f (x+t • 0, y+t • 1) = _
    rw [smul_zero, add_zero])

section
variable [ArcTheory]

lemma mixed (f : K → K → K) (x y : K) (h : HolAt (Function.uncurry f) (x, y)) :
    difZ (fun a => difZ (f a) y 1) x 1 =
      difZ (fun b => difZ (fun a => f a b) x 1) y 1 := by
  have e := h.difZ_comm (1, 0) (0, 1)
  simp only [difZ₁, difZ₂] at e
  exact e

variable [GenericTheory] [KmanTheory]

lemma side (hf : PatchZ f univ) (hy : y ∈ aisle ell) (φ : K) :
    rim ell y * slice (kRderiv 0 f) ell y φ =
      K.sin φ * slice (tide f) ell y φ - ell*y*K.cos φ * slice (kRderiv 2 f) ell y φ := by
  simp only [slice, tide_val, x_loc hy, y_loc hy]
  have t := tangent hf (loc ell y φ)
  rw [x_loc hy, y_loc hy, z_loc hy] at t
  karith [t * (K.cos φ),
    K.sin_sq_add_cos_sq φ * (rim ell y * kRderiv 0 f (loc ell y φ))]

variable [ElemTheory]

lemma north_east (hf : PatchZ f univ) (hy : y ∈ aisle ell) (φ : K) :
    HasDifZ (fun z => slice (kRderiv 2 f) ell z φ) y 1
      (rate ell y * slice (kRderiv 2 (tide f)) ell y φ) := by
  have e := mixed (slice f ell) y φ ((patch_slice hf ell).holAt ⟨hy, trivial⟩)
  simp only [(north hf hy _).difZ] at e
  let h := north (patch_rotate hf 2) hy φ
  have n : HasDifZ (fun z => difZ (slice f ell z) φ 1) y 1 _ :=
    h.congr (Filter.eventuallyEq_of_mem (aisle_mem hy) fun _ hz => (east hf hz φ).difZ.symm)
  refine h.congr_value (n.difZ.symm.trans (e.trans ?_))
  simpa only [zero_mul, zero_add] using
    ((HasDifZ.const (rate ell y)).mul (east (patch_tide hf) hy φ)).difZ

/-- Stress against a sideways rotation. The vertical derivative equals
a pure source plus a divergence term. The latter is written with just first
derivatives of `f` inside an azimuthal derivative (so integration by parts
keeps our later estimates down to first derivatives as well). -/
lemma side_stress (hf : PatchZ f univ) (hy : y ∈ aisle ell) (φ : K) :
    rim ell y * difZ (fun z => slice (kRderiv 0 f) ell z φ) y 1 =
      K.sin φ * (ell * slice (KS2.lap f) ell y φ) -
        rate ell y * difZ (fun t => K.sin t * slice (kRderiv 2 f) ell y t +
          ell*y*K.cos t * slice (tide f) ell y t) φ 1 := by
  have s := north (patch_rotate hf 0) hy φ
  have m := ((has_sin φ).mul (east (patch_rotate hf 2) hy φ)).add
    (((HasDifZ.const (ell*y)).mul (has_cos φ)).mul (east (patch_tide hf) hy φ))
  have r := ((HasDifZ.const (K.sin φ)).mul (north_tide hf hy φ)).sub
    (((has_height ell y).mul (.const (K.cos φ))).mul (north_east hf hy φ))
  have e := ((has_rim hy).mul s).uniq (r.congr (Filter.eventuallyEq_of_mem
    (aisle_mem hy) fun _ hz => (side hf hz φ).symm))
  rw [s.difZ, m.difZ]
  have rate_h := rate_mul hy
  rw [rim_sq hy] at rate_h
  karith [e, side hf hy φ * (ell*y*rate ell y), rate_h * (K.cos φ * slice (kRderiv 2 f) ell y φ)]

/-! ## Pairing a current -/

omit [ArcTheory] [GenericTheory] [KmanTheory] [ElemTheory] in
lemma grad_tangent (f : KS2 → K) (x : KS2) :
    x.1 ⬝ᵥ KS2.grad f x = 0 := by
  rw [dotProduct, Fin.sum_univ_three]
  change x.1 0 * (kRderiv 1 f x * x.1 2 - kRderiv 2 f x * x.1 1) +
    x.1 1 * (kRderiv 2 f x * x.1 0 - kRderiv 0 f x * x.1 2) +
    x.1 2 * (kRderiv 0 f x * x.1 1 - kRderiv 1 f x * x.1 0) = 0
  karith

omit [ElemTheory] in
lemma grad_spin (hf : PatchZ f univ) (x : KS2) :
    x.1 0 * KS2.grad f x 1 - x.1 1 * KS2.grad f x 0 = kRderiv 2 f x := by
  have t : x.1 ⬝ᵥ x.1 = 1 := x.2
  rw [dotProduct, Fin.sum_univ_three] at t
  change x.1 0 * (kRderiv 2 f x * x.1 0 - kRderiv 0 f x * x.1 2) -
    x.1 1 * (kRderiv 1 f x * x.1 2 - kRderiv 2 f x * x.1 1) = _
  karith [tangent hf x * (x.1 2), t * (kRderiv 2 f x)]

omit [ArcTheory] [GenericTheory] [KmanTheory] [ElemTheory] in
lemma spin_pair (hy : y ∈ aisle ell) (φ : K) {u v : Fin 3 → K}
    (hu : (loc ell y φ).1 ⬝ᵥ u = 0) (hv : (loc ell y φ).1 ⬝ᵥ v = 0) :
    let x := loc ell y φ
    rim ell y ^ 2 * (u ⬝ᵥ v) =
      (x.1 0 * u 1 - x.1 1 * u 0) * (x.1 0 * v 1 - x.1 1 * v 0) + u 2 * v 2 := by
  intro x
  have t : rim ell y ^ 2 + x.1 2 ^ 2 = 1 := by
    rw [rim_sq hy, show x.1 2 = _ from z_loc hy φ]; karith
  rw [dotProduct, Fin.sum_univ_three] at hu hv ⊢
  karith [hu * (x.1 0 * v 0 + x.1 1 * v 1), hv * (x.1 2 * u 2),
    xy_loc hy φ * (u 0 * v 0 + u 1 * v 1), t * (u 2 * v 2)]

lemma density (hf : PatchZ f univ) (hy : y ∈ aisle ell) {j : Fin 3 → K}
    (hj : (loc ell y φ).1 ⬝ᵥ j = 0) :
    ell/2 * (j ⬝ᵥ KS2.grad f (loc ell y φ)) =
      (ell/2 * (arr3 (-K.sin φ) (K.cos φ) 0 ⬝ᵥ j) / rim ell y) * difZ (slice f ell y) φ 1 +
       j 2 / 2 * difZ (fun z => slice f ell z φ) y 1 := by
  rw [(east hf hy φ).difZ, (north hf hy φ).difZ]
  have g := spin_pair hy φ hj (grad_tangent f _)
  dsimp only at g
  rw [grad_spin hf, x_loc hy, y_loc hy] at g
  have e (u : K) : ell/2 * u / rim ell y = rate ell y * rim ell y * u / 2 := by
    rw [div_eq_iff (rim_pos hy).ne']
    karith [rate_mul hy * u]
  conv_rhs => rw [e, dotProduct, Fin.sum_univ_three, arr3_0, arr3_1, arr3_2]
  simp only [slice, tide]
  karith [g * (rate ell y), rate_mul hy * (j ⬝ᵥ KS2.grad f (loc ell y φ))]

end

/-! ## Poles

The extension to closed heights need not be smooth in height, but is
still smoothly parametrized as circle orbit from any point over that
height. This will give continuity (liftability) at the poles.
-/

def orbit (x : KS2) (φ : K) : KS2 := KS2.rotate (KS3.az φ) x

lemma orbit_val (x : KS2) (φ : K) :
    (orbit x φ).1 = arr3 (K.cos φ * x.1 0 - K.sin φ * x.1 1)
      (K.sin φ * x.1 0 + K.cos φ * x.1 1) (x.1 2) :=
  KS3.az_mulVec φ x.1

lemma patch_orbit [GenericTheory] [ArcTheory] [KmanTheory] [ElemTheory] :
    PatchZ (Function.uncurry orbit) univ := by
  apply PatchZ.ksph
  simp only [Function.uncurry, orbit_val]
  zpatch

lemma orbit_periodic (x : KS2) : PeriodicAngle (orbit x) := by
  intro φ k hk
  apply Subtype.ext
  rw [orbit_val, orbit_val, PeriodicAngle.sin φ hk, PeriodicAngle.cos φ hk]

lemma loc_periodic (ell y : K) : PeriodicAngle (loc ell y) := by
  intro φ k hk
  rw [mul_comm _ k]
  exact KS2.longitude_int _ _ hk

lemma slice_periodic (f : KS2 → K) (ell y : K) : PeriodicAngle (slice f ell y) :=
  (loc_periodic ell y).post f

lemma orbit_loc (ell y φ : K) : orbit (loc ell y 0) φ = loc ell y φ := by
  apply Subtype.ext
  rw [orbit_val]
  simp only [loc, KS2.longitude_val', arr3_0, arr3_1, arr3_2, K.cos_zero, K.sin_zero,
    mul_one, mul_zero, sub_zero, add_zero]
  rw [mul_comm (K.cos φ), mul_comm (K.sin φ)]

lemma lifts_loc (ell : K) : Lifts (Function.uncurry (loc ell)) :=
  ⟨fun p => S2.longitude p.2 (rep ell * p.1),
    fun _ _ _ hp => hp.2.longitude ((Reads.rep ell).mul hp.1)⟩

lemma pole_val (hy : (ell*y)^2 = 1) (φ : K) :
    (loc ell y φ).1 = arr3 0 0 (ell*y) := by
  rw [loc, KS2.longitude_val _ _ ((sq_le_one_iff_abs_le_one _).mp hy.le),
    hy, sub_self, K.sqrt_zero, zero_mul, zero_mul]

lemma pole_tide (f : KS2 → K) (hy : (ell*y)^2 = 1) :
    slice (tide f) ell y = fun _ => 0 := by
  funext φ
  rw [slice, tide_val, pole_val hy, arr3_1, arr3_0, zero_mul, zero_mul, sub_self]

lemma pole_slice (f : KS2 → K) (hy : (ell*y)^2 = 1) :
    slice f ell y = fun _ => f (loc ell y 0) := by
  funext φ
  exact congrArg f (Subtype.ext ((pole_val hy φ).trans (pole_val hy 0).symm))

/-! ## Integration -/

section
variable [IntegrationTheory]

lemma restrict_height {F : K → K} {Y Z : K} (h : Y ≤ Z) (hF : Lifts F)
    (z : ∀ y, Y ≤ |y| → F y = 0) :
    integralZ (boxZ (-Z) Z) F = integralZ (boxZ (-Y) Y) F := by
  have out {a b} (hab : a ≤ b) (ho : ∀ y ∈ Icc a b, Y ≤ |y|) :
      integralZ (boxZ a b) F = 0 := by
    rw [← integralZ_zero (boxZ a b)]
    apply integralZ_congr'
    rw [boxZ_set_k, uIcc_of_le hab]
    exact fun y hy => z y (ho y hy)
  rw [← boxZ_add_k (b := -Y) (hF.restrict _), out (neg_le_neg h), zero_add,
    ← boxZ_add_k (b := Y) (c := Z) (hF.restrict _), out h, add_zero]
  · exact fun y hy => hy.1.trans (le_abs_self _)
  · exact fun y hy => neg_neg Y ▸ (neg_le_neg hy.2).trans (neg_le_abs y)

lemma height_scale {F : K → K} (hF : Lifts F) (he : ell ≠ 0) :
    integralZ (boxZ (-1) 1) F = ell * ∫ᶻ y in -ell⁻¹..ell⁻¹, F (ell*y) := by
  have cd : Nat.card (Cart.Index K) = 1 := by
    change Nat.card Unit = 1
    simp
  simpa only [smul_eq_mul, cd, pow_one, mul_neg, mul_inv_cancel₀ he] using
    (boxZ_scale (a := -ell⁻¹) (b := ell⁻¹) (c := ell) (hF.restrict _)).symm

variable [GenericTheory]

lemma lifts_mean (hf : Lifts f) (ell : K) :
    Lifts (fun y => integralZ circleZ (slice f ell y)) := by
  apply LiftsOn.integralZ_finite
  exact hf.comp ((lifts_loc ell).restrict _) fun _ _ => trivial

variable [KBridgeTheory]

omit [IntegrationTheory] [GenericTheory] in
lemma prob (hf : Lifts f) :
    integralZ kProb2 f = 1/2 * ∫ᶻ z in -1..1, ∫ᶻ φ, f (KS2.longitude φ z) ∂circleZ := by
  rw [kProb_integral hf, kArea2_mass, kArea2_longitude hf]
  simp only [boxZ_eq_circleZ, smul_eq_mul, integralZ_const_mul]
  have : 4 * K.pi ≠ 0 := (mul_pos (by karith) K.pi_pos).ne'
  rw [inv_mul_eq_iff_eq_mul₀ this]
  karith

lemma prob_slice (hf : Lifts f) (he : ell ≠ 0) :
    integralZ kProb2 f = ell/2 * ∫ᶻ y in -ell⁻¹..ell⁻¹, integralZ circleZ (slice f ell y) := by
  have h := lifts_mean hf 1
  unfold slice loc at h; simp only [one_mul] at h
  rw [prob hf, height_scale h he]
  unfold slice loc
  karith

lemma prob_band (hf : Lifts f) (he : 0 < ell) {Y : K} (hy : Y ∈ aisle ell)
    (hz : ∀ y φ, Y ≤ |y| → slice f ell y φ = 0) :
    integralZ kProb2 f =
      ∫ᶻ y in -Y..Y, ∫ᶻ φ, ell/2 * slice f ell y φ ∂circleZ := by
  have r : Y ≤ ell⁻¹ := by
    rw [← one_div, le_div_iff₀ he, mul_comm]
    exact (abs_lt.mp hy).2.le
  rw [prob_slice hf he.ne', restrict_height r (lifts_mean hf _)]
  · simp only [integralZ_const_mul]
  · intro y h
    rw [show slice f ell y = fun _ => 0 from funext (hz y · h), integralZ_zero]

end

lemma smooth_periodic [GenericTheory] [KmanTheory] {g : K → K}
    (h : PatchZ g univ) (per : PeriodicAngle g) : SmoothZ g univ := by
  obtain ⟨p, k⟩ := h (KModel.compactZ_Icc 0 (2*K.pi)) (subset_univ _)
  refine ⟨p, h.lifts.restrict _, fun φ _ => ?_⟩
  have hp := mul_pos zero_lt_two K.pi_pos
  obtain ⟨m, hm, h₁, h₂⟩ := IntK.exists_floor (φ/(2*K.pi))
  rw [le_div_iff₀ hp] at h₁
  rw [div_lt_iff₀ hp] at h₂
  have h' := k.hol (φ-2*K.pi*m) ⟨by karith [h₁], by karith [h₂]⟩
  intro c hc r
  have e : (fun t => g (c t - 2*K.pi*m)) = (fun t => g (c t)) :=
    funext fun _ => per.sub_period _ hm
  rw [← e]
  apply h' (hc.sub (.const _))
  intro t ht
  change High p ((c t - 2*K.pi*m)-(φ-2*K.pi*m))
  rw [sub_sub_sub_cancel_right]
  exact r ht

end

/-! ## Energy on circle slices

Elementary L² estimates with price. Our analytic estimate below will only
use the Hilbert structure through these elementary facts. We keep expressions
as integrals of products (`hear`) to allow for simple bilinear algebra.
-/

section
open Ultra ZoomCalc Set
open scoped ZFast
open Dens
variable [Zoom]

def hear (f g : K → K) := ∫ᶻ φ, f φ * g φ ∂circleZ

structure Plays (p : ℝ) (f : K → K) : Prop where
  lifts : Lifts f
  cost : Price p (span f)

lemma hear_comm (f g : K → K) : hear f g = hear g f :=
  integralZ_congr' fun _ _ => mul_comm _ _

lemma hear_add (f g h : K → K) : hear f (g+h) = hear f g + hear f h := by
  simp only [hear, Pi.add_apply, mul_add, integralZ_add]

lemma hear_sub (f g h : K → K) : hear f (g-h) = hear f g - hear f h := by
  simp only [hear, Pi.sub_apply, mul_sub, integralZ_sub]

lemma hear_smul (f : K → K) (c : K) (g : K → K) : hear f (c • g) = c * hear f g := by
  simp only [hear, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, integralZ_const_mul]

lemma add_hear (f g h : K → K) : hear (f+g) h = hear f h + hear g h := by
  rw [hear_comm, hear_add, hear_comm h f, hear_comm h g]

lemma sub_hear (f g h : K → K) : hear (f-g) h = hear f h - hear g h := by
  rw [hear_comm, hear_sub, hear_comm h f, hear_comm h g]

lemma smul_hear (c : K) (f g : K → K) : hear (c • f) g = c * hear f g := by
  rw [hear_comm, hear_smul, hear_comm g]

variable {f g : K → K} {p q : ℝ}

lemma Plays.mono (h : Plays p f) (e : q ≤ p) : Plays q f :=
  ⟨h.lifts, h.cost.mono e⟩

lemma Plays.from_hear (hf : Lifts f) (h : Price (p+p) (hear f f)) : Plays p f :=
  ⟨hf, by simpa only [span,hear,sq,add_self_div_two] using h.sqrt⟩

variable [IntegrationTheory] [GenericTheory]

lemma Plays.hears (h : Plays p f) (k : Plays q g) : Price (p+q) (hear f g) :=
  (h.cost.mul k.cost).of_abs_le ((cs h.lifts k.lifts).trans (le_abs_self _))

lemma Plays.uniform (hf : Lifts f) (h : ∀ φ, Price p (f φ)) : Plays p f :=
  Plays.from_hear hf (price_circleZ ((hf.restrict _).mul (hf.restrict _))
    fun φ _ => (h φ).mul (h φ))

lemma Plays.const {c : K} (h : Price p c) : Plays p (fun _ => c) :=
  .uniform (.const _) fun _ => h

lemma Plays.add (h : Plays p f) (k : Plays p g) : Plays p (f+g) := by
  apply Plays.from_hear (f := f+g) (h.lifts.add k.lifts)
  rw [add_hear, hear_add, hear_add]
  exact ((h.hears h).add (h.hears k)).add ((k.hears h).add (k.hears k))

lemma Plays.sub (h : Plays p f) (k : Plays p g) : Plays p (f-g) := by
  apply Plays.from_hear (f := f-g) (h.lifts.sub k.lifts)
  rw [sub_hear, hear_sub, hear_sub]
  exact ((h.hears h).sub (h.hears k)).sub ((k.hears h).sub (k.hears k))

lemma Plays.smul {c : K} (h : Plays q f) (k : Price p c) : Plays (p+q) (c • f) := by
  apply Plays.from_hear (f := c • f) ((LiftsOn.const c).mul h.lifts)
  rw [smul_hear, hear_smul]
  exact (k.mul (k.mul (h.hears h))).mono (by ring_nf; exact le_rfl)

lemma Plays.of_abs_le (k : Plays p g) (hf : Lifts f) (h : ∀ φ, |f φ| ≤ |g φ|) : Plays p f := by
  refine ⟨hf,k.cost.of_abs_le ?_⟩
  simpa only [abs_of_nonneg (span_nonneg _)] using span_mono hf k.lifts h

lemma Plays.mask (h : Plays p f) (k : Lifts g) (a : ∀ φ, |g φ| ≤ 1) :
    Plays p (g*f) :=
  h.of_abs_le (k.mul h.lifts) fun φ => by
    rw [Pi.mul_apply, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (a _)

lemma Plays.sin (h : Plays p f) : Plays p (K.sin*f) :=
  h.mask (.sin .id) K.abs_sin_le_one

lemma Plays.cos (h : Plays p f) : Plays p (K.cos*f) :=
  h.mask (.cos .id) K.abs_cos_le_one

end

/-! ## Backward energy estimate from a pole

We use a simple scalar lemma on an energy and its derivative. Starting at
the pole the energy is zero; down to the band the forcing vanishes, so it
stays zero. In the band, take a maximum and apply the mean value theorem.
We phrase this for the derivative of an energy (`hear` with itself,
=`span` squared), so we needn't regularize the norm at zero.
-/

section
open Ultra ZoomCalc Set
open scoped ZFast
open Dens
variable [Zoom]

lemma abs_turn {e : K} (he : |e| = 1) (z : K) : |e*z| = |z| := by
  rw [abs_mul, he, one_mul]

lemma turn_turn {e : K} (he : |e| = 1) (z : K) : e*(e*z) = z := by
  rw [← mul_assoc, ← sq, ← sq_abs, he, one_pow, one_mul]

lemma end_mem {e Y : K} (he : |e| = 1) (hy : 0 ≤ Y) : |e*Y| ≤ Y := by
  rw [abs_turn he, abs_of_nonneg hy]

lemma price_in {p : ℝ} {y Y : K} (hY : Price p Y) (hy : |y| ≤ Y) : Price p y :=
  hY.of_abs_le (hy.trans (le_abs_self _))

variable [IntegrationTheory] [GenericTheory]

lemma lift_power {E : K → K → K} (h : Lifts (Function.uncurry E)) :
    Lifts (fun y => hear (E y) (E y)) := by
  apply LiftsOn.integralZ_finite
  exact (h.restrict _).mul (h.restrict _)

/-- If `E` vanishes at one pole, is non-dissipative away from the band
(towards that pole), and has dissipation rate of a given price in the band,
its norm in the band has price at least that price plus the band width price. -/
lemma from_pole {E : K → K → K} {d : K → K} {p q : ℝ} {H Y e : K}
    (hy : 0 ≤ Y) (hH : Y < H) (w : Price p Y) (he : |e| = 1)
    (h : Lifts (Function.uncurry E))
    (pole : E (e*H) = 0)
    (hd : ∀ y, |y| < H → HasDifZ (fun z => hear (E z) (E z)) y 1 (d y))
    (wing : ∀ y, |y| < H → Y ≤ e*y → 0 ≤ e * d y)
    (decay : ∀ y, |y| ≤ Y → ∃ r, Price q r ∧ -(e * d y) ≤ r * span (E y))
    (y : K) (hband : |y| ≤ Y) :
    Plays (q+p) (E y) := by
  have lift (z) : Lifts (E z) :=
    h.comp ((LiftsOn.const z).pair .id) (fun _ _ => trivial)
  let N (t) := span (E (e*t))
  let F (t) := hear (E (e*t)) (E (e*t))
  have nn (t) : 0 ≤ N t := span_nonneg _
  have sqN (t) : N t ^ 2 = F t := by simpa only [N,F,hear,sq] using span_sq (lift (e*t))

  have fH : F H = 0 := by simp [F, pole, hear]
  have f : Lifts F := (lift_power h).comp ((LiftsOn.const e).mul .id) (fun _ _ => trivial)
  have normlift : Lifts N := by simpa only [N,F,hear,span,sq] using f.sqrt
  have mvt {a b} (ha : -H ≤ a) (hb : b ≤ H) (ab : a < b) :
      ∃ x ∈ Ioo a b, F b - F a = (e * d (e*x)) * (b-a) := by
    apply mean_valueZ (f' := fun x => e * d (e*x)) ab (f.restrict _)
    intro x hx
    have h' : |e*x| < H := by
      rw [abs_turn he]
      exact abs_lt.mpr ⟨ha.trans_lt hx.1, hx.2.trans_le hb⟩
    apply ((hd _ h').dir_smul e).congr_line
    apply Filter.Eventually.of_forall
    intro t
    rw [show e*x+t • (e • (1 : K)) = e*(x+t • (1 : K)) by
      simp only [smul_eq_mul]; karith]
  have endvalue : F Y ≤ 0 := by
    obtain ⟨x, hx, g⟩ := mvt (by karith [hy, hH]) le_rfl hH
    have hh := wing (e*x) (by
      rw [abs_turn he, abs_of_pos (hy.trans_lt hx.1)]; exact hx.2) (by
      rw [turn_turn he]; exact hx.1.le)
    rw [← fH]
    exact sub_nonneg.mp (g.ge.trans' (mul_nonneg hh (sub_nonneg.mpr hH.le)))
  obtain ⟨z, hz, maxim⟩ := (KModel.compactZ_Icc (-Y) Y).exists_isMaxOn
    (nonempty_Icc.mpr (by karith [hy])) (normlift.restrict _)
  have cost : Price (q+p) (N z) := by
    rcases (nn z).eq_or_lt with hz0|hz0
    · rw [← hz0]; exact .zero
    have hzF : 0 < F z := (sqN z) ▸ pow_pos hz0 _
    have hzY : z < Y := lt_of_le_of_ne hz.2 fun e => (e ▸ endvalue).not_gt hzF
    obtain ⟨x, hx, g⟩ := mvt ((neg_le_neg hH.le).trans hz.1) hH.le hzY
    have hxY : x ∈ Icc (-Y) Y := ⟨hz.1.trans hx.1.le, hx.2.le⟩
    obtain ⟨r, cr, hr⟩ := decay (e*x) (by rw [abs_turn he]; exact abs_le.mpr hxY)
    have hm := mul_le_mul (le_abs_self r) (maxim hxY) (nn x) (abs_nonneg r)
    have h₀ := mul_le_mul_of_nonneg_right (hr.trans hm) (sub_nonneg.mpr hzY.le)
    apply (cr.abs.mul (w.sub (price_in w (abs_le.mpr hz)))).of_abs_le
    rw [abs_of_nonneg (nn z)]
    apply le_trans _ (le_abs_self _)
    apply le_of_mul_le_mul_left _ hz0
    karith [g, h₀, sqN z, endvalue]
  refine ⟨lift y, cost.of_abs_le ?_⟩
  rw [abs_of_nonneg (span_nonneg _), abs_of_nonneg (nn z)]
  have hm := maxim (abs_le.mp (show |e*y| ≤ Y by rw [abs_turn he]; exact hband))
  exact (turn_turn he y) ▸ hm

lemma has_mean {μ : MeasureZ K} [μ.Finite] {E : K → K → K} {s : Set K}
    (h : PatchZ (Function.uncurry E) (s ×ˢ μ.set)) {y} (hy : y ∈ s) :
    HasDifZ (fun z => integralZ μ (E z)) y 1
      (∫ᶻ φ, difZ (fun z => E z φ) y 1 ∂μ) := by
  have c : CompactZ ({y} ×ˢ μ.set) := (CompactZ.singleton y).prod μ.compact_set
  obtain ⟨p, r⟩ := h c (prod_mono (singleton_subset_iff.mpr hy) .rfl)
  apply hasDifZ_integralZ_finite_hol (D := kBall p y)
  · intro φ hφ
    exact (r.hol (y, φ) ⟨rfl, hφ⟩).comp (.pair .id (.const φ)) fun _ hz =>
      mem_kBall_prod.mpr ⟨hz, mem_kBall⟩
  · intro z hz
    exact r.lifts.comp ((LiftsOn.const z).pair .id) fun φ hφ =>
      ⟨(y, φ), ⟨rfl, hφ⟩, mem_kBall_prod.mpr ⟨hz, mem_kBall⟩⟩
  · exact ⟨p, .rfl⟩

end

/-! ## Patches confined to the equator -/

section
open Ultra ZoomCalc Set
open scoped ZFast

variable [Zoom]

lemma patch_confined [ArcTheory] [GenericTheory] [KmanTheory] [ElemTheory]
    {g : K → K → K} {ell : K}
    (h : PatchZ (Function.uncurry g) (aisle ell ×ˢ univ))
    (zone : ∀ y φ, g y φ ≠ 0 → High 0 (ell*y)) :
    PatchZ (Function.uncurry g) univ := by
  let s (y) := 4 * (ell * y)^2
  let c (u y) := K.smoothTransition (u-s y)
  have tends (y) : c 3 y * y ∈ aisle ell := by
    by_cases t : 3 ≤ s y
    · rw [show c 3 y = 0 from K.smoothTransition.zero_of_nonpos (sub_nonpos.mpr t), zero_mul]
      simp [aisle]
    · have lt := not_le.mp t
      unfold s at lt
      have hy : |ell*y| < 1 := (sq_lt_one_iff_abs_lt_one _).mp (by karith [lt])
      change |ell * _| < 1
      rw [mul_left_comm, abs_mul, abs_of_nonneg (show 0 ≤ c 3 y from K.smoothTransition.nonneg _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (K.smoothTransition.le_one _)).trans_lt hy
  have e : Function.uncurry g = fun x => c 2 x.1 * g (c 3 x.1 * x.1) x.2 := by
    funext ⟨y, φ⟩
    change g y φ = c 2 y * g (c 3 y * y) φ
    have pin (hne : g y φ ≠ 0) : s y < 1 := by
      have a := zone _ _ hne
      have b : High 0 ((ell*y)+(ell*y)) := a.add a
      have r := KS2.equator_abs_lt_one b
      unfold s
      karith [(sq_lt_one_iff_abs_lt_one _).mpr r]
    rcases lt_or_ge (s y) 2 with t|t
    · rw [show c 3 y = 1 from K.smoothTransition.one_of_one_le (by karith [t]), one_mul]
      by_cases hz : g y φ = 0
      · rw [hz, mul_zero]
      · rw [show c 2 y = 1 from K.smoothTransition.one_of_one_le (by karith [pin hz]), one_mul]
    · rw [show c 2 y = 0 from K.smoothTransition.zero_of_nonpos (by karith [t]), zero_mul]
      exact of_not_not fun hz => (pin hz).not_ge (by karith [t])
  rw [e]
  unfold c s
  zpatch [h]
  exact fun _ _ => ⟨tends _, trivial⟩

/-! ## Thin-screen data

We record here the hypotheses of the thin-screen estimate for stress.
`Test` contains actual data as far as needed for computing the stresses;
`Copy` will specify a half-turn symmetric model and additional profiles for
just the leading term in the asymmetry.

The band width budget is `-a` (a small loss exponent). Profiles have value
price zero or better and, for a saving in axial stress, a longitude derivative
gain `n`. Thus the estimate with `n = 0` too is substantive: no smoothness
bounds beyond Lipschitz, no costs from higher derivatives or vertical
derivatives even in the critical regime.
-/

set_option genInjectivity false
set_option genSizeOf false

structure Ink (Y : K) (n : ℝ) (f : K → K → K) : Prop where
  smooth : PatchZ (Function.uncurry f) univ
  per (y) : PeriodicAngle (f y)
  value (y φ) : Price 0 (f y φ)
  slope (y φ) : Price n (difZ (f y) φ 1)
  out (y φ) : Y ≤ |y| → f y φ = 0

structure Test where
  Y : K
  ell : K
  /-- Width exponent of the physical ring. -/
  r : ℝ
  /-- Loss exponent of rescaled band cutoff. -/
  a : ℝ
  /-- Derivative gain. -/
  n : ℝ
  a_nonneg : 0 ≤ a
  thin : a < r
  gain : 0 ≤ n
  ell_pos : 0 < ell
  cost : Price r ell
  Y_pos : 0 < Y
  width : Price (-a) Y
  /-- Density and current components in band coordinates. -/
  q : K → K → K
  u : K → K → K
  v : K → K → K
  q_ink : Ink Y n q
  u_ink : Ink Y n u
  v_ink : Ink Y n v
  /-- Potential and subtracted mean. -/
  p : KS2 → K
  μ : K
  smooth : PatchZ p univ
  mass : Price (-a) μ
  lap {y} (φ) : y ∈ aisle ell →
    ell * KS2.lap p (loc ell y φ) = 2 * q y φ - ell * μ

def HalfTurn (f : K → K → K) : Prop := ∀ y φ, f y (φ + K.pi) = f y φ

/-- A model with π-symmetry, plus asymmetry trace inputs. The center `C`
only approximates the density (with a gain sufficient when tested against
the asymmetry); the profiles `U` and `V` test against that center. -/
structure Copy (t : Test) where
  /-- Accuracy. -/
  d : ℝ
  /-- Fine gain, capped so it doesn't ask to calculate regular part terms. -/
  g : ℝ
  g_nonneg : 0 ≤ g
  g_le : g ≤ t.n
  gain_le : t.n ≤ d
  cap : d + g ≤ t.r
  q : K → K → K
  u : K → K → K
  v : K → K → K
  q_ink : Ink t.Y t.n q
  u_ink : Ink t.Y t.n u
  v_ink : Ink t.Y t.n v
  q_half : HalfTurn q
  u_half : HalfTurn u
  v_half : HalfTurn v
  low (y φ) : Price t.n (v y φ)
  dq (y φ) : Price d (t.q y φ - q y φ)
  du (y φ) : Price d (t.u y φ - u y φ)
  dv (y φ) : Price d (t.v y φ - v y φ)
  C : K → K
  U : K → K → K
  V : K → K → K
  lift_C : Lifts C
  lift_U : Lifts (Function.uncurry U)
  lift_V : Lifts (Function.uncurry V)
  out_U (y φ) : t.Y ≤ |y| → U y φ = 0
  out_V (y φ) : t.Y ≤ |y| → V y φ = 0
  symmetry (y) : C (-y) = C y
  centered (y φ) : Price g (q y φ - C y)
  trace_U (y φ) : Price (d+g) (t.u y φ - u y φ - U y φ)
  trace_V (y φ) : Price (d+g) (t.v y φ - v y φ - V y φ)

/-! ## Vertical primitives -/

/-- Column between two heights. -/
def col (f : K → K → K) (l h φ : K) := ∫ᶻ y in l..h, f y φ

/-- Longitudinal marginal. -/
def stack (Y : K) (f : K → K → K) := col f (-Y) Y

/-- Signed vertical convolution. -/
def crosscut (Y : K) (f : K → K → K) (y : K) :=
  col f (-Y) y - col f y Y

/-- Vertical sum without specifying a cutoff. -/
def stack' (f : K → K → K) (φ : K) := ∫ᶻ y, f y φ

variable {Y : K} {p q : ℝ} {f : K → K → K}

lemma per_col (h : ∀ y, PeriodicAngle (f y)) (l r : K) : PeriodicAngle (col f l r) :=
  fun _ _ hm => integralZ_congr' fun y _ => h y _ hm

lemma per_crosscut (h : ∀ y, PeriodicAngle (f y)) (Y y : K) :
    PeriodicAngle (crosscut Y f y) :=
  (per_col h _ _).sub (per_col h _ _)

lemma half_crosscut (h : HalfTurn f) (Y : K) : HalfTurn (crosscut Y f) := by
  intro y φ
  simp only [crosscut, Pi.sub_apply, col, h _ _]

lemma lifts_profile (h : Lifts (Function.uncurry f)) (φ : K) :
    Lifts (fun y => f y φ) :=
  h.comp (LiftsOn.id.pair (.const φ)) fun _ _ => trivial

variable [IntegrationTheory]

lemma volume_eq (hy : 0 ≤ Y) {g : K → K} (h : Lifts g)
    (out : ∀ y, Y ≤ |y| → g y = 0) :
    integralZ volumeZ g = integralZ (boxZ (-Y) Y) g := by
  have a : -Y ≤ Y := by karith [hy]
  refine volumeZ_eq_boxZ h (fun _ => a) ?_
  intro y ne
  rw [boxZ_set_k, uIcc_of_le a]
  exact abs_le.mp (le_of_not_gt fun e => ne (out y e.le))

lemma col_cast (h : Lifts (Function.uncurry f)) (l r φ : K) :
    col f l r φ = (r-l) * ∫ᶻ t, f (l+(r-l)*t) φ ∂unitZ := by
  rw [col, boxZ_eq_unitZ ((lifts_profile h φ).restrict _), Cart.content_k]
  rfl

lemma lifts_col (h : Lifts (Function.uncurry f)) :
    Lifts (fun x : K × K × K => col f x.1 x.2.1 x.2.2) := by
  unfold col
  apply liftsOn_boxZ (.fst .id) (.fst (.snd .id))
  exact h.comp ((LiftsOn.snd .id).pair (.snd (.snd (.fst .id)))) fun _ _ => trivial

lemma col_chain (h : Lifts (Function.uncurry f)) (l m r : K) :
    col f l m + col f m r = col f l r :=
  funext fun φ => boxZ_add_k ((lifts_profile h φ).restrict _)

lemma col_symm (h : Lifts (Function.uncurry f)) (l r : K) : col f l r = -col f r l :=
  funext fun φ => boxZ_symm_k ((lifts_profile h φ).restrict _)

lemma col_slope_left (h : Lifts (Function.uncurry f)) (r y φ : K) :
    HasDifZ (fun z => col f z r φ) y 1 (-f y φ) := by
  have e : (fun z => col f z r φ) = fun z => -col f r z φ :=
    funext fun z => congrFun (col_symm h z r) φ
  rw [e]
  exact (hasDifZ_primitive (lifts_profile h φ) (subset_univ _) ⟨0, subset_univ _⟩).neg

variable [GenericTheory]

lemma price_col (h : Lifts (Function.uncurry f)) (cost : ∀ y φ, Price q (f y φ))
    {l r} (hl : Price p l) (hr : Price p r) (φ : K) : Price (p+q) (col f l r φ) :=
  price_integralZ_finite (by rw [boxZ_mass_k]; exact hr.sub hl)
    ((lifts_profile h φ).restrict _) fun y _ => cost y _

lemma price_crosscut (h : Lifts (Function.uncurry f)) (cost : ∀ y φ, Price q (f y φ))
    (hy : Price p Y) {y} (hb : |y| ≤ Y) (φ : K) : Price (p+q) (crosscut Y f y φ) :=
  (price_col h cost hy.neg (price_in hy hb) _).sub (price_col h cost (price_in hy hb) hy _)

lemma patch_col (h : PatchZ (Function.uncurry f) univ) :
    PatchZ (fun x : K × K × K => col f x.1 x.2.1 x.2.2) univ := by
  simp only [col_cast h.lifts]
  zpatch [h]

lemma patch_crosscut (h : PatchZ (Function.uncurry f) univ) (Y : K) :
    PatchZ (Function.uncurry (crosscut Y f)) univ := by
  change PatchZ (fun x : K × K => col f (-Y) x.1 x.2 - col f x.1 Y x.2) _
  zpatch [patch_col h]

def eastward (f : K → K → K) (y φ : K) := difZ (f y) φ 1

omit [IntegrationTheory] in
lemma patch_eastward [KmanTheory] (h : PatchZ (Function.uncurry f) univ) :
    PatchZ (Function.uncurry (eastward f)) univ := by
  zpatch [h] unfolding [eastward]

lemma east_col (h : PatchZ (Function.uncurry f) univ) (l r φ : K) :
    HasDifZ (col f l r) φ 1 (col (eastward f) l r φ) :=
  has_mean (E := fun t y => f y t) (by zpatch [h]) (mem_univ φ)

lemma east_crosscut (h : PatchZ (Function.uncurry f) univ) (Y y φ : K) :
    HasDifZ (crosscut Y f y) φ 1 (crosscut Y (eastward f) y φ) :=
  (east_col h _ _ _).sub (east_col h _ _ _)

lemma Ink.stack_eq (hf : Ink Y q f) (hy : 0 ≤ Y) :
    stack' f = stack Y f :=
  funext fun φ => volume_eq hy (lifts_profile hf.smooth.lifts φ) (fun y => hf.out y φ)

omit [GenericTheory] in
lemma crosscut_even {g : K → K} (h : Lifts g) (sym : ∀ y, g (-y) = g y) (Y y φ : K) :
    crosscut Y (fun z _ => g z) y φ = 2 * ∫ᶻ z in 0..y, g z := by
  have add (a b c : K) := boxZ_add_k (a := a) (b := b) (c := c) (h.restrict _)
  have neg := boxZ_scale (c := -1) (a := 0) (b := Y) (h.restrict _)
  have cd : Nat.card (Cart.Index K) = 1 := by change Nat.card Unit = 1; simp
  simp only [cd, pow_one, smul_eq_mul, neg_one_mul, sym, neg_zero] at neg
  rw [boxZ_symm_k (h.restrict (uIcc (-Y) 0))] at neg
  rw [crosscut, Pi.sub_apply, col, col]
  karith [neg, add (-Y) 0 y, add 0 y Y]

end

section
namespace Test
open Ultra ZoomCalc Set
open scoped ZFast
variable [Zoom] (t : Test) {y : K}

/-! ## Geometry at the populated heights -/

lemma cost_height (hy : |y| ≤ t.Y) : Price (t.r-t.a) (t.ell*y) :=
  t.cost.mul (price_in t.width hy)

lemma equator (hy : |y| ≤ t.Y) : High 0 (t.ell*y) :=
  (t.cost_height hy).high (sub_pos.mpr t.thin)

lemma aisle_mem (hy : |y| ≤ t.Y) : y ∈ aisle t.ell :=
  KS2.equator_abs_lt_one (t.equator hy)

lemma cost_rim (hy : |y| ≤ t.Y) : ExactPrice 0 (rim t.ell y) :=
  KS2.exact_round (t.equator hy)

lemma cost_rate (hy : |y| ≤ t.Y) : Price t.r (rate t.ell y) := by
  unfold rate
  rw [sq]
  exact (t.cost.div ((t.cost_rim hy).mul (t.cost_rim hy)).low).mono
    (by rw [add_zero, sub_zero])

lemma cost_rim_sub (hy : |y| ≤ t.Y) : Price (t.r-t.a) (rim t.ell y - 1) := by
  unfold rim
  simpa using KS2.price_round_sub (t.equator hy) (show High 0 (0:K) from .zero)
    (show Price (t.r-t.a) _ from (t.cost_height hy).sub .zero)

/-! ## The two stresses

We use the same expression for rotation about any axis of the frame,
but will estimate specifically the axial stress (2) and a horizontal
one (0).
-/

def stamp (i : Fin 3) (y : K) : K :=
  let f := slice (kRderiv i t.p) t.ell
  hear (t.u y) (fun φ => difZ (f y) φ 1) +
    hear (t.v y) (fun φ => difZ (fun z => f z φ) y 1)

def stress (i : Fin 3) : K := ∫ᶻ y in -t.Y..t.Y, t.stamp i y

variable [IntegrationTheory] [GenericTheory] [ArcTheory] [KmanTheory] [ElemTheory]

lemma patch_stamp (i : Fin 3) : PatchZ (t.stamp i) (aisle t.ell) := by
  unfold stamp hear
  zpatch [patch_slice (patch_rotate t.smooth i) t.ell, t.u_ink.smooth, t.v_ink.smooth]
  all_goals exact fun _ h => ⟨h.1, trivial⟩

lemma lifts_stamp (i : Fin 3) : LiftsOn (t.stamp i) (Icc (-t.Y) t.Y) :=
  ((t.patch_stamp i) (KModel.compactZ_Icc (-t.Y) t.Y)
    (fun _ h => t.aisle_mem (abs_le.mpr h))).liftsOn

omit [ElemTheory] [ArcTheory] [KmanTheory] in
lemma fee {f : K → K} (hf : LiftsOn f (Icc (-t.Y) t.Y)) {p : ℝ}
    (h : ∀ y, |y| ≤ t.Y → Price p (f y)) :
    Price (p-t.a) (integralZ (boxZ (-t.Y) t.Y) f) := by
  have e : (boxZ (-t.Y) t.Y).set = Icc (-t.Y) t.Y := by
    rw [boxZ_set_k, uIcc_of_le (by karith [t.Y_pos])]
  rw [sub_eq_add_neg, add_comm]
  exact price_integralZ_finite (by rw [boxZ_mass_k]; exact t.width.sub t.width.neg)
    (e.symm ▸ hf) fun y hy => h y (abs_le.mpr (show y ∈ Icc (-t.Y) t.Y from e ▸ hy))

end Test
end

/-! ## Applying the estimates back on the sphere

For sphere data we only need from outside: smooth density and current
supported at small height, tangency, Poisson equation, and estimates of
the corresponding coordinate profiles. These lemmas are for the
coordinate change and the regularity checks.
-/

section
open Ultra ZoomCalc Set
open scoped ZFast
variable [Zoom] [GenericTheory] [IntegrationTheory]

lemma circle_fee {g : K → K → K} (h : Lifts (Function.uncurry g)) (y : K)
    {p : ℝ} (c : ∀ φ, Price p (g y φ)) : Price p (integralZ circleZ (g y)) :=
  price_circleZ (h.comp ((LiftsOn.const y).pair .id) fun _ _ => trivial) fun φ _ => c φ

lemma price_mass [KBridgeTheory] {f : KS2 → K} {Y ell : K} {a p : ℝ}
    (he : 0 < ell) (hm : Y ∈ aisle ell) (w : Price (-a) Y)
    (h : Lifts f) (z : ∀ y φ, Y ≤ |y| → f (loc ell y φ) = 0)
    (cost : ∀ y φ, Price p (ell/2 * f (loc ell y φ))) :
    Price (-a + p) (integralZ kProb2 f) := by
  have l : Lifts (Function.uncurry (fun y φ => ell/2 * slice f ell y φ)) :=
    (LiftsOn.const (ell/2)).mul (h.comp (lifts_loc ell) fun _ _ => trivial)
  rw [prob_band h he hm z]
  refine price_integralZ_finite (by rw [boxZ_mass_k]; exact w.sub w.neg) ?_ ?_
  · apply LiftsOn.integralZ_finite
    exact l.restrict _
  · exact fun y _ => circle_fee l y (cost y)

variable [ArcTheory] [KmanTheory] [ElemTheory]

omit [IntegrationTheory] [ElemTheory] in
lemma patch_grad {f : KS2 → K} (hf : PatchZ f univ) :
    PatchZ (KS2.grad f) univ := by
  unfold KS2.grad
  zpatch [hf]

lemma stress_eq [KBridgeTheory] (t : Test) {j : KS2 → Fin 3 → K}
    (hj : PatchZ j univ) (ht : ∀ x, x.1 ⬝ᵥ j x = 0)
    (z : ∀ y φ, t.Y ≤ |y| → j (loc t.ell y φ) = 0)
    (hu : ∀ y φ, t.u y φ =
      t.ell/2 * (arr3 (-K.sin φ) (K.cos φ) 0 ⬝ᵥ j (loc t.ell y φ)) / rim t.ell y)
    (hv : ∀ y φ, t.v y φ = j (loc t.ell y φ) 2 / 2)
    (i : Fin 3) :
    (∫ᶻ x, j x ⬝ᵥ KS2.grad (kRderiv i t.p) x ∂kProb2) = t.stress i := by
  have f := patch_rotate t.smooth i
  have l := (hj.dot (patch_grad f)).lifts
  rw [prob_band l t.ell_pos (t.aisle_mem (abs_of_pos t.Y_pos).le)]
  · unfold Test.stress
    apply integralZ_congr'
    rw [boxZ_set_k, uIcc_of_le (by karith [t.Y_pos])]
    intro y hy
    unfold Test.stamp hear
    dsimp only
    rw [← integralZ_add]
    apply integralZ_congr'
    intro φ _
    rw [hu, hv]
    exact density f (t.aisle_mem (abs_le.mpr hy)) (ht _)
  · intro y φ h
    rw [slice, z y φ h, zero_dotProduct]

end

/-! ## Tilt test and asymmetry

Here we analyze the *leading* horizontal stress pairing on its own.
At each height we will get the circle mean of `twist`: a product of profile
values and derivatives with `sin`. Symmetry of the model and
a circle integration by parts bring this to a test (`traceTest`) of the
asymmetry profiles. Only derivative gains on the actual profiles and model
are needed; we needn't estimate errors for derivatives of the profiles.
-/

section
open Ultra ZoomCalc Set
open scoped ZFast
variable [Zoom]

def twist (Y : K) (q u v : K → K → K) (y φ : K) :=
  -(eastward u y φ) * K.sin φ * crosscut Y q y φ +
    2 * K.sin φ * v y φ * q y φ

def note (C : K → K) (U V : K → K → K) (y φ : K) :=
  K.cos φ * U y φ * (2 * ∫ᶻ z in 0..y, C z) +
    2 * K.sin φ * V y φ * C y

def traceTest (C : K → K) (U V : K → K → K) :=
  ∫ᶻ y, ∫ᶻ φ, note C U V y φ ∂circleZ

lemma eastward_shift {f : K → K → K} {y a : K}
    (e : ∀ φ, f y (φ+a) = f y φ) (φ : K) :
    eastward f y (φ+a) = eastward f y φ :=
  difZ_congr_line (.of_forall fun _ => by rw [add_right_comm, e])

lemma per_twist {q u v : K → K → K} (hq : ∀ y, PeriodicAngle (q y))
    (hu : ∀ y, PeriodicAngle (u y)) (hv : ∀ y, PeriodicAngle (v y))
    (Y y : K) : PeriodicAngle (twist Y q u v y) := by
  have h : PeriodicAngle (eastward u y) := fun _ _ hm =>
    eastward_shift (fun _ => hu y _ hm) _
  exact ((h.neg.mul .sin).mul (per_crosscut hq _ _)).add
    ((((PeriodicAngle.const _).mul .sin).mul (hv y)).mul (hq y))

lemma half_twist {q u v : K → K → K} (hq : HalfTurn q) (hu : HalfTurn u)
    (hv : HalfTurn v) (Y y φ : K) :
    twist Y q u v y (φ + K.pi) = -twist Y q u v y φ := by
  rw [twist, twist, eastward_shift (hu y), half_crosscut hq, hq, hv, K.sin_add_pi]
  karith

lemma crosscut_sub (Y : K) (f g : K → K → K) (y φ : K) :
    crosscut Y f y φ - crosscut Y g y φ =
    crosscut Y (fun z θ => f z θ - g z θ) y φ := by
  simp only [crosscut, Pi.sub_apply, col, integralZ_sub]
  karith

lemma patch_row [GenericTheory] {f : K → K → K}
    (h : PatchZ (Function.uncurry f) univ) (y : K) : PatchZ (f y) univ := by
  zpatch [h]

lemma lifts_note [IntegrationTheory] {C : K → K} {U V : K → K → K}
    (c : Lifts C) (u : Lifts (Function.uncurry U)) (v : Lifts (Function.uncurry V)) :
    Lifts (Function.uncurry (note C U V)) := by
  have d : Lifts (fun x : K × K => 2 * ∫ᶻ z in 0..x.1, C z) :=
    (.mul (.const _) (liftsOn_boxZ (.const _) (.fst .id)
      (c.comp (.snd .id) fun _ _ => trivial)))
  have s : Lifts (fun x : K × K => x.2) := .snd .id
  exact ((s.cos.mul u).mul d).add
    ((((LiftsOn.const 2).mul s.sin).mul v).mul (c.comp (.fst .id) fun _ _ => trivial))

namespace Copy
variable {t : Test} (k : Copy t)

def correction (y φ : K) :=
  (t.u y φ - k.u y φ) * K.sin φ * crosscut t.Y t.q y φ

lemma per_correction (y : K) : PeriodicAngle (k.correction y) :=
  (((t.u_ink.per y).sub (k.u_ink.per y)).mul .sin).mul
    (per_crosscut t.q_ink.per _ _)

lemma price_C (y : K) : Price 0 (k.C y) :=
  sub_sub_cancel (k.q y 0) (k.C y) ▸
    (k.q_ink.value y 0).sub ((k.centered y 0).mono k.g_nonneg)

lemma center_q (y φ : K) : Price k.g (t.q y φ - k.C y) :=
  ((k.dq y φ).mono (k.g_le.trans k.gain_le)).sub_trans (k.centered y φ)

/- We split the remainder into three products:
* bass from vertical current times density;
* alto from column terms;
* tenor from differentiated columns and profiles.
See `adjust` for the exact identity. -/

def bass (y φ : K) :=
  (t.v y φ - k.v y φ) * (t.q y φ - k.C y) +
  (t.v y φ - k.v y φ - k.V y φ) * k.C y +
  (t.q y φ - k.q y φ) * k.v y φ

lemma price_bass (y φ : K) : Price (k.d + k.g) (k.bass y φ) :=
  (((k.dv y φ).mul (k.center_q y φ)).add
    (((k.trace_V y φ).mul (k.price_C y)).mono (by rw [add_zero]))).add
      ((k.dq y φ).mul ((k.low y φ).mono k.g_le))

def crossC := crosscut t.Y (fun y _ => k.C y)

def alto (y φ : K) :=
  (t.u y φ - k.u y φ) * (crosscut t.Y t.q y φ - k.crossC y φ) +
  (t.u y φ - k.u y φ - k.U y φ) * k.crossC y φ

def tenor (y φ : K) :=
  (t.u y φ - k.u y φ) * crosscut t.Y (eastward t.q) y φ -
  (crosscut t.Y t.q y φ - crosscut t.Y k.q y φ) * eastward k.u y φ

variable [IntegrationTheory] [GenericTheory]

lemma price_alto {y : K} (hy : |y| ≤ t.Y) (φ : K) :
    Price (k.d+k.g-t.a) (k.alto y φ) := by
  have lc : Lifts (Function.uncurry (fun y (_ : K) => k.C y)) :=
    k.lift_C.comp (.fst .id) (fun _ _ => trivial)
  have l : Lifts (Function.uncurry (fun y φ => t.q y φ - k.C y)) :=
    t.q_ink.smooth.lifts.sub lc
  unfold alto crossC
  rw [crosscut_sub]
  exact (((k.du y φ).mul (price_crosscut l k.center_q t.width hy φ)).mono (by linarith)).add
    (((k.trace_U y φ).mul (price_crosscut lc (fun y _ => k.price_C y) t.width hy φ)).mono
      (by linarith))

variable [KmanTheory]

lemma price_tenor {y : K} (hy : |y| ≤ t.Y) (φ : K) :
    Price (k.d+k.g-t.a) (k.tenor y φ) := by
  have l : Lifts (Function.uncurry (fun y φ => t.q y φ - k.q y φ)) :=
    t.q_ink.smooth.lifts.sub k.q_ink.smooth.lifts
  have s := price_crosscut (patch_eastward t.q_ink.smooth).lifts
    (show ∀ y φ, Price t.n (eastward t.q y φ) from t.q_ink.slope) t.width hy φ
  unfold tenor
  rw [crosscut_sub]
  exact (((k.du y φ).mul s).mono (by linarith [k.g_le])).sub
    (((price_crosscut l k.dq t.width hy φ).mul (k.u_ink.slope y φ)).mono (by linarith [k.g_le]))

variable [ArcTheory] [ElemTheory]

omit [KmanTheory] in
lemma adjust (y φ : K) :
    twist t.Y t.q t.u t.v y φ - twist t.Y k.q k.u k.v y φ - note k.C k.U k.V y φ +
      difZ (k.correction y) φ 1 =
    K.cos φ * k.alto y φ +
      K.sin φ * (k.tenor y φ + (k.bass y φ + k.bass y φ)) := by
  have a := ((patch_row t.u_ink.smooth y).holAt (mem_univ φ)).hasDifZ 1
  have b := ((patch_row k.u_ink.smooth y).holAt (mem_univ φ)).hasDifZ 1
  have d : HasDifZ (k.correction y) φ 1 _ :=
    (((a.sub b).mul (has_sin φ)).mul (east_crosscut t.q_ink.smooth _ y φ))
  rw [d.difZ, twist, twist, note, alto, bass, tenor, crossC, crosscut_even k.lift_C k.symmetry]
  unfold eastward
  karith

omit [KmanTheory] [ArcTheory] in
lemma patch_correction :
    PatchZ (Function.uncurry k.correction) univ := by
  zpatch [t.u_ink.smooth, k.u_ink.smooth, patch_crosscut t.q_ink.smooth t.Y]
    unfolding [correction]

omit [ArcTheory] in
lemma patch_twist {Y : K} {q u v : K → K → K}
    (hq : PatchZ (Function.uncurry q) univ) (hu : PatchZ (Function.uncurry u) univ)
    (hv : PatchZ (Function.uncurry v) univ) :
    PatchZ (Function.uncurry (twist Y q u v)) univ := by
  zpatch [hq, hv, patch_eastward hu, patch_crosscut hq Y] unfolding [twist]

lemma compare_twist {y : K} (hy : |y| ≤ t.Y) :
    Price (k.d+k.g-t.a)
      (integralZ circleZ (twist t.Y t.q t.u t.v y) -
       integralZ circleZ (note k.C k.U k.V y)) := by
  have l := patch_twist (Y := t.Y) t.q_ink.smooth t.u_ink.smooth t.v_ink.smooth
  have m := patch_twist (Y := t.Y) k.q_ink.smooth k.u_ink.smooth k.v_ink.smooth
  have p : integralZ circleZ (twist t.Y k.q k.u k.v y) = 0 := by
    have r := circleZ_translate K.pi (per_twist k.q_ink.per k.u_ink.per k.v_ink.per _ y)
      (patch_row m y).lifts
    simp only [half_twist k.q_half k.u_half k.v_half, integralZ_neg] at r
    exact neg_eq_self.mp r
  have d : integralZ circleZ (eastward k.correction y) = 0 :=
    circleZ_dif (k.per_correction y) (patch_row k.patch_correction y).lifts
      (patch_row (patch_eastward k.patch_correction) y).lifts
      (fun φ => ((patch_row k.patch_correction y).holAt (mem_univ φ)).hasDifZ 1)
  have e : Price (k.d+k.g-t.a)
      (∫ᶻ φ, twist t.Y t.q t.u t.v y φ - twist t.Y k.q k.u k.v y φ -
        note k.C k.U k.V y φ + eastward k.correction y φ ∂circleZ) := by
    refine circle_fee (g := fun y φ => twist t.Y t.q t.u t.v y φ - twist t.Y k.q k.u k.v y φ -
      note k.C k.U k.V y φ + eastward k.correction y φ) ?_ y ?_
    · exact ((l.lifts.sub m.lifts).sub (lifts_note k.lift_C k.lift_U k.lift_V)).add
        (patch_eastward k.patch_correction).lifts
    intro φ
    rw [eastward, k.adjust]
    have b := (k.price_bass y φ).mono (sub_le_self _ t.a_nonneg)
    simpa only [zero_add] using
      ((Price.cos φ).mul (k.price_alto hy φ)).add
        ((Price.sin φ).mul ((k.price_tenor hy φ).add (b.add b)))
  simpa only [integralZ_add, integralZ_sub, d, p, add_zero, sub_zero] using e

/-- Reduction from the integrated estimate against `traceTest` to testing the
horizontal stamp formula (with no asymmetry profiles) at each height. -/
lemma compare_trace {p : ℝ} (hp : p ≤ k.d+k.g-t.a)
    (h : ∀ y, |y| ≤ t.Y →
      Price p (t.stamp 0 y - integralZ circleZ (twist t.Y t.q t.u t.v y))) :
    Price (p-t.a) (t.stress 0 - traceTest k.C k.U k.V) := by
  have l : Lifts (fun y => integralZ circleZ (note k.C k.U k.V y)) := by
    apply LiftsOn.integralZ_finite
    exact (lifts_note k.lift_C k.lift_U k.lift_V).restrict _
  rw [traceTest, volume_eq t.Y_pos.le l, Test.stress, ← integralZ_sub]
  · exact t.fee ((t.lifts_stamp _).sub (l.restrict _)) fun y hy =>
      (h y hy).sub_trans ((k.compare_twist hy).mono hp)
  · intro y hy
    rw [← integralZ_zero circleZ]
    apply integralZ_congr'
    intro φ _
    rw [note, k.out_U y φ hy, k.out_V y φ hy]; karith

end Copy
end

section
open Ultra ZoomCalc Set

theorem providesCyl [GenericTheory] [KmanTheory] [ArcTheory] [ElemTheory] :
    Tone.Cyl where
  lap {_ p} hp {ell y} φ _ h := by
    have h := show y ∈ aisle ell from h
    have hp := hp.patchZ
    dsimp
    change _ = _ + ell^2 * difZ (fun x => difZ (slice p ell y) x 1) φ 1
    simp_rw [fun x => (east hp h x).difZ]
    rw [(east (patch_rotate hp 2) h φ).difZ]
    let g t := (1-(ell*t)^2) * difZ (fun z => slice p ell z φ) t 1
    change _ = _ * difZ g y 1 + _
    have eqn := (((HasDifZ.const ell).mul (north_tide hp h φ)).congr
      (g := g) (Filter.eventuallyEq_of_mem (aisle_mem h) (fun t ht => by
        dsimp [g]
        rw [(north hp ht φ).difZ, ← rim_sq ht]
        rw [← mul_assoc, mul_comm _ (rate ..), rate_mul ht]))).difZ
    rw [eqn, ← rim_sq h]
    change _ * slice (KS2.lap p) ell y φ = _
    karith [rate_mul h * (ell * slice (kRderiv 2 (kRderiv 2 p)) ell y φ)]

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Mem.Cylinder.providesCyl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Cylinder
