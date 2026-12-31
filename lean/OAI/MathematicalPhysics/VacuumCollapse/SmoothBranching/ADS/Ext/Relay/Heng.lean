module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Round
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.OpticK.ORoot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Fast
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KSolve.Solver

/-!
# Null headings and angular separation

Pointwise estimates, in the Cartesian coordinates, for
the geometry used to write and to relay waves.

* At a point in the band assume `Frame` (from a local slate).
  Take a null velocity with nonzero time component, either sign
  (`Ray`); normalize to time component one (`dir`). We give
  uniform bounds and coercivity facts (also for the inverse
  metric). For example the normalized velocity is bounded, and
  the temporal component of the associated covector is firmly
  negative. This makes it easy to estimate the ratio of axial to
  temporal momentum (`peg`) of the ray.
* To test clearance between two rays (`Apart`), one can compare
  ratios instead of the directions themselves. This is useful
  since the momenta can reflect properties of whole geodesics.
  The two rays need not even be taken with respect to the same
  metric; here we account for small metric error. The comparison
  works directly with the two metric values (the difference
  between them, of course, may be much smaller than the error in
  pretending either is Schwarzschild).
* `Apart.ring` gives that the negative pairing of the two
  directions in the first metric is comparable to the squared
  separation in directions. `Apart.chime` allows perturbation
  of the first covector in that test; `Clear` also comes with
  price consequences. These are for strong transversality
  (cf. `Stagecast.Spark.Criteria`, the snapshot quantities
  in `Strong`).
* For testing against directions in a scan (input: unit spatial
  momentum, Euclidean metric), see `Frame.scan_info` on the
  future root and the ray it gives. Thus again one can compare
  ratios; `Frame.scan_gap` has the resulting bounds.

All calculations are over the zoom field. We use
`ZoomCalc.GenericTheory` (for size estimates).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Heng

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped KSolve

open Geod (Mat4 Background Phase)
open AxK ZoomCalc ZoomCalc.Cart
open scoped Matrix

variable [Zoom]

local notation "K4" => KV 4
local notation "M" => Mat4 K

open Geod.Round (schwarz schwarzInv)

/-- Quantitative pointwise criterion. In the band we have a
Schwarzschild model to accuracy `100*s`, for both metric and inverse. -/
structure Frame (s : K) (x : K4) (g : M) : Prop where
  small : s ≤ 1e-12
  band : |srad x - 3| ≤ 0.01
  symm : g.IsSymm
  det : |g.det + 1| ≤ 0.1
  norm : size g ≤ 5
  inv : size g⁻¹ ≤ 5
  close : size (g - schwarz x) ≤ 100*s
  close_inv : size (g⁻¹ - schwarzInv x) ≤ 100*s

/-- Velocity normalized to time component one (when defined). -/
def dir (v : K4) : K4 := (v 0)⁻¹ • v

/-- Ratio of momenta: axial to temporal. The sign convention on
geodesic momenta cancels. -/
def peg (x : K4) (g : M) (v : K4) : K :=
  let p := g *ᵥ v
  (x 1 * p 2 - x 2 * p 1) / p 0

structure Ray (g : M) (v : K4) : Prop where
  time : v 0 ≠ 0
  null : Geod.bil g v v = 0

/-- Criterion for two rays to be apart. Can compare the headings
directly in the chart, or use the ratio of momenta. Require metric
error much below even squared separation. -/
structure Apart (x : K4) (g h : M) (v w : K4) (δ : K) : Prop where
  pos : 0 < δ
  le : δ ≤ 1
  close : size (g - h) ≤ 1e-20 * δ^2
  gap : δ ≤ size (dir v - dir w) ∨ δ ≤ |peg x g v - peg x h w|

/-- Scanner covector from unit spatial momentum `ξ`. -/
def scan (g : M) (ξ : KV 3) : K4 := ktx (-OpticK.root g ξ) ξ

/-- Axial to temporal ratio for a scan. -/
def scanPeg (x : K4) (g : M) (ξ : KV 3) : K :=
  (x 1 * ξ 1 - x 2 * ξ 0) / (-OpticK.root g ξ)

open scoped ZoomCalc.Fast.Table ZoomCalc.Fast

variable {s t : K} {x v w : K4} {g h : M} {δ : K}

theorem of_slate {G : Background K} {C m : K}
    (hs : s ≤ 1e-12) (hx : x ∈ Geod.Round.band) (hsym : (G x).IsSymm)
    (h : Geod.Round.Slate C m s G x) :
    Frame s x (G x) :=
  ⟨hs, hx, hsym, h.det, h.norm, h.inv, h.close, h.close_inv⟩

/-! ## Preliminary bounds -/

private theorem dt_dot (v : K4) : dt ⬝ᵥ v = v 0 := by
  simp [dt, dotProduct, vec4]

private theorem ktx_dot (a b : K) (v w : KV 3) :
    ktx a v ⬝ᵥ ktx b w = a * b + v ⬝ᵥ w := by
  rw [dotProduct, Fin.sum_univ_succ]; simp [ktx, dotProduct]

private theorem dot_nn {n} (v : KV n) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

private theorem schwarz_cs (v w : K4) :
    (v ⬝ᵥ w)^2 ≤ (v ⬝ᵥ v) * (w ⬝ᵥ w) := by
  unfold dotProduct
  simpa only [sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v w

section Size
variable [GenericTheory]

private theorem entry {n} (v : KV n) (i) : |v i| ≤ size v :=
  abs_coord_le_size v (Sigma.mk i ())

private theorem size_via_dot {n} (v : KV n) : size v ^ 2 ≤ v ⬝ᵥ v := by
  rw [← K.sq_sqrt (dot_nn v)]
  refine pow_le_pow_left₀ (size_nonneg _) (size_le_iff.mpr ⟨K.sqrt_nonneg _, ?_⟩) 2
  rintro ⟨i,_⟩
  change |v i| ≤ _
  refine le_of_sq_le_sq ?_ (K.sqrt_nonneg _)
  rw [K.sq_sqrt (dot_nn v), sq_abs, sq]
  exact Finset.single_le_sum (f := fun i => v i * v i) (fun _ _ => mul_self_nonneg _)
    (Finset.mem_univ i)

private theorem diff_le (v w : K4) : size (v-w) ≤ size v + size w := by
  simpa only [sub_eq_add_neg, size_neg] using size_add_le v (-w)

private theorem dot_le (v w : K4) :
    |v ⬝ᵥ w| ≤ 4 * (size v * size w) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h (i) (_ : i ∈ Finset.univ) : |v i * w i| ≤ size v * size w := by
    rw [abs_mul]
    exact mul_le_mul (entry ..) (entry ..) (abs_nonneg _) (size_nonneg _)
  simpa using Finset.sum_le_sum h

private theorem apply_le (g : M) (v : K4) :
    size (g *ᵥ v) ≤ 4 * (size g * size v) := by
  have row (i) : size (g i) ≤ size g :=
    size_le_iff.mpr ⟨size_nonneg g, fun j => abs_coord_le_size g (Sigma.mk i j)⟩
  refine size_le_iff.mpr ⟨?_,?_⟩
  · exact mul_nonneg (by norm_num) (mul_nonneg (size_nonneg _) (size_nonneg _))
  · rintro ⟨i,_⟩
    exact le_trans (dot_le (g i) v) (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (row i) (size_nonneg _)) (by norm_num))

private theorem bil_le (g : M) (v w : K4) :
    |Geod.bil g v w| ≤ 16 * size g * size v * size w := by
  have m := mul_le_mul_of_nonneg_left (apply_le g w) (size_nonneg v)
  unfold Geod.bil
  ksolve [dot_le v (g *ᵥ w), m]

end Size

namespace Frame

private theorem radii (f : Frame s x g) : 2.99 ≤ srad x ∧ srad x ≤ 3.01 := by
  ksolve [f.band]

theorem det_ne (f : Frame s x g) : g.det ≠ 0 := by
  ksolve [f.det]

private theorem r_sq (x : K4) : srad x ^ 2 = ksp x ⬝ᵥ ksp x :=
  K.sq_sqrt (dot_nn _)

private theorem unit (f : Frame s x g) : dr x ⬝ᵥ dr x = 1 := by
  rw [dr, ktx_dot, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← r_sq]
  ksolve [f.radii]

private theorem radial_sq (f : Frame s x g) (v : K4) : (dr x ⬝ᵥ v)^2 ≤ v ⬝ᵥ v := by
  simpa only [f.unit, one_mul] using schwarz_cs (dr x) v

variable [GenericTheory]

theorem nonneg (f : Frame s x g) : 0 ≤ s := by
  ksolve [(size_nonneg _).trans f.close]

private theorem radial_size (f : Frame s x g) : size (dr x) ≤ 1 := by
  ksolve [size_via_dot (dr x), f.unit]

theorem position (f : Frame s x g) : size (ksp x) ≤ 3.01 := by
  ksolve [size_via_dot (ksp x), r_sq x, f.radii]

end Frame

/-! ## Testing against Schwarzschild -/

private def form (x : K4) (a b : K) : M :=
  1 + a • KerrK.square (dr x) - b • KerrK.square dt

private theorem form_apply (x : K4) (a b : K) (v : K4) :
    form x a b *ᵥ v = v + (a * (dr x ⬝ᵥ v)) • dr x - (b * v 0) • dt := by
  simp only [form, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, KerrK.square, Matrix.vecMulVec_mulVec, op_smul_eq_smul, dt_dot, mul_smul]

private theorem form_time (x : K4) (a b : K) (v : K4) :
    (form x a b *ᵥ v) 0 = (1-b) * v 0 := by
  rw [form_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
    show dr x 0 = 0 from rfl, show (dt:K4) 0 = 1 from rfl, smul_zero, smul_eq_mul, mul_one,
    add_zero, sub_mul, one_mul]

private theorem form_bil (x : K4) (a b : K) (v : K4) :
    Geod.bil (form x a b) v v = v ⬝ᵥ v + a * (dr x ⬝ᵥ v)^2 - b * v 0^2 := by
  rw [Geod.bil, form_apply, dotProduct_sub, dotProduct_add, dotProduct_smul,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, dotProduct_comm v dt, dt_dot,
    dotProduct_comm v (dr x), sq, sq, mul_assoc a, mul_assoc b]

variable [GenericTheory]

private theorem form_time_err {x v : K4} {g : M} {a b s : K}
    (h : size (g - form x a b) ≤ 100*s) :
    |(g *ᵥ v) 0 - (1-b) * v 0| ≤ 400*s * size v := by
  rw [← form_time x a, ← Pi.sub_apply, ← Matrix.sub_mulVec]
  refine (entry ..).trans ((apply_le _ _).trans ?_)
  ksolve [h, size_nonneg v]

omit [GenericTheory] in
private theorem bil_sub_matrix (g h : M) (v w : K4) :
    Geod.bil g v w - Geod.bil h v w = Geod.bil (g - h) v w := by
  simp only [Geod.bil, Matrix.sub_mulVec, dotProduct_sub]

private theorem form_err {x : K4} {g : M} {a b s : K}
    (h : size (g - form x a b) ≤ 100*s) (v : K4) :
    |Geod.bil g v v - (v ⬝ᵥ v + a * (dr x ⬝ᵥ v)^2 - b * v 0^2)|
    ≤ 1600*s * (v ⬝ᵥ v) := by
  rw [← form_bil, bil_sub_matrix]
  refine (bil_le ..).trans ?_
  ksolve [mul_le_mul h (size_via_dot v) (sq_nonneg _) ((size_nonneg _).trans h)]

private def A (x : K4) : K := 2 / (srad x - 2)
private def B (x : K4) : K := 2 / srad x

namespace Frame

omit [GenericTheory] in
private theorem coefficients (f : Frame s x g) :
    (1.97 ≤ A x ∧ A x ≤ 2.03) ∧ (0.66 ≤ B x ∧ B x ≤ 0.67) := by
  unfold A B; ksolve [f.radii]

omit [GenericTheory] in
private theorem built (f : Frame s x g) :
    size (g - form x (A x) (2-B x)) ≤ 100*s :=
  f.close

omit [GenericTheory] in
private theorem dual (f : Frame s x g) :
    size (g⁻¹ - form x (-B x) (2+A x)) ≤ 100*s := by
  rw [form, neg_smul, ← sub_eq_add_neg]
  exact f.close_inv

theorem coercive (f : Frame s x g) (v : K4) :
    0.99 * (v ⬝ᵥ v) - 1.35 * v 0^2 ≤ Geod.bil g v v := by
  obtain ⟨⟨lo,_⟩,l,_⟩ := f.coefficients
  have p : 0 ≤ A x := by ksolve [lo]
  ksolve [form_err f.built v, mul_nonneg p (sq_nonneg (dr x ⬝ᵥ v)),
    mul_le_mul_of_nonneg_right f.small (dot_nn v),
    mul_le_mul_of_nonneg_right l (sq_nonneg (v 0)), dot_nn v]

theorem coercive_inv (f : Frame s x g) (v : K4) :
    0.32 * (v ⬝ᵥ v) - 4.1 * v 0^2 ≤ Geod.bil g⁻¹ v v := by
  obtain ⟨⟨_,hi⟩,_,u⟩ := f.coefficients
  have p := mul_le_mul u (f.radial_sq v) (sq_nonneg _) (by ksolve [])
  ksolve [form_err f.dual v, p, mul_le_mul_of_nonneg_right f.small (dot_nn v),
    mul_le_mul_of_nonneg_right hi (sq_nonneg (v 0)), dot_nn v]

theorem residual {p u : K4} {ε : K} (f : Frame s x g)
    (ht : size (u - dt) ≤ 0.01) (h : |p ⬝ᵥ u| ≤ ε)
    (hq : Geod.bil g⁻¹ p p ≤ ε^2) : size p ≤ 100 * ε := by
  have a : |p 0| ≤ ε + 0.04 * size p := by
    have q := dot_le p (u - dt)
    rw [dotProduct_sub, dotProduct_comm p dt, dt_dot] at q
    ksolve [mul_le_mul_of_nonneg_left ht (size_nonneg p), q, h]
  have e := (abs_nonneg _).trans h
  by_contra! bad
  have e' : ε ≤ 0.01 * size p := by ksolve [bad]
  have r : |p 0| ≤ 0.05 * size p := by ksolve [a, e']
  ksolve [pow_le_pow_left₀ (abs_nonneg _) r 2, sq_abs (p 0),
    pow_le_pow_left₀ e e' 2, f.coercive_inv p, hq, size_via_dot p, bad, e]

theorem speed (f : Frame s x g) (hn : Geod.bil g v v = 0) :
    size v ≤ 2 * |v 0| := by
  ksolve [hn, f.coercive v, size_via_dot v]

end Frame

omit [GenericTheory] in
theorem dir_time (ht : v 0 ≠ 0) : dir v 0 = 1 := inv_mul_cancel₀ ht

omit [GenericTheory] in
theorem dir_restore (ht : v 0 ≠ 0) : v 0 • dir v = v :=
  smul_inv_smul₀ ht v

omit [GenericTheory] in
theorem Ray.norm_null (hv : Ray g v) :
    Geod.bil g (dir v) (dir v) = 0 := by
  rw [Geod.bil, dir, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
    ← Geod.bil, hv.null, smul_zero, smul_zero]

omit [GenericTheory] in
theorem peg_dir (ht : v 0 ≠ 0) : peg x g (dir v) = peg x g v := by
  unfold peg
  rw [dir, Matrix.mulVec_smul]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [mul_left_comm (x 1), mul_left_comm (x 2), ← mul_sub,
    mul_div_mul_left _ _ (inv_ne_zero ht)]

namespace Frame

theorem size_dir (f : Frame s x g) (hv : Ray g v) : size (dir v) ≤ 2 := by
  simpa only [dir_time hv.time, abs_one, mul_one] using f.speed hv.norm_null

theorem energy_dir (f : Frame s x g) (hv : Ray g v) :
    (g *ᵥ dir v) 0 ∈ Set.Icc (-0.35) (-0.32) := by
  have q := form_time_err (v := dir v) f.built
  rw [dir_time hv.time] at q
  rw [Set.mem_Icc]
  ksolve [q, f.coefficients.2, mul_le_mul f.small (f.size_dir hv) (size_nonneg _) (by ksolve [])]

theorem energy_ratio (f : Frame s x g) (hv : Ray g v) :
    (g *ᵥ v) 0 / v 0 ∈ Set.Icc (-0.35) (-0.32) := by
  have p := f.energy_dir hv
  rw [dir, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul] at p
  exact p

omit [GenericTheory] in
theorem raise (f : Frame s x g) (p : K4) : g *ᵥ (g⁻¹ *ᵥ p) = p := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr f.det_ne),
    Matrix.one_mulVec]

section Geodesic
variable {G : Background K} {z : Phase K}

omit [GenericTheory] in
theorem momentum (f : Frame s z.1 (G z.1)) : G z.1 *ᵥ Geod.vel G z = -z.2 := by
  rw [Geod.vel, Matrix.mulVec_neg, f.raise]

omit [GenericTheory] in
theorem null_vel (f : Frame s z.1 (G z.1)) (he : Geod.energy G z = 0) :
    Geod.bil (G z.1) (Geod.vel G z) (Geod.vel G z) = 0 := by
  rw [Geod.bil, f.momentum, dotProduct_neg, dotProduct_comm]
  unfold Geod.energy at he
  ksolve [he]

omit [GenericTheory] in
theorem peg_vel (f : Frame s z.1 (G z.1)) :
    peg z.1 (G z.1) (Geod.vel G z) =
      (z.1 1 * z.2 2 - z.1 2 * z.2 1) / z.2 0 := by
  simp only [peg, f.momentum, Pi.neg_apply, mul_neg, ← neg_sub', neg_div_neg_eq]

end Geodesic

end Frame

/-! ### Quadratic bounds -/

omit [GenericTheory] in
private theorem bil_commute {g : M} (hg : g.IsSymm) (v w : K4) :
    Geod.bil g v w = Geod.bil g w v := by
  rw [Geod.bil, Geod.bil, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hg.eq,
    dotProduct_comm]

omit [GenericTheory] in
private theorem square {g : M} (hg : g.IsSymm) (v w : K4) :
    Geod.bil g (v-w) (v-w) =
      Geod.bil g v v - 2 * Geod.bil g v w + Geod.bil g w w := by
  have h := bil_commute hg v w
  unfold Geod.bil at *
  rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub]
  ksolve [h]

namespace Frame

theorem quadratic_le (f : Frame s x g) (v : K4) :
    Geod.bil g v v ≤ 3.1 * (v ⬝ᵥ v) := by
  obtain ⟨⟨_,hi⟩,_,u⟩ := f.coefficients
  have p := mul_le_mul hi (f.radial_sq v) (sq_nonneg _) (by ksolve [])
  ksolve [form_err f.built v, p, mul_le_mul_of_nonneg_right f.small (dot_nn v),
    mul_le_mul_of_nonneg_right u (sq_nonneg (v 0)), dot_nn v]

theorem spatial (f : Frame s x g) (hv : v 0 = 0) :
    (v ⬝ᵥ v)/2 ≤ Geod.bil g v v := by
  have h := f.coercive v
  rw [hv] at h
  ksolve [h, dot_nn v]

theorem quadratic_ge (f : Frame s x g) (v : K4) :
    -0.4 * (v ⬝ᵥ v) ≤ Geod.bil g v v := by
  ksolve [f.coercive v, entry v 0, dot_nn v, size_via_dot v]

theorem bil_unit (f : Frame s x g)
    (hv : v ⬝ᵥ v ≤ 1) (hw : w ⬝ᵥ w ≤ 1) : |Geod.bil g v w| ≤ 10 := by
  have r : (v-w) ⬝ᵥ (v-w) ≤ 4 := by
    have hp := dot_nn (v+w)
    rw [add_dotProduct, dotProduct_add, dotProduct_add] at hp
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub]
    ksolve [hv, hw, hp]
  ksolve [square f.symm v w, hv, hw, r,
    f.quadratic_le (v-w), f.quadratic_ge (v-w),
    f.quadratic_le v, f.quadratic_ge v, f.quadratic_le w, f.quadratic_ge w]

end Frame

private theorem dt_size : size (dt : K4) ≤ 1 := by
  have q : (dt : K4) ⬝ᵥ dt = 1 := dt_dot dt
  ksolve [size_via_dot dt, q]

namespace Frame

theorem time (f : Frame s x g) : Geod.bil g dt dt ≤ -0.2 := by
  rw [Geod.bil, dt_dot]
  have q := form_time_err (v := dt) f.built
  rw [show dt 0 = (1:K) from rfl] at q
  ksolve [q, f.coefficients.2, mul_le_mul f.small dt_size (size_nonneg _) (by ksolve [])]

theorem tx (f : Frame s x g) (i : Fin 3) : |g 0 i.succ| ≤ 100*s := by
  have h : form x (A x) (2-B x) 0 i.succ = 0 := by
    have z : dt i.succ = (0:K) := by fin_cases i <;> rfl
    simp [form, (Fin.succ_ne_zero i).symm, KerrK.square, Matrix.vecMulVec,
      show dr x 0 = 0 from rfl, z]
  let e := g - form x (A x) (2-B x)
  have p : |e 0 i.succ| ≤ size e :=
    abs_coord_le_size e (Sigma.mk 0 (Sigma.mk i.succ ()))
  have r := p.trans f.built
  unfold e at r
  rwa [Matrix.sub_apply, h, sub_zero] at r

end Frame

/-! ## Separation -/

private def axial (x p : K4) : K := x 1 * p 2 - x 2 * p 1

omit [GenericTheory] in
private theorem axial_sub (x p q : K4) :
    axial x p - axial x q = axial x (p - q) := by
  simp only [axial, Pi.sub_apply, mul_sub]
  exact sub_sub_sub_comm ..

namespace Frame

private theorem axial_le (f : Frame s x g) (p : K4) :
    |axial x p| ≤ 7 * size p := by
  have h₁ : |x 1| ≤ 3.01 := (entry (ksp x) 0).trans f.position
  have h₂ : |x 2| ≤ 3.01 := (entry (ksp x) 1).trans f.position
  unfold axial
  ksolve [h₁, h₂, entry p 2, entry p 1]

private theorem momentum_le (f : Frame s x g) (hv : Ray g v) :
    size (g *ᵥ dir v) ≤ 40 := by
  ksolve [apply_le g (dir v), mul_le_mul f.norm (f.size_dir hv) (size_nonneg _) (by ksolve [])]

private theorem axial_eq (f : Frame s x g) (hv : Ray g v) :
    peg x g v * (g *ᵥ dir v) 0 = axial x (g *ᵥ dir v) := by
  rw [← peg_dir hv.time]
  exact div_mul_cancel₀ _ (by ksolve [(f.energy_dir hv).2])

theorem peg_le (f : Frame s x g) (hv : Ray g v) :
    |peg x g v| ≤ 1e3 := by
  ksolve [f.axial_eq hv, f.axial_le (g *ᵥ dir v), f.momentum_le hv, (f.energy_dir hv).2]

/-- Bound change in the ratio by change in the momentum attached to
the normalized velocity. -/
theorem peg_change (f : Frame s x g) (f' : Frame t x h)
    (hv : Ray g v) (hw : Ray h w) :
    |peg x g v - peg x h w| ≤ 4e3 * size (g *ᵥ dir v - h *ᵥ dir w) := by
  let p := g *ᵥ dir v
  let q := h *ᵥ dir w
  let a := peg x g v
  let b := peg x h w
  have h₁ : |b * (p 0 - q 0)| ≤ 1e3 * size (p-q) := by
    rw [abs_mul]
    exact mul_le_mul (f'.peg_le hw) (entry (p-q) 0) (abs_nonneg _) (by ksolve [])
  have h₂ := f.axial_le (p-q)
  rw [← axial_sub] at h₂
  have m₁ : a * p 0 = axial x p := f.axial_eq hv
  have m₂ : b * q 0 = axial x q := f'.axial_eq hw
  have e : p 0 ≤ -0.32 := (f.energy_dir hv).2
  change |a - b| ≤ 4e3 * size (p-q)
  ksolve [h₁, h₂, m₁, m₂, e]

theorem peg_lip (f : Frame s x g) (f' : Frame t x h)
    (hv : Ray g v) (hw : Ray h w) :
    |peg x g v - peg x h w| ≤ 1e5 * (size (g-h) + size (dir v - dir w)) := by
  have d : g *ᵥ dir v - h *ᵥ dir w =
      g *ᵥ (dir v - dir w) + (g-h) *ᵥ dir w := by
    rw [Matrix.sub_mulVec, Matrix.mulVec_sub, sub_add_sub_cancel]
  refine (f.peg_change f' hv hw).trans ?_
  rw [d]
  have e := (size_add_le ..).trans (add_le_add (apply_le g (dir v - dir w))
    (apply_le (g-h) (dir w)))
  ksolve [e, mul_le_mul_of_nonneg_right f.norm (size_nonneg (dir v - dir w)),
    mul_le_mul_of_nonneg_left (f'.size_dir hw) (size_nonneg (g-h)),
    size_nonneg (dir v - dir w), size_nonneg (g-h)]

end Frame

theorem Apart.separate (a : Apart x g h v w δ) (f : Frame s x g) (f' : Frame t x h)
    (hv : Ray g v) (hw : Ray h w) :
    1e-6 * δ ≤ size (dir v - dir w) := by
  ksolve [a.gap, a.close, f.peg_lip f' hv hw, a.pos, a.le]

/-! ## Clear interactions -/

/-- Bounds both at the certified gap (e.g., signed separation
in peg) and at actual direction difference. The tested quantity
has negative sign and size comparable to the squared angle when
using a positive gap. -/
structure Clear (δ : K) (v w : K4) (z : K) : Prop where
  lower : 1e-18 * δ^2 ≤ |z|
  upper : |z| ≤ 1e4
  near : 0.1 * size (dir v - dir w)^2 ≤ -z
  far : -z ≤ 100 * size (dir v - dir w)^2

namespace Apart

/-- Polarization: self-term from the metric change is
negligible compared to squared separation. -/
private theorem pair (a : Apart x g h v w δ)
    (f : Frame s x g) (f' : Frame t x h) (hv : Ray g v) (hw : Ray h w) :
    let d := size (dir v - dir w)
    (-Geod.bil g (dir v) (dir w)) ∈ Set.Icc (0.2 * d^2) (80 * d^2) := by
  let V := dir v
  let W := dir w
  let d := size (V-W)
  have p : 1e-12 * δ^2 ≤ d^2 := by
    have sep : 1e-6 * δ ≤ d := a.separate f f' hv hw
    ksolve [a.pos, sep]
  have q : |Geod.bil g W W| ≤ 1e-17 * δ^2 := by
    have zero : Geod.bil h W W = 0 := hw.norm_null
    rw [← sub_zero (Geod.bil g W W), ← zero, bil_sub_matrix]
    have sW : size W ≤ 2 := f'.size_dir hw
    ksolve [bil_le (g-h) W W, a.close, size_nonneg (g-h), size_nonneg W, sW]
  have time : (V-W) 0 = 0 := by
    simp [V, W, dir_time hv.time, dir_time hw.time]
  have lo := f.spatial time
  have hi := f.quadratic_le (V-W)
  have hi' := dot_le (V-W) (V-W)
  have size' := size_via_dot (V-W)
  change d^2 ≤ _ at size'
  change _ ≤ 4 * (d * d) at hi'
  have nul : Geod.bil g V V = 0 := hv.norm_null
  change -Geod.bil g V W ∈ Set.Icc (0.2 * d^2) (80 * d^2)
  rw [Set.mem_Icc]
  ksolve [p, q, lo, hi, hi', size', nul, square f.symm V W]

private theorem clear (a : Apart x g h v w δ)
    (f : Frame s x g) (f' : Frame t x h) (hv : Ray g v) (hw : Ray h w)
    {z : K} (e : |z - Geod.bil g (dir v) (dir w)| ≤ 1e-17 * δ^2) :
    Clear δ v w z := by
  let d := size (dir v - dir w)
  have p : 1e-12 * δ^2 ≤ d^2 := by
    have sep : 1e-6 * δ ≤ d := a.separate f f' hv hw
    ksolve [a.pos, sep]
  have q : d^2 ≤ 16 := by
    have r : d ≤ _ := (diff_le ..).trans (add_le_add (f.size_dir hv) (f'.size_dir hw))
    ksolve [r, show 0 ≤ d from size_nonneg _]
  have h : 0.1 * d^2 ≤ -z ∧ -z ≤ 100 * d^2 := by
    have b : 0.2 * d^2 ≤ _ ∧ _ ≤ 80 * d^2 := a.pair f f' hv hw
    ksolve [e, p, b]
  exact ⟨by ksolve [p, h], by ksolve [q, h], h.1, h.2⟩

theorem ring (a : Apart x g h v w δ)
    (f : Frame s x g) (f' : Frame t x h) (hv : Ray g v) (hw : Ray h w) :
    Clear δ v w (Geod.bil g (dir v) (dir w)) :=
  a.clear f f' hv hw (by ksolve [])

/-- Substitute for the first covector in the pairing, e.g. an
approximate description of a suitably rescaled tile gradient. -/
theorem chime (a : Apart x g h v w δ)
    (f : Frame s x g) (f' : Frame t x h) (hv : Ray g v) (hw : Ray h w) {k : K4} {c : K}
    (hk : size (c • k - g *ᵥ dir v) ≤ 1e-20 * δ^2) :
    Clear δ v w (c * (k ⬝ᵥ dir w)) := by
  refine a.clear f f' hv hw ?_
  rw [bil_commute f.symm, Geod.bil, dotProduct_comm (dir w),
    ← smul_eq_mul, ← smul_dotProduct, ← sub_dotProduct]
  ksolve [dot_le (c • k - g *ᵥ dir v) (dir w),
    mul_le_mul hk (f'.size_dir hw) (size_nonneg _) (by ksolve [])]

end Apart

section Pricing
omit [GenericTheory]
variable {z : K}

theorem Clear.low (c : Clear δ v w z) {p : ℝ} (h : Low p δ) : Low (2*p) z := by
  have t : Price 0 (1e18 : K) := by
    rw [show (1e18 : K) = (↑(10^18 : ℕ)) by norm_num]
    exact Price.natCast _
  have e : Low (2*p) ((1e18 : K)⁻¹ * δ^2) := by
    simpa using (t.inv (by ksolve [])).mul (h.pow 2)
  exact e.of_abs_le (by ksolve [c.lower])

theorem Clear.price (c : Clear δ v w z) : Price 0 z := by
  have t : Price 0 (1e4 : K) := by
    rw [show (1e4 : K) = (↑(10^4 : ℕ)) by norm_num]
    exact Price.natCast _
  exact t.of_abs_le (by ksolve [c.upper])

theorem Clear.exact_zero (c : Clear δ v w z) (h : Low 0 δ) : ExactPrice 0 z :=
  ⟨c.price, by simpa only [mul_zero] using c.low h⟩

end Pricing

/-! ## The scanner -/

/-- Data at a unit scan. -/
structure ScanInfo (s : K) (x : K4) (g : M) (ξ : KV 3) : Prop where
  root : OpticK.root g ξ ∈ Set.Icc 0.1 1
  tangent : |ksp x ⬝ᵥ ξ| ≤ 0.01 →
    OpticK.root g ξ ∈ Set.Icc 0.54 0.61
  sharp : |srad x - 3| ≤ 10*s → |ksp x ⬝ᵥ ξ| ≤ 10*s →
    |OpticK.root g ξ - K.sqrt 27 / 9| ≤ 1e5*s ∧
    size (g⁻¹ *ᵥ scan g ξ - ktx (K.sqrt 27 / 3) ξ) ≤ 1e6*s
  bound : scan g ξ ⬝ᵥ scan g ξ ≤ 2
  time : (g⁻¹ *ᵥ scan g ξ) 0 ∈ Set.Icc 0.1 10
  ray : Ray g (g⁻¹ *ᵥ scan g ξ)
  ratio : peg x g (g⁻¹ *ᵥ scan g ξ) = scanPeg x g ξ

/-- Bounds at a scan direction separated from another ray in ratio. -/
structure ScanGap (g : M) (v : K4) (ξ : KV 3) (δ : K) : Prop where
  hard : 1e-20 * δ^2 * |v 0| ≤ |scan g ξ ⬝ᵥ v|
  tile {k : K4} {c : K} : size (c • k - g *ᵥ dir v) ≤ 1e-20 * δ^2 →
    1e-20 * δ^2 ≤ |c * (scan g ξ ⬝ᵥ (g⁻¹ *ᵥ k))|

variable {ξ : KV 3} {e : K}

omit [GenericTheory] in
private theorem radial_ktx (x : K4) (e : K) (ξ : KV 3) :
    dr x ⬝ᵥ ktx e ξ = (srad x)⁻¹ * (ksp x ⬝ᵥ ξ) := by
  rw [dr, ktx_dot, smul_dotProduct, smul_eq_mul, zero_mul, zero_add]

namespace Frame

omit [GenericTheory] in
private theorem radial_ktx_le (f : Frame s x g) (e : K) (ξ : KV 3) :
    |dr x ⬝ᵥ ktx e ξ| ≤ |ksp x ⬝ᵥ ξ| := by
  rw [radial_ktx, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (by ksolve [f.radii])

/-- Quadratic estimate for null covectors. -/
private theorem dual_upper (f : Frame s x g)
    (hn : Geod.bil g⁻¹ (ktx e ξ) (ktx e ξ) = 0) :
    e^2 ≤ 0.35 * (ξ ⬝ᵥ ξ) := by
  obtain ⟨⟨lo,_⟩,l,_⟩ := f.coefficients
  have k := form_err f.dual (ktx e ξ)
  rw [hn, ktx_dot, show ktx e ξ 0 = e from rfl] at k
  have tt := mul_le_mul_of_nonneg_right f.small (dot_nn (ktx e ξ))
  rw [ktx_dot] at tt
  ksolve [k, tt, mul_le_mul_of_nonneg_right lo (sq_nonneg e),
    mul_le_mul_of_nonneg_right l (sq_nonneg (dr x ⬝ᵥ ktx e ξ))]

/-- Error near tangency, including a quadratic error in spatial radial momentum. -/
private theorem dual_err (f : Frame s x g)
    (hn : Geod.bil g⁻¹ (ktx e ξ) (ktx e ξ) = 0) :
    |(1+A x) * e^2 - (ξ ⬝ᵥ ξ)| ≤ 2200*s * (ξ ⬝ᵥ ξ) + (ksp x ⬝ᵥ ξ)^2 := by
  have k := form_err f.dual (ktx e ξ)
  rw [hn, ktx_dot, show ktx e ξ 0 = e from rfl] at k
  have err : |B x * (dr x ⬝ᵥ ktx e ξ)^2| ≤ (ksp x ⬝ᵥ ξ)^2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg (dr x ⬝ᵥ ktx e ξ))]
    apply le_trans (mul_le_of_le_one_left (sq_nonneg _) (by ksolve [f.coefficients.2]))
    exact sq_le_sq.mpr (f.radial_ktx_le ..)
  ksolve [k, err, mul_le_mul_of_nonneg_left (f.dual_upper hn) f.nonneg,
    mul_nonneg f.nonneg (dot_nn ξ)]

theorem tangent (f : Frame s x g)
    (hn : Geod.bil g⁻¹ (ktx e ξ) (ktx e ξ) = 0)
    (hr : |ksp x ⬝ᵥ ξ| ≤ 0.01 * K.sqrt (ξ ⬝ᵥ ξ)) :
    |e| ∈ Set.Icc (0.54 * K.sqrt (ξ ⬝ᵥ ξ)) (0.61 * K.sqrt (ξ ⬝ᵥ ξ)) := by
  have lo : 0.30 * (ξ ⬝ᵥ ξ) ≤ e^2 := by
    have rr := pow_le_pow_left₀ (abs_nonneg _) hr 2
    rw [sq_abs] at rr
    ksolve [rr, dot_nn ξ, f.dual_err hn,
      mul_le_mul_of_nonneg_right f.small (dot_nn ξ),
      mul_le_mul_of_nonneg_right f.coefficients.1.2 (sq_nonneg e)]
  rw [Set.mem_Icc]
  ksolve [lo, f.dual_upper hn, dot_nn ξ]

end Frame

section Branch
omit [GenericTheory]

private theorem move_time (ξ : KV 3) (a b : K) :
    ktx a ξ - b • dt = ktx (a-b) ξ := by
  funext i
  cases i using Fin.cases
  · simp [ktx, show dt 0 = (1:K) from rfl]
  · rename_i i
    have z : dt i.succ = (0:K) := by fin_cases i <;> rfl
    simp [ktx, z]

private theorem dt_time (g : M) : (g *ᵥ dt) 0 = g 0 0 := by
  rw [← dt_dot (g 0), dotProduct_comm dt]
  rfl

private theorem quadratic {a c : K} (ha : a < 0) (hc : 0 < c) (b : K) :
    let e := (b - K.sqrt (b^2 - a*c)) / a
    0 < e ∧ c - 2 * (e*b) + e * (e*a) = 0 := by
  have ac := mul_neg_of_neg_of_pos ha hc
  have r : b < K.sqrt (b^2 - a*c) := by ksolve [ac]
  intro e
  refine ⟨div_pos_of_neg_of_neg (sub_neg.mpr r) ha, ?_⟩
  apply mul_left_cancel₀ (ne_of_lt ha)
  have z : K.sqrt (b^2 - a*c) = b - e*a := by
    rw [show e*a = _ from div_mul_cancel₀ _ (ne_of_lt ha)]
    exact (sub_sub_cancel _ _).symm
  have h := K.sq_sqrt (sub_nonneg.mpr (ac.le.trans (sq_nonneg b)))
  rw [z] at h
  ksolve [h]

end Branch

namespace Frame

theorem inv_time (f : Frame s x g) : g⁻¹ 0 0 < 0 := by
  have q := form_time_err (v := dt) f.dual
  rw [dt_time, show dt 0 = (1:K) from rfl] at q
  ksolve [q, f.coefficients.1, mul_le_mul f.small dt_size (size_nonneg _) (by ksolve [])]

theorem scan_null (f : Frame s x g) (hξ : ξ ⬝ᵥ ξ = 1) :
    0 < OpticK.root g ξ ∧ Geod.bil g⁻¹ (scan g ξ) (scan g ξ) = 0 := by
  let p := ktx 0 ξ
  have k := f.coercive_inv (ktx 0 ξ)
  rw [ktx_dot, hξ, show ktx 0 ξ 0 = 0 from rfl] at k
  have c : 0 < Geod.bil g⁻¹ (ktx 0 ξ) (ktx 0 ξ) := by ksolve [k]
  obtain ⟨pos, eq⟩ := quadratic f.inv_time c ((g⁻¹ *ᵥ p) 0)
  refine ⟨pos, ?_⟩
  let e := OpticK.root g ξ
  have m : scan g ξ = p - e • dt := by
    unfold p; rw [move_time, zero_sub]; rfl
  rw [m, square f.symm.inv, bil_commute f.symm.inv p (e • dt)]
  simp only [Geod.bil, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
    dt_dot, dt_time, smul_eq_mul]
  exact eq

private theorem root_abs (f : Frame s x g) (hξ : ξ ⬝ᵥ ξ = 1) :
    0.1 ≤ OpticK.root g ξ ∧ OpticK.root g ξ ≤ 1 := by
  obtain ⟨pos, eq⟩ := f.scan_null hξ
  have k := f.coercive_inv (scan g ξ)
  rw [eq, scan, ktx_dot, hξ, show ktx (-OpticK.root g ξ) ξ 0 = -OpticK.root g ξ from rfl] at k
  have h := f.dual_upper eq
  ksolve [pos, k, h, hξ]

private theorem scan_dot (f : Frame s x g) (hξ : ξ ⬝ᵥ ξ = 1) :
    scan g ξ ⬝ᵥ scan g ξ ≤ 2 := by
  rw [scan, ktx_dot, hξ]; ksolve [f.root_abs hξ]

private theorem scan_size (f : Frame s x g) (hξ : ξ ⬝ᵥ ξ = 1) :
    size (scan g ξ) ≤ 2 := by
  ksolve [size_via_dot (scan g ξ), f.scan_dot hξ]

/-- At a near-tangential scan close to `r = 3`.
We use only the zeroth-order pointwise accuracy of the slate. -/
private theorem quartz (f : Frame s x g) (hξ : ξ ⬝ᵥ ξ = 1)
    (hr : |srad x - 3| ≤ 10*s) (ht : |ksp x ⬝ᵥ ξ| ≤ 10*s) :
    |OpticK.root g ξ - K.sqrt 27 / 9| ≤ 1e5*s ∧
    size (g⁻¹ *ᵥ scan g ξ - ktx (K.sqrt 27 / 3) ξ) ≤ 1e6*s := by
  have ac : |A x - 2| ≤ 100*s := by unfold A; ksolve [f.radii, hr]
  obtain ⟨pos, eq⟩ := f.scan_null hξ
  have root := f.root_abs hξ
  have sq : |3 * (OpticK.root g ξ)^2 - 1| ≤ 3000*s := by
    have k := f.dual_err eq
    rw [hξ] at k
    have r : |(A x - 2) * (OpticK.root g ξ)^2| ≤ 100*s := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg (OpticK.root g ξ))]
      exact (mul_le_of_le_one_right (abs_nonneg _) (by ksolve [root])).trans ac
    have t : (ksp x ⬝ᵥ ξ)^2 ≤ 100*s := by ksolve [ht, f.small, f.nonneg]
    ksolve [r, k, t, f.nonneg]
  have err : |OpticK.root g ξ - K.sqrt 27 / 9| ≤ 1e5*s := by
    have r : 0.5 ≤ K.sqrt 27 / 9 := by ksolve []
    ksolve [sq, pos, r, f.nonneg]
  refine ⟨err, ?_⟩
  have time : |-(OpticK.root g ξ) - (2+A x) * (scan g ξ) 0 - K.sqrt 27 / 3| ≤ 5e5*s := by
    rw [show (scan g ξ) 0 = -(OpticK.root g ξ) from rfl]
    ksolve [ac, err, root]
  let F := form x (-B x) (2+A x)
  let p := scan g ξ
  let e := -OpticK.root g ξ - (2+A x) * p 0 - K.sqrt 27 / 3
  let b := -B x * (dr x ⬝ᵥ p)
  have E : F *ᵥ p - ktx (K.sqrt 27 / 3) ξ = e • dt + b • dr x := by
    have E' : p - ((2+A x) * p 0) • dt - e • dt = ktx (K.sqrt 27 / 3) ξ := by
      nth_rw 1 [show p = ktx (-OpticK.root g ξ) ξ from rfl]
      rw [move_time, move_time]
      exact congrArg (fun t => ktx t ξ) (sub_sub_cancel ..)
    unfold F
    rw [← E', form_apply, add_sub_right_comm p, add_sub_right_comm, sub_sub_cancel]
  have h₁ : size ((g⁻¹ - F) *ᵥ p) ≤ 1e3*s := by
    have q := mul_le_mul f.dual (f.scan_size hξ) (size_nonneg _) (by ksolve [f.nonneg])
    refine (apply_le ..).trans ?_
    unfold F p; ksolve [q, f.nonneg]
  have h₂ : size (e • dt) ≤ 5e5*s := by
    rw [size_smul]
    exact (mul_le_of_le_one_right (abs_nonneg _) dt_size).trans time
  have h₃ : size (b • dr x) ≤ 10*s := by
    rw [size_smul]
    refine (mul_le_of_le_one_right (abs_nonneg _) f.radial_size).trans ?_
    unfold b
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by ksolve [f.coefficients.2])).trans
      ((f.radial_ktx_le ..).trans ht)
  have all := add_le_add h₁ ((size_add_le ..).trans (add_le_add h₂ h₃))
  change size (g⁻¹ *ᵥ p - ktx (K.sqrt 27 / 3) ξ) ≤ _
  rw [← sub_add_sub_cancel (g⁻¹ *ᵥ p) (F *ᵥ p), ← Matrix.sub_mulVec, E]
  exact ((size_add_le ..).trans all).trans (by ksolve [f.nonneg])

theorem scan_info (f : Frame s x g) (hξ : ξ ⬝ᵥ ξ = 1) : ScanInfo s x g ξ := by
  obtain ⟨pos, null⟩ := f.scan_null hξ
  have root := f.root_abs hξ
  have time : 0.1 ≤ (g⁻¹ *ᵥ scan g ξ) 0 ∧ (g⁻¹ *ᵥ scan g ξ) 0 ≤ 10 := by
    have k := form_time_err (v := scan g ξ) f.dual
    rw [show (scan g ξ) 0 = -(OpticK.root g ξ) from rfl] at k
    ksolve [k, root, f.coefficients.1,
      mul_le_mul f.small (f.scan_size hξ) (size_nonneg _) (by ksolve [])]
  refine ⟨root, ?_, f.quartz hξ, f.scan_dot hξ, time, ⟨by ksolve [time.1], ?_⟩, ?_⟩
  · intro hr
    have u := f.tangent null
    rw [hξ, K.sqrt_one, mul_one, mul_one, mul_one, abs_neg, abs_of_pos pos] at u
    exact u hr
  · rw [Geod.bil, f.raise, dotProduct_comm]
    exact null
  · unfold peg
    rw [f.raise]
    rfl

theorem scan_gap (f : Frame s x g)
    (hξ : ξ ⬝ᵥ ξ = 1) (hv : Ray g v) (pos : 0 < δ) (le : δ ≤ 1)
    (gap : δ ≤ |peg x g v - scanPeg x g ξ|) :
    ScanGap g v ξ δ := by
  let p := scan g ξ
  let w := g⁻¹ *ᵥ p
  have info := f.scan_info hξ
  have hw : Ray g w := info.ray
  have a : Apart x g g v w δ := by
    refine ⟨pos, le, ?_, Or.inr ?_⟩
    · rw [sub_self, size_zero]; ksolve []
    · rwa [← info.ratio] at gap
  have mv : g *ᵥ w = p := f.raise _
  have charge {q : K} (hq : Clear δ v w q) :
      1e-20 * δ^2 ≤ |w 0 * q| := by
    have t : 0.1 ≤ |w 0| := info.time.1.trans (le_abs_self _)
    rw [abs_mul]
    ksolve [mul_le_mul t hq.lower (by ksolve []) (abs_nonneg _)]
  constructor
  · have u := charge (a.ring f f hv hw)
    rw [Geod.bil, ← smul_eq_mul (w 0), ← dotProduct_smul, ← Matrix.mulVec_smul,
      dir_restore hw.time, mv] at u
    refine (mul_le_mul_of_nonneg_right u (abs_nonneg (v 0))).trans ?_
    rw [mul_comm, ← abs_mul, ← smul_eq_mul, ← smul_dotProduct, dir_restore hv.time,
      dotProduct_comm]
  · intro k c hk
    rw [show scan g ξ = p from rfl, ← Geod.bil, bil_commute f.symm.inv]
    have u := charge (a.chime f f hv hw hk)
    rw [mul_left_comm (w 0), ← smul_eq_mul (w 0), ← dotProduct_smul,
      dir_restore hw.time] at u
    exact u

end Frame

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Heng
