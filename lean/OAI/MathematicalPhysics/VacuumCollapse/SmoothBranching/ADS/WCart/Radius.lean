module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WCart.FluxTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Real
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Radial transport for Cartan forms

For the recovery step we want radial gauge on the metric perturbation
if the primitive has radial gauge and is zero at the wall. Along a ray
we show constancy of the relevant entry `skewConst` of the primitive
(an infinitesimal rotation in the radial plane). This uses

* radial gauge of a one-form ⇒ radial derivative of the pulled-back
  form is given by its exterior derivative;
* horizontality of that exterior derivative.

The radial plane is spanned by the spatial direction vector and the
position `n`; the derivative of the latter is proportional to the
former.

In the other direction, we want vanishing of a recovered gauge vector
along the ray. The relevant transport is `gaugeConst`.

Here are the derivative identities over any local calculus as well as
integrated versions in the real case.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WCart

set_option autoImplicit false

@[expose] public section

noncomputable section

open Matrix Cal Collar Ext Filter
open FG (Disk RadialVar base)
open Hyp (V5 M5)

section

variable {F E : Type} [Field F] [Field E] [Algebra F E]

local notation "φ" => algebraMap F E

theorem Skew.swap {A : M5 E} (h : Skew A) (v w : V5 E) :
    v ⬝ᵥ A *ᵥ w = -(w ⬝ᵥ A *ᵥ v) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, h, neg_mulVec, neg_dotProduct, dotProduct_comm]

theorem Skew.self [CharZero E] {A : M5 E} (h : Skew A) (v : V5 E) :
    v ⬝ᵥ A *ᵥ v = 0 :=
  self_eq_neg.mp (h.swap v v)

theorem Skew1.eval1 {a : Form1 E} (h : Skew1 a) (T : V4 F) :
    Skew (eval1 a T) := by
  simp [Skew, WCart.eval1, transpose_sum, show ∀ i, (a i)ᵀ = -(a i) from h]

theorem map_eta : Hyp.eta.map φ = Hyp.eta := by
  rw [Hyp.eta, Hyp.eta, diagonal_map (map_zero φ)]
  congr 1
  funext i
  cases i using Fin.cases with
  | zero => simp [Hyp.pair]
  | succ i => cases i using Fin.cases <;> simp [Hyp.pair, put_succ]

namespace Radius

/-- Along a ray; also how we push tangent vectors. -/
def ray (t : F) (w : V3 F) (r : F) : V4 F :=
  put t (r • w)

/-- Radial vector. -/
def rayV (x : V4 F) : V4 F :=
  put 0 (tail x)

theorem rayV_apply (x : V4 F) (i) :
    rayV x i = if i = 0 then 0 else x i := by
  cases i using Fin.cases <;> simp [rayV, put_succ, tail]

theorem rayV_neg (x : V4 F) : rayV x = -Hyp.vsharp x := by
  funext i
  cases i using Fin.cases <;> simp [rayV, Hyp.vsharp, put_succ]

theorem ray_one (t : F) (w : V3 F) : ray t w 1 = put t w := by simp [ray]

theorem rayV_ray (t r : F) (w : V3 F) : rayV (ray t w r) = r • put 0 w := by
  funext i
  cases i using Fin.cases <;> simp [rayV, ray, put_succ]

/-! ## Transport of a form in radial gauge -/

section

variable [LinearOrder F] [IsStrictOrderedRing F] [Streets F] [Spots F F]
  [City F] [Laws F F]
  [Spots F E] [Laws F E]

variable {t r : F} {w : V3 F}

theorem nice_ray :
    niceAtV (ray t w) r := by
  intro i
  cases i using Fin.cases with
  | zero => exact niceAt.const _
  | succ i =>
    simp only [ray, put_succ, Pi.smul_apply, smul_eq_mul]
    exact niceAt.id.mul (niceAt.const _)

theorem dot_ray :
    dotV (ray t w) r = put 0 w := by
  funext i
  cases i using Fin.cases
  · exact dot_const _
  · simp only [dotV, ray, put_succ, Pi.smul_apply, smul_eq_mul]
    rw [dot_mul niceAt.id (niceAt.const _), dot_id, dot_const, mul_zero, one_mul, add_zero]

theorem dot_comp_ray {f : V4 F → E} (hf : nice f (ray t w r)) :
    r • dot (fun s => f (ray t w s)) r =
      ∑ i, rayV (ray t w r) i • D i f (ray t w r) := by
  rw [dot_compV hf nice_ray, rayV_ray, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← dot_ray (r := r) (t := t), Pi.smul_apply, smul_assoc]
  rfl

theorem rayV_D {f : V4 F → V4 E} {x : V4 F} (hf : niceV f x)
    (h : ∀ᶠ y in hood x, ∑ i, rayV y i • f y i = 0) (j : Fin 4) :
    ∑ i, rayV x i • D j (fun y => f y i) x = -(if j = 0 then 0 else f x j) := by
  have nr (i) : nice (fun y => rayV y i) x := by
    simp only [rayV_apply]; split; exact nice_const _; exact nice_proj _
  have e := D_congr (nice_sum fun i => (nr i).smul (hf i)) (g := fun _ => 0) h j
  rw [D_sum (fun i => (nr i).smul (hf i)), D_const] at e
  have d (i) : D j (fun y => rayV y i) x • f x i =
      if j = i then (if i = 0 then 0 else f x i) else 0 := by
    simp only [rayV_apply]
    by_cases hi : i = 0
    · simp [hi, D_const]
    · simp [hi, D_proj, ite_smul]
  simp_rw [D_smul (nr _) (hf _), d] at e
  rw [eq_neg_iff_add_eq_zero, add_comm]
  simpa [Finset.sum_add_distrib] using e

theorem transport {f : V4 F → V4 E} (hf : niceV f (ray t w r))
    (h : ∀ᶠ y in hood (ray t w r), ∑ i, rayV y i • f y i = 0) (s : F) (v : V3 F) :
    r • dot (fun p => ∑ j, ray s v p j • f (ray t w p) j) r =
      ∑ j, ray s v r j • ∑ i,
        rayV (ray t w r) i • (D i (fun y => f y j) (ray t w r) -
          D j (fun y => f y i) (ray t w r)) := by
  rw [dot_sum (fun j => (nice_ray j).smul ((hf j).compAt nice_ray)), Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [smul_sub (rayV _ _), Finset.sum_sub_distrib]
  rw [rayV_D hf h, sub_neg_eq_add, ← dot_comp_ray (hf j),
    dot_smul (nice_ray j) ((hf j).compAt nice_ray), smul_add, smul_add,
    smul_comm (ray s v r j) r, add_comm]
  congr 1
  have e : r • dot (fun p => ray s v p j) r = rayV (ray s v r) j := by
    change r • dotV (ray s v) r j = _
    rw [dot_ray, rayV_ray]; rfl
  rw [← smul_assoc, e, rayV_apply]
  split <;> simp

variable {a : V4 F → Form1 E}

theorem nice_eval (ha : nice1 a (ray t w r)) (s : F) (v : V3 F) :
    niceAtM (fun p => eval1 (a (ray t w p)) (ray s v p)) r := by
  intro i j
  simp only [eval1, Matrix.sum_apply, Matrix.smul_apply]
  exact niceAt_sum fun k => (nice_ray k).smul ((ha k i j).compAt nice_ray)

theorem transportM (ha : nice1 a (ray t w r))
    (h : ∀ᶠ y in hood (ray t w r), Radial a y) (s : F) (v : V3 F) :
    r • dotM (fun p => eval1 (a (ray t w p)) (ray s v p)) r =
      ∑ j, ray s v r j • ∑ i, rayV (ray t w r) i • d1 a (ray t w r) i j := by
  ext k l
  simp only [dotM_apply, eval1, Matrix.sum_apply, Matrix.smul_apply]
  refine transport (f := fun y i => a y i k l) (fun i => ha i k l) ?_ s v
  filter_upwards [h] with y hy
  have e := congrArg (fun A : M5 E => A k l) hy
  simpa [eval1, rayV, Matrix.sum_apply] using e

end

/-! ## Radial plane and seed -/

theorem map_mulVec {α β : Type} [Fintype β] (A : Matrix α β F) (v : β → F) :
    A.map φ *ᵥ (φ ∘ v) = φ ∘ (A *ᵥ v) :=
  funext fun _ => ((φ).map_mulVec A v _).symm

theorem map_smulV {α : Type} (v : α → F) (c : F) :
    φ ∘ (c • v) = c • (φ ∘ v) := by
  funext
  simp [Algebra.smul_def]

/-- The spatial direction in ambient space. -/
def sp (v : V3 F) := Hyp.pair 0 0 v

theorem sp_smul (c : F) (v : V3 F) : sp (c • v) = c • sp v := by
  funext i
  cases i using Fin.cases with
  | zero => simp [sp, Hyp.pair]
  | succ i => cases i using Fin.cases <;> simp [sp, Hyp.pair, put_succ]

theorem sp_ray (t : F) (w : V3 F) (r : F) :
    sp (Hyp.spatial (ray t w r)) =
      (factor (r • w) * r) • sp w := by
  simp [Hyp.spatial, ray, smul_smul, sp_smul]

variable [Cal.Circle F]

theorem seed_eval (x : V4 F) (a : Form1 E) (T : V4 F) (i) :
    (seedAt x a *ᵥ (φ ∘ T)) i =
      (φ ∘ T) ⬝ᵥ pitch x (a i) + pitch x (eval1 a T) i := by
  simp only [eval1, pitch, sum_mulVec, smul_mulVec, mulVec_sum, mulVec_smul, Finset.sum_apply]
  rw [show (seedAt x a *ᵥ _) i = _ from dotProduct_comm (seedAt x a i) _]
  simp only [seedAt, dotProduct, of_apply, Function.comp_apply, pitch, mul_add,
    Pi.smul_apply, Algebra.smul_def, Finset.sum_add_distrib]

variable [LinearOrder F] [IsStrictOrderedRing F] [Streets F] [Spots F F]
  [City F] [Laws F F] [CircleLaw F] [Hyp.API]

theorem dn_ray (x : V4 F) :
    Hyp.dn x *ᵥ rayV x = z x • sp (Hyp.spatial x) := by
  rw [rayV_neg, mulVec_neg, Hyp.dn_radial, neg_sub]
  unfold Hyp.m Hyp.n
  rw [← smul_sub]
  congr 1
  funext i
  cases i using Fin.cases with
  | zero => simp [Hyp.pair, sp]
  | succ i => cases i using Fin.cases <;> simp [Hyp.pair, sp, put_succ]

theorem pitch_ray (x : V4 F) (B : M5 E) :
    (φ ∘ rayV x) ⬝ᵥ pitch x B =
      z x • ((φ ∘ sp (Hyp.spatial x)) ⬝ᵥ B *ᵥ (φ ∘ Hyp.n x)) := by
  rw [pitch, dotProduct_mulVec, vecMul_transpose, map_mulVec, dn_ray, map_smulV, smul_dotProduct]

variable {a : V4 F → Form1 E} {t r : F} {w : V3 F} {x : V4 F}

theorem radial (hr : r ≠ 0) (hrd : Radial a (ray t w r))
    (he : ∀ u, skewConst a t w u r = 0) :
    RadialVar (seed a) (ray t w r) := by
  let x := ray t w r
  have h (T : V4 F) :
      (φ ∘ sp w) ⬝ᵥ eval1 (a x) T *ᵥ (φ ∘ Hyp.n x) = 0 := by
    specialize he (put (T 0) (r⁻¹ • tail T))
    simp only [skewConst, put_zero, tail_put, smul_smul, mul_inv_cancel₀ hr, one_smul,
      put_tail] at he
    exact he
  change eval1 (a x) (rayV x) = 0 at hrd
  funext i
  change (seedAt x (a x) *ᵥ (φ ∘ rayV x)) i = 0
  have p := h (Pi.single i 1)
  simp [eval1, Pi.single_apply, ite_smul] at p
  rw [seed_eval, hrd, pitch_ray, sp_ray, map_smulV, smul_dotProduct, p]
  simp [pitch]

variable [Spots F E] [Laws F E]

theorem generator_z [Collar.Theory] (b : V4 F → M5 E) :
    WAction.dz E z x ⬝ᵥ generator b x = z x • rate b x := by
  have dz : WAction.dz E z x = φ ∘ Hyp.v x := by
    funext i
    rw [WAction.dz, D_map (nice_z _), Hyp.D_z]; rfl
  have m := (Hyp.isMetric_g x).isMetric
  have e : φ ∘ Hyp.vsharp x = -(φ ∘ rayV x) := by
    rw [rayV_neg]
    funext; simp
  rw [dz, generator, dotProduct_mulVec, ← mulVec_transpose, base, EE.inv_map _ m.isUnit_det,
    ← Matrix.transpose_map, m.inv_isSymm.eq, map_mulVec, Hyp.v_sharp, e, neg_dotProduct,
    pitch_ray, rate, smul_neg]
  rfl

theorem nice_n : niceAtV (fun p => φ ∘ Hyp.n (ray t w p)) r :=
  fun i => (nice_map (Hyp.nice_n _ i)).compAt nice_ray

theorem dot_n :
    r • dotV (fun p => φ ∘ Hyp.n (ray t w p)) r =
      z (ray t w r) • (φ ∘ sp (Hyp.spatial (ray t w r))) := by
  rw [← map_smulV, ← dn_ray, ← Hyp.jac_n]
  funext i
  simp only [Pi.smul_apply, dotV, Function.comp_apply]
  rw [dot_comp_ray (f := fun y => φ (Hyp.n y i))
    (nice_map (Hyp.nice_n _ i))]
  simp only [mulVec, dotProduct, map_sum, map_mul,
    D_map (Hyp.nice_n _ i), Algebra.smul_def]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem niceSkew (ha : nice1 a (ray t w r)) (u) :
    niceAt (skewConst a t w u) r :=
  (niceAtV.const _).dotProduct ((nice_eval ha (u 0) (tail u)).mulVec nice_n)

theorem dotSkew (hr : r ≠ 0) (ha : nice1 a (ray t w r)) (sk : Skew1 (a (ray t w r)))
    (hor : Horizontal (ray t w r) (d1 a (ray t w r)))
    (rad : ∀ᶠ y in hood (ray t w r), Radial a y) (u : V4 F) :
    dot (skewConst a t w u) r = 0 := by
  let := Algebra.charZero_of_charZero F E
  have hm := nice_eval ha (u 0) (tail u)
  change dot (fun p => (φ ∘ sp w) ⬝ᵥ eval1 (a (ray t w p)) (ray (u 0) (tail u) p) *ᵥ
      (φ ∘ Hyp.n (ray t w p))) r = 0
  rw [dot_dotProduct (niceAtV.const _) (hm.mulVec nice_n), dotV_const, zero_dotProduct,
    zero_add, dotV_mulVec hm nice_n]
  apply smul_right_injective _ hr
  dsimp only
  rw [smul_zero, ← dotProduct_smul, smul_add, ← smul_mulVec, transportM ha rad,
    ← mulVec_smul, dot_n, sp_ray, map_smulV]
  simp only [sum_mulVec, smul_mulVec, hor _ _, smul_zero, Finset.sum_const_zero, zero_add,
    mulVec_smul, dotProduct_smul, (sk.eval1 _).self]

/-! ## Vanishing of recovered gauge along rays

If h is radial, `alpha` kills the radial vector. We show that the
averaged `beta`, contracting its first index with that vector,
also kills it in either of the last two slots. This uses that
the ray is geodesic up to parametrization.

Hence, with the same contraction in the coordinate index,
`form h` kills both directions in the radial plane.
-/

private theorem geodesicF (hz : z x ≠ 0) :
    ∃ a : F, ∑ i, rayV x i • (Hyp.christMat g x i *ᵥ rayV x) = a • rayV x := by
  obtain ⟨a, ha⟩ := Hyp.christ_G_radial hz
  let c := (z x)⁻¹ * (Hyp.v x ⬝ᵥ Hyp.vsharp x)
  have d (i) : g x i ⬝ᵥ Hyp.vsharp x = Hyp.v x i := by
    change (g x *ᵥ _) i = _
    rw [← Hyp.v_sharp, mulVec_mulVec,
      mul_nonsing_inv _ (Hyp.isMetric_g x).isMetric.isUnit_det, one_mulVec]
  have e (i) : Hyp.christMat g x i *ᵥ Hyp.vsharp x =
      Hyp.christMat Hyp.G x i *ᵥ Hyp.vsharp x + c • Pi.single i 1 := by
    simp only [c, Hyp.christ_G hz, sub_mulVec, smul_mulVec, add_mulVec, one_mulVec,
      vecMulVec_mulVec, d, op_smul_eq_smul, add_sub_cancel_left, smul_smul, sub_add_cancel]
  refine ⟨-(a + c), ?_⟩
  simp only [rayV_neg, Pi.neg_apply, mulVec_neg, neg_smul_neg, e, smul_add, Finset.sum_add_distrib]
  simp only [sum_mulVec, smul_mulVec] at ha
  rw [ha, add_smul]
  funext i
  simp [Pi.single_apply, mul_comm]

variable [Algebra ℚ E]

theorem christ_base (i j k : Fin 4) :
    EE.Spot.christ (base E) x i j k = φ (EE.Spot.christ g x i j k) := by
  have hm := Hyp.isMetric_g x
  have d : EE.Spot.dm (base E) x = fun l => (EE.Spot.dm g x l).map φ := by
    ext l a b
    exact D_map (hm.nice a b) l
  rw [EE.Spot.christ, d, base, EE.inv_map _ hm.isMetric.isUnit_det, EE.Spot.christ, EE.map_christ]

private theorem geodesic (hz : z x ≠ 0) :
    ∃ c : E, ∀ j, ∑ k, (φ ∘ rayV x) k * (∑ i, (φ ∘ rayV x) i *
      EE.Spot.christ (base E) x j k i) = c * (φ ∘ rayV x) j := by
  obtain ⟨a, ha⟩ := geodesicF hz
  refine ⟨φ a, fun j => ?_⟩
  simpa [mulVec, dotProduct, Hyp.christMat, christ_base, mul_comm] using
    congrArg (φ) (congrFun ha j)

private theorem radial_nabla (hz : z x ≠ 0) {A : Disk F E} (ha : niceM A x)
    (hc : ∀ᶠ y in hood x, (A y)ᵀ *ᵥ (φ ∘ rayV y) = 0)
    (hr : A x *ᵥ (φ ∘ rayV x) = 0) :
    let R := φ ∘ rayV x
    let M (k j) := ∑ i, R i * EE.Spot.nabla (base E) A x k i j
    (∀ k, ∑ j, M k j * R j = 0) ∧ (∀ j, ∑ k, M k j * R k = 0) := by
  intro R M
  -- Contracting the first tensor index in ∇A leaves both other slots tangential.
  -- Indeed, M = -A(∇R,-); now use ∇_R R proportional to R.
  let Γ := EE.Spot.christ (base E) x
  let V (k b) := ∑ i, R i * Γ b k i
  have h (j) : ∀ᶠ y in hood x, ∑ i, rayV y i • A y i j = 0 := by
    filter_upwards [hc] with y e
    simpa [mulVec, dotProduct, Algebra.smul_def, mul_comm] using congrFun e j
  have c (j) : ∑ i, R i * A x i j = 0 := by
    simpa only [R, Function.comp_apply, Algebra.smul_def] using hood_self (h j)
  have r (i) : ∑ j, A x i j * R j = 0 := congrFun hr i
  have d (k j) : ∑ i, R i * EE.Spot.dm A x k i j = -(if k = 0 then 0 else A x k j) := by
    simpa only [R, Function.comp_apply, Algebra.smul_def, EE.Spot.dm, of_apply] using
      rayV_D (f := fun y i => A y i j) (fun i => ha i j) (h j) k
  have m (k j) :
      M k j = -(if k = 0 then 0 else A x k j) - ∑ b, V k b * A x b j := by
    change (∑ i, R i * (EE.Spot.dm A x k i j -
      ∑ b, (Γ b k i * A x b j + Γ b k j * A x i b))) = _
    simp only [mul_sub, Finset.sum_sub_distrib, d, Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    calc
      _ = V k b * A x b j + Γ b k j * ∑ i, R i * A x i b := by
        simp only [V, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [c, mul_zero, add_zero]
  obtain ⟨p, hp⟩ := geodesic (E := E) hz
  change ∀ b, ∑ k, R k * V k b = p * R b at hp
  constructor
  · intro k
    simp only [m, sub_mul, neg_mul, Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_neg_distrib]
    rw [Finset.sum_comm (f := fun j b => V k b * A x b j * R j)]
    simp only [mul_assoc, ← Finset.mul_sum, r, mul_zero, Finset.sum_const_zero]
    split <;> simp [r]
  · intro j
    have r0 : R 0 = 0 := by simp [R, rayV_apply]
    have p1 (k) : M k j * R k = -(R k * A x k j) - ∑ b, R k * V k b * A x b j := by
      rw [mul_comm, m]
      simp only [mul_sub, mul_neg, mul_assoc, Finset.mul_sum]
      split
      · subst k; rw [r0]; simp
      · rfl
    simp only [p1, Finset.sum_sub_distrib, Finset.sum_neg_distrib, c]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hp]
    simp only [mul_assoc, ← Finset.mul_sum, c, mul_zero, neg_zero, sub_self]

variable [Collar.Theory] {h : Disk F E}

/-- The radial contraction of the primitive coefficients. -/
theorem alpha_beta_radial (hz : 0 < z x) (hh : FG.SymSide h x)
    (hrad : ∀ᶠ y in hood x, RadialVar h y) :
    let R := φ ∘ rayV x
    let B := ∑ i, R i • beta h x i
    (alpha h x)ᵀ *ᵥ R = 0 ∧ B *ᵥ R = 0 ∧ Bᵀ *ᵥ R = 0 := by
  intro R B
  have ha : niceM (alpha h) x :=
    (FG.OrderM.of_ne hz.ne' hh.nice 2).strip.smul (nice_const _)
  have hc : ∀ᶠ y in hood x, (alpha h y)ᵀ *ᵥ (φ ∘ rayV y) = 0 := by
    have hs := hh.symm
    rw [FG.side_of_pos hz] at hs
    filter_upwards [hrad, (nice_z x).eventually_ne hz.ne', hs] with y hr hy s
    change h y *ᵥ (φ ∘ rayV y) = 0 at hr
    simp only [alpha, FG.stripM_of_ne hy, transpose_smul, s.eq, smul_mulVec, hr, smul_zero]
  have hr : alpha h x *ᵥ R = 0 := by
    have hx := hood_self hrad
    have : h x *ᵥ R = 0 := hx
    simp only [alpha, FG.stripM_of_ne hz.ne', smul_mulVec, this, smul_zero]
  have hc₀ := hood_self hc
  let M : M4 E := of fun k j => ∑ i, R i * EE.Spot.nabla (base E) (alpha h) x k i j
  obtain ⟨m₁, m₂⟩ := radial_nabla hz.ne' ha hc hr
  have c (j) : ∑ i, R i * alpha h x i j = 0 := by
    simpa [mulVec, dotProduct, R, mul_comm] using congrFun hc₀ j
  have hB : B = φ (z x) • (Mᵀ - M) := by
    have v : alpha h x *ᵥ (φ ∘ Hyp.vsharp x) = 0 := by
      rw [show (φ ∘ Hyp.vsharp x) = -R by funext; simp [R, rayV_neg], mulVec_neg, hr, neg_zero]
    ext j k
    simp only [B, beta, v, M, Matrix.sum_apply, Matrix.sub_apply, Matrix.smul_apply,
      transpose_apply, of_apply, Pi.zero_apply, mul_zero, sub_zero, smul_eq_mul]
    simp only [mul_sub, mul_add, mul_left_comm (R _) (φ _), Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, c, mul_zero, add_zero]
  have a : M *ᵥ R = 0 := funext m₁
  have b : Mᵀ *ᵥ R = 0 := funext m₂
  refine ⟨hc₀, ?_⟩
  simp [hB, smul_mulVec, sub_mulVec, a, b]

section

omit [Spots F E] [Laws F E] [Algebra ℚ E] [Collar.Theory]

-- The plane containing the position n all along the ray:
-- spanned by n and dn(R) at one radius.

theorem n_plane (hz : z (ray t w r) ≠ 0) (hr : r ≠ 0) (s : F) :
    let x := ray t w r
    ∃ c : F, Hyp.n (ray t w s) = Hyp.n x + c • (Hyp.dn x *ᵥ rayV x) := by
  let f (p : F) := factor (p • w) * p
  have e (p : F) : Hyp.n (ray t w p) =
      Hyp.pair (Cal.Circle.cos t) (Cal.Circle.sin t) 0 + f p • sp w := by
    rw [← sp_ray t]
    funext i
    cases i using Fin.cases with
    | zero => simp [Hyp.n, sp, Hyp.pair, ray]
    | succ i => cases i using Fin.cases <;> simp [Hyp.n, sp, Hyp.pair, ray, put_succ]
  dsimp only
  refine ⟨(f s - f r) / (z (ray t w r) * f r), ?_⟩
  have h : f r ≠ 0 := mul_ne_zero (Hyp.factor_pos _).ne' hr
  rw [e, e, dn_ray, sp_ray, smul_smul, smul_smul, mul_assoc,
    div_mul_cancel₀ _ (mul_ne_zero hz h), sub_smul]
  abel

-- Therefore n from anywhere along the ray maps into the span of R.

theorem u_plane (hz : z (ray t w r) ≠ 0) (hr : r ≠ 0) (s : F) :
    let x := ray t w r
    let U := Hyp.eta * Hyp.dn x * (g x)⁻¹
    ∃ c : F, Uᵀ *ᵥ Hyp.n (ray t w s) = c • rayV x := by
  intro x U
  have m := (Hyp.isMetric_g x).isMetric
  have d : Uᵀ = (g x)⁻¹ * (Hyp.eta * Hyp.dn x)ᵀ := by
    unfold U
    rw [transpose_mul, m.inv_isSymm.eq]
  have u : (g x)⁻¹ *ᵥ Hyp.v x = -rayV x := by rw [Hyp.v_sharp, rayV_neg, neg_neg]
  have n : Uᵀ *ᵥ Hyp.n x = z x • rayV x := by
    rw [d, ← mulVec_mulVec, mulVec_transpose, ← vecMul_vecMul, Hyp.n_dn, mulVec_smul, u,
      neg_smul_neg]
  let p := Hyp.v x ⬝ᵥ rayV x
  have l : Uᵀ *ᵥ Hyp.dn x *ᵥ rayV x = (1 + p) • rayV x := by
    rw [d, ← mulVec_mulVec, mulVec_mulVec (rayV x), transpose_mul,
      show (Hyp.eta : M5 F)ᵀ = Hyp.eta by simp [Hyp.eta],
      Hyp.dn_metric, sub_mulVec, vecMulVec_mulVec, op_smul_eq_smul, mulVec_sub,
      mulVec_mulVec, nonsing_inv_mul _ m.isUnit_det, one_mulVec, mulVec_smul,
      u, smul_neg, sub_neg_eq_add, add_smul, one_smul]
  obtain ⟨a, ha⟩ := n_plane hz hr s
  refine ⟨z x + a * (1 + p), ?_⟩
  change Hyp.n (ray t w s) = Hyp.n x + a • (Hyp.dn x *ᵥ rayV x) at ha
  rw [ha, mulVec_add, n, mulVec_smul, l, smul_smul, ← add_smul]

theorem push_plane (hz : z (ray t w r) ≠ 0) (hr : r ≠ 0) (s : F) {A : M4 E} :
    let x := ray t w r
    let R := φ ∘ rayV x
    A *ᵥ R = 0 → Aᵀ *ᵥ R = 0 →
    push x A *ᵥ (φ ∘ Hyp.n (ray t w s)) = 0 := by
  intro x R h h'
  let P := φ ∘ Hyp.n (ray t w s)
  let N := Hyp.eta *ᵥ (φ ∘ Hyp.n x)
  let U := (Hyp.eta : M5 E) * (Hyp.dn x).map φ * (base E x)⁻¹
  let V := (φ (z x) / 2) • U - vecMulVec N (φ ∘ Hyp.vsharp x)
  obtain ⟨c, hc⟩ := u_plane hz hr s
  have e : Uᵀ *ᵥ P = c • R := by
    have m := (Hyp.isMetric_g x).isMetric
    have eu : U = ((Hyp.eta : M5 F) * Hyp.dn x * (g x)⁻¹).map φ := by
      unfold U
      rw [Matrix.map_mul, Matrix.map_mul, map_eta, base, EE.inv_map _ m.isUnit_det]
    rw [eu, ← transpose_map]
    exact (map_mulVec ..).trans ((congrArg (φ ∘ ·) hc).trans (map_smulV ..))
  have h₁ : A *ᵥ Uᵀ *ᵥ P = 0 := by rw [e, mulVec_smul, h, smul_zero]
  have h₂ : Aᵀ *ᵥ Vᵀ *ᵥ P = 0 := by
    have v : φ ∘ Hyp.vsharp x = -R := by funext; simp [R, rayV_neg]
    simp only [V, v, transpose_sub, transpose_smul, transpose_vecMulVec, sub_mulVec,
      smul_mulVec, e, mulVec_sub, vecMulVec_mulVec, op_smul_eq_smul, mulVec_smul, mulVec_neg,
      h', neg_zero, smul_zero, sub_self]
  change (V * A * Uᵀ - (V * A * Uᵀ)ᵀ) *ᵥ P = 0
  simp only [sub_mulVec, transpose_mul, transpose_transpose, ← mulVec_mulVec,
    h₁, h₂, mulVec_zero, sub_self]

end

theorem form_plane (hz : 0 < z (ray t w r)) (hr : r ≠ 0)
    (hh : FG.SymSide h (ray t w r))
    (hrad : ∀ᶠ y in hood (ray t w r), RadialVar h y) (s : F) :
    eval1 (form h (ray t w r)) (rayV (ray t w r)) *ᵥ (φ ∘ Hyp.n (ray t w s)) = 0 := by
  let x := ray t w r
  let R := φ ∘ rayV x
  let N := Hyp.eta *ᵥ (φ ∘ Hyp.n x)
  let U := (Hyp.eta : M5 E) * (Hyp.dn x).map φ * (base E x)⁻¹
  let B (i) := vecMulVec N (U *ᵥ alpha h x i)
  obtain ⟨hα, hβ, hβ'⟩ := alpha_beta_radial hz hh hrad
  have sα : ∑ i, R i • alpha h x i = 0 := by
    funext j
    change (∑ i, R i • alpha h x i) j = 0
    simpa [R, x, mulVec, dotProduct, mul_comm, -algebraMap_smul] using congrFun hα j
  have v : ∑ i, R i • (U *ᵥ alpha h x i) = 0 := by
    simp only [← mulVec_smul, ← mulVec_sum, sα, mulVec_zero]
  have a : ∑ i, R i • B i = 0 := by
    ext j k
    have e := congrFun v k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at e
    simp only [B, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul,
      mul_left_comm _ (N j), ← Finset.mul_sum, e, mul_zero, Matrix.zero_apply]
  let L : M4 E →ₗ[E] M5 E := { toFun := push x, map_add' := push_add x, map_smul' := push_smul x }
  have ea : eval1 (form h x) (rayV x) = L (∑ i, R i • beta h x i) := by
    rw [eval1]
    have e (i) : rayV x i • form h x i = R i • (B i - (B i)ᵀ + L (beta h x i)) := by
      change rayV x i • form h x i = φ (rayV x i) • form h x i
      rw [algebraMap_smul]
    simp only [e, smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← transpose_smul, ← transpose_sum, a, transpose_zero, sub_zero, zero_add,
      map_sum, map_smul]
  rw [ea]
  exact push_plane hz.ne' hr s hβ hβ'

variable {b : V4 F → M5 E}

omit [CircleLaw F] [Hyp.API] [Collar.Theory] [Algebra ℚ E] in
theorem niceGauge (hb : niceM b (ray t w r)) (s i) :
    niceAt (gaugeConst b t w s i) r := by
  have h : niceAtM (fun p => b (ray t w p)) r := fun _ _ => (hb _ _).compAt nice_ray
  exact h.mulVec (niceAtV.const _) i

theorem dotGauge (hz : 0 < z (ray t w r)) (hr : r ≠ 0) (hb : niceM b (ray t w r))
    (hh : FG.SymSide h (ray t w r))
    (db : d0 b (ray t w r) = form h (ray t w r))
    (hrad : ∀ᶠ y in hood (ray t w r), RadialVar h y)
    (s i) : dot (gaugeConst b t w s i) r = 0 := by
  have m : niceAtM (fun p => b (ray t w p)) r := fun _ _ => (hb _ _).compAt nice_ray
  let X := φ ∘ Hyp.n (ray t w s)
  have d : r • dotM (fun p => b (ray t w p)) r =
      eval1 (d0 b (ray t w r)) (rayV (ray t w r)) := by
    ext j k
    simp only [eval1, Matrix.sum_apply, Matrix.smul_apply]
    exact dot_comp_ray (hb j k)
  have e : r • dotV (fun p => b (ray t w p) *ᵥ X) r = 0 := by
    rw [dotV_mulVec m (niceAtV.const X), dotV_const, mulVec_zero, add_zero,
      ← smul_mulVec, d, db]
    exact form_plane hz hr hh hrad s
  exact congrFun ((smul_eq_zero.mp e).resolve_left hr) i

end Radius

end

open Radius

theorem z_ray {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {t r : F} {w : V3 F} (hw : w ⬝ᵥ w = 1) (hp : 0 < r) (hr : r < 1) :
    0 < z (ray t w r) := by
  rw [ray, z, tail_put, factor, smul_dotProduct, dotProduct_smul, hw, smul_eq_mul, smul_eq_mul,
    mul_one, sub_pos, lt_div_iff₀ (by positivity)]
  have := mul_lt_mul_of_pos_left hr hp
  linarith

/-! ## Integration along rays (real calculus) -/

open Set

private theorem ray_constant {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {r : ℝ} (hr : r ≤ 1) (zero : f 1 = 0)
    (h : ∀ p ∈ Icc r 1, niceAt f p)
    (d : ∀ p ∈ Ico r 1, dot f p = 0) :
    f r = 0 := by
  have s p hp := (niceAt_real.mp (h p hp)).differentiableAt
  rw [← zero]
  symm
  apply constant_of_has_deriv_right_zero (fun p hp => (s p hp).continuousAt.continuousWithinAt)
    _ 1 ⟨hr, le_rfl⟩
  intro p hp
  rw [← d p hp, dot_real]
  exact (s p ⟨hp.1, hp.2.le⟩).hasDerivAt.hasDerivWithinAt

variable {E : Type} [NormedField E] [NormedAlgebra ℝ E]
  [Cal.Circle ℝ] [CircleLaw ℝ] [Hyp.API]
  {t r : ℝ} {w : V3 ℝ}

theorem seed_radial_real {a : V4 ℝ → Form1 E} (hp : 0 < r) (hr : r ≤ 1)
    (ha : ∀ p ∈ Icc r 1, nice1 a (ray t w p)) (zero : a (put t w) = 0)
    (cond : ∀ p ∈ Ico r 1, let x := ray t w p
      Skew1 (a x) ∧ Horizontal x (d1 a x) ∧ (∀ᶠ y in hood x, Radial a y)) :
    RadialVar (seed a) (ray t w r) := by
  let : Laws ℝ E := laws_real
  rcases hr.eq_or_lt with rfl | h
  · simp [RadialVar, seed, ray_one, zero]
  have rd := hood_self (cond r ⟨le_rfl, h⟩).2.2
  apply radial hp.ne' rd
  intro u
  apply ray_constant hr _ (fun p i => niceSkew (ha p i) u)
  · intro p i
    obtain ⟨s, h', d⟩ := cond p i
    exact dotSkew (hp.trans_le i.1).ne' (ha p ⟨i.1, i.2.le⟩) s h' d _
  · simp [skewConst, zero, eval1]

theorem generator_zero_real [Collar.Theory] [Algebra ℚ E]
    {b : V4 ℝ → M5 E} {h : Disk ℝ E}
    (hw : w ⬝ᵥ w = 1) (hp : 0 < r) (hr : r ≤ 1)
    (hb : ∀ p ∈ Icc r 1, niceM b (ray t w p)) (zero : b (put t w) = 0)
    (cond : ∀ p ∈ Ico r 1, let x := ray t w p
      FG.SymSide h x ∧ d0 b x = form h x ∧ (∀ᶠ y in hood x, RadialVar h y)) :
    generator b (ray t w r) = 0 ∧ rate b (ray t w r) = 0 := by
  let : Laws ℝ E := laws_real
  have e : b (ray t w r) *ᵥ (algebraMap ℝ E ∘ Hyp.n (ray t w r)) = 0 := by
    funext i
    change gaugeConst b t w r i r = 0
    apply ray_constant hr _ (fun p l => niceGauge (hb p l) r i)
    · intro p l
      obtain ⟨hs, d, g⟩ := cond p l
      have hp' := hp.trans_le l.1
      exact dotGauge (z_ray hw hp' l.2) hp'.ne' (hb p ⟨l.1, l.2.le⟩) hs d g r i
    · simp [gaugeConst, zero]
  simp [generator, pitch, rate, e]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WCart
