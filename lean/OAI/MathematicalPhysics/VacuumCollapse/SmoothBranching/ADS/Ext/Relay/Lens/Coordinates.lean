module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Lens.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Core and leaf coordinates

Local identities in a strip shot, without estimates.

* `pack`, `unpack` between ruling coordinates and matrix columns.
* `Shot.ratio_eq`: leaf-to-core determinant ratio, by rank one.
* `Shot.Dual.rosen`: Rosen condition from the dual test.
* `Shot.screen_action`: reading the screen form on two launch variations.
* `Shot.jac_mul`, `Shot.opt_dot` as leaf derivatives.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Lens

set_option autoImplicit false

public section
noncomputable section

open DSL Wing ZoomCalc
open scoped Matrix

variable [Zoom]

/-- Column to ruling-coordinate vector. -/
@[expose] def unpack (v : K4) : Coord K :=
  (fun i => v i.castSucc, v 3)

/-- Inverse of `unpack`. -/
@[expose] def pack (a : Coord K) : K4 :=
  Fin.snoc a.1 a.2

theorem pack_cast (a : Coord K) (i : Fin 3) : pack a i.castSucc = a.1 i :=
  Fin.snoc_castSucc ..

theorem pack_last (a : Coord K) : pack a (Fin.last 3) = a.2 :=
  Fin.snoc_last ..

@[simp] theorem unpack_pack (a : Coord K) : unpack (pack a) = a :=
  Prod.ext (funext (pack_cast a)) (pack_last a)

@[simp] theorem pack_unpack (v : K4) : pack (unpack v) = v := by
  funext i
  exact Fin.lastCases (pack_last _) (pack_cast _) i

@[expose] def unpackEquiv : K4 ≃ₗ[K] Coord K where
  toFun := unpack
  invFun := pack
  left_inv := pack_unpack
  right_inv := unpack_pack
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem unpack_single (i : Fin 4) : unpack (Pi.single i 1) = unit i := by
  exact Prod.ext (funext fun _ => Pi.single_apply ..) (Pi.single_apply ..)

theorem unpack_eq (v : K4) : unpack v = ∑ i, v i • unit i := by
  change unpackEquiv v = _
  nth_rw 1 [show v = ∑ i, v i • Pi.single i (1 : K) from ?_]
  · rw [map_sum]
    exact Finset.sum_congr rfl fun i _ =>
      (map_smul unpackEquiv (v i) _).trans (congrArg _ (unpack_single i))
  · funext j
    simp [Pi.single_apply]

theorem unit_last : unit (3 : Fin 4) = ((0, 1) : Coord K) :=
  Prod.ext (funext fun i => ite_eq_right i.castSucc_ne_last) rfl

theorem apply_unpack {X : Type} [AddCommGroup X] [Module K X]
    (L : Coord K →ₗ[K] X) (v : K4) :
    L (unpack v) = ∑ i, v i • L (unit i) := by
  simp only [unpack_eq, map_sum, map_smul]

theorem apply_unpack_dot (L : Coord K →ₗ[K] K) (v : K4) :
    L (unpack v) = (fun i => L (unit i)) ⬝ᵥ v := by
  rw [dotProduct_comm]
  exact apply_unpack ..

theorem apply_unpack_vec {ι : Type} (L : Coord K →ₗ[K] (ι → K)) (v : K4) :
    L (unpack v) = (Matrix.of fun i j => L (unit j) i) *ᵥ v := by
  funext i
  exact apply_unpack_dot ((LinearMap.proj i).comp L) v

theorem unpack_arc {f : K → K4} (hf : Arc f) : Arc (fun t => unpack (f t)) :=
  hf.linear unpackEquiv.toLinearMap

theorem pack_arc {f : K → Coord K} (hf : Arc f) : Arc (fun t => pack (f t)) :=
  hf.linear unpackEquiv.symm.toLinearMap

theorem unpack_price {p} {v : K4} (hv : Price p v) : Price p (unpack v) :=
  Price.pair (a := fun i : Fin 3 => v i.castSucc) (fun _ => hv.apply _) (hv.apply 3)

theorem pack_price {p} {a : Coord K} (ha : Price p a) : Price p (pack a) := by
  intro i
  induction i using Fin.lastCases with
  | last => rw [pack_last]; exact ha.snd
  | cast i => rw [pack_cast]; exact ha.fst.apply i

theorem unit_price (i : Fin 4) : Price 0 (unit i) := by
  rw [← unpack_single]
  refine unpack_price fun j => ?_
  rw [Pi.single_apply]
  split
  · exact .one
  · exact .zero

/-! ## Rank one -/

section
variable {n : Type} [Fintype n] [DecidableEq n]
open Matrix

theorem det_rank (u v : n → K) : (1 + vecMulVec u v).det = 1 + v ⬝ᵥ u := by
  rw [← det_one_add_replicateCol_mul_replicateRow (ι := Unit),
    show replicateCol Unit u * replicateRow Unit v = vecMulVec u v from ?_]
  ext i j
  simp [mul_apply, vecMulVec]

theorem ratio_rank (A : Matrix n n K) (ha : A.det ≠ 0) (u v : n → K) :
    (A + vecMulVec u v).det / A.det = 1 + v ⬝ᵥ (A⁻¹ *ᵥ u) := by
  rw [div_eq_iff ha, mul_comm, ← det_rank, ← det_mul, mul_add, mul_one, mul_vecMulVec,
    mulVec_mulVec, A.mul_nonsing_inv (isUnit_iff_ne_zero.mpr ha), one_mulVec]

end

section
variable {A X Y : Type} [AddCommGroup A] [SMul K A] [Prices A] [PriceGroup A]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]

theorem difZ_left (f : X × Y → A) (x y v) :
    difZ f (x, y) (v, 0) = difZ (fun u => f (u, y)) x v := by
  refine difZ_congr_line (Filter.Eventually.of_forall fun t => ?_)
  change f (_, y + t • (0 : Y)) = _
  rw [smul_zero, add_zero]; rfl

theorem difZ_right (f : X × Y → A) (x y v) :
    difZ f (x, y) (0, v) = difZ (fun u => f (x, u)) y v := by
  refine difZ_congr_line (Filter.Eventually.of_forall fun t => ?_)
  change f (x + t • (0 : X), _) = _
  rw [smul_zero, add_zero]; rfl

end

open Filter
namespace Shot
variable (f : Shot K)

theorem leaf_last (a) : f.leaf a 3 = (0, 0, 1) := by
  rw [leaf, unit_last, difZ_dir_zero]

theorem jac_last (μ a i) : f.jac μ a i 3 = f.head μ a i := by
  rw [jac, Matrix.of_apply, leaf_last, difZ_right]
  rfl

theorem opt_last (μ a) : f.opt μ a 3 = 0 := by
  rw [opt, leaf_last, difZ_right, difZ_right]
  change difZ (fun _ => f.u μ a.1) _ _ = _
  rw [difZ_const]

variable [ArcTheory] {f} {a : Coord K}

theorem dif_pos (h : HolAt f.chart.pos a) (d) :
    difZ f.chart.pos a d = f.core a *ᵥ pack d :=
  (congrArg _ (unpack_pack d)).symm.trans (apply_unpack_vec h.difZLinear (pack d))

theorem dif_hit (h : HolAt (Function.uncurry f.hit) (0, a))
    (hm : f.hit 0 =ᶠ[nhdsZ a] f.chart.pos) (ν d) :
    difZ (Function.uncurry f.hit) (0, a) (ν, d) =
    difZ f.chart.pos a d + ν • difZ (fun μ => f.hit μ a) 0 1 := by
  have e : (ν, d) = (0, d) + ν • ((1, 0) : K × Coord K) := by
    simp [Prod.smul_mk]
  rw [e, h.difZ_dir_add, h.difZ_dir_smul, difZ_left, difZ_right, ← difZ_congr hm]
  rfl

theorem jac_eq (h : HolAt (Function.uncurry f.hit) (0, a))
    (hm : f.hit 0 =ᶠ[nhdsZ a] f.chart.pos) :
    f.jac 0 a = f.core a + Matrix.vecMulVec (difZ (fun μ => f.hit μ a) 0 1)
      (fun i => difZ f.tile a.1 (unit i).1) := by
  ext i j
  rw [jac, Matrix.of_apply, leaf, dif_hit h hm, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  rfl

/-- Determinant ratio in terms of the displacement correction.
Doesn't require a criterion on estimates. -/
theorem ratio_eq (h : HolAt (Function.uncurry f.hit) (0, a))
    (ht : HolAt f.tile a.1) (hm : f.hit 0 =ᶠ[nhdsZ a] f.chart.pos)
    (hd : (f.core a).det ≠ 0) :
    f.ratio a = 1 + difZ f.tile a.1 (f.correction a).1 := by
  rw [ratio, jac_eq h hm, ratio_rank _ hd]
  exact congrArg (1 + ·)
    (apply_unpack_dot (ht.difZLinear.comp (LinearMap.fst K _ _)) _).symm

omit [ArcTheory] in
theorem pack_correction (f : Shot K) (a) :
    pack (f.correction a) = (f.core a)⁻¹ *ᵥ difZ (fun μ => f.hit μ a) 0 1 :=
  pack_unpack _

theorem dif_correction (h : HolAt f.chart.pos a) (hd : (f.core a).det ≠ 0) :
    difZ f.chart.pos a (f.correction a) = difZ (fun μ => f.hit μ a) 0 1 := by
  rw [dif_pos h, pack_correction, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd), Matrix.one_mulVec]

end Shot

/-! ## Rosen coordinates -/

namespace Shot
open Matrix

section
variable (f : Shot K) (μ : K) (a : Coord K)

theorem adapt_det : (f.adapt μ a).det = f.opt μ a 0 := by
  let u : K4 := Pi.single 0 1
  have e : f.adapt μ a = 1 + vecMulVec u (f.opt μ a - u) := by
    ext i j
    simp only [adapt, of_apply, Matrix.add_apply, one_apply, vecMulVec, u, Pi.single_apply, Pi.sub_apply]
    rcases eq_or_ne i 0 with rfl | h
    · rcases eq_or_ne j 0 with rfl | h
      · simp
      · simp [h, h.symm]
    · simp [h]
  rw [e, det_rank]
  simp [u]

theorem adapt_first (v : K4) : (f.adapt μ a *ᵥ v) 0 = f.opt μ a ⬝ᵥ v := by
  simp [mulVec, dotProduct, adapt]

theorem adapt_rest (v : K4) {i} (hi : i ≠ 0) : (f.adapt μ a *ᵥ v) i = v i := by
  simp [mulVec, dotProduct, adapt, hi]

end

section
variable {n m : Type} [Fintype n] [Fintype m]

theorem gram_dot (F : Matrix n m K) (G : Matrix n n K) (v w : m → K) :
    v ⬝ᵥ ((Fᵀ * G * F) *ᵥ w) = (F *ᵥ v) ⬝ᵥ (G *ᵥ (F *ᵥ w)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

end

variable {f : Shot K} {μ : K} {a : Coord K}

theorem head_mul (f : Shot K) (μ a) :
    f.head μ a = f.jac μ a *ᵥ Pi.single 3 1 := by
  rw [mulVec_single_one]
  exact funext fun i => (f.jac_last μ a i).symm

theorem Dual.head (h : f.Dual μ a) (v : K4) :
    f.head μ a ⬝ᵥ (f.g (f.hit μ a) *ᵥ (f.jac μ a *ᵥ v)) = -(f.opt μ a ⬝ᵥ v) := by
  rw [head_mul, ← gram_dot, single_dotProduct, one_mul]
  change _ ⬝ᵥ v = _
  rw [funext h, ← neg_dotProduct]; rfl

theorem Dual.null (h : f.Dual μ a) :
    f.head μ a ⬝ᵥ (f.g (f.hit μ a) *ᵥ f.head μ a) = 0 := by
  conv_lhs => rhs; rw [head_mul]
  rw [h.head, dotProduct_single, opt_last, zero_mul, neg_zero]

theorem adapt_unit (h : f.opt μ a 0 ≠ 0) : IsUnit (f.adapt μ a).det :=
  f.adapt_det μ a ▸ isUnit_iff_ne_zero.mpr h

theorem frame_last (h : f.opt μ a 0 ≠ 0) :
    f.frame μ a *ᵥ Pi.single 3 1 = f.head μ a := by
  have e : f.adapt μ a *ᵥ Pi.single 3 1 = Pi.single 3 1 := by
    funext i
    rcases eq_or_ne i 0 with rfl | g
    · rw [adapt_first, dotProduct_single, opt_last]
      exact zero_mul _
    exact adapt_rest _ _ _ _ g
  rw [← e, frame, mulVec_mulVec, Matrix.mul_assoc,
    nonsing_inv_mul _ (adapt_unit h), mul_one, ← head_mul]

theorem Dual.rosen (d : f.Dual μ a) (h : f.opt μ a 0 ≠ 0) (i) :
    ((f.frame μ a)ᵀ * f.g (f.hit μ a) * f.frame μ a) 3 i =
      if i = 0 then -1 else 0 := by
  let v : K4 := Pi.single i 1
  have e := gram_dot (f.frame μ a) (f.g (f.hit μ a)) (Pi.single 3 1) v
  rw [frame_last h, single_dotProduct, one_mul, mulVec_single_one] at e
  refine e.trans ?_
  rw [frame, ← mulVec_mulVec, d.head, ← adapt_first, mulVec_mulVec,
    mul_nonsing_inv _ (adapt_unit h), one_mulVec]
  by_cases hi : i = 0 <;> simp [v, hi, eq_comm]

private theorem dot_tail {x : K4} (hx : x 0 = 0) (hx' : x 3 = 0) (y : K4) :
    x ⬝ᵥ y = (fun i => x (ys i)) ⬝ᵥ (fun i => y (ys i)) := by
  unfold dotProduct
  rw [Fin.sum_univ_four, Fin.sum_univ_two, hx, hx', zero_mul, zero_mul, zero_add, add_zero]
  rfl

private theorem gram_tail (G : M4) {x y : K4}
    (hx : x 0 = 0) (hx' : x 3 = 0) (hy : y 0 = 0) (hy' : y 3 = 0) :
    x ⬝ᵥ (G *ᵥ y) =
      (fun i => x (ys i)) ⬝ᵥ ((G.submatrix ys ys) *ᵥ (fun i => y (ys i))) := by
  rw [dot_tail hx hx']
  refine congrArg ((fun i => x (ys i)) ⬝ᵥ ·) (funext fun i => ?_)
  change G (ys i) ⬝ᵥ y = _
  rw [dotProduct_comm, dot_tail hy hy', dotProduct_comm]
  rfl

private theorem skip (v : Launch K) :
    let x := f.adapt μ a *ᵥ pack (v, 0)
    x 3 = 0 ∧ (fun i => x (ys i)) = (fun i => v i.succ) := by
  constructor
  · rw [adapt_rest _ _ _ _ (show (3 : Fin 4) ≠ 0 by decide)]
    exact pack_last _
  · funext i
    have : ys i ≠ 0 := by fin_cases i <;> decide
    rw [adapt_rest _ _ _ _ this]
    exact pack_cast _ _

theorem frame_adapt (h : f.opt μ a 0 ≠ 0) (d) :
    f.frame μ a *ᵥ (f.adapt μ a *ᵥ d) = f.jac μ a *ᵥ d := by
  rw [mulVec_mulVec, frame, Matrix.mul_assoc,
    nonsing_inv_mul _ (adapt_unit h), mul_one]

/-- The screen applied to variations preserving optical phase along
leaves. Only their tails are needed on the left side. -/
theorem screen_action (h : f.opt μ a 0 ≠ 0)
    {u v : Launch K} (hu : f.opt μ a ⬝ᵥ pack (u, 0) = 0)
    (hv : f.opt μ a ⬝ᵥ pack (v, 0) = 0) :
    (fun i => u i.succ) ⬝ᵥ (f.screen μ a *ᵥ (fun i => v i.succ)) =
    (f.jac μ a *ᵥ pack (u, 0)) ⬝ᵥ (f.g (f.hit μ a) *ᵥ (f.jac μ a *ᵥ pack (v, 0))) := by
  rw [← adapt_first] at hu hv
  rw [← frame_adapt h, ← frame_adapt h (pack (v, 0)), ← gram_dot,
    gram_tail _ hu (skip _).1 hv (skip _).1, (skip _).2, (skip _).2]
  rfl

section
variable [ArcTheory]

private def liftDir (ht : HolAt f.tile a.1) : Coord K →ₗ[K] K × Coord K :=
  (ht.difZLinear.comp (LinearMap.fst K ..)).prod LinearMap.id

theorem jac_mul (ht : HolAt f.tile a.1) (h : HolAt (Function.uncurry f.hit) (μ, a))
    (d : Coord K) :
    f.jac μ a *ᵥ pack d =
      difZ (Function.uncurry f.hit) (μ, a) (difZ f.tile a.1 d.1, d) := by
  have e := apply_unpack_vec (h.difZLinear.comp (liftDir ht)) (pack d)
  rw [unpack_pack] at e
  exact e.symm

theorem opt_dot (ht : HolAt f.tile a.1) (h : HolAt (Function.uncurry f.u) (μ, a.1))
    (d : Coord K) :
    f.opt μ a ⬝ᵥ pack d =
      difZ (Function.uncurry f.u) (μ, a.1) (difZ f.tile a.1 d.1, d.1) := by
  let L := (LinearMap.fst K K (Coord K)).prod
    ((LinearMap.fst K ..).comp (LinearMap.snd K K (Coord K)))
  have e := apply_unpack_dot (h.difZLinear.comp (L.comp (liftDir ht))) (pack d)
  rw [unpack_pack] at e
  refine Eq.trans ?_ e.symm
  refine congrArg (· ⬝ᵥ pack d) (funext fun j => ?_)
  change difZ _ (μ, a) _ = difZ _ (μ, a.1) _
  exact difZ_congr_line (Filter.Eventually.of_forall fun _ => rfl)

end
end Shot

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Lens
