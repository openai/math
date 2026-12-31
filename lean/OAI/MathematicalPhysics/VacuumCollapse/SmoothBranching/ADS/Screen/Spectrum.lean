module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Portal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Duo

/-!
# Changing axes in a tidal reading

Reflecting proof. Algebra and calculus for pulling back the electric
spectrum. We give the infinitesimal action `dObs`, useful for
differentiating the frame in calibration and control prices (ADS, `iprice`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Spectrum

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Ext
open scoped Matrix

variable [Zoom]

/-! ## Contraction -/

private theorem pair_add (A B C : Spectrum2) : EE.pair A (B+C) = EE.pair A B + EE.pair A C := by
  simp only [EE.pair_eq_trace, mul_add, Matrix.trace_add]

private theorem pair_smul (A B : Spectrum2) (r : K) : EE.pair A (r • B) = r * EE.pair A B := by
  simp only [EE.pair_eq_trace, Algebra.mul_smul_comm, Matrix.trace_smul, smul_eq_mul]

theorem dot_comm (x y : Spectrum) : dot x y = dot y x := by
  unfold dot
  refine congrArg₂ (· + ·) ?_ ?_
  · exact EE.pair_comm ..
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => EE.pair_comm ..

theorem dot_add (x y z : Spectrum) : dot x (y+z) = dot x y + dot x z := by
  simp only [dot, Prod.fst_add, Prod.snd_add, Pi.add_apply, pair_add, Finset.sum_add_distrib]
  exact add_add_add_comm ..

theorem dot_smul (x : Spectrum) (r : K) (y : Spectrum) : dot x (r • y) = r * dot x y := by
  simp only [dot, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, pair_smul, mul_add, Finset.mul_sum]

theorem add_dot (x y z : Spectrum) : dot (x+y) z = dot x z + dot y z := by
  rw [dot_comm, dot_add, dot_comm z x, dot_comm z y]

theorem smul_dot (r : K) (x y : Spectrum) : dot (r • x) y = r * dot x y := by
  rw [dot_comm, dot_smul, dot_comm]

def dotB : Spectrum →ₗ[K] Spectrum →ₗ[K] K :=
  LinearMap.mk₂ K dot add_dot smul_dot dot_add (fun r x y => dot_smul x r y)

theorem dotB_apply (x y) : dotB x y = dot x y := rfl

@[simp] theorem dot_zero (x) : dot x 0 = 0 := map_zero (dotB x)

@[simp] theorem zero_dot (x) : dot 0 x = 0 := by rw [dot_comm, dot_zero]

theorem price_dot {p q} {x y : Spectrum} (hx : Price p x) (hy : Price q y) :
    Price (p + q) (dot x y) := by
  have h {A B : Spectrum2} (a : Price p A) (b : Price q B) : Price (p+q) (EE.pair A B) :=
    Price.sum fun _ _ => Price.sum fun _ _ => (a ..).mul (b ..)
  exact (h hx.1 hy.1).add (Price.sum fun _ _ => Price.sum fun _ _ => h (hx.2 _ _) (hy.2 _ _))

theorem arc_dot {x y : K → Spectrum} (hx : Arc x) (hy : Arc y) : Arc (fun t => dot (x t) (y t)) :=
  hx.bilinear hy dotB

/-! ## Pullback -/

def observeL (Q : KMat 3 3) : Spectrum →ₗ[K] Spectrum where
  toFun := observe Q
  map_add' a b := by
    refine Prod.ext ?_ (funext fun i => funext fun j => ?_)
    · dsimp only [observe, Prod.fst_add]
      rw [mul_add, add_mul]
    · dsimp only [observe, Prod.snd_add, Pi.add_apply]
      simp only [mul_add, add_mul, smul_add, Finset.sum_add_distrib]
  map_smul' t a := by
    refine Prod.ext ?_ (funext fun i => funext fun j => ?_)
    · dsimp only [observe, RingHom.id_apply, Prod.smul_fst]
      rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    · dsimp only [observe, RingHom.id_apply, Prod.smul_snd, Pi.smul_apply]
      simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_comm _ t, Finset.smul_sum]

theorem observeL_apply (Q x) : observeL Q x = observe Q x := rfl

@[simp] theorem observe_zero (Q) : observe Q 0 = 0 := map_zero (observeL Q)

theorem observe_add (Q x y) : observe Q (x+y) = observe Q x + observe Q y :=
  map_add (observeL Q) x y

theorem observe_smul (Q) (r : K) (x) : observe Q (r • x) = r • observe Q x :=
  map_smul (observeL Q) r x

theorem price_observe {p} {Q : KMat 3 3} {s : Spectrum}
    (hq : Price 0 Q) (hs : Price p s) : Price p (observe Q s) := by
  have ht : Price 0 Qᵀ := fun i j => hq j i
  have main {m : KMat 3 3} (hm : Price p m) : Price p (Qᵀ * m * Q) := by
    simpa only [zero_add, add_zero] using (ht.mul hm).mul hq
  refine ⟨main hs.1, fun i j => ?_⟩
  change Price p ((observe Q s).2 i j)
  dsimp only [observe]
  refine Price.sum fun k _ => Price.sum fun l _ => ?_
  simpa only [zero_add] using ((hq k i).mul (hq l j)).smul (main (hs.2 k l))

@[simp] theorem observe_one (x : Spectrum) : observe 1 x = x := by
  refine Prod.ext ?_ (funext fun i => funext fun j => ?_) <;>
    simp [observe, Matrix.one_apply]

omit [Zoom] in
private theorem shuffle {A : Type} [AddCommMonoid A] (f : Fin 3 → Fin 3 → Fin 3 → Fin 3 → A) :
    ∑ i, ∑ j, ∑ k, ∑ l, f i j k l = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
  conv => lhs; arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  symm
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem observe_mul (P Q x) : observe (P*Q) x = observe Q (observe P x) := by
  refine Prod.ext ?_ (funext fun i => funext fun j => ?_)
  · simp only [observe, Matrix.transpose_mul, mul_assoc]
  · simp only [observe, Matrix.mul_apply]
    simp only [Finset.sum_mul]
    simp only [Finset.mul_sum, Finset.sum_smul]
    simp only [Finset.sum_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
      Finset.smul_sum, smul_smul]
    rw [shuffle]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    refine congrArg₂ (fun (b : K) (c : Spectrum2) => b • c) ?_ ?_
    · ring
    · simp only [Matrix.transpose_mul, mul_assoc]

private theorem pair_adjoint (Q X Y : Spectrum2) :
    EE.pair (Qᵀ * X * Q) Y = EE.pair X (Q * Y * Qᵀ) := by
  simp only [EE.pair_eq_trace, Matrix.transpose_mul, Matrix.transpose_transpose, mul_assoc]
  rw [Matrix.trace_mul_comm]
  simp only [mul_assoc]

private theorem pair_sum (X) (f : Fin 3 → Spectrum2) :
    EE.pair X (∑ i, f i) = ∑ i, EE.pair X (f i) := by
  simp only [EE.pair_eq_trace, Finset.mul_sum, Matrix.trace_sum]

theorem dot_observe_left (Q x y) : dot (observe Q x) y = dot x (observe Qᵀ y) := by
  rw [dot_comm]
  simp only [dot, observe, pair_sum, pair_smul, Matrix.transpose_transpose, Matrix.transpose_apply]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [EE.pair_comm, pair_adjoint]
  · rw [shuffle]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [EE.pair_comm, pair_adjoint]

theorem arc_observe {Q} {x : K → Spectrum} (hq : Arc Q) (hx : Arc x) :
    Arc (fun t => observe (Q t) (x t)) := by
  have ht : Arc (fun t => (Q t)ᵀ) := fun i j => hq j i
  refine ⟨(ht.mul hx.fst).mul hq, fun i j => ?_⟩
  simp only [observe]
  exact Arc.sum fun k _ => Arc.sum fun l _ =>
    ((hq.entry k i).mul (hq.entry l j)).smul
      ((ht.mul ((hx.snd.apply k).apply l)).mul hq)

theorem liftsOn_observe {X R : Type} [Reps X R] {U : Set X} {Q : X → Spectrum2} {x : X → Spectrum}
    (hq : LiftsOn Q U) (hx : LiftsOn x U) :
    LiftsOn (fun t => observe (Q t) (x t)) U := by
  have ht : LiftsOn (fun t => (Q t)ᵀ) U := LiftsOn.matrix fun i j => hq.entry j i
  unfold observe
  exact ((ht.matMul hx.fst).matMul hq).pair (LiftsOn.pi fun i => LiftsOn.pi fun j =>
    LiftsOn.sum fun k _ => LiftsOn.sum fun l _ =>
      ((hq.entry k i).mul (hq.entry l j)).smul
        ((ht.matMul ((hx.snd.apply k).apply l)).matMul hq))

/-! ## Infinitesimal action -/

def dObs (A : KMat 3 3) (x : Spectrum) : Spectrum :=
  difZ (fun Q => observe Q x) 1 A

theorem holAt_observe (x : Spectrum) (Q) : HolAt (fun R => observe R x) Q :=
  ⟨0, fun _ h _ => arc_observe h (.const x)⟩

variable [ArcTheory]

theorem hasDifZ_observe (A x) :
    HasDifZ (fun Q => observe Q x) 1 A (dObs A x) :=
  (holAt_observe ..).hasDifZ _

theorem dObs_add_left (A B x) : dObs (A+B) x = dObs A x + dObs B x :=
  (holAt_observe ..).difZ_dir_add ..

theorem dObs_smul_left (r : K) (A x) : dObs (r • A) x = r • dObs A x :=
  (holAt_observe ..).difZ_dir_smul ..

theorem dObs_add (A x y) : dObs A (x+y) = dObs A x + dObs A y := by
  simp only [dObs, observe_add]
  exact (holAt_observe ..).difZ_add (holAt_observe ..) _

theorem dObs_smul (A) (r : K) (x) : dObs A (r • x) = r • dObs A x := by
  simp only [dObs, observe_smul]
  exact (holAt_observe ..).difZ_const_smul ..

def dObsB : KMat 3 3 →ₗ[K] Spectrum →ₗ[K] Spectrum :=
  LinearMap.mk₂ K dObs dObs_add_left dObs_smul_left dObs_add (fun r A x => dObs_smul A r x)

theorem dObsB_apply (A x) : dObsB A x = dObs A x := rfl

theorem price_dObs {p q} {A x} (ha : Price p A) (hx : Price q x) :
    Price (p + q) (dObs A x) := by
  rw [add_comm]
  refine price_difZ_of_arc_scaled (arc_observe (.line ..) (.const _)) fun t ht =>
    price_observe (Price.one.add ?_) hx
  simpa only [neg_add_cancel, zero_add] using
    (High.price ht).smul ((Price.mon (-p)).smul ha)

omit [ArcTheory] in
private theorem trans_diff (A : Spectrum2) : HasDifZ (fun Q => Qᵀ) 1 A Aᵀ :=
  HasDifZ.id.linear (Matrix.transposeLinearEquiv _ _ K K).toLinearMap

theorem dObs_fst (A x) : (dObs A x).1 = Aᵀ * x.1 + x.1 * A := by
  have h := ((trans_diff A).mul (.const x.1)).mul .id
  simp only [mul_one, Matrix.transpose_one, one_mul, add_zero] at h
  exact (hasDifZ_observe A x).fst.uniq h

theorem dObs_pair (A X) : dObs A (X, 0) = (Aᵀ * X + X * A, 0) := by
  have h := (hasDifZ_observe A (X, 0)).snd
  simp only [observe, Pi.zero_apply, mul_zero, zero_mul, smul_zero, Finset.sum_const_zero] at h
  exact Prod.ext (dObs_fst ..) (h.uniq (.const 0))

theorem dot_dObs_left (A x y) : dot (dObs A x) y = dot x (dObs Aᵀ y) := by
  have h : HasDifZ (fun Q => dot (observe Q x) y) 1 A (dot (dObs A x) y) :=
    (hasDifZ_observe A x).linear (dotB.flip y)
  simp only [dot_observe_left] at h
  have h₂ := (trans_diff A).comp (holAt_observe y _)
  rw [Matrix.transpose_one] at h₂
  exact h.uniq (h₂.linear (dotB x))

theorem observe_dObs {A B Q : KMat 3 3} (h : A * Q = Q * B) (x : Spectrum) :
    observe Q (dObs A x) = dObs B (observe Q x) := by
  let D := difZ (fun R => observe R x) Q (Q * B)
  refine Eq.trans (b := D) ?_ ?_
  · have e : HasDifZ (fun T => T * Q) 1 A (Q * B) := by
      simpa only [mul_zero, add_zero, h] using
        (HasDifZ.id (x := 1) (v := A)).mul (.const Q)
    have a := e.comp (holAt_observe x _)
    simp only [one_mul, observe_mul] at a
    exact ((hasDifZ_observe A x).linear (observeL Q)).uniq a
  · have e : HasDifZ (fun T => Q * T) 1 B (Q * B) := by
      simpa only [zero_mul, zero_add] using
        (HasDifZ.const Q).mul (HasDifZ.id (x := 1) (v := B))
    have a := e.comp (holAt_observe x _)
    simp only [mul_one, observe_mul] at a
    exact a.uniq (hasDifZ_observe B (observe Q x))

theorem observe_quad {r q A x} (hr : 0 ≤ r) (ha : Price r A) (hx : Price q x) :
    Price (2*r+q) (observe (1+A) x - x - dObs A x) := by
  rcases hr.eq_or_lt with e|h
  · subst r
    rw [mul_zero]
    exact Price.sub (by rw [zero_add]; exact (price_observe (Price.one.add ha) hx).sub hx)
      (price_dObs ha hx)
  let B := mon (-r) • A
  have hb : Price 0 B := by simpa only [neg_add_cancel] using (Price.mon (-r)).smul ha
  have hB : mon r • B = A := by
    unfold B
    rw [smul_smul, ← mon_add, add_neg_cancel, mon_zero, one_smul]
  have est := (arc_observe (.line 1 B) (.const x)).price_sub_sum_range
    (fun _ ht => price_observe (Price.one.add
      (by simpa only [zero_add] using (High.price ht).smul hb)) hx)
    h (Price.mon r) 2
  have e : difZ (fun t : K => observe (1 + t • B) x) 0 1 = dObs B x :=
    difZ_line (f := fun Q => observe Q x)
  rw [Finset.sum_range_succ, Finset.sum_range_one, coeffZ_zero, coeffZ_one, e, pow_one,
    pow_zero, zero_smul, add_zero, observe_one, one_smul, ← dObs_smul_left, hB,
    ← sub_sub, Nat.cast_ofNat, add_comm q] at est
  exact est

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Spectrum
