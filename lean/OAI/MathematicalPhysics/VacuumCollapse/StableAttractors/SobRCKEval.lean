module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRCKPost
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcColumns
import Mathlib.Analysis.Calculus.MeanValue
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Operator fields and CKSpace

* `CAt.of_probes`: regularity from testing after probes.
* `cOn_op_field`: passing from strong to norm topology at a cost of one derivative.
* `CKSpace.cOn_eval`: varying the evaluation point; again lose one derivative.
* `CKSpace.cAt_ckRep`: currying via the postcomposition theorem.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open scoped Accelerate FastAdditive

public section
noncomputable section

open Set Filter Topology

variable {E ι F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {s : Set E} {T : E → F →L[ℝ] G} {A : ℝ}

/-- Upgrade to C^(k+1) from candidate columns, checked after separating probes. -/
theorem CAt.of_probes [Finite ι] [CompleteSpace F] [CompleteSpace G]
    {τ : Type} {f : E → F} {k : ℕ} {x : E}
    (p : τ → F →L[ℝ] G)
    (sep : ∀ v w, (∀ u, p u v = p u w) → v = w)
    {S : ι → E → F} (h : ∀ i, CAt k (S i) x)
    (test : ∀ᶠ y in 𝓝 x, ∀ u, DifferentiableAt ℝ (fun z => p u (f z)) y ∧
      ∀ i : ι, StableAttractors.pd i (fun z => p u (f z)) y = p u (S i y)) :
    CAt (k+1) f x := by
  let := Fintype.ofFinite ι
  let D y := ∑ i, columnL E F i (S i y)
  have hD : CAt k D x := ContDiffAt.sum fun i _ => (h i).clm _
  have hc := hD.ev_nat.mono fun _ h => h.continuousAt
  refine CAt.succ_of_hasFDerivAt ?_ hD
  filter_upwards [hc.eventually_nhds, test.eventually_nhds] with y hd ht
  refine hasFDerivAt_of_probes p sep hd (ht.mono fun z hz u => ?_)
  suffices (p u).comp (D z) = fderiv ℝ (fun w => p u (f w)) z by
    rw [this]
    exact (hz u).1.hasFDerivAt
  apply ContinuousLinearMap.ext
  intro v
  rw [fderiv_eq_sum, ContinuousLinearMap.comp_apply]
  unfold D
  rw [sum_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [columnL_apply, map_smul, (hz u).2]

/-- Strong Cⁿ⁺¹ regularity with uniform derivative bounds implies Cⁿ regularity of
an operator field in operator norm. -/
theorem cOn_op_field [Finite ι] [CompleteSpace G]
    (hs : IsOpen s) (hA : 0 ≤ A)
    (hc : ∀ u, COn (n+1) (fun y => T y u) s)
    (hb : ∀ w : List ι, w.length ≤ n+1 → ∀ x ∈ s, ∀ u,
      ‖pds w (fun y => T y u) x‖ ≤ A * ‖u‖) :
    COn n T s := by
  let := Fintype.ofFinite ι
  induction n generalizing T with
  | zero =>
    -- Continuity in norm follows by a Lipschitz estimate on balls.
    let C := ∑ i, ‖columnL E G i‖ * A
    have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg (columnL E G i)) hA
    have bd x (hx : x ∈ s) u : ‖fderiv ℝ (fun y => T y u) x‖ ≤ C * ‖u‖ := by
      unfold C
      rw [← sum_columnL_pd, Finset.sum_mul]
      refine norm_sum_le_of_le _ fun i _ => ?_
      rw [mul_assoc]
      exact ((columnL E G i).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hb [i] le_rfl x hx u) (norm_nonneg _))
    intro x hx
    obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp (hs.mem_nhds hx)
    rw [CAt, Nat.cast_zero, WithTop.coe_zero, contDiffAt_zero]
    refine ⟨_, Metric.ball_mem_nhds x hr,
      ((lipschitzOnWith_iff_dist_le_mul (K := ⟨C, hC⟩)).mpr (fun y hy z hz => ?_)).continuousOn⟩
    rw [dist_eq_norm, dist_eq_norm]
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC (norm_nonneg _)) fun u =>
      ((convex_ball x r).norm_image_sub_le_of_norm_fderiv_le
        (fun t ht => (hc u t (h ht)).diff (by simp)) (fun t ht => bd t (h ht) u)
        hz hy).trans_eq ?_
    exact mul_right_comm ..
  | succ n ih =>
    have d u x hx := (hc u x hx).diff (by simp)
    -- Assemble strong partial derivatives as operators.
    have ex i x (hx : x ∈ s) : ∃ S : F →L[ℝ] G, ∀ u, S u = pd i (fun y => T y u) x := by
      let l : F →ₗ[ℝ] G :=
        { toFun := fun u => pd i (fun y => T y u) x
          map_add' := fun u v => by
            simp only [map_add]
            exact pd_add i (d u x hx) (d v x hx)
          map_smul' := fun c u => by
            simp only [map_smul, RingHom.id_apply]
            rw [pd_smul i (differentiableAt_const _) (d u x hx), pd_const, zero_smul, zero_add] }
      exact ⟨l.mkContinuous _ (hb [i] (by simp) x hx), fun u => rfl⟩
    choose! S hS using ex
    -- Apply the induction hypothesis to them.
    have h (i : ι) : COn n (S i) s := by
      have e x (hx : x ∈ s) u : (fun y => S i y u) =ᶠ[𝓝 x] pd i (fun y => T y u) :=
        (hs.eventually_mem hx).mono fun y hy => hS i y hy u
      refine ih (fun u x hx => ((hc u x hx).pd i (by simp)).congr (e x hx u)) ?_
      intro w hw x hx u
      rw [pds_congr w (e x hx u)]
      have b := hb (w ++ [i]) (by simpa using hw) x hx u
      rw [pds_append] at b
      exact b
    rw [Nat.cast_succ]
    intro x hx
    refine CAt.of_probes (fun u : F => ContinuousLinearMap.apply ℝ G u)
      (fun _ _ he => ContinuousLinearMap.ext he) (fun i => h i x hx) ?_
    exact (hs.eventually_mem hx).mono fun y hy u => ⟨d u y hy, fun i => (hS i y hy u).symm⟩

namespace CKSpace

variable [Finite ι] {k : ℕ}

/-- Operator-norm regularity of evaluation at interior points. -/
theorem cOn_eval [CompleteSpace F] :
    COn (k : ℕ∞) (eval [] : E → CKSpace (k+1) s F →L[ℝ] F) (interior s) :=
  cOn_op_field isOpen_interior zero_le_one
    (fun u => by rw [← Nat.cast_add_one]; exact u.cOn)
    (fun w hw x hx u => (u.ckBd.bound w hw x hx).trans (one_mul _).symm.le)

variable {f : F → E → G} {p : F}

/-- Local currying on a compact domain. -/
theorem exists_curry [CompleteSpace G] {m : ℕ∞} (hs : IsCompact (closure (interior s)))
    (hf : ∀ y ∈ closure (interior s), CAt (k+m) (Function.uncurry f) (p, y)) :
    ∃ U : F → CKSpace k s G, CAt m U p ∧
      ∀ᶠ q in 𝓝 p, EqOn (U q).val (f q) (closure (interior s)) := by
  have id_ck : CKOn k id s := CKOn.of_cOn hs fun _ _ => contDiff_id.contDiffAt
  let V (q : F) := pair (const k s q, ckRep k id s)
  have hc : CAt m V p :=
    (pair.contDiff.comp ((const k s).contDiff.prodMk contDiff_const)).contDiffAt
  have val q x (hx : x ∈ closure (interior s)) : (V q).val x = (q, x) :=
    (val_pair ..).trans (Prod.ext (val_const q hx) (id_ck.rep hx))
  have point x (hx : x ∈ closure (interior s)) :
      CAt (k+m) (Function.uncurry f) ((V p).val x) :=
    (val p x hx).symm ▸ hf x hx
  refine ⟨_, CAt.chain (f := V) (cAt_post hs point) hc, ?_⟩
  filter_upwards [hc.continuousAt.eventually (eventually_value hs (fun x hx =>
    ((point x hx).lower (l := k) le_self_add).ev_nat))] with q h x hx
  exact (post_val hs h hx).trans (congrArg _ (val q x hx))

/-- Local currying into CKSpace. -/
theorem cAt_ckRep [CompleteSpace G] {m : ℕ∞} (hs : IsCompact (closure (interior s)))
    (hf : ∀ y ∈ closure (interior s), CAt (k+m) (Function.uncurry f) (p, y)) :
    CAt m (fun q => ckRep k (f q) s) p := by
  obtain ⟨U, hU, h⟩ := exists_curry hs hf
  refine hU.congr (h.mono fun q hq => ?_)
  have ck : CKOn k (f q) s := (U q).ckBd.ckOn.congr hq
  exact ext ((ck.rep.trans hq.symm).mono subset_closure)

end CKSpace

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
