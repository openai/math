module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Similarity.CycleSimilarity
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Chart -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

-- internal

/-!
# Gas covariance under spatial similarities

The cotangent lift on momentum uses inverse transpose. The
contravariant-density stress of a pulled-back brightness picks up
the determinant as expected. This follows by changing the momentum
variable by an orthogonal matrix and using homogeneity.

Main results are `mom_pull` (moment stress) and `tr_pull` (transport
operator), as well as their linearizations in a metric direction. Most
data need no regularity because all the maps we change variables by are
isomorphisms (so e.g. if an integral fails to converge on one side,
it fails on both – here applied before multiplying by the possibly zero
weight).
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Similarity

set_option autoImplicit false

open Red Filter Topology

variable {c : ℝ} {A : Mat 3} (ha : Similarity c A) {g h : Met} {b : Br} {x : X 4}
include ha

-- begin internal

open Mat MeasureTheory

private theorem chart (k : ℕ∞) (x : X 4) : Ray.ChartAt k (P A).mv x where
  reg := (P A).clm.contDiff.contDiffAt
  time := Eventually.of_forall fun _ => by rw [P_mv, X.cons_zero]
  det := by rw [jac_mat]; exact ha.det_p

omit ha in
private theorem pullG_eq : pullG A g = pullMetric (P A).mv g := by
  funext y
  rw [pullG, pullMetric, jac_mat]

omit ha in
private theorem cot (t : ℝ) (z : Ray.Phase 3) :
    Ray.cot (P A).mv t z = (A.mv z.1, A.inv.tp.mv z.2) := by
  have sl : Ray.slice (P A).mv t = A.mv := by
    funext y
    rw [Ray.slice, P_mv, X.tail_cons, X.tail_cons]
  rw [Ray.cot, sl, Ray.lift, jac_mat]

-- end internal

public theorem temporalAt {k : ℕ∞} (hg : TemporalAt k g ((P A).mv x)) :
    TemporalAt k (pullG A g) x := /-impl-/ by
  rw [pullG_eq]
  exact (ha.chart ..).temporalAt hg

public theorem vel (hg : Temporal (g ((P A).mv x))) (p : X 3) :
    (P A).mv (Ray.vel (pullG A g x) 0 p) =
      Ray.vel (g ((P A).mv x)) 0 (A.inv.tp.mv p) := /-impl-/ by
  let z : Ray.Phase 3 := (x.tail, p)
  have e : Ray.event (x 0) z = x := X.cons_tail _
  have r := (ha.chart 1 _).velocity_pull (z := z) (t := x 0) (G := g) (by rwa [e]) 0
  erw [←pullG_eq, jac_mat] at r
  unfold Ray.velocity at r
  rw [(ha.chart 1 _).event_cot, cot, e] at r
  exact r

public theorem push_wind (hg : TemporalAt 1 g ((P A).mv x)) {p : X 3} (hp : p ≠ 0) :
    let z := wind (pullG A g) x p
    ((P A).mv z.1, A.inv.tp.mv z.2) = wind g ((P A).mv x) (A.inv.tp.mv p) := /-impl-/ by
  let z : Ray.Phase 3 := (x.tail, p)
  have e : Ray.event (x 0) z = x := X.cons_tail _
  have r := (ha.chart 1 _).rhs_null (z := z) (t := x 0) (G := g) (by rwa [e]) hp
  let L := (A.clm.prodMap A.inv.tp.clm).comp (ContinuousLinearMap.snd ℝ ℝ _)
  have ec : Function.uncurry (Ray.cot (P A).mv) = L :=
    funext fun _ => cot _ _
  rw [ec, L.fderiv, ←pullG_eq, cot] at r
  unfold wind
  rw [P_mv, X.cons_zero, X.tail_cons, ←r]
  dsimp
  rw [P_mv, X.cons_zero, X.tail_cons]
  rfl

omit ha in
public theorem kernel_bil (G : Mat 4) (p : X 3) (x y : X 4) :
    (kernel G p).bil x y = (Ray.vel G 0 p 0)⁻¹ *
      (Ray.vel G 0 p ⬝ᵥ x) * (Ray.vel G 0 p ⬝ᵥ y) := /-impl-/ by
  unfold Mat.bil kernel dotProduct
  conv_rhs => lhs; rw [Finset.mul_sum]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intros; ring

-- begin internal

omit ha in
private theorem integral_rotate (h : Similarity 1 A) (f : X 3 → Mat 4) :
    (∫ p, f (A.mv p)) = ∫ p, f p := by
  have m : MeasurePreserving A.mv := by
    refine ⟨A.clm.continuous.measurable, ?_⟩
    change Measure.map (A.toMatrix.toLin' : X 3 → X 3) volume = volume
    rw [Real.map_matrix_volume_pi_eq_smul_volume_pi h.det_ne]
    erw [abs_inv, h.abs_det]; simp
  exact m.integral_comp (A.equiv h.det_ne).toHomeomorph.measurableEmbedding f

private def O (c : ℝ) (A : Mat 3) := c • A.inv.tp

private theorem o_rotates : Similarity 1 (O c A) := by
  have hc := ha.pos
  refine ⟨zero_lt_one, fun v => ?_⟩
  rw [O, ha.inv_tp, smul_smul, smul_mv, len_smul, ha.len_mv,
    abs_of_pos (by positivity : 0 < c * (c^2)⁻¹)]
  field_simp

private theorem kernel_rotate (hg : Temporal (g ((P A).mv x))) (p : X 3) :
    (kernel (g ((P A).mv x)) ((O c A).mv p)).pull (P A).inv.tp =
      c • kernel (pullG A g x) p := by
  let u := Ray.vel (pullG A g x) 0 p
  let v := Ray.vel (g ((P A).mv x)) 0 ((O c A).mv p)
  have hc := ha.pos
  have vu : v = c • (P A).mv u := by
    unfold v u
    rw [ha.vel hg, O, smul_mv]
    simpa only [mul_zero] using Ray.vel_dil _ 0 hc.le _
  have vi : (P A).inv.mv v = c • u := by rw [vu, mv_smul, inv_mv_mv ha.det_p]
  have vt : v 0 = c * u 0 := by rw [vu, Pi.smul_apply, smul_eq_mul, P_mv, X.cons_zero]
  have vd (w) : v ⬝ᵥ (P A).inv.tp.mv w = c * (u ⬝ᵥ w) := by
    rw [dot_tp_mv, vi, dotProduct_comm, smul_dotProduct, smul_eq_mul]
  unfold v u at vt vd
  apply ext_bil; intro a b
  rw [pull_bil, smul_bil, smul_eq_mul, kernel_bil, kernel_bil, vt, vd, vd]
  field_simp

private theorem gas_integrand (hg : Temporal (g ((P A).mv x))) (hb : RepGas 4 b) (p : X 3) :
    (Red.shell p * pullB A b x p) • kernel (pullG A g x) p =
      (ratio A x ^ 2 * |(P A).det|) •
        (((Red.shell ((O c A).mv p) * b ((P A).mv x) ((O c A).mv p)) •
          kernel (g ((P A).mv x)) ((O c A).mv p)).pull (P A).inv.tp) := by
  have hc := ha.pos
  rw [pullB, smul_pull, ha.kernel_rotate hg, smul_smul, smul_smul, det_P, ha.abs_det]
  simp only [Red.shell, ha.o_rotates.len_mv, one_mul]
  rw [O, smul_mv, hb.hom _ _ _ hc]
  congr 1
  field_simp

private def L : Mat 4 ≃L[ℝ] Mat 4 :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun m => m.pull (P A).inv.tp
    map_add' := by intros; rw [add_pull]
    map_smul' := by intros; rw [smul_pull]; rfl
    invFun := fun m => m.pull (P A).tp
    left_inv := by intro m; dsimp; rw [← pull_mm, ← Mat.tp_mm, mm_inv ha.det_p, tp_one, pull_one]
    right_inv := by intro m; dsimp; rw [← pull_mm, ← Mat.tp_mm, inv_mm_self ha.det_p, tp_one, pull_one] }

-- end internal

public theorem mom_pull (hg : Temporal (g ((P A).mv x))) (hb : RepGas 4 b) :
    mom (pullG A g) (pullB A b) x = pullS A (mom g b) x := /-impl-/ by
  rw [pullS, mom, mom]
  simp only [ha.gas_integrand hg hb]
  rw [integral_smul, ← integral_rotate ha.o_rotates
    (fun p => (Red.shell p * b ((P A).mv x) p) • kernel (g ((P A).mv x)) p)]
  congr 1
  exact ha.L.integral_comp_comm _

public theorem tr_pull (hg : TemporalAt 1 g ((P A).mv x)) (p : X 3) :
    tr (pullG A g) (pullB A b) x p =
      (ratio A x)^3 * tr g b ((P A).mv x) (A.inv.tp.mv p) := /-impl-/ by
  classical
  let S := ((P A).equiv ha.det_p).prodCongr (A.inv.tp.equiv (by
    rw [det_tp, det_inv]; exact inv_ne_zero ha.det_ne))
  let f := fun y : X 4 × X 3 => (len y.1)⁻¹ ^ 2 * b y.1 y.2
  have eq : (fun y : X 4 × X 3 => (len y.1)⁻¹ ^ 2 * pullB A b y.1 y.2) = f ∘ S := by
    funext y
    change _ = (len ((P A).mv y.1))⁻¹ ^ 2 * _
    rw [pullB, ←mul_assoc]
    congr 1
    by_cases h : y.1 = 0
    · simp [h]
    rw [ratio, ←mul_pow, div_eq_mul_inv, inv_mul_cancel_left₀ (len_pos.mpr h).ne']
  by_cases hp : p = 0
  · simp [hp, Red.tr]
  have hp' : A.inv.tp.mv p ≠ 0 := by
    rwa [← mv_zero A.inv.tp, Ne, (mv_injective (by simp [ha.det_ne])).eq_iff]
  rw [Red.tr, Red.tr, ite_eq_right hp, ite_eq_right hp', eq, S.comp_right_fderiv, ContinuousLinearMap.comp_apply]
  have e : S (wind (pullG A g) x p) = _ := ha.push_wind hg hp
  erw [e, ← mul_assoc (ratio A x ^ 3)]
  congr 1
  rw [ratio, ← mul_pow]
  by_cases h : x = 0
  · simp [h]
  have : (P A).mv x ≠ 0 := by rwa [← mv_zero (P A), Ne, (mv_injective ha.det_p).eq_iff]
  rw [div_mul_cancel₀ _ (len_pos.mpr this).ne']

-- begin internal

omit ha
private theorem pullG_line (s : ℝ) :
    pullG A g + s • pullG A h = pullG A (g + s • h) := by
  funext y; simp only [pullG, Pi.add_apply, Pi.smul_apply, add_pull, smul_pull]

private theorem pd_rule {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f f' : ℝ → E) (k : ℝ)
    (h : f =ᶠ[𝓝 0] k • f') : pd () f 0 = k • pd () f' 0 := by
  rw [pd, h.fderiv_eq, fderiv_const_smul_field]; rfl

private theorem pert {M N : Mat 4} (h : Temporal M) (s : N.Symm) :
    ∀ᶠ t : ℝ in 𝓝 0, Temporal (M + t • N) := by
  have l : Tendsto (fun t : ℝ => M + t • N) (𝓝 0) (𝓝 M) := by
    have s : Continuous (fun t : ℝ => M+t • N) := by fun_prop
    simpa using s.tendsto 0
  exact (l.eventually h.eventually).mono fun _ e => e (h.lorentz.symm.add (s.smul _))

include ha

-- end internal

public theorem dmom_pull (hg : Temporal (g ((P A).mv x))) (hb : RepGas 4 b)
    (hs : (h ((P A).mv x)).Symm) :
    dmom (pullG A g) (pullG A h) (pullB A b) x = pullS A (dmom g h b) x := /-impl-/ by
  let f := fun t : ℝ => mom (g + t • h) b ((P A).mv x)
  have eq : (fun t : ℝ => mom (pullG A g + t • pullG A h) (pullB A b) x) =ᶠ[𝓝 0]
      ((ratio A x)^2 * |(P A).det|) • (ha.L ∘ f) := by
    filter_upwards [pert hg hs] with t ht
    rw [pullG_line, ha.mom_pull ht hb]; rfl
  rw [dmom, pd_rule _ _ _ eq, pd, ha.L.comp_fderiv]; rfl

public theorem dtr_pull (hg : TemporalAt 1 g ((P A).mv x)) (hh : CAt 1 h ((P A).mv x))
    (hs : ∀ᶠ y in 𝓝 ((P A).mv x), (h y).Symm) (p : X 3) :
    dtr (pullG A g) (pullG A h) (pullB A b) x p =
      (ratio A x)^3 * dtr g h b ((P A).mv x) (A.inv.tp.mv p) := /-impl-/ by
  exact pd_rule _ _ _ (by
    filter_upwards [pert hg.temporal hs.self_of_nhds] with t ht
    rw [pullG_line]
    exact ha.tr_pull (TemporalAt.of_symm (hg.smooth.add (contDiffAt_const.smul hh)) ht (by
      filter_upwards [hg.eventually_temporal, hs] with z hz hs
      exact hz.lorentz.symm.add (hs.smul _))) p)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Similarity
