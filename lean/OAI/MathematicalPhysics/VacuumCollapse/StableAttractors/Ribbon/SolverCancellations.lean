module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.SolverFrame
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.GeoTensorTactic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Raw.WaveEinsteinSymbolRing
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack

/-!
# Frame algebra for nonlinearities

* Tensor covariance of `quadratic`, `lorenz`. We use both ordinary and
  boosted frame estimates.
* Evaluation on TT + gauge emission in the null direction.
* Special pure `ee` input. Cancellation for a derivative orthogonal
  to `n`, tested on the `nn` component against the first-order terms.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon

set_option autoImplicit false
set_option synthInstance.maxSize 512
open scoped Accelerate

@[expose] public noncomputable section

open scoped TensRing
open ER ER.Raw

/-! ## Frame covariance -/

abbrev GradTen := Four (Ten ℝ)

def gradFrame (f : Mat 4) (p : GradTen) : GradTen :=
  fun i => ∑ k, f k i • inFrame f (p k)

lemma unpack_gradFrame (f : Mat 4) (p : GradTen) (i j k : Fin 4) :
    unpack (gradFrame f p i) j k =
      ∑ a, ∑ b, ∑ c, f a i * f b j * f c k * unpack (p a) b c := by
  simp only [gradFrame, unpack_sum, Finset.sum_apply, unpack_smul,
    unpack_inFrame, Pi.smul_apply]
  unfold Mat.pull Mat.mm Mat.tp
  tens_ring

section
variable {f : Mat 4} (hf : f.det ≠ 0) (u : Ten ℝ) (p : GradTen)
include hf

lemma lorenz_frame :
    lorenz (inFrame f.inv.tp u) (gradFrame f p) = f.tp.mv (lorenz u p) := by
  funext i
  simp only [Mat.mv, lorenz, unpack_gradFrame, unpack_inFrame]
  unfold Mat.pull Mat.mm Mat.tp
  tens_ring [Mat.mm_inv_sum hf]

private lemma gamma_frame (i j k : Fin 4) :
    unpack (gamma (inFrame f.inv.tp u) (gradFrame f p) i) j k =
      ∑ a, ∑ b, ∑ c, f.inv i a * f b j * f c k * unpack (gamma u p a) b c := by
  simp only [gamma, unpack_pack, unpack_gradFrame, unpack_inFrame]
  unfold Mat.pull Mat.mm Mat.tp
  tens_ring [Mat.mm_inv_sum hf]

private lemma raise_frame (i j k : Fin 4) :
    unpack (raiseBoth (inFrame f.inv.tp u) (gradFrame f p i)) j k =
      ∑ a, ∑ b, ∑ c, f a i * f.inv j b * f.inv k c * unpack (raiseBoth u (p a)) b c := by
  simp only [raiseBoth, unpack_pack, unpack_gradFrame, unpack_inFrame]
  unfold Mat.pull Mat.mm Mat.tp
  tens_ring [Mat.mm_inv_sum hf]

lemma quadratic_frame :
    quadratic (inFrame f.inv.tp u) (gradFrame f p) = inFrame f (quadratic u p) := by
  apply ext_ten
  intro i j
  rw [unpack_inFrame_apply]
  simp only [quadratic, bil, unpack_pack, raise_frame hf, unpack_gradFrame,
    gamma_frame hf, lorenz_frame hf]
  unfold Mat.mv Mat.tp
  tens_ring [Mat.mm_inv_sum hf]

end

/-! ## Homogeneity -/

lemma lorenz_linear (u : Ten ℝ) : IsLinearMap ℝ (lorenz u) where
  map_add := lorenz_add u
  map_smul _ _ := by
    funext
    simp only [lorenz, Pi.smul_apply, unpack_smul]
    tens_ring

lemma gamma_smul (u : Ten ℝ) (r : ℝ) (p : GradTen) :
    gamma u (r • p) = r • gamma u p := by
  funext k
  apply ext_ten
  intro i j
  simp only [gamma, Pi.smul_apply, unpack_pack, unpack_smul]
  tens_ring

lemma quadratic_smul (u : Ten ℝ) (r : ℝ) (p : GradTen) :
    quadratic u (r • p) = r • r • quadratic u p := by
  apply ext_ten
  intro i j
  simp only [quadratic, unpack_pack, unpack_smul, Pi.smul_apply, raiseBoth, (lorenz_linear _).map_smul,
    gamma_smul]
  tens_ring

/-! ## Null emission: gauge part drops out -/

lemma deWitt_axis {h : Ten ℝ} (hh : defect h = 0) :
    deWitt nullTen h h = 2 * Complex.normSq (tt h) := by
  have hu : IsInv nullTen nullTen := by
    rw [IsInv, unpack_nullTen]
    intro i j
    exact congrFun (congrFun nullGram_mm i) j
  have hn : PairNull nullTen (Pi.single 0 1) (Pi.single 3 (-1)) := by
    constructor <;> simp [quad_nullTen, bil_nullTen]
  have he : Screen nullTen (Pi.single 0 1) (screenOf (Mat.one 4)) := by
    apply screen_of_nullFrame (inFrame_one _)
    rw [Mat.tp_one, Mat.one_mv]
    intro i; fin_cases i <;> rfl
  have hc : symC nullTen (Pi.single 0 1) h = 0 := by rw [symC_axis, hh, smul_zero]
  have ht := readTT_screenOf (Mat.one 4) h
  rw [inFrame_one] at ht
  rw [deWitt_screen hu hn he hc hc, dotProduct, Fin.sum_univ_two, ← ht,
    Complex.normSq_apply]
  rfl

/-- Pure ee component. -/
def pureEE (r : ℝ) : Ten ℝ := Pi.single s(0, 0) r

lemma pureEE_ee (r : ℝ) : pureEE r s(0, 0) = r :=
  Pi.single_eq_same ..

lemma unpack_pureEE (r : ℝ) (i j : Fin 4) :
    unpack (pureEE r) i j = if i = 0 ∧ j = 0 then r else 0 := by
  simp [pureEE, unpack, Pi.single_apply]

/-- Quadratic on a plane Lorenz jet: pure `ee`, measuring the TT norm. -/
lemma quadratic_axis (r : ℝ) {h : Ten ℝ} (hh : defect h = 0) :
    (-2 : ℝ) • quadratic nullTen (fun i => (Pi.single 0 r : X 4) i • h) =
    pureEE (r ^ 2 * Complex.normSq (tt h)) := by
  have hn : quad nullTen (Pi.single 0 r) = 0 := by simp [quad_nullTen]
  have hc : symC nullTen (Pi.single 0 r) h = 0 := by rw [symC_axis, hh, smul_zero]
  rw [quadratic_null hn hc, deWitt_axis hh]
  apply ext_ten
  intro i j
  simp only [unpack_smul, Pi.smul_apply, symMul, unpack_pack, unpack_pureEE,
    smul_eq_mul, Pi.single_apply, ite_and, show (half : ℝ) = 1/2 by simp [half]]
  split_ifs <;> ring

/-! ## Pure ee -/

lemma symC_pure (r v : ℝ) {ξ : X 4} (hξ : ξ 3 = 0) :
    symC (invTen (nullTen + pureEE r)) ξ (pureEE v) = 0 := by
  -- Multiplication on the right by the inverse, reading row 3,
  -- gives the sparsity needed of row 0 of the inverse.
  have hn (i : Fin 4) (hi : 3 ≠ i) : unpack (invTen (nullTen + pureEE r)) 0 i = 0 := by
    rw [invTen_unpack]
    let m : Mat 4 := unpack (nullTen + pureEE r)
    by_cases hd : m.det = 0
    · change m.toMatrix⁻¹ 0 i = 0
      rw [Matrix.nonsing_inv_apply_not_isUnit _ (fun h => h.ne_zero hd)]
      rfl
    · have hm (k : Fin 4) : m 3 k = if k = 0 then -1 else 0 := by
        unfold m
        rw [unpack_add, unpack_nullTen, Pi.add_apply, Pi.add_apply,
          unpack_pureEE, ite_eq_right (by simp), add_zero]
        cases k using fourRows <;> rfl
      simpa [hm, hi] using Mat.mm_inv_sum hd 3 i
  have ht : tr (invTen (nullTen + pureEE r)) (pureEE v) = 0 := by
    simp [tr, Fin.sum_univ_four, unpack_pureEE, hn]
  funext i
  simp [symC, ht, mv, Fin.sum_univ_four, unpack_pureEE, hn, hξ]

/-! ## Special first-order cancellation

Test on the double-null entry. The Lorenz term is zero; connection
terms can only change one slot; the correction differentiates in
the last direction.
-/

private lemma box_nn (u : Ten ℝ) (z : X 4) (G : GradTen) (ξ : X 4)
    {h : Ten ℝ} {n : X 4} (hh : mv h n = 0) :
    bil (boxFirst u z G (fun i => ξ i • h)) n n = 0 := by
  have hm (i : Fin 4) : ∑ j, unpack h i j * n j = 0 := congrFun hh i
  simp only [bil, boxFirst, unpack_add, unpack_neg, unpack_sum, unpack_smul, Finset.sum_apply,
    Pi.add_apply, Pi.neg_apply, Pi.smul_apply, unpack_sub, Pi.sub_apply, unpack_pack]
  tens_ring [hm]

lemma eFirst_nn (g u : Ten ℝ) (p : GradTen) (a : Aux ℝ)
    (ξ n : X 4) (h : Ten ℝ) (hc : symC u ξ h = 0) (hh : mv h n = 0) (hξ : n ⬝ᵥ ξ = 0) :
    bil (eFirst g u p a (fun i => ξ i • h)) n n = 0 := by
  have hz : symMul (mv g (T a)) 0 = 0 := by
    apply ext_ten
    intro i j
    rw [symMul, unpack_pack]
    simp [unpack]
  have hr : rev g u 0 = 0 := by simp [rev, tr, unpack]
  simp only [eFirst, lorenz_symbol, hc, Pi.zero_apply, zero_smul, Finset.sum_const_zero,
    zero_add, hz, hr, sub_zero, correction_smul]
  have hb := box_nn u (Raw.z a) (gamma u (physD g p (Raw.z a))) ξ hh
  unfold bil at hb ⊢
  unfold dotProduct at hξ
  simp only [unpack_add, unpack_smul, Pi.add_apply, Pi.smul_apply, unpack_pack]
  tens_ring [hb, hξ]

namespace Tube
open scoped Est

variable {g : Tube} {x : X 4}

private lemma dual_col (hf : (g.frm x).det ≠ 0) :
    (g.frm x).inv.mv ((g.frm x).tp 3) = Pi.single 3 1 := by
  funext i
  rw [Pi.single_apply]
  exact Mat.inv_mm_sum hf i 3

lemma mv_put_pure (hf : (g.frm x).det ≠ 0) (v : ℝ) :
    mv (g.put x (pureEE v)) ((g.frm x).tp 3) = 0 := by
  have he : mv (pureEE v) (Pi.single 3 1) = 0 := by
    funext i
    simp [mv, Fin.sum_univ_four, unpack_pureEE]
  rw [put_eq, inBase, mv_inFrame, dual_col hf, he, Mat.mv_zero]

lemma eFirst_put_pure (hf : (g.frm x).det ≠ 0)
    (G : Ten ℝ) (r : ℝ) (hG : inFrame (g.frm x) G = nullTen + pureEE r)
    (p : GradTen) (a : Aux ℝ) (v : ℝ)
    {ξ : X 4} (hξ : (g.frm x).tp.mv ξ 3 = 0) :
    unpack (inFrame (g.frm x)
      (eFirst G (invTen G) p a (fun i => ξ i • g.put x (pureEE v)))) 3 3 = 0 := by
  rw [unpack_inFrame_apply]
  refine eFirst_nn _ _ _ _ _ _ _ ?_ (mv_put_pure hf _) hξ
  have hd : (g.frm x).tp.det ≠ 0 := by rw [Mat.det_tp]; exact hf
  rw [← Mat.inv_mv_mv hd (symC _ _ _), ← symC_inFrame hf, put_eq,
    inFrame_inBase hf, ← invTen_inFrame, hG, symC_pure _ _ hξ, Mat.mv_zero]

private def testN (n : X 4) : Ten ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun h := bil h n n
    map_add' h k := by simp only [bil, unpack_add, Pi.add_apply]; tens_ring
    map_smul' r h := by simp only [bil, unpack_smul, Pi.smul_apply, RingHom.id_apply]; tens_ring
  }

/-- In differentiating the change of basis only one slot changes
at a time; on `nn` we get zero (a double zero undifferentiated). -/
lemma pd_put_pure (hf : (g.frm x).det ≠ 0)
    (hr : CAt 1 (fun y => (g.frm y).inv) x) (hp : CAt 1 g.put x)
    (j : Fin 4) (v : ℝ) :
    unpack (inFrame (g.frm x) (pd j g.put x (pureEE v))) 3 3 = 0 := by
  let n := (g.frm x).tp 3
  let t := fun y => (g.frm y).inv.mv n 0
  have ht : DifferentiableAt ℝ t x := by
    apply CAt.diff1
    unfold t Mat.mv; est
  have hz : t x = 0 := by unfold t n; rw [dual_col hf]; rfl
  have he : (fun y => testN n (g.put y (pureEE v))) = fun y => v * t y * t y := by
    funext y
    change bil _ n n = _
    rw [put_eq, inBase, bil_inFrame]
    simp [bil, unpack_pureEE, Fin.sum_univ_four, t]
  have hd : pd j (fun y => testN n (g.put y (pureEE v))) x = 0 := by
    have hd : DifferentiableAt ℝ (fun y => v * t y) x := (differentiableAt_const v).mul ht
    rw [he, pd_mul j hd ht, hz]
    simp
  rw [pd_clm, pd_eval j hp.diff1 (differentiableAt_const _), pd_const, map_zero, add_zero] at hd
  · rw [unpack_inFrame_apply]
    exact hd
  · exact hp.diff1.clm_apply (differentiableAt_const _)

end Tube

/-! ## Null expression for tension symbol -/

lemma lorenz_null (p : GradTen) (i : Fin 4) :
    lorenz nullTen p i =
      -p 0 s(i, 3) + p 1 s(i, 1) + p 2 s(i, 2) - p 3 s(i, 0) +
      p i s(0, 3) - defect (p i) 0 := by
  rw [lorenz, unpack_nullTen]
  simp [Fin.sum_univ_four, nullGram, unpack, defect, half, Sym2.eq_swap]
  ring

lemma lorenz_n (p : GradTen) :
    lorenz nullTen p 3 =
      -p 0 s(3, 3) + p 1 s(3, 1) + p 2 s(3, 2) - defect (p 3) 0 := by
  rw [lorenz_null, show s((3 : Fin 4), 0) = s(0, 3) from Sym2.eq_swap]
  ring

lemma lorenz_pure (p : X 4) :
    lorenz nullTen (fun i => pureEE (p i)) = Pi.single 0 (-p 3) := by
  funext i; rw [lorenz_null]
  simp only [defect, as_unpack, unpack_pureEE]
  by_cases hi : i = 0 <;> simp [hi]

/-! ## Principal symbol of divergence on trace reversal -/

lemma symbol_rev {g u : Ten ℝ} (hu : IsInv g u) (h : Ten ℝ) (ξ : X 4) :
    Raw.div u 0 0 (fun i => ξ i • rev g u h) = symC u ξ h := by
  funext j
  simp only [Raw.div, symC, rev, unpack_sub, Raw.mv, unpack_smul,
    show unpack (0 : Ten ℝ) = 0 from rfl, Pi.zero_apply, Pi.sub_apply, Pi.smul_apply]
  tens_ring [hu, unpack_swap u, unpack_swap h, unpack_swap g]

/-! ## Boosts -/

/-- Frame inverse metric for the perturbed metric. -/
def Uframe (q : Ten ℝ) := invTen (nullTen + q)

namespace Boost

/-- Weight for each covariant slot. -/
def wt (w : ℝ) (i : Fin 4) :=
  if i = 0 then w⁻¹ else if i = 3 then w else 1

def frame (w : ℝ) : Mat 4 :=
  fun i j => if i = j then wt w i else 0

variable (w : ℝ)

lemma wt_inv (i : Fin 4) : wt w⁻¹ i = (wt w i)⁻¹ := by
  unfold wt
  split_ifs <;> simp

lemma transpose : (frame w).tp = frame w := by
  funext i j
  by_cases hi : i = j <;> simp [frame, hi, eq_comm]

lemma vec (v : X 4) (i : Fin 4) :
    (frame w).mv v i = wt w i * v i := by
  simp [Mat.mv, frame]

lemma tensor (h : Ten ℝ) (i j : Fin 4) :
    unpack (inFrame (frame w) h) i j = wt w i * wt w j * unpack h i j := by
  rw [unpack_inFrame, Mat.pull, transpose]
  simp [Mat.mm, frame]
  ring

lemma grad (p : GradTen) (i : Fin 4) :
    gradFrame (frame w) p i = wt w i • inFrame (frame w) (p i) := by
  simp [gradFrame, frame]

variable {w} (hw : w ≠ 0)
include hw

lemma nonzero (i : Fin 4) : wt w i ≠ 0 := by
  unfold wt
  split_ifs <;> simp [hw]

lemma frame_mm : (frame w).mm (frame w⁻¹) = Mat.one 4 := by
  apply Mat.ext_mv
  intro v
  funext i
  rw [Mat.mm_mv, vec, vec, wt_inv, ← mul_assoc, mul_inv_cancel₀ (nonzero hw i),
    one_mul, Mat.one_mv]

lemma det : (frame w).det ≠ 0 := by
  have he := congrArg Mat.det (frame_mm hw)
  rw [Mat.det_mm, Mat.det_one] at he
  exact left_ne_zero_of_mul_eq_one he

lemma null : inFrame (frame w) nullTen = nullTen := by
  apply ext_ten
  intro i j; rw [tensor, unpack_nullTen]
  cases i using fourRows <;> cases j using fourRows <;>
    first | exact mul_zero _ | simp [wt, hw]

lemma uframe (q : Ten ℝ) :
    Uframe (inFrame (frame w) q) = inFrame (frame w).inv.tp (Uframe q) := by
  rw [Uframe, Uframe, ← invTen_inFrame, (inFrame_linear _).map_add, null hw]

lemma quadratic_boost (q : Ten ℝ) (p : GradTen) :
    inFrame (frame w) (quadratic (Uframe q) p) =
      quadratic (Uframe (inFrame (frame w) q)) (gradFrame (frame w) p) := by
  rw [uframe hw, quadratic_frame (det hw)]

lemma lorenz_boost (q : Ten ℝ) (p : GradTen) :
    (frame w).tp.mv (lorenz (Uframe q) p) =
      lorenz (Uframe (inFrame (frame w) q)) (gradFrame (frame w) p) := by
  rw [uframe hw, lorenz_frame (det hw)]

end Boost

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon
