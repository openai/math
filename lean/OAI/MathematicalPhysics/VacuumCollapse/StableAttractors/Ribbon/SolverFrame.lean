module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Geometry
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSymbol
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.GeoTensorTactic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSymbolPull

/-!
# Linear algebra of null frames

Ribbon carrier and edge components in frame `(e,A,n)`; projections
and injections. Frame actions on covariant tensors and symbol
identities. In Section ECarrier, at the tube axis the phase gradient
has frame components `(r,0,0,0)` (`r` nonzero). Then the Lorenz symbol is −r times
`defect`, and gauge polarizations are precisely `onlyGauge`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon

set_option autoImplicit false

@[expose] public noncomputable section

open scoped TensRing
open ER

/-! ## Components -/

/-- For `cases` on coordinate indices (preserving numeral notation). -/
lemma fourRows {P : Fin 4 → Prop} (h₀ : P 0) (h₁ : P 1) (h₂ : P 2) (h₃ : P 3)
    (i : Fin 4) : P i := by
  fin_cases i <;> assumption

lemma unpack_onlyTT (b : ℂ) (i j : Fin 4) :
    unpack (onlyTT b) i j =
    if i = 1 then (if j = 1 then b.re else if j = 2 then b.im else 0)
    else if i = 2 then (if j = 1 then b.im else if j = 2 then -b.re else 0)
    else 0 := by
  unfold onlyTT
  rw [unpack_pack_eq]
  intro i j
  cases i using fourRows <;> cases j using fourRows <;> rfl

lemma unpack_onlyGauge (a : X 4) (i j : Fin 4) :
    unpack (onlyGauge a) i j =
    if i = 0 then a j else if j = 0 then a i else 0 := by
  unfold onlyGauge
  rw [unpack_pack_eq]
  intro i j
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj]

lemma unpack_onlyDefect (a : X 4) (i j : Fin 4) :
    unpack (onlyDefect a) i j =
    if i = 0 ∨ j = 0 then 0
    else if i = 3 then a j
    else if j = 3 then a i
    else if i = j then a 0 else 0 := by
  unfold onlyDefect
  rw [unpack_pack_eq]
  intro i j
  cases i using fourRows <;> cases j using fourRows <;> rfl

/-- Reassemble from (tt,gauge,defect). -/
lemma ten_split (h : Ten ℝ) :
    onlyTT (tt h) + onlyGauge (gauge h) + onlyDefect (defect h) = h := by
  apply ext_ten
  intro i j
  unfold tt gauge defect
  simp only [unpack_add, Pi.add_apply, unpack_onlyTT, unpack_onlyGauge, unpack_onlyDefect]
  cases i using fourRows <;> cases j using fourRows <;>
    simp +decide only [unpack, Sym2.eq_swap, ite_true, ite_false, zero_add, add_zero] <;> ring

lemma as_unpack (h : Ten ℝ) (i j : Fin 4) : h s(i, j) = unpack h i j := rfl

@[simp] lemma tt_onlyTT (b : ℂ) : tt (onlyTT b) = b := by
  simp [tt, as_unpack, unpack_onlyTT]

@[simp] lemma tt_onlyGauge (a : X 4) : tt (onlyGauge a) = 0 := by
  simp [Complex.ext_iff, tt, as_unpack, unpack_onlyGauge]

@[simp] lemma tt_onlyDefect (a : X 4) : tt (onlyDefect a) = 0 := by
  simp [Complex.ext_iff, tt, as_unpack, unpack_onlyDefect]

@[simp] lemma gauge_onlyTT (a : ℂ) : gauge (onlyTT a) = 0 := by
  funext i
  simp [gauge, as_unpack, unpack_onlyTT]

@[simp] lemma gauge_onlyGauge (a : X 4) : gauge (onlyGauge a) = a := by
  funext i
  simp [gauge, as_unpack, unpack_onlyGauge]

@[simp] lemma gauge_onlyDefect (a : X 4) : gauge (onlyDefect a) = 0 := by
  funext i
  simp [gauge, as_unpack, unpack_onlyDefect]

@[simp] lemma defect_onlyTT (a : ℂ) : defect (onlyTT a) = 0 := by
  funext i
  simp [defect, as_unpack, unpack_onlyTT]

@[simp] lemma defect_onlyGauge (a : X 4) : defect (onlyGauge a) = 0 := by
  funext i
  by_cases hi : i = 0 <;> simp [defect, as_unpack, unpack_onlyGauge, hi]

@[simp] lemma defect_onlyDefect (a : X 4) : defect (onlyDefect a) = a := by
  funext i
  by_cases hi : i = 0 <;> simp [defect, as_unpack, unpack_onlyDefect, hi]

lemma tt_linear : IsLinearMap ℝ tt where
  map_add a b := by simp [Complex.ext_iff, tt]; ring
  map_smul r a := by simp [Complex.ext_iff, tt]; ring

lemma gauge_linear : IsLinearMap ℝ gauge := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

lemma defect_linear : IsLinearMap ℝ defect where
  map_add a b := by
    funext i
    simp only [defect, Pi.add_apply]
    split
    · ring
    · rfl
  map_smul r a := by
    funext i
    simp only [defect, Pi.smul_apply, smul_eq_mul]
    split
    · ring
    · rfl

lemma ten_ext {h k : Ten ℝ} (ht : tt h = tt k) (hg : gauge h = gauge k)
    (hd : defect h = defect k) : h = k := by
  rw [← ten_split h, ht, hg, hd, ten_split]

private lemma injections_linear :
    IsLinearMap ℝ onlyTT ∧ IsLinearMap ℝ onlyGauge ∧ IsLinearMap ℝ onlyDefect := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    constructor
    · exact fun _ _ => ten_ext (by simp [tt_linear.map_add])
        (by simp [gauge_linear.map_add]) (by simp [defect_linear.map_add])
    · exact fun _ _ => ten_ext (by simp [tt_linear.map_smul])
        (by simp [gauge_linear.map_smul]) (by simp [defect_linear.map_smul])

lemma onlyTT_linear : IsLinearMap ℝ onlyTT := injections_linear.1
lemma onlyGauge_linear : IsLinearMap ℝ onlyGauge := injections_linear.2.1
lemma onlyDefect_linear : IsLinearMap ℝ onlyDefect := injections_linear.2.2

/-- Use `asCLM` whenever a coefficient is given as an unbundled linear map. -/
lemma coe_asCLM {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E]
    {f : E → F} (hf : IsLinearMap ℝ f) : ⇑(asCLM f) = f := by
  let L := (IsLinearMap.mk' f hf).toContinuousLinearMap
  change ⇑(fderiv ℝ L 0) = _
  exact congrArg _ L.fderiv

lemma tt_asCLM : ⇑(asCLM tt) = tt := coe_asCLM tt_linear
lemma onlyTT_asCLM : ⇑(asCLM onlyTT) = onlyTT := coe_asCLM onlyTT_linear
lemma gauge_asCLM : ⇑(asCLM gauge) = gauge := coe_asCLM gauge_linear
lemma onlyGauge_asCLM : ⇑(asCLM onlyGauge) = onlyGauge := coe_asCLM onlyGauge_linear
lemma defect_asCLM : ⇑(asCLM defect) = defect := coe_asCLM defect_linear
lemma onlyDefect_asCLM : ⇑(asCLM onlyDefect) = onlyDefect := coe_asCLM onlyDefect_linear

/-! ## Frame action -/

variable (f f' : Mat 4) (h g : Ten ℝ)

-- Identify with the linear pullback for symmetric tensors.

private lemma pull : inFrame f = pullSym f :=
  funext fun _ => (pullSym_apply ..).symm

lemma unpack_inFrame : unpack (inFrame f h) = Mat.pull (unpack h) f := by
  rw [pull, unpack_pullSym]

lemma inFrame_linear : IsLinearMap ℝ (inFrame f) := by
  rw [pull]
  exact (pullSym f).isLinear

lemma inBase_linear : IsLinearMap ℝ (inBase f) :=
  inFrame_linear _

lemma inFrame_mm : inFrame (f.mm f') h = inFrame f' (inFrame f h) := by
  rw [pull, pull, pull, pullSym_mm]

lemma inFrame_one : inFrame (Mat.one 4) h = h := by
  rw [pull, pullSym_one]

lemma Tube.put_eq (g : Tube) (x : X 4) : ⇑(g.put x) = inBase (g.frm x) :=
  coe_asCLM (inBase_linear _)

section
variable {f}

lemma inFrame_inBase (hf : f.det ≠ 0) (h : Ten ℝ) :
    inFrame f (inBase f h) = h := by
  rw [inBase, ← inFrame_mm, Mat.inv_mm_self hf, inFrame_one]

lemma inBase_inFrame (hf : f.det ≠ 0) (h : Ten ℝ) :
    inBase f (inFrame f h) = h := by
  rw [inBase, ← inFrame_mm, Mat.mm_inv hf, inFrame_one]

end

lemma invTen_inFrame :
    invTen (inFrame f g) = inFrame f.inv.tp (invTen g) := by
  rw [pull, pull, invTen_pullSym]

open ER.Raw

lemma mv_inFrame (v : X 4) :
    mv (inFrame f h) v = f.tp.mv (mv h (f.mv v)) := by
  change Mat.mv (unpack _) _ = f.tp.mv (Mat.mv (unpack h) _)
  rw [unpack_inFrame, Mat.pull, Mat.mm_mv, Mat.mm_mv]

lemma bil_inFrame (v w : X 4) :
    bil (inFrame f h) v w = bil h (f.mv v) (f.mv w) := by
  change Mat.bil (unpack _) _ _ = Mat.bil (unpack _) _ _
  rw [unpack_inFrame, Mat.pull_bil]

lemma inFrame_symMul (ξ η : X 4) :
    inFrame f (symMul ξ η) = symMul (f.tp.mv ξ) (f.tp.mv η) := by
  rw [pull, pullSym_symMul]

section
variable {f} (hf : f.det ≠ 0)
include hf

lemma bil_dual_inFrame (u : Ten ℝ) (ξ η : X 4) :
    bil (inFrame f.inv.tp u) (f.tp.mv ξ) (f.tp.mv η) = bil u ξ η := by
  rw [bil_inFrame, ← Mat.mm_mv, ← Mat.mm_mv, ← Mat.tp_mm,
    Mat.mm_inv hf, Mat.tp_one, Mat.one_mv, Mat.one_mv]

lemma symC_inFrame (u : Ten ℝ) (ξ : X 4) (h : Ten ℝ) :
    symC (inFrame f.inv.tp u) (f.tp.mv ξ) (inFrame f h) = f.tp.mv (symC u ξ h) := by
  rw [pull, pull, symC_frame hf]

lemma symJ_inFrame (g : Ten ℝ) (ξ v : X 4) :
    symJ (inFrame f g) (f.tp.mv ξ) (f.inv.mv v) = inFrame f (symJ g ξ v) := by
  rw [symJ, mv_inFrame, Mat.mv_inv_mv hf, symJ, (inFrame_linear f).map_smul,
    inFrame_symMul]

end

/-! ## Null Gram matrix -/

def nullTen : Ten ℝ := pack nullGram

lemma unpack_nullTen : unpack nullTen = nullGram :=
  unpack_pack_eq (by intro i j; cases i using fourRows <;> cases j using fourRows <;> rfl)

lemma mv_nullGram (v : X 4) :
    nullGram.mv v = ![-v 3, v 1, v 2, -v 0] := by
  funext i
  rw [Mat.mv, Fin.sum_univ_four]
  cases i using fourRows <;> simp [nullGram]

lemma mv_nullTen (v : X 4) :
    mv nullTen v = ![-v 3, v 1, v 2, -v 0] := by
  change Mat.mv (unpack _) _ = _
  rw [unpack_nullTen, mv_nullGram]

lemma nullGram_mm : nullGram.mm nullGram = Mat.one 4 := by
  apply Mat.ext_mv
  intro v
  rw [Mat.mm_mv, mv_nullGram, mv_nullGram, Mat.one_mv]
  funext i
  cases i using fourRows <;> simp

lemma det_nullGram_ne : nullGram.det ≠ 0 := by
  have h := congrArg Mat.det nullGram_mm
  rw [Mat.det_mm, Mat.det_one] at h
  exact left_ne_zero_of_mul_eq_one h

lemma inv_nullGram : nullGram.inv = nullGram := by
  calc
    _ = nullGram.inv.mm (nullGram.mm nullGram) := by rw [nullGram_mm, Mat.mm_one]
    _ = _ := by rw [← Mat.mm_assoc, Mat.inv_mm_self det_nullGram_ne, Mat.one_mm]

lemma invTen_nullTen : invTen nullTen = nullTen := by
  rw [invTen, unpack_nullTen, inv_nullGram, nullTen]

lemma mv_nullTen_twice (v : X 4) : mv nullTen (mv nullTen v) = v := by
  change Mat.mv (unpack _) (Mat.mv (unpack _) _) = _
  rw [unpack_nullTen, ← Mat.mm_mv, nullGram_mm, Mat.one_mv]

lemma bil_nullTen (v w : X 4) :
    bil nullTen v w = -v 0 * w 3 + v 1 * w 1 + v 2 * w 2 - v 3 * w 0 := by
  have e : bil nullTen v w = v ⬝ᵥ mv nullTen w := by
    unfold bil dotProduct mv
    tens_ring
  rw [e, mv_nullTen]
  simp [dotProduct, Fin.sum_univ_four]
  ring

lemma quad_nullTen (v : X 4) :
    quad nullTen v = -2 * v 0 * v 3 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [quad, bil_nullTen]
  ring

lemma tr_nullTen :
    tr nullTen h = -2 * h s(0, 3) + h s(1, 1) + h s(2, 2) := by
  rw [tr, unpack_nullTen]
  simp [Fin.sum_univ_four, nullGram, unpack, Sym2.eq_swap]
  ring

lemma symC_nullTen (ξ : X 4) (i : Fin 4) :
    symC nullTen ξ h i =
    -h s(i, 0) * ξ 3 + h s(i, 1) * ξ 1 + h s(i, 2) * ξ 2 - h s(i, 3) * ξ 0 +
      (h s(0, 3) - defect h 0) * ξ i := by
  rw [symC, mv_nullTen, tr_nullTen]
  simp [mv, Fin.sum_univ_four, unpack, defect, half]
  ring

lemma symC_axis (r : ℝ) :
    symC nullTen (Pi.single 0 r) h = -r • defect h := by
  funext i
  rw [symC_nullTen]
  by_cases hi : i = 0 <;>
    simp [hi, defect, Sym2.eq_swap] <;> ring

/-- The fixed identification of gauge vectors with gauge components
at frequency `(1,0,0,0)`: lower by the Gram and double the `e` component.
See `symJ_axis`. -/
def gaugeMixEquiv : X 4 ≃ₗ[ℝ] X 4 where
  toFun v := ![-2 * v 3, v 1, v 2, -v 0]
  invFun v := ![-v 3, v 1, v 2, -v 0 / 2]
  left_inv v := by
    funext i
    cases i using fourRows <;> simp
  right_inv v := by
    funext i
    cases i using fourRows <;> simp
    ring
  map_add' a b := by
    funext i
    cases i using fourRows <;> simp <;> ring
  map_smul' r a := by
    funext i
    cases i using fourRows <;> simp
    ring

def gaugeMix : X 4 →L[ℝ] X 4 := gaugeMixEquiv.toLinearMap.toContinuousLinearMap

def gaugeUnmix : X 4 →L[ℝ] X 4 := gaugeMixEquiv.symm.toLinearMap.toContinuousLinearMap

lemma gaugeMix_apply (v : X 4) :
    gaugeMix v = ![-2 * v 3, v 1, v 2, -v 0] := rfl

lemma gaugeUnmix_apply (v : X 4) :
    gaugeUnmix v = ![-v 3, v 1, v 2, -v 0 / 2] := rfl

lemma gaugeMix_left (v : X 4) : gaugeUnmix (gaugeMix v) = v := gaugeMixEquiv.left_inv v

lemma gaugeMix_right (v : X 4) : gaugeMix (gaugeUnmix v) = v := gaugeMixEquiv.right_inv v

lemma symJ_axis (r : ℝ) (v : X 4) :
    symJ nullTen (Pi.single 0 r) v = onlyGauge (r • gaugeMix v) := by
  have he (i : Fin 4) :
      gaugeMix v i = (if i = 0 then 2 else 1) * mv nullTen v i := by
    rw [gaugeMix_apply, mv_nullTen]
    cases i using fourRows <;> simp
  apply ext_ten
  intro i j
  simp only [symJ, unpack_smul, Pi.smul_apply, unpack_onlyGauge, symMul, unpack_pack,
    smul_eq_mul, he]
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj, half]
  ring

/-! ## Screen -/

/-- Screen pair given by the frame. -/
def screenOf (f : Mat 4) : Basis2 ℝ := fun i => f.tp (tx i)

lemma unpack_inFrame_apply (i j : Fin 4) :
    unpack (inFrame f h) i j = bil h (f.tp i) (f.tp j) := by
  rw [unpack_inFrame]
  unfold Mat.pull Mat.mm bil Mat.tp
  tens_ring

def planeComplex : Two ℝ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun v := ⟨v 0, v 1⟩
    map_add' a b := rfl
    map_smul' r a := by apply Complex.ext <;> simp
  }

lemma readTT_screenOf :
    planeComplex (readTT (screenOf f) h) = tt (inFrame f h) := by
  unfold tt
  simp only [as_unpack, unpack_inFrame_apply]
  apply Complex.ext
  · change half * (bil h (f.tp 1) (f.tp 1) - bil h (f.tp 2) (f.tp 2)) = _ / 2
    simp [half]; ring
  · rfl

lemma plane_ttDrift (ω : ℝ) (v : Two ℝ) :
    planeComplex (ttDrift ω v) = (2 * ω) • (Complex.I * planeComplex v) := by
  rw [ttDrift, map_smul]
  congr 1
  change (⟨-v 1, v 0⟩ : ℂ) = Complex.I * (⟨v 0, v 1⟩ : ℂ)
  apply Complex.ext <;> simp

lemma screen_of_nullFrame {g : Ten ℝ} {f : Mat 4} {ξ : X 4}
    (hg : inFrame f g = nullTen)
    (hξ : ∀ i, f.tp.mv ξ (tx i) = 0) : Screen g ξ (screenOf f) where
  ker i := by rw [dotProduct_comm]; exact hξ i
  ortho i j := by
    rw [screenOf, screenOf, ← unpack_inFrame_apply, hg, unpack_nullTen]
    fin_cases i <;> fin_cases j <;> rfl

namespace Tube.PointOK
variable {s : Span} {g : Tube} {x : X 4} (hp : PointOK s g x)
include hp

lemma inFrame_put (v : Ten ℝ) : inFrame (g.frm x) (g.put x v) = v := by
  rw [put_eq, inFrame_inBase hp.frame_det]

lemma put_inFrame (v : Ten ℝ) : g.put x (inFrame (g.frm x) v) = v := by
  rw [put_eq, inBase_inFrame hp.frame_det]

lemma inFrame_host : inFrame (g.frm x) (g.host x) = nullTen :=
  congrArg pack hp.frame

lemma inFrame_inv : inFrame (g.frm x).inv.tp (g.inv x) = nullTen := by
  rw [inv, ← invTen_inFrame, hp.inFrame_host, invTen_nullTen]

end Tube.PointOK

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon
