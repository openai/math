module

public import OAI.Analysis.Harmonic.SolidHarmonic.VJet.NearlyInternalJet
public import OAI.Analysis.AsymptoticField.NearlyInternalFunctions
public import OAI.Analysis.AsymptoticField.VectorRepresentation

/-! # Nearly-internal harmonic jets: interface

Additive pieces (use together as needed):

* `[HarmCol]`: velocity evaluation.
* `[HarmColShift]`: coefficient algebra and transfer.
* `[HarmColAlgebra]`: scalar potentials; rotations (regular jets).

In bounds all norms on Col are sharp norms.
-/

open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.Analysis.Harmonic

@[expose] public noncomputable section

open Set

namespace SolidHarmonic

open AsymptoticField
open scoped FastNormed FastVector FastRealJet FastCol FastVJet
open scoped Matrix Matrix.Norms.Elementwise

/-! ## Velocity evaluation -/

namespace VJet

variable [Scale]

class ColFunctions : Prop where
  represents_ceval {d} {j' : ℕ → VJet d} {j : Col (VJet d)} {x' : ℕ → R3} {x : AsymptoticVector3}
      (hj : Represents j' j) (hx : VRep x' x) :
    VRep (fun n => (j' n).eval (x' n)) (ceval j x)
  represents_jacobianWithin_ceval {d} {j' : ℕ → VJet d}
    {j : Col (VJet d)} {x' : ℕ → R3} {x : AsymptoticVector3}
      (hj : Represents j' j) (hx : VRep x' x) :
    Represents (fun n => Matrix.of fun i k => partialDeriv k (j' n).eval (x' n) i)
      (jacobianWithin univ (ceval j) x)
  represents_couter {d} {j' : ℕ → VJet d} {j : Col (VJet d)} {x' : ℕ → R3} {x : AsymptoticVector3}
      (hj : Represents j' j) (hx : VRep x' x) (hne : x ≠ 0) :
    VRep (fun n => (j' n).outer (x' n)) (couter j x)
  represents_jacobianWithin_couter {d} {j' : ℕ → VJet d}
    {j : Col (VJet d)} {x' : ℕ → R3} {x : AsymptoticVector3}
      (hj : Represents j' j) (hx : VRep x' x) (hne : x ≠ 0) :
    Represents (fun n => Matrix.of fun i k => partialDeriv k (j' n).outer (x' n) i)
      (jacobianWithin univ (couter j) x)

  regular_ceval (d) : Regular (Function.uncurry (ceval (d := d)))
  regularOn_couter (d) : RegularOn (Function.uncurry (couter (d := d))) {p | p.2 ≠ 0}
  regular_jacobianWithin_ceval (d) : Regular
    (fun p : Col (VJet d) × AsymptoticVector3 => jacobianWithin univ (ceval p.1) p.2)
  regularOn_jacobianWithin_couter (d) :
    RegularOn (fun p : Col (VJet d) × AsymptoticVector3 => jacobianWithin univ (couter p.1) p.2)
      {p | p.2 ≠ 0}

  cdiv_ceval {d} (j : Col (VJet d)) (x) : cdiv univ (ceval j) x = 0
  ccurl_ceval {d} (j : Col (VJet d)) (x) : ccurl univ (ceval j) x = 0
  cdiv_couter {d} (j : Col (VJet d)) {x} (hx : x ≠ 0) : cdiv univ (couter j) x = 0
  ccurl_couter {d} (j : Col (VJet d)) {x} (hx : x ≠ 0) : ccurl univ (couter j) x = 0

  ceval_add {d} (j k : Col (VJet d)) (x) : ceval (j + k) x = ceval j x + ceval k x
  ceval_smul {d} (a : 𝓡) (j : Col (VJet d)) (x) : ceval (a • j) x = a • ceval j x
  couter_add {d} (j k : Col (VJet d)) (x) : couter (j + k) x = couter j x + couter k x
  couter_smul {d} (a : 𝓡) (j : Col (VJet d)) (x) : couter (a • j) x = a • couter j x

  cjet_ceval_joint {d} {j : Col (VJet d)} {x : AsymptoticVector3}
      {A R : ℝ} (hj : ‖j‖ ≤ A) (hx : max 1 ‖x‖ ≤ R) :
    JetBound ({k | ‖k‖ ≤ A} ×ˢ {y | ‖y‖ ≤ R}) (Function.uncurry ceval) (j, x) (A * R ^ d)
  cjet_couter_joint {d} {j : Col (VJet d)} {x : AsymptoticVector3}
      {A : ℝ} (hj : ‖j‖ ≤ A) (hx : x ≠ 0) :
    JetBound ({k | ‖k‖ ≤ A} ×ˢ {y | ‖y‖ ≤ ‖x‖}) (Function.uncurry couter) (j, x)
      (A * ‖x‖⁻¹ ^ 3 * (max 1 ‖x‖⁻¹) ^ d)

  cjet_ceval {d} (j : Col (VJet d)) (x) :
    JetBound {v | ‖v‖ ≤ max 1 ‖x‖} (ceval j) x (‖j‖ * (max 1 ‖x‖) ^ d)
  cjet_couter {d} (j : Col (VJet d)) {x} (hx : x ≠ 0) :
    JetBound {v | ‖v‖ ≤ ‖x‖} (couter j) x (‖j‖ * ‖x‖⁻¹ ^ 3 * (max 1 ‖x‖⁻¹) ^ d)

  norm_jacobianWithin_ceval_unit {d} (j : Col (VJet d)) {x} (hx : ‖x‖ ≤ 1) :
    ‖jacobianWithin univ (ceval j) x‖ ≤ ‖j‖
  lip_jacobianWithin_couter_unit {d} (j : Col (VJet d)) {x y} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖jacobianWithin univ (couter j) x - jacobianWithin univ (couter j) y‖ ≤ ‖j‖ * ‖x - y‖

export ColFunctions (represents_ceval represents_jacobianWithin_ceval
  represents_couter represents_jacobianWithin_couter regular_ceval regularOn_couter
  regular_jacobianWithin_ceval regularOn_jacobianWithin_couter
    cdiv_ceval ccurl_ceval cdiv_couter ccurl_couter ceval_add
  ceval_smul couter_add couter_smul cjet_ceval_joint cjet_couter_joint cjet_ceval cjet_couter
  norm_jacobianWithin_ceval_unit lip_jacobianWithin_couter_unit)

variable [ColFunctions] {d : ℕ}

/-- Jet evaluation at a fixed position. -/
def cevalL (x : AsymptoticVector3) :
    Col (VJet d) →L[𝓡] AsymptoticVector3 := LinearMap.toContinuousLinearMap {
  toFun j := ceval j x
  map_add' _ _ := ceval_add ..
  map_smul' _ _ := ceval_smul .. }

def couterL (x : AsymptoticVector3) :
    Col (VJet d) →L[𝓡] AsymptoticVector3 := LinearMap.toContinuousLinearMap {
  toFun j := couter j x
  map_add' _ _ := couter_add ..
  map_smul' _ _ := couter_smul .. }

theorem cevalL_apply (x : AsymptoticVector3) (j : Col (VJet d)) : cevalL x j = ceval j x := rfl

theorem ceval_sub (j k : Col (VJet d)) (x) :
    ceval (j - k) x = ceval j x - ceval k x := map_sub (cevalL x) j k

theorem couter_sub (j k : Col (VJet d)) (x) :
    couter (j - k) x = couter j x - couter k x := map_sub (couterL x) j k

@[simp] theorem ceval_zero (d) (x) : ceval (d := d) 0 x = 0 := map_zero (cevalL x)

@[simp] theorem couter_zero (d) (x) : couter (d := d) 0 x = 0 := map_zero (couterL x)

theorem cjet_ceval_unit (j : Col (VJet d)) {x} (hx : ‖x‖ ≤ 1) :
    JetBound {v | ‖v‖ ≤ 1} (ceval j) x ‖j‖ := by
  simpa [max_eq_left hx] using cjet_ceval j x

theorem cjet_couter_unit (j : Col (VJet d)) {x} (hx : ‖x‖ = 1) :
    JetBound {v | ‖v‖ ≤ 1} (couter j) x ‖j‖ := by
  have h : x ≠ 0 := norm_ne_zero_iff.mp (by simp [hx])
  simpa [hx] using cjet_couter j h

end VJet

class HarmCol : Prop where
  functions [Scale] : VJet.ColFunctions

attribute [instance] HarmCol.functions

/-! ## Transfer operators -/

namespace VJet

variable [Scale]

class ColShiftRep : Prop where
  represents_ccut {d} (e) {j' : ℕ → VJet d} {j : Col (VJet d)} (hj : Represents j' j) :
    Represents (fun i => cut e (j' i)) (ccut e j)

  represents_cscale {d} {j' : ℕ → VJet d} {j : Col (VJet d)} {r' : ℕ → ℝ} {r : 𝓡}
      (hr : Represents r' r) (hj : Represents j' j) :
    Represents (fun i => scale (r' i) (j' i)) (cscale r j)
  represents_cscaleOut {d} {j' : ℕ → VJet d} {j : Col (VJet d)} {r' : ℕ → ℝ} {r : 𝓡}
      (hr : Represents r' r) (hj : Represents j' j) (hne : r ≠ 0) :
    Represents (fun i => scaleOut (r' i) (j' i)) (cscaleOut r j)

  represents_ctranslate {d} {j' : ℕ → VJet d} {j : Col (VJet d)} {p' : ℕ → R3} {p : AsymptoticVector3}
      (hp : VRep p' p) (hj : Represents j' j) :
    Represents (fun i => translate (p' i) (j' i)) (ctranslate p j)
  represents_ctranslateOut {d} {j' : ℕ → VJet d}
    {j : Col (VJet d)} {p' : ℕ → R3} {p : AsymptoticVector3}
      (hp : VRep p' p) (hj : Represents j' j) :
    Represents (fun i => translateOut (p' i) (j' i)) (ctranslateOut p j)

  represents_cdown {d} {j' : ℕ → VJet d} {j : Col (VJet d)} {p' : ℕ → R3} {p : AsymptoticVector3}
      {n' : ℕ → ℝ} {n : 𝓡}
      (hn : Represents n' n) (hp : VRep p' p) (hj : Represents j' j) (hne : n ≠ 0) :
    Represents (fun i => down (n' i) (p' i) (j' i)) (cdown n p j)

export ColShiftRep (represents_ccut represents_cscale represents_cscaleOut
  represents_ctranslate represents_ctranslateOut represents_cdown)

class ColShiftAlgebra : Prop where
  ccut_self {d} (j : Col (VJet d)) : ccut d j = j
  ccut_ccut {d e k} (j : Col (VJet d)) (h : min d k ≤ e) : ccut k (ccut e j) = ccut k j
  ccut_cscale {d} (j : Col (VJet d)) (e r) : ccut e (cscale r j) = cscale r (ccut e j)
  cscale_cscale {d} (j : Col (VJet d)) (r s) :
    cscale s (cscale r j) = cscale (r * s) j
  cscaleOut_cscaleOut {d} (j : Col (VJet d)) (r s) :
    cscaleOut s (cscaleOut r j) = cscaleOut (r * s) j
  cscale_one {d} (j : Col (VJet d)) : cscale 1 j = j
  cscaleOut_one {d} (j : Col (VJet d)) : cscaleOut 1 j = j

  ceval_ccut {d} (j : Col (VJet d)) {e} (h : d ≤ e) :
    ceval (ccut e j) = ceval j
  couter_ccut {d} (j : Col (VJet d)) {e} (h : d ≤ e) :
    couter (ccut e j) = couter j
  ceval_cscale {d} (j : Col (VJet d)) (r x) :
    ceval (cscale r j) x = ceval j (r • x)
  couter_cscaleOut {d} (j : Col (VJet d)) {r} (hr : 0 < r) (x) :
    couter (cscaleOut r j) x = couter j (r • x)
  ceval_ctranslate {d} (j : Col (VJet d)) (p x) :
    ceval (ctranslate p j) x = ceval j (p + x)
  ceval_cdown {d} (j : Col (VJet d)) (n p x) :
    ceval (cdown n p j) x = n⁻¹ • ceval j (p + n⁻¹ • x)

export ColShiftAlgebra (ccut_self ccut_ccut ccut_cscale cscale_cscale cscaleOut_cscaleOut cscale_one
  cscaleOut_one ceval_ccut couter_ccut ceval_cscale couter_cscaleOut ceval_ctranslate ceval_cdown)

theorem ceval_rescale [ColShiftAlgebra] {d} (u : Col (VJet d))
    (R : 𝓡) {r : 𝓡} (hne : r ≠ 0) (x) :
    ceval (cscale (r / R) u) (r⁻¹ • x) = ceval u (R⁻¹ • x) := by
  rw [ceval_cscale, div_eq_inv_mul, mul_smul, smul_inv_smul₀ hne]

/-- Compare a jet normalized at radius `R` to a unit-normalized jet
of lower degree, using intermediate radius `r`. -/
theorem ceval_compare [ColFunctions] [ColShiftAlgebra] {d e}
    (u : Col (VJet d)) (v : Col (VJet e)) (R : 𝓡) {r : 𝓡} (hne : r ≠ 0) (h : e ≤ d) (x) :
    ceval u (R⁻¹ • x) - ceval v x =
      ceval (cscale (r / R) u - ccut d (cscale r v)) (r⁻¹ • x) := by
  rw [ceval_sub, ceval_rescale _ _ hne, ceval_ccut _ h, ceval_cscale, smul_inv_smul₀ hne]

class ColShiftBounds : Prop where
  norm_ccut_le (d e) : ‖ccut (d := d) e‖ ≤ 1
  norm_cscale_le (d) (r) : ‖cscale (d := d) r‖ ≤ (max 1 ‖r‖) ^ d
  norm_cscaleOut_le (d) (r) :
    ‖cscaleOut (d := d) r‖ ≤ ‖r‖⁻¹ ^ 3 * (max 1 ‖r‖⁻¹) ^ d
  norm_cscale_small {d e} {j : Col (VJet d)} {r : 𝓡} (hj : ccut e j = 0) (hr : ‖r‖ ≤ 1) :
    ‖cscale r j‖ ≤ ‖r‖ ^ (e + 1) * ‖j‖

  regular_cscale (d) : Regular (fun z : 𝓡 × Col (VJet d) => cscale z.1 z.2)
  regular_ctranslate (d) : Regular (fun z : AsymptoticVector3 × Col (VJet d) => ctranslate z.1 z.2)
  regular_ctranslateOut (d) : Regular
    (fun z : AsymptoticVector3 × Col (VJet d) => ctranslateOut z.1 z.2)
  regular_cdown (d n) : Regular (fun z : AsymptoticVector3 × Col (VJet d) => cdown n z.1 z.2)
  regular_cup (d n) : Regular (fun z : AsymptoticVector3 × Col (VJet d) => cup n z.1 z.2)

  cjet_cscale {d} {r : 𝓡} {j : Col (VJet d)}
      {R A : ℝ} (hr : max 1 ‖r‖ ≤ R) (hj : ‖j‖ ≤ A) :
    JetBound ({y | ‖y‖ ≤ R} ×ˢ {k | ‖k‖ ≤ A})
      (fun z => cscale z.1 z.2) (r, j) (R ^ d * A)
  cjet_ctranslate {d} {p : AsymptoticVector3} {j : Col (VJet d)}
      {R A : ℝ} (hp : max 1 ‖p‖ ≤ R) (hj : ‖j‖ ≤ A) :
    JetBound ({y | ‖y‖ ≤ R} ×ˢ {k | ‖k‖ ≤ A})
      (fun z => ctranslate z.1 z.2) (p, j) (R ^ d * A)
  cjet_ctranslateOut {d} {p : AsymptoticVector3} {j : Col (VJet d)}
      {R A : ℝ} (hp : max 1 ‖p‖ ≤ R) (hj : ‖j‖ ≤ A) :
    JetBound ({y | ‖y‖ ≤ R} ×ˢ {k | ‖k‖ ≤ A})
      (fun z => ctranslateOut z.1 z.2) (p, j) (R ^ d * A)
  cjet_cdown {d} {n : 𝓡} (hn : 1 ≤ ‖n‖) {p : AsymptoticVector3} {j : Col (VJet d)}
      {R A : ℝ} (hp : max 1 ‖p‖ ≤ R) (hj : ‖j‖ ≤ A) :
    JetBound ({y | ‖y‖ ≤ R} ×ˢ {k | ‖k‖ ≤ A})
      (fun z => cdown n z.1 z.2) (p, j) (‖n‖⁻¹ * R ^ d * A)
  cjet_cup {d} {n : 𝓡} (hn : 1 ≤ ‖n‖) {p : AsymptoticVector3} {j : Col (VJet d)}
      {R A : ℝ} (hp : max 1 ‖p‖ ≤ R) (hj : ‖j‖ ≤ A) :
    JetBound ({y | ‖y‖ ≤ R} ×ˢ {k | ‖k‖ ≤ A})
      (fun z => cup n z.1 z.2) (p, j) (‖n‖⁻¹ ^ 2 * R ^ d * A)

export ColShiftBounds (norm_ccut_le norm_cscale_le norm_cscaleOut_le norm_cscale_small regular_cscale
  regular_ctranslate regular_ctranslateOut regular_cdown
    regular_cup cjet_cscale cjet_ctranslate cjet_ctranslateOut
  cjet_cdown cjet_cup)

variable [ColShiftBounds]

/-- Contraction under zooming in (incoming). -/
theorem norm_cscale_le_one {r : 𝓡} (h : ‖r‖ ≤ 1) (d) :
    ‖cscale (d := d) r‖ ≤ 1 := by
  simpa only [max_eq_left h, one_pow] using norm_cscale_le d r

/-- Contraction under zooming out (outgoing). -/
theorem norm_cscaleOut_le_one {r : 𝓡} (h : 1 ≤ ‖r‖) (d) :
    ‖cscaleOut (d := d) r‖ ≤ 1 :=
  have h' := inv_le_one_of_one_le₀ h
  (norm_cscaleOut_le ..).trans (by
    rw [max_eq_left h', one_pow, mul_one]
    exact pow_le_one₀ (by positivity) h')

theorem norm_cdown_le (d) {n : 𝓡} (hn : 1 ≤ ‖n‖) (p) :
    ‖cdown (d := d) n p‖ ≤ ‖n‖⁻¹ * (max 1 ‖p‖) ^ d :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun j =>
    (cjet_cdown (p := p) (j := j) hn le_rfl le_rfl).bound [] (by simp)

theorem norm_cup_le (d) {n : 𝓡} (hn : 1 ≤ ‖n‖) (p) :
    ‖cup (d := d) n p‖ ≤ ‖n‖⁻¹ ^ 2 * (max 1 ‖p‖) ^ d :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun j =>
    (cjet_cup (p := p) (j := j) hn le_rfl le_rfl).bound [] (by simp)

end VJet

class HarmColShift : Prop where
  rep [Scale] : VJet.ColShiftRep
  algebra [Scale] : VJet.ColShiftAlgebra
  bounds [Scale] : VJet.ColShiftBounds

attribute [instance] HarmColShift.rep HarmColShift.algebra HarmColShift.bounds

/-! ## Potentials -/

namespace VJet

variable [Scale]

class ColPotential : Prop where
  represents_cpotential {d} {j' : ℕ → VJet d} {j : Col (VJet d)} {x' : ℕ → R3} {x : AsymptoticVector3}
      (hj : Represents j' j) (hx : VRep x' x) :
    Represents (fun n => (j' n).potential (x' n)) (cpotential j x)
  represents_couterPotential {d} {j' : ℕ → VJet d}
    {j : Col (VJet d)} {x' : ℕ → R3} {x : AsymptoticVector3}
      (hj : Represents j' j) (hx : VRep x' x) (hne : x ≠ 0) :
    Represents (fun n => (j' n).outerPotential (x' n)) (couterPotential j x)
  regular_cpotential (d) : Regular (Function.uncurry (cpotential (d := d)))
  regularOn_couterPotential (d) : RegularOn
    (Function.uncurry (couterPotential (d := d))) {p | p.2 ≠ 0}
  cgrad_cpotential {d} (j : Col (VJet d)) :
    cgrad univ (cpotential j) = ceval j
  cgrad_couterPotential {d} (j : Col (VJet d)) {x} (hx : x ≠ 0) :
    cgrad univ (couterPotential j) x = couter j x
  cpotential_add {d} (j k : Col (VJet d)) (x) :
    cpotential (j + k) x = cpotential j x + cpotential k x
  cpotential_smul {d} (a : 𝓡) (j : Col (VJet d)) (x) :
    cpotential (a • j) x = a * cpotential j x
  couterPotential_add {d} (j k : Col (VJet d)) (x) :
    couterPotential (j + k) x = couterPotential j x + couterPotential k x
  couterPotential_smul {d} (a : 𝓡) (j : Col (VJet d)) (x) :
    couterPotential (a • j) x = a * couterPotential j x
  cjet_cpotential_joint {d} {j : Col (VJet d)} {x : AsymptoticVector3}
      {A R : ℝ} (hj : ‖j‖ ≤ A) (hx : max 1 ‖x‖ ≤ R) :
    JetBound ({k | ‖k‖ ≤ A} ×ˢ {y | ‖y‖ ≤ R}) (Function.uncurry cpotential) (j, x) (A * R ^ (d + 1))
  cjet_couterPotential_joint {d} {j : Col (VJet d)} {x : AsymptoticVector3}
      {A : ℝ} (hj : ‖j‖ ≤ A) (hx : x ≠ 0) :
    JetBound ({k | ‖k‖ ≤ A} ×ˢ {y | ‖y‖ ≤ ‖x‖}) (Function.uncurry couterPotential) (j, x)
      (A * ‖x‖⁻¹ ^ 2 * (max 1 ‖x‖⁻¹) ^ d)

export ColPotential
  (represents_cpotential represents_couterPotential regular_cpotential regularOn_couterPotential
  cgrad_cpotential cgrad_couterPotential cpotential_add cpotential_smul couterPotential_add
  couterPotential_smul cjet_cpotential_joint cjet_couterPotential_joint)

end VJet

/-! ## Rotation -/

local notation "Mat₃" => Matrix (Fin 3) (Fin 3) ℝ

/-- Rotate a harmonic mode. Take the STF projection to define it
smoothly even for nonorthogonal matrices. -/
def Solid.rotate {k} (Q : Mat₃) : Solid k →L[ℝ] Solid k :=
  project.comp ((ContinuousMultilinearMap.compContinuousLinearMapL
    (fun _ => matEquiv Qᵀ)).comp tensorL)

namespace VJet

def rotate {d} (Q : Mat₃) : VJet d →L[ℝ] VJet d :=
  .pi fun i => (Solid.rotate Q).comp (.proj i)

class Rotate : Prop where
  tensor_rotate {k} {Q : Mat₃} (h : Qᵀ * Q = 1) (m : Solid k) (v) :
    (m.rotate Q).tensor v = m.tensor (fun i => matEquiv Qᵀ (v i))
  eval_rotate {d} {Q : Mat₃} (h : Qᵀ * Q = 1) (j : VJet d) (x) :
    (j.rotate Q).eval x = matEquiv Q (j.eval (matEquiv Qᵀ x))

export Rotate (tensor_rotate eval_rotate)

variable [Scale]

def crotate {d} (Q : AsymptoticMatrix3) : Col (VJet d) →L[𝓡] Col (VJet d) :=
  actCLM _ _ (DCol.lift fun i => rotate (reprSeq Q i))

class ColRotate : Prop where
  represents_crotate {d} {Q' : ℕ → Mat₃} {Q : AsymptoticMatrix3} {j' : ℕ → VJet d} {j : Col (VJet d)}
      (hQ : Represents Q' Q) (hj : Represents j' j) :
    Represents (fun n => rotate (Q' n) (j' n)) (crotate Q j)
  regular_crotate (d) : Regular (fun z : AsymptoticMatrix3 × Col (VJet d) => crotate z.1 z.2)
  cjet_crotate {d} {Q : AsymptoticMatrix3} {j : Col (VJet d)}
      {A : ℝ} (hQ : ‖Q‖ ≤ 1) (hj : ‖j‖ ≤ A) :
    JetBound ({P | ‖P‖ ≤ 1} ×ˢ {k | ‖k‖ ≤ A})
      (fun z => crotate z.1 z.2) (Q, j) A
  norm_crotate (d) {Q : AsymptoticMatrix3} (h : Qᵀ * Q = 1) :
    ‖crotate (d := d) Q‖ ≤ 1
  ceval_crotate {d} {Q : AsymptoticMatrix3} (h : Qᵀ * Q = 1) (j : Col (VJet d)) (x) :
    ceval (crotate Q j) x = Q *ᵥ ceval j (Qᵀ *ᵥ x)

export ColRotate (represents_crotate regular_crotate cjet_crotate norm_crotate ceval_crotate)

end VJet

class HarmColAlgebra : Prop where
  potential [Scale] : VJet.ColPotential
  rotate : VJet.Rotate
  crotate [Scale] : VJet.ColRotate

attribute [instance] HarmColAlgebra.potential HarmColAlgebra.rotate HarmColAlgebra.crotate

end SolidHarmonic

end

end OAI.Analysis.Harmonic
