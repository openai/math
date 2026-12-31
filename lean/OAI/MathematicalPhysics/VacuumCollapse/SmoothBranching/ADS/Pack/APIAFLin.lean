module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIOrder

/-!
# Linearity of the flat self-kernel

The integral over K is defined on all functions as a K-linear functional.
Thus the (anti-)linearity identities here require no hypotheses.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc KSpin
open scoped ComplexConjugate

variable [Zoom]

private theorem int_smulC {A B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B]
    [Cart B] [Module KC B] [SMulCommClass K KC B]
    (μ : MeasureZ A) (c : KC) (f : A → B) :
    ∫ᶻ x, c • f x ∂μ = c • integralZ μ f :=
  (map_integralZ μ f (c • (LinearMap.id : B →ₗ[K] B))).symm

/-! ## Pairs -/

theorem pair_add_left (x x' y : Rad) : pair (x+x') y = pair x y + pair x' y := by
  funext p i j; exact add_mul ..

theorem pair_add_right (x y y' : Rad) : pair x (y+y') = pair x y + pair x y' := by
  funext p i j; exact mul_add ..

theorem pair_smul_left (c : KC) (x y : Rad) : pair (c • x) y = c • pair x y := by
  funext p i j; exact mul_assoc ..

theorem pair_smul_right (c : KC) (x y : Rad) : pair x (c • y) = c • pair x y := by
  funext p i j; exact mul_left_comm ..

theorem twSwap_add (a b : Twin) : twSwap (a+b) = twSwap a + twSwap b := rfl
theorem twSwap_smul (c : KC) (a : Twin) : twSwap (c • a) = c • twSwap a := rfl
theorem twSwap_twSwap (a : Twin) : twSwap (twSwap a) = a := rfl

theorem twSwap_pair (x y : Rad) : twSwap (pair x y) = pair y x := by
  funext p i j; exact mul_comm ..

theorem twSym_add (a b : Twin) : twSym (a+b) = twSym a + twSym b := by
  rw [twSym, twSwap_add, add_add_add_comm, smul_add]; rfl

theorem twSym_smul (c : KC) (a : Twin) : twSym (c • a) = c • twSym a := by
  rw [twSym, twSwap_smul, ← smul_add, smul_comm]; rfl

theorem twSwap_twSym (a : Twin) : twSwap (twSym a) = twSym a := by
  rw [twSym, twSwap_smul, twSwap_add, twSwap_twSwap, add_comm]

theorem pairS_eq (x y : Rad) :
    pairS x y = (2:KC)⁻¹ • (pair x y + pair y x) := by
  rw [pairS, twSym, twSwap_pair]

theorem pairS_comm (x y : Rad) : pairS x y = pairS y x := by
  rw [pairS_eq, add_comm, pairS_eq]

/-! ## Contraction -/

theorem contract_add_right (a : Twin) (z w : Rad) :
    contract a (z+w) = contract a z + contract a w := by
  funext x i
  simp only [contract, kip2, Pi.add_apply, kip_add_left, integralZ_add]

theorem contract_smul_right (c : KC) (a : Twin) (z : Rad) :
    contract a (c • z) = conj c • contract a z := by
  funext x i
  simp only [contract, kip2, Pi.smul_apply, kip_smul_left]
  exact int_smulC ..

theorem contract_add_left (a b : Twin) (z : Rad) :
    contract (a+b) z = contract a z + contract b z := by
  funext x i
  simp only [contract, kip2, Pi.add_apply, kip_add_right, integralZ_add]

theorem contract_smul_left (c : KC) (a : Twin) (z : Rad) :
    contract (c • a) z = c • contract a z := by
  funext x i
  simp only [contract, kip2, Pi.smul_apply, kip_smul_right]
  exact int_smulC ..

theorem contract_pair (x y z : Rad) :
    contract (pair x y) z = kip2 z y • x := by
  funext w i
  change kip2 z (x w i • y) = _ * _
  simp only [kip2, Pi.smul_apply, kip_smul_right]
  exact (int_smulC ..).trans (mul_comm ..)

/-! ## Mixing -/

theorem mixHel_add (θ φ : K) (x y : HH) :
    mixHel θ φ (x+y) = mixHel θ φ x + mixHel θ φ y := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [mixHel, mul_add, smul_add] <;> exact add_add_add_comm ..

theorem mixHel_smul (θ φ : K) (c : KC) (x : HH) :
    mixHel θ φ (c • x) = c • mixHel θ φ x := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [mixHel, mul_add, KC.smul_def] <;>
    exact congrArg₂ (· + ·) (mul_left_comm ..) (mul_left_comm ..)

theorem mix_add (a b : Twin) (θ φ : K) : mix (a+b) θ φ = mix a θ φ + mix b θ φ :=
  funext fun _ => mixHel_add ..

theorem mix_smul (c : KC) (a : Twin) (θ φ : K) : mix (c • a) θ φ = c • mix a θ φ :=
  funext fun _ => mixHel_smul ..

theorem mixAvg_add (a b : Twin) (θ : K) : mixAvg (a+b) θ = mixAvg a θ + mixAvg b θ := by
  funext p
  simp only [mixAvg, mix_add, Pi.add_apply, integralZ_add, smul_add]

theorem mixAvg_smul (c : KC) (a : Twin) (θ : K) :
    mixAvg (c • a) θ = c • mixAvg a θ := by
  funext p
  simp only [mixAvg, mix_smul, Pi.smul_apply, int_smulC]
  rw [smul_comm]

theorem mixFP_add (a b : Twin) : mixFP (a+b) = mixFP a + mixFP b := by
  funext p
  simp only [mixFP, mixAvg_add, Pi.add_apply, add_sub_add_comm, smul_add, integralZ_add]

theorem mixFP_smul (c : KC) (a : Twin) : mixFP (c • a) = c • mixFP a := by
  funext p
  simp only [mixFP, mixAvg_smul, Pi.smul_apply, ← smul_sub]
  rw [← int_smulC]; exact integralZ_congr' fun _ _ => smul_comm ..

theorem mixFM_add (a b : Twin) : mixFM (a+b) = mixFM a + mixFM b := by
  funext p
  simp only [mixFM, mixAvg_add, Pi.add_apply, add_sub_add_comm, smul_add, integralZ_add]

theorem mixFM_smul (c : KC) (a : Twin) : mixFM (c • a) = c • mixFM a := by
  funext p
  simp only [mixFM, mixAvg_smul, Pi.smul_apply, ← smul_sub]
  rw [← int_smulC]; exact integralZ_congr' fun _ _ => smul_comm ..

/-! ## Interaction -/

theorem afOp_add (L : K) (a b : Twin) :
    afOp L (a+b) = afOp L a + afOp L b := by
  funext p
  simp only [afOp, mixFP_add, Pi.add_apply, smul_add]
  exact add_add_add_comm ..

theorem afOp_smul (L : K) (c : KC) (a : Twin) :
    afOp L (c • a) = c • afOp L a := by
  funext p
  simp only [afOp, mixFP_smul, Pi.smul_apply, smul_add]
  exact congrArg₂ (· + ·) (smul_comm ..) (smul_comm ..)

theorem afOrderOp_add (L : K) (a b : Twin) :
    afOrderOp L (a+b) = afOrderOp L a + afOrderOp L b := by
  funext p
  simp only [afOrderOp, mixFM_add, Pi.add_apply, smul_add]
  exact add_add_add_comm ..

theorem afOrderOp_smul (L : K) (c : KC) (a : Twin) :
    afOrderOp L (c • a) = c • afOrderOp L a := by
  funext p
  simp only [afOrderOp, mixFM_smul, Pi.smul_apply, smul_add]
  exact congrArg₂ (· + ·) (smul_comm ..) (smul_comm ..)

theorem af_comm (L : K) (x y z : Rad) : af L x y z = af L y x z := by
  unfold af; rw [pairS_comm]

theorem af_add_fst (L : K) (x x' y z : Rad) :
    af L (x+x') y z = af L x y z + af L x' y z := by
  simp only [af, pairS, pair_add_left, twSym_add, afOp_add, contract_add_left]

theorem af_add_snd (L : K) (x y y' z : Rad) :
    af L x (y+y') z = af L x y z + af L x y' z := by
  simp only [af, pairS, pair_add_right, twSym_add, afOp_add, contract_add_left]

theorem af_add_thd (L : K) (x y z z' : Rad) :
    af L x y (z+z') = af L x y z + af L x y z' :=
  contract_add_right ..

theorem af_smul_fst (L : K) (c : KC) (x y z : Rad) :
    af L (c • x) y z = c • af L x y z := by
  simp only [af, pairS, pair_smul_left, twSym_smul, afOp_smul, contract_smul_left]

theorem af_smul_snd (L : K) (c : KC) (x y z : Rad) :
    af L x (c • y) z = c • af L x y z := by
  simp only [af, pairS, pair_smul_right, twSym_smul, afOp_smul, contract_smul_left]

theorem af_smul_thd (L : K) (c : KC) (x y z : Rad) :
    af L x y (c • z) = conj c • af L x y z :=
  contract_smul_right ..

theorem afOrder_add_fst (L : K) (x x' y z : Rad) :
    afOrder L (x+x') y z = afOrder L x y z + afOrder L x' y z := by
  simp only [afOrder, pair_add_left, afOrderOp_add, contract_add_left]

theorem afOrder_add_snd (L : K) (x y y' z : Rad) :
    afOrder L x (y+y') z = afOrder L x y z + afOrder L x y' z := by
  simp only [afOrder, pair_add_right, afOrderOp_add, contract_add_left]

theorem afOrder_add_thd (L : K) (x y z z' : Rad) :
    afOrder L x y (z+z') = afOrder L x y z + afOrder L x y z' :=
  contract_add_right ..

theorem afOrder_smul_fst (L : K) (c : KC) (x y z : Rad) :
    afOrder L (c • x) y z = c • afOrder L x y z := by
  simp only [afOrder, pair_smul_left, afOrderOp_smul, contract_smul_left]

theorem afOrder_smul_snd (L : K) (c : KC) (x y z : Rad) :
    afOrder L x (c • y) z = c • afOrder L x y z := by
  simp only [afOrder, pair_smul_right, afOrderOp_smul, contract_smul_left]

theorem afOrder_smul_thd (L : K) (c : KC) (x y z : Rad) :
    afOrder L x y (c • z) = conj c • afOrder L x y z :=
  contract_smul_right ..

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack
