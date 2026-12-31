module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.ConstraintAdj
public import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsBasic

/-!
# Dilation covariance of encoded constraints and adjoint kernel

Used also with large dilations, to transfer a density statement between scales.
No regularity or validity assumptions are needed here, since the junk-value conventions
for derivatives respect dilation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix

sb_fix_matrix

open Change
open scoped Matrix.Norms.Elementwise

def dilatePair (a : ℝ) (w : Pair) : Pair :=
  fun x => ((w (a • x)).1, a • (w (a • x)).2)

theorem dilate_mul (a b : ℝ) (w : Pair) :
    dilatePair (a * b) w = dilatePair a (dilatePair b w) := by
  funext x
  simp only [dilatePair, mul_smul, smul_comm a b]

theorem dilate_one (w : Pair) : dilatePair 1 w = w := by
  funext x
  simp [dilatePair]

theorem IsSymm.dilate {w : Pair} (hw : IsSymm w) (a : ℝ) : IsSymm (dilatePair a w) :=
  fun _ => ⟨(hw _).1, (hw _).2.smul a⟩

theorem Valid.dilate {w : Pair} (hw : Valid w) (a : ℝ) : Valid (dilatePair a w) :=
  ⟨hw.1.dilate a, fun _ => hw.2 _⟩

local notation "M" => Mat 3 3

theorem toK_smul (a : ℝ) (h k : M) : toK h (a • k) = a • toK h k := by
  rw [toK, toK, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, mul_smul,
    smul_sub]

theorem fromK_smul (a : ℝ) (h K : M) : fromK h (a • K) = a • fromK h K := by
  rw [fromK, fromK, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    mul_div_assoc, mul_smul, smul_sub]

theorem encode_dilate (a : ℝ) (w : Pair) :
    encode (dilatePair a w) = dilatePair a (encode w) := by
  funext x
  simp only [encode, dilatePair, enc, toK_smul]

theorem decode_dilate (a : ℝ) (w : Pair) :
    decode (dilatePair a w) = dilatePair a (decode w) := by
  funext x
  simp only [decode, dilatePair, dec, fromK_smul]

namespace Change

def jetScale (a : ℝ) (q : Jet) : Jet :=
  ((q.1.1, a • q.1.2), a • q.2)

lemma gamma_smul (a : ℝ) (h : M) (dh : Fin 3 → M) :
    gamma h (a • dh) = a • gamma h dh := by
  funext i j k
  simp only [gamma, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
  rw [mul_left_comm a]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intros
  ring

private lemma prod (a x y : ℝ) : (a • x) * (a • y) = a ^ 2 • (x * y) := by
  simp only [smul_eq_mul]
  ring

lemma lowScalar_smul (a : ℝ) (h : M) (d : Fin 3 → M) (Γ : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    lowScalar h (a • d) (a • Γ) = a ^ 2 • lowScalar h d Γ := by
  simp only [lowScalar, Pi.smul_apply, Matrix.smul_apply, prod, ← smul_sub,
    mul_smul_comm (a ^ 2),
    ← Finset.smul_sum]

lemma lowMom_smul (a : ℝ) (k : M) (Γ : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    lowMom (a • k) (a • Γ) = a ^ 2 • lowMom k Γ := by
  funext i
  simp only [lowMom, Pi.smul_apply, Matrix.smul_apply, prod, ← smul_add, ← Finset.smul_sum]

lemma extrinsic_smul (Λ a : ℝ) (h k : M) :
    extrinsic (a ^ 2 * Λ) h (a • k) = a ^ 2 • extrinsic Λ h k := by
  simp only [extrinsic, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  ring

theorem lower_scale (Λ a : ℝ) (q : Jet) :
    lower (a ^ 2 * Λ) (jetScale a q) = a ^ 2 • lower Λ q := by
  simp only [lower, jetScale, dec, fromK_smul]
  have h : (fun i => (fderiv ℝ fromH q.1.1) ((a • q.2) i)) =
      a • (fun i => (fderiv ℝ fromH q.1.1) (q.2 i)) := by
    funext i
    simp only [Pi.smul_apply, map_smul]
  rw [h, gamma_smul, lowScalar_smul, lowMom_smul, extrinsic_smul, ← smul_add]
  rfl

private lemma intertwine {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E → F} (e : E ≃L[ℝ] E)
    (a : ℝ) (h : f ∘ e = a • g) (q v : E) :
    fderiv ℝ f (e q) (e v) = a • fderiv ℝ g q v :=
  calc
    _ = fderiv ℝ (f ∘ e) q v := by rw [e.comp_right_fderiv]; rfl
    _ = _ := by rw [h, fderiv_const_smul_field]; rfl

open ContinuousLinearEquiv in
theorem lower_fderiv_scale (Λ : ℝ) {a : ℝ} (ha : a ≠ 0) (q v : Jet) :
    fderiv ℝ (lower (a ^ 2 * Λ)) (jetScale a q) (jetScale a v) =
      a ^ 2 • fderiv ℝ (lower Λ) q v := by
  let u := Units.mk0 a ha
  let e : Jet ≃L[ℝ] Jet :=
    prodCongr (prodCongr (ContinuousLinearEquiv.refl _ _) (smulLeft u)) (smulLeft u)
  have he (q : Jet) : e q = jetScale a q := rfl
  have h : lower (a ^ 2 * Λ) ∘ e = a ^ 2 • lower Λ := by
    funext q
    rw [Function.comp_apply, he, lower_scale]
    rfl
  rw [← he, ← he]
  exact intertwine e (a ^ 2) h q v

end Change

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def scale (a : ℝ) (f : V 3 → E) : V 3 → E := fun x => f (a • x)

private lemma pd_scale (a : ℝ) (f : V 3 → E) (i : Fin 3) (x : V 3) :
    pd i (scale a f) x = a • pd i f (a • x) := by
  unfold scale
  rw [pd, fderiv_comp_smul]
  rfl

private lemma pd2_scale (a : ℝ) (f : V 3 → E) (i j : Fin 3) (x : V 3) :
    pd i (pd j (scale a f)) x = a ^ 2 • pd i (pd j f) (a • x) := by
  have h : pd j (scale a f) = a • scale a (pd j f) := funext (pd_scale a f j)
  rw [h, pd_const_smul, pd_scale, smul_smul, sq]

end

private lemma fst_dilate (a : ℝ) (v : Pair) : fst (dilatePair a v) = scale a (fst v) := rfl

theorem L_dilate (a : ℝ) (v : Pair) (x : V 3) :
    L (dilatePair a v) x = a ^ 2 • L v (a • x) := by
  have h : snd (dilatePair a v) = a • scale a (snd v) := rfl
  simp only [L, fst_dilate, pd2_scale, h, pd_const_smul, pd_scale, smul_smul, ← sq,
    Matrix.smul_apply, ← Finset.smul_sum]
  rfl

theorem jet_dilate (a : ℝ) (v : Pair) (x : V 3) :
    jet (dilatePair a v) x = jetScale a (jet v (a • x)) := by
  simp only [jet, fst_dilate, pd_scale]
  rfl

theorem N_dilate (Λ a : ℝ) (v : Pair) (x : V 3) :
    N (a ^ 2 * Λ) (dilatePair a v) x = a ^ 2 • N Λ v (a • x) := by
  rw [N, jet_dilate, lower_scale]
  rfl

theorem DN_dilate (Λ : ℝ) {a : ℝ} (ha : a ≠ 0) (v w : Pair) (x : V 3) :
    DN (a ^ 2 * Λ) (dilatePair a v) (dilatePair a w) x = a ^ 2 • DN Λ v w (a • x) := by
  rw [DN, jet_dilate, jet_dilate, lower_fderiv_scale Λ ha]
  rfl

namespace Adj

variable {Λ a : ℝ} (ha : a ≠ 0) {w : Pair}

include ha in
private lemma coef_dilate (q : Jet) (x : V 3) :
    coef (a ^ 2 * Λ) (dilatePair a w) (jetScale a q) x = a ^ 2 • coef Λ w q (a • x) := by
  rw [coef, encode_dilate, jet_dilate, lower_fderiv_scale Λ ha]
  rfl

include ha in
private lemma coef_dilate' (q : Jet) (hq : q.1.1 = 0) (x : V 3) :
    coef (a ^ 2 * Λ) (dilatePair a w) q x = a • coef Λ w q (a • x) := by
  apply smul_right_injective _ ha
  dsimp only
  rw [smul_smul, ← sq, ← coef_dilate ha]
  have h : jetScale a q = a • q :=
    Prod.ext (Prod.ext (by simp only [jetScale, Prod.smul_fst, hq, smul_zero]) rfl) rfl
  rw [h, coef, coef, map_smul]

private lemma pair_scale (b : ℝ) (y : Source) {z z' : Source} (x : V 3)
    (h : z' x = b • z (a • x)) :
    pair (scale a y) z' x = b • pair y z (a • x) := by
  simp only [pair, sc, vec, scale, h, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, mul_smul_comm,
    ← Finset.smul_sum, ← smul_add]

include ha in
private lemma cofactor_dilate (y : Source) (i j : Fin 3) (x : V 3) :
    cofactor (a ^ 2 * Λ) (dilatePair a w) (scale a y) i j x = a ^ 2 • cofactor Λ w y i j (a • x) := by
  have hd (k : Fin 3) :
      pair (scale a y) (coef (a ^ 2 * Λ) (dilatePair a w) (dDir i j k)) =
        a • scale a (pair y (coef Λ w (dDir i j k))) := by
    funext x
    exact pair_scale a y x (coef_dilate' ha _ rfl x)
  have hh := coef_dilate (Λ := Λ) (w := w) ha (hDir i j) x
  rw [show jetScale a (hDir i j) = hDir i j by simp only [jetScale, hDir, smul_zero]] at hh
  have hs : sc (scale a y) = scale a (sc y) := rfl
  simp only [cofactor, hd, hs, pd2_scale, pair_scale _ y x hh, pd_const_smul, pd_scale, smul_smul,
    ← sq, ← smul_neg, ← Finset.smul_sum, ← smul_add]

include ha in
private lemma momentum_dilate (y : Source) (i j : Fin 3) (x : V 3) :
    momentum (a ^ 2 * Λ) (dilatePair a w) (scale a y) i j x = a • momentum Λ w y i j (a • x) := by
  have hk := coef_dilate' (Λ := Λ) (w := w) ha (kDir i j) rfl x
  have hv (k : Fin 3) : vec (scale a y) k = scale a (vec y k) := rfl
  simp only [momentum, hv, pd_scale, pair_scale a y x hk, ← smul_neg, ← smul_add]

end Adj

theorem AdjKernel.dilate {Λ : ℝ} {w : Pair} {y : Source} {U : Set (V 3)} (h : AdjKernel Λ w y U)
    {a : ℝ} (ha : a ≠ 0) :
    AdjKernel (a ^ 2 * Λ) (dilatePair a w) (fun x => y (a • x)) ((a • ·) ⁻¹' U) := by
  change AdjKernel _ _ (scale a y) _
  refine ⟨h.1.comp (contDiffOn_id.const_smul a) (fun _ hx => hx), ?_⟩
  intro x hx i j
  rw [Adj.cofactor_dilate ha, Adj.momentum_dilate ha, (h.2 _ hx i j).1, (h.2 _ hx i j).2,
    smul_zero, smul_zero]
  exact ⟨rfl, rfl⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint
