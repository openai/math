module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Tractor linear algebra and first-order calculus

Slots, form (`pair`), skewness and isometry. The basis `(ξ,f,y)`,
in particular `(X,e a,Y a)`. Construction `byBasis` for prescribing a
matrix on such a basis. Dyads and wedges. Evaluation on a vector as
`evalOne`. Calculus for pointwise operations. Regularity and first-order
connection calculus through curvature commutation (`D_comm`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix RealArith
section

open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open _root_.Matrix

/-! ## Vector slots -/

variable {v w : V 6}

lemma middle_apply (v : V 6) (i : Fin 4) :
    middle v i = v i.succ.succ := rfl

lemma slots_ext (h₀ : v 0 = w 0) (h₁ : v 1 = w 1) (hm : middle v = middle w) :
    v = w := by
  funext i
  cases i using Fin.cases with
  | zero => exact h₀
  | succ i =>
    cases i using Fin.cases with
    | zero => exact h₁
    | succ i => exact congrFun hm i

lemma middle_tx (a b : ℝ) (x : V 4) :
    middle (tx a (tx b x)) = x := by
  unfold middle
  rw [sp_tx, sp_tx]

lemma tx_middle (v : V 6) : tx (v 0) (tx (v 1) (middle v)) = v := by
  exact slots_ext rfl rfl (middle_tx ..)

@[simp] lemma ofMiddle_zero (x : V 4) : ofMiddle x 0 = 0 := rfl
@[simp] lemma ofMiddle_one (x : V 4) : ofMiddle x 1 = 0 := rfl
@[simp] lemma middle_ofMiddle (x : V 4) : middle (ofMiddle x) = x := middle_tx ..

@[simp] lemma X_zero : X 0 = 0 := rfl
@[simp] lemma X_one : X 1 = 1 := rfl
@[simp] lemma Y₀_zero : Y₀ 0 = 1 := rfl
@[simp] lemma Y₀_one : Y₀ 1 = 0 := rfl

lemma X_ne : X ≠ 0 := by intro h; simpa using congrFun h 1
lemma Y₀_ne : Y₀ ≠ 0 := by intro h; simpa using congrFun h 0

@[simp] lemma middle_Y₀ : middle Y₀ = 0 := by
  funext i
  simp [middle_apply, Y₀, Pi.single_eq_of_ne]

@[simp] lemma middle_X : middle X = 0 := by
  funext i
  rw [middle_apply, X, Pi.single_eq_of_ne]
  · rfl
  · exact fun h => Fin.succ_ne_zero i (Fin.succ_injective _ h)

lemma middle_add (v w : V 6) : middle (v + w) = middle v + middle w := rfl

lemma middle_sub (v w : V 6) : middle (v - w) = middle v - middle w := rfl

lemma middle_smul (r : ℝ) (v : V 6) : middle (r • v) = r • middle v := rfl

lemma middle_sum {ι : Type*} (s : Finset ι) (f : ι → V 6) :
    middle (∑ i ∈ s, f i) = ∑ i ∈ s, middle (f i) := by
  funext j
  simp only [middle_apply, Finset.sum_apply]

lemma ofMiddle_add (x y : V 4) : ofMiddle (x + y) = ofMiddle x + ofMiddle y := by
  apply slots_ext <;> simp [middle_add]

lemma ofMiddle_smul (r : ℝ) (x : V 4) : ofMiddle (r • x) = r • ofMiddle x := by
  apply slots_ext <;> simp [middle_smul]

lemma eq_smul_X (h₀ : v 0 = 0) (hm : middle v = 0) : v = v 1 • X := by
  apply slots_ext <;> simp [middle_smul, h₀, hm]

lemma slots_decomp (v : V 6) :
    v 0 • Y₀ + v 1 • X + ofMiddle (middle v) = v := by
  apply slots_ext <;> simp [middle_add, middle_smul]

/-! ## Tractor form -/

lemma dot_slots (v w : V 6) :
    v ⬝ᵥ w = v 0 * w 0 + (v 1 * w 1 + middle v ⬝ᵥ middle w) := by
  rw [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_succ]; rfl

lemma tau_mulVec (v : V 6) :
    tau *ᵥ v = tx (v 1) (tx (v 0) (eta 4 *ᵥ middle v)) := by
  apply slots_ext
  · exact single_one_dotProduct ..
  · exact single_one_dotProduct ..
  rw [middle_tx]
  funext i
  rw [middle_apply, mulVec]
  simp only [tau, of_apply, Fin.cons_succ]
  rw [dot_slots, ofMiddle_zero, ofMiddle_one, zero_mul, zero_mul, zero_add,
      zero_add, middle_ofMiddle]
  rfl

lemma pair_slots (v w : V 6) :
    pair v w = v 0 * w 1 + v 1 * w 0 + bil (eta 4) (middle v) (middle w) := by
  rw [pair, bil, dot_slots, tau_mulVec, middle_tx, add_assoc]; rfl

lemma pair_comm (v w : V 6) : pair v w = pair w v := by
  rw [pair_slots, pair_slots, bil_comm (isSymm_eta _)]
  rarith

lemma transpose_tau : tauᵀ = tau := isSymm_iff_bil.mpr pair_comm

lemma tau_mul_tau : tau * tau = 1 := by
  apply ext_of_mulVec_single
  intro i
  rw [← mulVec_mulVec, tau_mulVec, tau_mulVec, middle_tx,
      mulVec_mulVec, eta_mul_eta, one_mulVec, one_mulVec]
  exact tx_middle (Pi.single i 1)

lemma det_tau_ne : tau.det ≠ 0 := by
  have h := congrArg Matrix.det tau_mul_tau
  rw [det_mul, det_one] at h
  exact left_ne_zero_of_mul (h.symm ▸ one_ne_zero)

lemma ext_pair_left (h : ∀ u, pair v u = pair w u) : v = w :=
  ext_bil_left det_tau_ne h

lemma ext_pair_right (h : ∀ u, pair u v = pair u w) : v = w :=
  ext_bil_right det_tau_ne h

lemma pair_X_right (v : V 6) : pair v X = v 0 := by
  simp [pair_slots, bil_zero_right]

lemma pair_X_left (v : V 6) : pair X v = v 0 :=
  (pair_comm ..).trans (pair_X_right v)

lemma pair_Y₀_right (v : V 6) : pair v Y₀ = v 1 := by
  simp [pair_slots, bil_zero_right]

lemma pair_Y₀_left (v : V 6) : pair Y₀ v = v 1 :=
  (pair_comm ..).trans (pair_Y₀_right v)

lemma pair_ofMiddle_right (v : V 6) (x : V 4) :
    pair v (ofMiddle x) = bil (eta 4) (middle v) x := by
  simp [pair_slots]

lemma pair_ofMiddle_left (x : V 4) (v : V 6) :
    pair (ofMiddle x) v = bil (eta 4) x (middle v) := by
  simp [pair_slots]

lemma pair_zero_left (w : V 6) : pair 0 w = 0 :=
  bil_zero_left ..

lemma pair_zero_right (v : V 6) : pair v 0 = 0 :=
  bil_zero_right ..

lemma pair_neg_left (v w : V 6) : pair (-v) w = -pair v w :=
  bil_neg_left ..

lemma pair_neg_right (v w : V 6) : pair v (-w) = -pair v w :=
  bil_neg_right ..

lemma pair_add_left (v v' w : V 6) : pair (v + v') w = pair v w + pair v' w :=
  bil_add_left ..

lemma pair_add_right (v w w' : V 6) : pair v (w + w') = pair v w + pair v w' :=
  bil_add_right ..

lemma pair_sub_left (v v' w : V 6) : pair (v - v') w = pair v w - pair v' w :=
  bil_sub_left ..

lemma pair_sub_right (v w w' : V 6) : pair v (w - w') = pair v w - pair v w' :=
  bil_sub_right ..

lemma pair_smul_left (r : ℝ) (v w : V 6) : pair (r • v) w = r * pair v w :=
  bil_smul_left ..

lemma pair_smul_right (r : ℝ) (v w : V 6) : pair v (r • w) = r * pair v w :=
  bil_smul_right ..

lemma pair_sum_left {ι : Type*} (s : Finset ι) (f : ι → V 6) (w : V 6) :
    pair (∑ i ∈ s, f i) w = ∑ i ∈ s, pair (f i) w :=
  bil_sum_left ..

lemma pair_sum_right {ι : Type*} (s : Finset ι) (f : ι → V 6) (v : V 6) :
    pair v (∑ i ∈ s, f i) = ∑ i ∈ s, pair v (f i) :=
  bil_sum_right ..

/-! ## Skew matrices, adjoints and isometries -/

def adj (a : Mat 6 6) : Mat 6 6 := tau * aᵀ * tau

def IsOrtho (h : Mat 6 6) : Prop := hᵀ * tau * h = tau

variable {a b h h' : Mat 6 6}

lemma skew_iff_pair :
    skew a ↔ ∀ v w, pair (a *ᵥ v) w = -pair v (a *ᵥ w) := by
  simp only [pair, bil_mulVec_left, bil_mulVec_right, ← neg_bil]
  exact ⟨fun hs v w => by rw [eq_neg_of_add_eq_zero_left hs],
    fun hs => by rw [skew, bil_ext hs, neg_add_cancel]⟩

lemma skew.pair_left (ha : skew a) (v w : V 6) : pair (a *ᵥ v) w = -pair v (a *ᵥ w) :=
  skew_iff_pair.mp ha v w

lemma skew.pair_right (ha : skew a) (v w : V 6) : pair v (a *ᵥ w) = -pair (a *ᵥ v) w :=
  by rw [ha.pair_left, neg_neg]

lemma skew.pair_self_left (ha : skew a) (v : V 6) : pair (a *ᵥ v) v = 0 := by
  rarith [ha.pair_left v v, pair_comm v (a *ᵥ v)]

lemma skew.pair_self_right (ha : skew a) (v : V 6) : pair v (a *ᵥ v) = 0 := by
  rw [pair_comm, ha.pair_self_left]

lemma skew.mulVec_X_zero (ha : skew a) : (a *ᵥ X) 0 = 0 := by
  rw [← pair_X_left (a *ᵥ X), ha.pair_self_right]

lemma pair_adj_left (a : Mat 6 6) (v w : V 6) : pair (adj a *ᵥ v) w = pair v (a *ᵥ w) := by
  rw [pair, pair, bil_mulVec_left, bil_mulVec_right, adj,
      transpose_mul, transpose_mul, transpose_tau, transpose_transpose, mul_assoc,
      mul_assoc, tau_mul_tau, mul_one]

lemma pair_adj_right (a : Mat 6 6) (v w : V 6) : pair v (adj a *ᵥ w) = pair (a *ᵥ v) w := by
  rw [pair_comm, pair_adj_left, pair_comm]

lemma adj_adj (a : Mat 6 6) : adj (adj a) = a := by
  simp only [adj, transpose_mul, transpose_tau, transpose_transpose]
  rw [← mul_assoc, tau_mul_tau, one_mul, mul_assoc, tau_mul_tau, mul_one]

lemma adj_one : adj 1 = 1 := by rw [adj, transpose_one, mul_one, tau_mul_tau]

lemma adj_mul (a b : Mat 6 6) : adj (a * b) = adj b * adj a := by
  simp only [adj, transpose_mul, mul_assoc]
  rw [← mul_assoc tau tau, tau_mul_tau, one_mul]

lemma adj_zero : adj 0 = 0 := by rw [adj, transpose_zero, mul_zero, zero_mul]

lemma adj_add (a b : Mat 6 6) : adj (a + b) = adj a + adj b := by
  simp only [adj, transpose_add, mul_add, add_mul]

lemma adj_sub (a b : Mat 6 6) : adj (a - b) = adj a - adj b := by
  simp only [adj, transpose_sub, mul_sub, sub_mul]

lemma adj_smul (r : ℝ) (a : Mat 6 6) : adj (r • a) = r • adj a := by
  rw [adj, transpose_smul, Matrix.mul_smul, Matrix.smul_mul, adj]

lemma skew_iff_adj : skew a ↔ adj a = -a := by
  constructor
  · intro ha
    rw [adj, mul_assoc, eq_neg_of_add_eq_zero_left ha, mul_neg, ← mul_assoc,
        tau_mul_tau, one_mul]
  · intro ha
    have e : tau * adj a = aᵀ * tau := by
      rw [adj, ← mul_assoc, ← mul_assoc, tau_mul_tau, one_mul]
    rw [skew, ← e, ha, mul_neg, neg_add_cancel]

lemma skew.adj_eq (ha : skew a) : adj a = -a := skew_iff_adj.mp ha

lemma skew_zero : skew 0 := by rw [skew_iff_adj, adj_zero, neg_zero]

lemma skew.add (ha : skew a) (hb : skew b) : skew (a+b) := by
  rw [skew_iff_adj, adj_add, ha.adj_eq, hb.adj_eq, neg_add]

lemma skew.sub (ha : skew a) (hb : skew b) : skew (a-b) := by
  rw [skew_iff_adj, adj_sub, ha.adj_eq, hb.adj_eq, sub_eq_add_neg,
      sub_eq_add_neg, neg_add]

lemma skew.neg (ha : skew a) : skew (-a) := by
  simpa only [zero_sub] using skew_zero.sub ha

lemma skew.smul (ha : skew a) (r : ℝ) : skew (r • a) := by
  rw [skew_iff_adj, adj_smul, ha.adj_eq, smul_neg]

lemma skew_sum {ι : Type*} {s : Finset ι} {f : ι → Mat 6 6} (hf : ∀ i ∈ s, skew (f i)) :
    skew (∑ i ∈ s, f i) := by
  exact Finset.sum_induction _ _ (fun _ _ => skew.add) skew_zero hf

lemma skew.comm (ha : skew a) (hb : skew b) : skew (a*b - b*a) := by
  simp [skew_iff_adj, adj_sub, adj_mul, ha.adj_eq, hb.adj_eq]

lemma isOrtho_iff_pair :
    IsOrtho h ↔ ∀ v w, pair (h *ᵥ v) (h *ᵥ w) = pair v w := by
  simp only [pair, ← bil_pull]
  exact ⟨fun hh v w => by rw [show pull tau h = tau from hh], fun hh => bil_ext hh⟩

lemma isOrtho_iff_adj : IsOrtho h ↔ adj h * h = 1 := by
  rw [adj, mul_assoc, mul_assoc, ← mul_assoc hᵀ]
  constructor
  · exact fun hh => by rw [hh, tau_mul_tau]
  · intro he
    have he' := congrArg (tau * ·) he
    rwa [← mul_assoc, tau_mul_tau, one_mul, mul_one] at he'

lemma isOrtho_one : IsOrtho 1 := by rw [IsOrtho, transpose_one, one_mul, mul_one]

namespace IsOrtho

variable (hh : IsOrtho h)
include hh

lemma pair_map (v w : V 6) : pair (h *ᵥ v) (h *ᵥ w) = pair v w :=
  isOrtho_iff_pair.mp hh v w

lemma mul (hh' : IsOrtho h') : IsOrtho (h * h') := by
  apply isOrtho_iff_pair.mpr
  intro v w
  rw [← mulVec_mulVec, ← mulVec_mulVec, hh.pair_map, hh'.pair_map]

lemma det_ne : h.det ≠ 0 := by
  have hdet := congrArg Matrix.det (isOrtho_iff_adj.mp hh)
  rw [det_mul, det_one] at hdet
  exact right_ne_zero_of_mul (hdet.symm ▸ one_ne_zero)

lemma adj_eq : adj h = h⁻¹ := by
  rw [← one_mul h⁻¹, ← isOrtho_iff_adj.mp hh, mul_assoc, mat_mul_inv hh.det_ne, mul_one]

lemma ortho_adj : IsOrtho (adj h) := by
  rw [isOrtho_iff_adj, adj_adj, hh.adj_eq, mat_mul_inv hh.det_ne]

lemma inv : IsOrtho h⁻¹ :=
  hh.adj_eq ▸ hh.ortho_adj

lemma skew_conj (ha : skew a) : skew (h * a * h⁻¹) := by
  rw [skew_iff_adj, ← hh.adj_eq, adj_mul, adj_mul, adj_adj, ha.adj_eq,
      neg_mul, mul_neg, mul_assoc]

end IsOrtho

/-! ## Dyads -/

def dyad (v w : V 6) : Mat 6 6 :=
  vecMulVec v (tau *ᵥ w)

def wedge (v w : V 6) : Mat 6 6 :=
  dyad v w - dyad w v

lemma dyad_mulVec (v w u : V 6) : dyad v w *ᵥ u = pair w u • v := by
  rw [dyad, vecMulVec_mulVec, pair, bil_eq_dot transpose_tau, op_smul_eq_smul]

lemma wedge_mulVec (v w u : V 6) :
    wedge v w *ᵥ u = pair w u • v - pair v u • w := by
  rw [wedge, sub_mulVec, dyad_mulVec, dyad_mulVec]

lemma adj_dyad (v w : V 6) : adj (dyad v w) = dyad w v := by
  apply ext_of_mulVec_single
  intro i
  apply ext_pair_left
  intro u
  rw [pair_adj_left, dyad_mulVec, dyad_mulVec, pair_smul_left, pair_smul_right,
      mul_comm, pair_comm _ v]

lemma skew_wedge (v w : V 6) : skew (wedge v w) := by
  rw [skew_iff_adj, wedge, adj_sub, adj_dyad, adj_dyad, neg_sub]

/-! ## Evaluation of one-forms -/

section
variable {E : Type*} [AddCommGroup E] [Module ℝ E] (f : Fin 4 → E)

def evalOne (x : V 4) : E := ∑ i, x i • f i

lemma evalOne_single (i : Fin 4) : evalOne f (Pi.single i 1) = f i := by
  simp [evalOne, Pi.single_apply]

lemma evalOne_zero : evalOne f 0 = 0 := by simp [evalOne]

lemma evalOne_add (x y : V 4) : evalOne f (x + y) = evalOne f x + evalOne f y := by
  simp only [evalOne, Pi.add_apply, add_smul, Finset.sum_add_distrib]

lemma evalOne_smul (r : ℝ) (x : V 4) : evalOne f (r • x) = r • evalOne f x := by
  simp only [evalOne, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

end

lemma evalOne_mulVec (a : Fiber) (x : V 4) (v : V 6) :
    evalOne a x *ᵥ v = evalOne (fun i => a i *ᵥ v) x := by
  rw [evalOne, sum_mulVec]
  simp only [smul_mulVec, evalOne]

lemma mulVec_evalOne (a : Mat 6 6) (f : Frame) (x : V 4) :
    a *ᵥ evalOne f x = evalOne (fun i => a *ᵥ f i) x := by
  rw [evalOne, mulVec_sum]
  simp only [mulVec_smul, evalOne]

lemma skew_evalOne (a : Fiber) (ha : ∀ i, skew (a i)) (x : V 4) :
    skew (evalOne a x) :=
  skew_sum (fun i _ => (ha i).smul _)

/-! ## Gram algebra -/

section
variable (f : Frame)

lemma gram_apply (i j : Fin 4) : gram f i j = pair (f i) (f j) := rfl

lemma isSymm_gram : (gram f).IsSymm :=
  Matrix.ext fun _ _ => pair_comm _ _

lemma pair_evalOne_right (x : V 4) (i : Fin 4) :
    pair (f i) (evalOne f x) = (gram f *ᵥ x) i := by
  simp only [evalOne, pair_sum_right, pair_smul_right, mulVec, dotProduct,
    gram_apply, mul_comm]

lemma pair_evalOne (x y : V 4) :
    pair (evalOne f x) (evalOne f y) = bil (gram f) x y := by
  rw [evalOne, pair_sum_left]
  simp_rw [pair_smul_left, pair_evalOne_right]
  rfl

/-- Horizontal coordinates w.r.t. the frame. -/
def horizontal (v : V 6) : V 4 := (gram f)⁻¹ *ᵥ fun i => pair (f i) v

lemma horizontal_zero_of_pair (v : V 6) (h : ∀ i, pair (f i) v = 0) :
    horizontal f v = 0 := by
  rw [horizontal, show (fun i => pair (f i) v) = 0 from funext h, mulVec_zero]

lemma evalOne_horizontal (v : V 6) :
    evalOne f (horizontal f v) =
      ∑ i, ∑ j, ((gram f)⁻¹ i j * pair (f j) v) • f i := by
  simp only [evalOne, horizontal, mulVec, dotProduct, Finset.sum_smul]

variable {f} (hf : (gram f).det ≠ 0)
include hf

lemma horizontal_evalOne (x : V 4) : horizontal f (evalOne f x) = x := by
  simp only [horizontal, pair_evalOne_right, inv_mulVec_mulVec₀ hf]

lemma horizontal_frame (i : Fin 4) : horizontal f (f i) = Pi.single i 1 := by
  rw [← evalOne_single f i, horizontal_evalOne hf]

lemma pair_evalOne_horizontal (v : V 6) (i : Fin 4) :
    pair (f i) (evalOne f (horizontal f v)) = pair (f i) v := by
  rw [pair_evalOne_right, horizontal, mulVec_inv_mulVec₀ hf]

end

/-! ## Basis -/

/-- `ξ,f` can be completed to an adapted tractor basis if also `ξ ≠ 0`. -/
structure IsFrame (ξ : V 6) (f : Frame) : Prop where
  null : pair ξ ξ = 0
  orth : ∀ i, pair ξ (f i) = 0
  det : (gram f).det ≠ 0

/-- A null pair `ξ,y` in duality and a frame spanning their orthogonal complement. -/
structure IsBasis (ξ : V 6) (f : Frame) (y : V 6) : Prop extends IsFrame ξ f where
  unit : pair ξ y = 1
  null_y : pair y y = 0
  orth_y : ∀ i, pair y (f i) = 0

variable {ξ : V 6} {f : Frame} {y ξ' : V 6} {f' : Frame} {y' : V 6}

lemma IsFrame.orth' (hf : IsFrame ξ f) (i : Fin 4) : pair (f i) ξ = 0 := by
  rw [pair_comm, hf.orth]

lemma IsFrame.eval (hf : IsFrame ξ f) (x : V 4) : pair ξ (evalOne f x) = 0 := by
  simp only [evalOne, pair_sum_right, pair_smul_right, hf.orth, mul_zero, Finset.sum_const_zero]

lemma IsFrame.horizontal_eq_zero (hf : IsFrame ξ f) : horizontal f ξ = 0 :=
  horizontal_zero_of_pair f ξ hf.orth'

lemma IsFrame.basis (hf : IsFrame ξ f) (hne : pair Y₀ ξ ≠ 0) :
    IsBasis ξ f (dual ξ f) := by
  let v := (pair Y₀ ξ)⁻¹ • Y₀
  let p := v - evalOne f (horizontal f v)
  have hp : pair ξ p = 1 := by
    dsimp only [p, v]
    rw [pair_sub_right, hf.eval, sub_zero, pair_smul_right, pair_comm ξ, inv_mul_cancel₀ hne]
  have hp' : pair p ξ = 1 := (pair_comm ..).trans hp
  have he : dual ξ f = p - (pair p p / 2) • ξ := by
    dsimp only [p]
    rw [evalOne_horizontal]; rfl
  rw [he]
  refine ⟨hf, ?_, ?_, ?_⟩
  · rw [pair_sub_right, hp, pair_smul_right, hf.null, mul_zero, sub_zero]
  · clear_value p
    rw [pair_sub_left, pair_smul_left, pair_sub_right, pair_sub_right,
        pair_smul_right, pair_smul_right, hp, hp', hf.null]
    rarith
  · intro i
    rw [pair_sub_left, pair_smul_left, hf.orth, mul_zero, sub_zero, pair_comm]
    exact (pair_sub_right _ _ _).trans (sub_eq_zero.mpr (pair_evalOne_horizontal hf.det v i).symm)

section
variable (ξ f y)

/-- In the adapted basis the tractor slots mean: coefficient 0 on `y`,
1 on `ξ`, middle coefficients on `f`. -/
def assemble (v : V 6) : V 6 :=
  v 0 • y + v 1 • ξ + evalOne f (middle v)

/-- Slots of a tractor w.r.t. the given basis. -/
def slots (v : V 6) : V 6 :=
  tx (pair ξ v) (tx (pair y v) (horizontal f v))

lemma assemble_slots (v : V 6) :
    assemble ξ f y (slots ξ f y v) =
      pair ξ v • y + pair y v • ξ + evalOne f (horizontal f v) := by
  rw [assemble, slots, middle_tx]
  rfl

lemma assemble_add (v w : V 6) :
    assemble ξ f y (v + w) = assemble ξ f y v + assemble ξ f y w := by
  simp only [assemble, Pi.add_apply, middle_add, add_smul, evalOne_add]
  rw [add_add_add_comm (v 0 • _), add_add_add_comm]

lemma assemble_smul (r : ℝ) (v : V 6) :
    assemble ξ f y (r • v) = r • assemble ξ f y v := by
  simp only [assemble, Pi.smul_apply, smul_eq_mul, middle_smul, evalOne_smul, smul_add, smul_smul]

end

namespace IsBasis

variable (hf : IsBasis ξ f y)
include hf

lemma unit' : pair y ξ = 1 := (pair_comm ..).trans hf.unit

lemma swap : IsBasis y f ξ :=
  ⟨⟨hf.null_y, hf.orth_y, hf.det⟩, hf.unit', hf.null, hf.orth⟩

lemma orth_y' (i : Fin 4) : pair (f i) y = 0 := hf.swap.orth' i

lemma pair_assemble_top (v : V 6) : pair ξ (assemble ξ f y v) = v 0 := by
  rw [assemble, pair_add_right, pair_add_right, hf.eval, pair_smul_right,
      pair_smul_right, hf.unit, hf.null, mul_one, mul_zero, add_zero, add_zero]

lemma pair_assemble_bottom (v : V 6) : pair y (assemble ξ f y v) = v 1 := by
  rw [assemble, pair_add_right, pair_add_right, hf.swap.eval, pair_smul_right,
      pair_smul_right, hf.unit', hf.null_y, mul_one, mul_zero, zero_add, add_zero]

lemma pair_assemble_frame (v : V 6) (i : Fin 4) :
    pair (f i) (assemble ξ f y v) = (gram f *ᵥ middle v) i := by
  rw [assemble, pair_add_right, pair_add_right, pair_smul_right,
      pair_smul_right, hf.orth', hf.orth_y', mul_zero, mul_zero, zero_add,
      zero_add, pair_evalOne_right]

lemma slots_assemble (v : V 6) : slots ξ f y (assemble ξ f y v) = v := by
  simp only [slots, hf.pair_assemble_top, hf.pair_assemble_bottom, horizontal,
    hf.pair_assemble_frame, inv_mulVec_mulVec₀ hf.det, tx_middle]

lemma exists_assemble (v : V 6) : ∃ w, assemble ξ f y w = v := by
  let L : V 6 →ₗ[ℝ] V 6 := ⟨⟨assemble ξ f y, assemble_add ξ f y⟩, assemble_smul ξ f y⟩
  have hl : Function.LeftInverse (slots ξ f y) L := hf.slots_assemble
  exact LinearMap.injective_iff_surjective.mp hl.injective v

lemma assemble_slots_id (v : V 6) : assemble ξ f y (slots ξ f y v) = v := by
  obtain ⟨w,rfl⟩ := hf.exists_assemble v
  rw [hf.slots_assemble]

lemma decomp (v : V 6) :
    v = pair ξ v • y + pair y v • ξ + evalOne f (horizontal f v) :=
  (hf.assemble_slots_id v).symm.trans (assemble_slots ξ f y v)

lemma ext_pair (hξ : pair ξ v = pair ξ w) (hy : pair y v = pair y w)
    (hm : ∀ i, pair (f i) v = pair (f i) w) : v = w := by
  rw [hf.decomp v, hξ, hy, horizontal, funext hm]
  exact (hf.decomp w).symm

lemma ext_mat (hξ : a *ᵥ ξ = b *ᵥ ξ) (hy : a *ᵥ y = b *ᵥ y)
    (hm : ∀ i, a *ᵥ f i = b *ᵥ f i) : a = b := by
  apply ext_of_mulVec_single
  intro i
  obtain ⟨v,hv⟩ := hf.exists_assemble (Pi.single i 1)
  rw [← hv]
  simp only [assemble, mulVec_add, mulVec_smul, hξ, hy, mulVec_evalOne, hm]

lemma eq_smul (hv : pair ξ v = 0) (hm : ∀ i, pair (f i) v = 0) :
    v = pair y v • ξ := by
  simpa only [hv, horizontal_zero_of_pair f v hm, zero_smul, zero_add, evalOne_zero,
    add_zero] using hf.decomp v

lemma unique (h' : IsBasis ξ f y') : y = y' := by
  have hd : y' = y + pair y y' • ξ := by
    simpa only [h'.unit, h'.swap.horizontal_eq_zero, evalOne_zero, add_zero, one_smul] using
      hf.decomp y'
  have hn : pair y y' = 0 := by
    have hp : pair (y + pair y y' • ξ) y' = 0 := by rw [← hd, h'.null_y]
    rw [pair_add_left, pair_smul_left, h'.unit, mul_one] at hp
    rarith [hp]
  rw [hn, zero_smul, add_zero] at hd
  exact hd.symm

lemma pair_assemble (v w : V 6) :
    pair (assemble ξ f y v) (assemble ξ f y w) =
    v 0 * w 1 + v 1 * w 0 + bil (gram f) (middle v) (middle w) := by
  rw [assemble, pair_add_left, pair_add_left, pair_smul_left, pair_smul_left,
      hf.pair_assemble_top, hf.pair_assemble_bottom, evalOne, pair_sum_left]
  simp_rw [pair_smul_left, hf.pair_assemble_frame]
  rfl

lemma expansion (v w : V 6) :
    pair v w = pair ξ v * pair y w + pair y v * pair ξ w +
      ∑ i, ∑ j, (gram f)⁻¹ i j * pair (f i) w * pair (f j) v := by
  conv => lhs; rw [hf.decomp v]
  rw [pair_add_left, pair_add_left, pair_smul_left, pair_smul_left, evalOne_horizontal]
  simp_rw [pair_sum_left, pair_smul_left]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    mul_right_comm ..)

lemma skew_ext (ha : skew a) (hb : skew b)
    (hξ : a *ᵥ ξ = b *ᵥ ξ) (hm : ∀ i, a *ᵥ f i = b *ᵥ f i) : a = b := by
  refine hf.ext_mat hξ (hf.ext_pair ?_ ?_ ?_) hm
  · rw [ha.pair_right, hb.pair_right, hξ]
  · rw [ha.pair_self_right, hb.pair_self_right]
  · intro i
    rw [ha.pair_right, hb.pair_right, hm]

lemma skew_of_pair
    (hξ : pair ξ (a *ᵥ ξ) = 0) (hy : pair y (a *ᵥ y) = 0)
    (hξy : pair ξ (a *ᵥ y) = -pair y (a *ᵥ ξ))
    (hξf : ∀ i, pair ξ (a *ᵥ f i) = -pair (f i) (a *ᵥ ξ))
    (hyf : ∀ i, pair y (a *ᵥ f i) = -pair (f i) (a *ᵥ y))
    (hff : ∀ i j, pair (f i) (a *ᵥ f j) = -pair (f j) (a *ᵥ f i)) :
    skew a := by
  rw [skew_iff_adj]
  have aux (v w : V 6) : pair v (adj a *ᵥ w) = pair v (-a *ᵥ w) ↔
      pair w (a *ᵥ v) = -pair v (a *ᵥ w) := by
    rw [pair_adj_right, neg_mulVec, pair_neg_right, pair_comm _ w]
  apply hf.ext_mat
  · refine hf.ext_pair ((aux ..).mpr ?_) ((aux ..).mpr hξy) fun i => (aux ..).mpr (hξf i)
    rw [hξ, neg_zero]
  · refine hf.ext_pair ((aux ..).mpr ?_) ((aux ..).mpr ?_) fun i => (aux ..).mpr (hyf i)
    · rw [hξy, neg_neg]
    · rw [hy, neg_zero]
  · intro i
    refine hf.ext_pair ((aux ..).mpr ?_) ((aux ..).mpr ?_) fun j => (aux ..).mpr (hff i j)
    · rw [hξf, neg_neg]
    · rw [hyf, neg_neg]

end IsBasis

/-! ## Basis prescription -/

/-- Prescribe a matrix on an adapted basis `(ξ,f,y)`.
Target `(ξ',f',y')` need not be a basis. -/
def byBasis (ξ : V 6) (f : Frame) (y ξ' : V 6) (f' : Frame) (y' : V 6) : Mat 6 6 :=
  dyad y' ξ + dyad ξ' y + ∑ i, ∑ j, (gram f)⁻¹ i j • dyad (f' i) (f j)

section
variable (ξ f y ξ' f' y')

lemma byBasis_mulVec (v : V 6) :
    byBasis ξ f y ξ' f' y' *ᵥ v =
      pair ξ v • y' + pair y v • ξ' + evalOne f' (horizontal f v) := by
  rw [byBasis, add_mulVec, add_mulVec]
  simp only [dyad_mulVec, sum_mulVec, smul_mulVec, evalOne, horizontal, mulVec,
    dotProduct, Finset.sum_smul, smul_smul]

end

namespace IsBasis

variable (hf : IsBasis ξ f y)
include hf

-- Keep target arguments in the same order, after the basis hypothesis.

lemma byBasis_ξ (ξ' : V 6) (f' : Frame) (y' : V 6) :
    byBasis ξ f y ξ' f' y' *ᵥ ξ = ξ' := by
  rw [byBasis_mulVec, hf.null, hf.unit', hf.horizontal_eq_zero,
      zero_smul, one_smul, evalOne_zero, zero_add, add_zero]

lemma byBasis_y (ξ' : V 6) (f' : Frame) (y' : V 6) :
    byBasis ξ f y ξ' f' y' *ᵥ y = y' := by
  rw [byBasis_mulVec, hf.unit, hf.null_y, hf.swap.horizontal_eq_zero,
      zero_smul, one_smul, evalOne_zero, add_zero, add_zero]

lemma byBasis_frame (ξ' : V 6) (f' : Frame) (y' : V 6) (i : Fin 4) :
    byBasis ξ f y ξ' f' y' *ᵥ f i = f' i := by
  rw [byBasis_mulVec, hf.orth, hf.orth_y, horizontal_frame hf.det, evalOne_single,
      zero_smul, zero_smul, zero_add, zero_add]

lemma byBasis_assemble (ξ' : V 6) (f' : Frame) (y' v : V 6) :
    byBasis ξ f y ξ' f' y' *ᵥ assemble ξ f y v = assemble ξ' f' y' v := by
  simp only [assemble, mulVec_add, mulVec_smul, hf.byBasis_ξ, hf.byBasis_y,
    mulVec_evalOne, hf.byBasis_frame]

lemma byBasis_ortho (h' : IsBasis ξ' f' y') (hg : gram f' = gram f) :
    IsOrtho (byBasis ξ f y ξ' f' y') := by
  apply isOrtho_iff_pair.mpr
  intro v w
  obtain ⟨v,rfl⟩ := hf.exists_assemble v
  obtain ⟨w,rfl⟩ := hf.exists_assemble w
  rw [hf.byBasis_assemble, hf.byBasis_assemble, hf.pair_assemble, h'.pair_assemble, hg]

lemma byBasis_self : byBasis ξ f y ξ f y = 1 := by
  apply hf.ext_mat
  · rw [hf.byBasis_ξ, one_mulVec]
  · rw [hf.byBasis_y, one_mulVec]
  · intro i; rw [hf.byBasis_frame, one_mulVec]

end IsBasis

/-! ## Isometries on bases -/

lemma IsOrtho.gram_map (hh : IsOrtho h) (f : Frame) :
    gram (fun i => h *ᵥ f i) = gram f :=
  Matrix.ext fun _ _ => hh.pair_map ..

lemma IsFrame.map (hf : IsFrame ξ f) (hh : IsOrtho h) :
    IsFrame (h *ᵥ ξ) (fun i => h *ᵥ f i) where
  null := by rw [hh.pair_map, hf.null]
  orth i := (hh.pair_map ..).trans (hf.orth i)
  det := by rw [hh.gram_map]; exact hf.det

lemma IsBasis.map (hf : IsBasis ξ f y) (hh : IsOrtho h) :
    IsBasis (h *ᵥ ξ) (fun i => h *ᵥ f i) (h *ᵥ y) where
  toIsFrame := hf.toIsFrame.map hh
  unit := by rw [hh.pair_map, hf.unit]
  null_y := by rw [hh.pair_map, hf.null_y]
  orth_y i := (hh.pair_map ..).trans (hf.orth_y i)

lemma IsBasis.map_y (hf : IsBasis ξ f y) (h' : IsBasis ξ' f' y') (hh : IsOrtho h)
    (hξ : h *ᵥ ξ = ξ') (hm : ∀ i, h *ᵥ f i = f' i) : h *ᵥ y = y' := by
  have hb := hf.map hh
  rw [hξ, funext hm] at hb
  exact hb.unique h'

lemma IsBasis.ortho_ext (hf : IsBasis ξ f y) (hh : IsOrtho h) (hh' : IsOrtho h')
    (hξ : h *ᵥ ξ = h' *ᵥ ξ) (hm : ∀ i, h *ᵥ f i = h' *ᵥ f i) : h = h' :=
  hf.ext_mat hξ (hf.map_y (hf.map hh') hh hξ hm) hm

/-! ## Index changes and section changes on frames -/

/-- Change of tangent indices. -/
def framePull (f : Frame) (m : Mat 4 4) : Frame :=
  fun i => evalOne f (m.col i)

variable {m : Mat 4 4}

lemma gram_framePull (f : Frame) (m : Mat 4 4) : gram (framePull f m) = pull (gram f) m := by
  ext i j
  rw [pull_apply, ← pair_evalOne]; rfl

lemma IsFrame.framePull (hf : IsFrame ξ f) (hd : m.det ≠ 0) : IsFrame ξ (framePull f m) where
  null := hf.null
  orth _ := hf.eval _
  det := by rw [gram_framePull]; exact pull_det_ne hf.det hd

lemma IsBasis.framePull (hf : IsBasis ξ f y) (hd : m.det ≠ 0) : IsBasis ξ (framePull f m) y where
  toIsFrame := hf.toIsFrame.framePull hd
  unit := hf.unit
  null_y := hf.null_y
  orth_y _ := hf.swap.eval _

lemma evalOne_framePull (f : Frame) (m : Mat 4 4) (x : V 4) :
    evalOne (framePull f m) x = evalOne f (m *ᵥ x) := by
  simp only [framePull, evalOne, Finset.smul_sum, smul_smul, Matrix.col_apply, mulVec,
    dotProduct, Finset.sum_smul]
  simp_rw [mul_comm (x _)]
  rw [Finset.sum_comm]

/-- Frame change under rescaling `ξ ↦ r • ξ`, with `dr` standing for its partials. -/
def frameScale (ξ : V 6) (f : Frame) (r : ℝ) (dr : V 4) : Frame :=
  fun i => r • f i + dr i • ξ

lemma IsFrame.gram_frameScale (hf : IsFrame ξ f) (r : ℝ) (dr : V 4) :
    gram (frameScale ξ f r dr) = r^2 • gram f := by
  ext i j
  simp only [gram_apply, frameScale, pair_add_left, pair_add_right, pair_smul_left,
    pair_smul_right, hf.null, hf.orth, hf.orth', mul_zero, add_zero, Matrix.smul_apply, smul_eq_mul,
    pow_two, mul_assoc]

lemma IsFrame.scale (hf : IsFrame ξ f) {r : ℝ} (hr : r ≠ 0) (dr : V 4) :
    IsFrame (r • ξ) (frameScale ξ f r dr) where
  null := by rw [pair_smul_left, pair_smul_right, hf.null, mul_zero, mul_zero]
  orth i := by
    rw [Cartan.frameScale, pair_smul_left, pair_add_right, pair_smul_right, pair_smul_right,
        hf.null, hf.orth, mul_zero, mul_zero, add_zero, mul_zero]
  det := by
    rw [hf.gram_frameScale, Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hr)) hf.det

/-! ## Connection frames -/

section

-- Use uppercase for a single connection fiber here.

variable {A : Fiber}

lemma evalOne_e (A : Fiber) (x : V 4) : evalOne (e A) x = evalOne A x *ᵥ X :=
  (evalOne_mulVec ..).symm

lemma coframe_col (A : Fiber) (i : Fin 4) : (coframe A).col i = middle (e A i) := rfl

lemma coframe_mulVec (A : Fiber) (x : V 4) :
    coframe A *ᵥ x = middle (evalOne (e A) x) := by
  funext i
  simp only [coframe, mulVec, dotProduct, of_apply, evalOne, middle_sum, middle_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

lemma metric_apply (A : Fiber) (i j : Fin 4) : metric A i j = pair (e A i) (e A j) := rfl

lemma isSymm_metric (A : Fiber) : (metric A).IsSymm := isSymm_gram _

lemma metric_eq (hs : ∀ i, skew (A i)) : metric A = pull (eta 4) (coframe A) := by
  have hz (i : Fin 4) : (e A i) 0 = 0 := (hs i).mulVec_X_zero
  ext i j
  rw [metric_apply, pair_slots, hz, hz, zero_mul, mul_zero, zero_add, zero_add,
      pull_apply, coframe_col, coframe_col]

lemma good_iff : Good A ↔ (∀ i, skew (A i)) ∧ (coframe A).det ≠ 0 := by
  constructor
  · rintro ⟨hs,hd⟩
    rw [metric_eq hs, pull_det_ne_iff] at hd
    exact ⟨hs, hd.2⟩
  · rintro ⟨hs,hd⟩
    refine ⟨hs, ?_⟩
    rw [metric_eq hs]
    exact pull_det_ne (lorentz_eta 4).det_ne hd

lemma Good.det_coframe (ha : Good A) : (coframe A).det ≠ 0 :=
  (good_iff.mp ha).2

lemma Good.frame (ha : Good A) : IsFrame X (e A) where
  null := by rw [pair_X_left, X_zero]
  orth i := (ha.sk i).pair_self_right X
  det := ha.det

lemma Good.basis (ha : Good A) : IsBasis X (e A) (Y A) :=
  ha.frame.basis (by rw [pair_X_right]; exact one_ne_zero)

end

/-! ## Middle-only frames from coframes -/

def frameMid (m : Mat 4 4) : Frame := fun i => ofMiddle (m.col i)

lemma gram_frameMid (m : Mat 4 4) : gram (frameMid m) = pull (eta 4) m := by
  ext i j
  rw [gram_apply, frameMid, frameMid, pair_ofMiddle_right, middle_ofMiddle, pull_apply]

lemma basis_frameMid (hd : m.det ≠ 0) : IsBasis X (frameMid m) Y₀ where
  null := by rw [pair_X_left, X_zero]
  orth i := by rw [pair_X_left, frameMid, ofMiddle_zero]
  det := by rw [gram_frameMid]; exact pull_det_ne (lorentz_eta 4).det_ne hd
  unit := by rw [pair_X_left, Y₀_zero]
  null_y := by rw [pair_Y₀_left, Y₀_one]
  orth_y i := by rw [pair_Y₀_left, frameMid, ofMiddle_one]

lemma dual_frameMid (hd : m.det ≠ 0) : dual X (frameMid m) = Y₀ :=
  ((basis_frameMid hd).toIsFrame.basis (by rw [pair_X_right]; exact one_ne_zero)).unique
    (basis_frameMid hd)

/-! ## Gauges -/

lemma isGauge_one : IsGauge 1 :=
  ⟨isOrtho_one, 1, by rw [one_mulVec, one_smul]⟩

lemma factor_one : factor 1 = 1 := by rw [factor, one_mulVec, X_one, inv_one]

lemma factor_eq {r : ℝ} (e : h *ᵥ X = r • X) : factor h = r⁻¹ := by
  rw [factor, e, Pi.smul_apply, smul_eq_mul, X_one, mul_one]

namespace IsGauge

variable (hh : IsGauge h)
include hh

lemma ortho : IsOrtho h := hh.iso

lemma det_ne : h.det ≠ 0 := hh.ortho.det_ne

lemma map_X : h *ᵥ X = (factor h)⁻¹ • X := by
  obtain ⟨r,e⟩ := hh.line
  rw [factor_eq e, inv_inv, e]

lemma factor_ne : factor h ≠ 0 := by
  intro hn
  have he := hh.map_X
  rw [hn, _root_.inv_zero, zero_smul] at he
  exact mulVec_ne_zero (mulVec_injective_iff_det_ne.mpr hh.det_ne) X_ne he

lemma map_smul_X : h *ᵥ (factor h • X) = X := by
  rw [mulVec_smul, hh.map_X, smul_smul, mul_inv_cancel₀ hh.factor_ne, one_smul]

lemma inv_map_X : h⁻¹ *ᵥ X = factor h • X := by
  apply mulVec_injective_iff_det_ne.mpr hh.det_ne
  rw [mulVec_inv_mulVec₀ hh.det_ne, hh.map_smul_X]

lemma inv : IsGauge h⁻¹ := ⟨hh.ortho.inv, _, hh.inv_map_X⟩

lemma factor_inv : factor h⁻¹ = (factor h)⁻¹ := factor_eq hh.inv_map_X

lemma mul_map_X (hh' : IsGauge h') :
    (h * h') *ᵥ X = (factor h * factor h')⁻¹ • X := by
  rw [← mulVec_mulVec, hh'.map_X, mulVec_smul, hh.map_X, smul_smul, _root_.mul_inv_rev]

lemma mul (hh' : IsGauge h') : IsGauge (h * h') :=
  ⟨hh.ortho.mul hh'.ortho, _, hh.mul_map_X hh'⟩

lemma factor_mul (hh' : IsGauge h') : factor (h * h') = factor h * factor h' := by
  rw [factor_eq (hh.mul_map_X hh'), inv_inv]

lemma top (v : V 6) : (h *ᵥ v) 0 = factor h * v 0 := by
  have e := hh.ortho.pair_map (factor h • X) v
  rwa [hh.map_smul_X, pair_X_left, pair_smul_left, pair_X_left] at e

end IsGauge

/-- Induced action on the middle quotient (`X`-orthogonal modulo `X`) for gauges. -/
def quotientMap (h : Mat 6 6) : Mat 4 4 :=
  Matrix.of fun i j => h i.succ.succ j.succ.succ

lemma quotientMap_mulVec (h : Mat 6 6) (x : V 4) :
    quotientMap h *ᵥ x = middle (h *ᵥ ofMiddle x) := by
  funext i
  rw [middle_apply, mulVec, mulVec, dot_slots, ofMiddle_zero, ofMiddle_one,
    mul_zero, mul_zero, zero_add, zero_add, middle_ofMiddle]; rfl

lemma quotientMap_one : quotientMap 1 = 1 := by
  apply ext_of_mulVec_single
  intro i
  rw [quotientMap_mulVec, one_mulVec, middle_ofMiddle, one_mulVec]

namespace IsGauge

variable (hh : IsGauge h)
include hh

lemma middle_map (hv : v 0 = 0) : middle (h *ᵥ v) = quotientMap h *ᵥ middle v := by
  conv => lhs; rw [← slots_decomp v]
  rw [hv, zero_smul, zero_add, mulVec_add, mulVec_smul, hh.map_X,
      middle_add, middle_smul, middle_smul, middle_X, smul_zero, smul_zero, zero_add,
      quotientMap_mulVec]

lemma quotientMap_pull : pull (eta 4) (quotientMap h) = eta 4 := by
  apply bil_ext
  intro x y
  rw [bil_pull, quotientMap_mulVec, quotientMap_mulVec]
  have e := hh.ortho.pair_map (ofMiddle x) (ofMiddle y)
  rwa [pair_slots, hh.top, hh.top, ofMiddle_zero, ofMiddle_zero, mul_zero,
      mul_zero, zero_mul, zero_add, zero_add, pair_ofMiddle_left, middle_ofMiddle] at e

lemma quotientMap_mul (hh' : IsGauge h') :
    quotientMap (h * h') = quotientMap h * quotientMap h' := by
  apply ext_of_mulVec_single
  intro i
  rw [quotientMap_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hh.middle_map, ← quotientMap_mulVec]
  rw [hh'.top, ofMiddle_zero, mul_zero]

end IsGauge

/-! ## Regularity of pointwise operations

`cd_...` lemmas allow any smoothness order `k` including `ω` and any
base normed space. Thus also give e.g. continuous-at statements by
specializing the inputs to projections, or using order zero on fields
continuous in a neighborhood.
-/

section Regularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ∞ω} {x : E}
  {u v : E → V 6} {w : E → V 4} {g : E → Mat 4 4} {h : E → Mat 6 6}
  {ξ ξ' y y' : E → V 6} {f f' : E → Frame} {r : E → ℝ} {a : E → Fiber}

lemma cd_middle (hu : ContDiffAt ℝ k u x) :
    ContDiffAt ℝ k (fun z => middle (u z)) x :=
  contDiffAt_pi.mpr fun i => contDiffAt_pi.mp hu i.succ.succ

lemma cd_ofMiddle (hw : ContDiffAt ℝ k w x) :
    ContDiffAt ℝ k (fun z => ofMiddle (w z)) x :=
  contDiffAt_const.tx (contDiffAt_const.tx hw)

lemma cd_pair (hu : ContDiffAt ℝ k u x) (hv : ContDiffAt ℝ k v x) :
    ContDiffAt ℝ k (fun z => pair (u z) (v z)) x :=
  contDiffAt_const.bil hu hv

lemma cd_adj (hh : ContDiffAt ℝ k h x) :
    ContDiffAt ℝ k (fun z => adj (h z)) x :=
  (contDiffAt_const.matrix_mul hh.matrix_transpose).matrix_mul contDiffAt_const

lemma cd_dyad (hu : ContDiffAt ℝ k u x) (hv : ContDiffAt ℝ k v x) :
    ContDiffAt ℝ k (fun z => dyad (u z) (v z)) x :=
  contDiffAt_matrix.mpr fun i j =>
    (contDiffAt_pi.mp hu i).mul
      (contDiffAt_pi.mp (contDiffAt_const.matrix_mulVec hv) j)

lemma cd_wedge (hu : ContDiffAt ℝ k u x) (hv : ContDiffAt ℝ k v x) :
    ContDiffAt ℝ k (fun z => wedge (u z) (v z)) x :=
  (cd_dyad hu hv).sub (cd_dyad hv hu)

lemma cd_evalOne {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]
    {p : E → Fin 4 → N}
    (hp : ContDiffAt ℝ k p x) (hw : ContDiffAt ℝ k w x) :
    ContDiffAt ℝ k (fun z => evalOne (p z) (w z)) x :=
  ContDiffAt.sum fun i _ => (contDiffAt_pi.mp hw i).smul (contDiffAt_pi.mp hp i)

lemma cd_gram (hf : ContDiffAt ℝ k f x) :
    ContDiffAt ℝ k (fun z => gram (f z)) x :=
  contDiffAt_matrix.mpr fun i j => cd_pair (contDiffAt_pi.mp hf i) (contDiffAt_pi.mp hf j)

lemma cd_horizontal (hf : ContDiffAt ℝ k f x) (hd : (gram (f x)).det ≠ 0)
    (hu : ContDiffAt ℝ k u x) :
    ContDiffAt ℝ k (fun z => horizontal (f z) (u z)) x :=
  ((cd_gram hf).matrix_inv hd).matrix_mulVec
    (contDiffAt_pi.mpr fun i => cd_pair (contDiffAt_pi.mp hf i) hu)

lemma cd_dual (hξ : ContDiffAt ℝ k ξ x) (hf : ContDiffAt ℝ k f x)
    (hne : pair Y₀ (ξ x) ≠ 0) (hd : (gram (f x)).det ≠ 0) :
    ContDiffAt ℝ k (fun z => dual (ξ z) (f z)) x := by
  let v z := (pair Y₀ (ξ z))⁻¹ • Y₀
  have hv : ContDiffAt ℝ k v x :=
    ((cd_pair contDiffAt_const hξ).inv hne).smul contDiffAt_const
  have hp := hv.sub (cd_evalOne hf (cd_horizontal hf hd hv))
  simp_rw [dual, ← evalOne_horizontal]
  exact hp.sub (((cd_pair hp hp).div_const 2).smul hξ)

lemma cd_assemble (hξ : ContDiffAt ℝ k ξ x) (hf : ContDiffAt ℝ k f x)
    (hy : ContDiffAt ℝ k y x) (hu : ContDiffAt ℝ k u x) :
    ContDiffAt ℝ k (fun z => assemble (ξ z) (f z) (y z) (u z)) x :=
  (((contDiffAt_pi.mp hu 0).smul hy).add ((contDiffAt_pi.mp hu 1).smul hξ)).add
    (cd_evalOne hf (cd_middle hu))

lemma cd_slots (hξ : ContDiffAt ℝ k ξ x) (hf : ContDiffAt ℝ k f x)
    (hy : ContDiffAt ℝ k y x) (hd : (gram (f x)).det ≠ 0) (hu : ContDiffAt ℝ k u x) :
    ContDiffAt ℝ k (fun z => slots (ξ z) (f z) (y z) (u z)) x :=
  (cd_pair hξ hu).tx ((cd_pair hy hu).tx (cd_horizontal hf hd hu))

lemma cd_byBasis (hξ : ContDiffAt ℝ k ξ x) (hf : ContDiffAt ℝ k f x)
    (hy : ContDiffAt ℝ k y x) (hd : (gram (f x)).det ≠ 0)
    (hξ' : ContDiffAt ℝ k ξ' x) (hf' : ContDiffAt ℝ k f' x)
    (hy' : ContDiffAt ℝ k y' x) :
    ContDiffAt ℝ k (fun z => byBasis (ξ z) (f z) (y z) (ξ' z) (f' z) (y' z)) x :=
  ((cd_dyad hy' hξ).add (cd_dyad hξ' hy)).add
    (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
      (((cd_gram hf).matrix_inv hd).matrix_elem i j).smul
        (cd_dyad (contDiffAt_pi.mp hf' i) (contDiffAt_pi.mp hf j)))

lemma cd_framePull (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g x) :
    ContDiffAt ℝ k (fun z => framePull (f z) (g z)) x :=
  contDiffAt_pi.mpr fun i => cd_evalOne hf (hg.matrix_col i)

lemma cd_frameScale (hξ : ContDiffAt ℝ k ξ x) (hf : ContDiffAt ℝ k f x)
    (hr : ContDiffAt ℝ k r x) (hw : ContDiffAt ℝ k w x) :
    ContDiffAt ℝ k (fun z => frameScale (ξ z) (f z) (r z) (w z)) x :=
  contDiffAt_pi.mpr fun i =>
    (hr.smul (contDiffAt_pi.mp hf i)).add ((contDiffAt_pi.mp hw i).smul hξ)

lemma cd_frameMid (hg : ContDiffAt ℝ k g x) :
    ContDiffAt ℝ k (fun z => frameMid (g z)) x :=
  contDiffAt_pi.mpr fun i => cd_ofMiddle (hg.matrix_col i)

lemma cd_e (ha : ContDiffAt ℝ k a x) :
    ContDiffAt ℝ k (fun z => e (a z)) x :=
  contDiffAt_pi.mpr fun i => (contDiffAt_pi.mp ha i).matrix_mulVec contDiffAt_const

lemma cd_coframe (ha : ContDiffAt ℝ k a x) :
    ContDiffAt ℝ k (fun z => coframe (a z)) x :=
  contDiffAt_matrix.mpr fun i j =>
    contDiffAt_pi.mp (cd_middle (contDiffAt_pi.mp (cd_e ha) j)) i

lemma cd_metric (ha : ContDiffAt ℝ k a x) :
    ContDiffAt ℝ k (fun z => metric (a z)) x :=
  cd_gram (cd_e ha)

lemma cd_Y (ha : ContDiffAt ℝ k a x) (hd : (metric (a x)).det ≠ 0) :
    ContDiffAt ℝ k (fun z => Y (a z)) x :=
  cd_dual contDiffAt_const (cd_e ha) (by rw [pair_X_right]; exact one_ne_zero) hd

lemma cd_factor (hh : ContDiffAt ℝ k h x) (hne : factor (h x) ≠ 0) :
    ContDiffAt ℝ k (fun z => factor (h z)) x :=
  (contDiffAt_pi.mp (hh.matrix_mulVec contDiffAt_const) 1).inv
    (by simpa [factor] using hne)

lemma cd_quotientMap (hh : ContDiffAt ℝ k h x) :
    ContDiffAt ℝ k (fun z => quotientMap (h z)) x :=
  contDiffAt_matrix.mpr fun i j => hh.matrix_elem i.succ.succ j.succ.succ

end Regularity

end

/-! ## Basic connection calculus -/

open _root_.Matrix _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

section

variable {n : ℕ} {x : V n} {i : Fin n}

lemma pd_pair {u v : V n → V 6} (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    pd i (fun z => pair (u z) (v z)) x = pair (pd i u x) (v x) + pair (u x) (pd i v x) := by
  simp only [pair]
  rw [pd_bil (by exact differentiableAt_const _) hu hv, pd_const, zero_bil, zero_add]

lemma skew_pd {a : V n → Mat 6 6} (ha : DifferentiableAt ℝ a x)
    (hs : ∀ᶠ z in 𝓝 x, skew (a z)) :
    skew (pd i a x) := by
  have e : (fun z => (a z)ᵀ * tau + tau * a z) =ᶠ[𝓝 x] fun _ => 0 := hs
  have hd := e.pd_eq (i := i)
  have hc : DifferentiableAt ℝ (fun _ : V n => tau) x := differentiableAt_const _
  rwa [pd_fun_add (ha.matrix_transpose.matrix_mul hc) (hc.matrix_mul ha),
       pd_matrix_mul ha.matrix_transpose hc, pd_matrix_mul hc ha, pd_matrix_transpose ha,
       pd_const, pd_const, mul_zero, zero_mul, add_zero, zero_add] at hd

end

variable {A B : Conn} {u v : V 4 → V 6} {x : V 4} {i j : Fin 4}
  {k k' : ℕ∞ω}

lemma Regular.good (ha : Regular A k x) : Good (A x) := ha.eventually_good.self_of_nhds

lemma Regular.of_le (ha : Regular A k x) (hle : k' ≤ k) : Regular A k' x :=
  ⟨ha.cd.of_le hle, ha.eventually_good⟩

lemma Regular.eventually (ha : Regular A k x) (hne : k ≠ ∞) :
    ∀ᶠ z in 𝓝 x, Regular A k z := by
  filter_upwards [ha.cd.eventually hne, eventually_eventually_nhds.mpr ha.eventually_good]
  exact fun _ => Regular.mk

lemma Regular.congr (ha : Regular A k x) (h : B =ᶠ[𝓝 x] A) : Regular B k x := by
  refine ⟨ha.cd.congr_of_eventuallyEq h, ?_⟩
  filter_upwards [ha.eventually_good, h] with z hz e
  exact e.symm ▸ hz

lemma Regular.isMetricAt (ha : Regular A k x) :
    Coord.IsMetricAt k (fun z => metric (A z)) x :=
  ⟨cd_metric ha.cd, Eventually.of_forall fun _ => isSymm_metric _, ha.good.det⟩

lemma D_const (A : Conn) (v : V 6) (x : V 4) (i : Fin 4) :
    D A (fun _ => v) x i = A x i *ᵥ v := by rw [D, pd_const, zero_add]

lemma D_X (A : Conn) (x : V 4) : D A (fun _ => X) x = e (A x) :=
  funext fun i => D_const A X x i

lemma D_congr (ha : A x = B x) (h : u =ᶠ[𝓝 x] v) : D A u x = D B v x := by
  funext i
  rw [D, D, ha, h.eq_of_nhds, h.pd_eq]

lemma D_zero_of_ev (h : ∀ᶠ z in 𝓝 x, u z = 0) : D A u x = 0 := by
  rw [D_congr (v := fun _ => 0) rfl h]
  funext i
  rw [D_const, mulVec_zero, Pi.zero_apply]

lemma D_add (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    D A (fun z => u z + v z) x i = D A u x i + D A v x i := by
  rw [D, D, D, pd_fun_add hu hv, mulVec_add, add_add_add_comm]

lemma D_sub (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    D A (fun z => u z - v z) x i = D A u x i - D A v x i := by
  rw [D, D, D, pd_fun_sub hu hv, mulVec_sub, sub_add_sub_comm]

lemma D_smul {s : V 4 → ℝ} (hs : DifferentiableAt ℝ s x) (hu : DifferentiableAt ℝ u x) :
    D A (fun z => s z • u z) x i = pd i s x • u x + s x • D A u x i := by
  rw [D, D, pd_fun_smul hs hu, mulVec_smul, smul_add, add_assoc]

lemma D_sum {ι : Type*} {s : Finset ι} {u : ι → V 4 → V 6}
    (hu : ∀ j ∈ s, DifferentiableAt ℝ (u j) x) :
    D A (fun z => ∑ j ∈ s, u j z) x i = ∑ j ∈ s, D A (u j) x i := by
  unfold D
  rw [pd_fun_sum hu, mulVec_sum, Finset.sum_add_distrib]

lemma pd_pair_D (hs : skew (A x i)) (hu : DifferentiableAt ℝ u x)
    (hv : DifferentiableAt ℝ v x) :
    pd i (fun z => pair (u z) (v z)) x = pair (D A u x i) (v x) + pair (u x) (D A v x i) := by
  rw [D, D, pair_add_left, pair_add_right, pd_pair hu hv, hs.pair_left]
  rarith

lemma cd_D (ha : ContDiffAt ℝ k A x) (hu : ContDiffAt ℝ (k+1) u x) :
    ContDiffAt ℝ k (D A u) x :=
  contDiffAt_pi.mpr fun i => (hu.pd i le_rfl).add
    ((contDiffAt_pi.mp ha i).matrix_mulVec (hu.of_le le_self_add))

lemma cd_F (ha : ContDiffAt ℝ (k+1) A x) :
    ContDiffAt ℝ k (F A) x := by
  have h := contDiffAt_pi.mp (ha.of_le (show k ≤ k+1 from le_self_add))
  have hd i := contDiffAt_pi.mp (ha.pd i le_rfl)
  exact contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
    (((hd i j).sub (hd j i)).add ((h i).matrix_mul (h j))).sub ((h j).matrix_mul (h i))

lemma cd_K (ha : ContDiffAt ℝ (k+1) A x) :
    ContDiffAt ℝ k (K A) x :=
  contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
    (contDiffAt_pi.mp (contDiffAt_pi.mp (cd_F ha) i) j).matrix_mulVec contDiffAt_const

lemma cd_L (ha : ContDiffAt ℝ (k+1) A x) (hd : (metric (A x)).det ≠ 0) :
    ContDiffAt ℝ k (L A) x := by
  have h := ha.of_le (show k ≤ k+1 from le_self_add)
  exact contDiffAt_pi.mpr fun j => ContDiffAt.sum fun i _ => ContDiffAt.sum fun k _ =>
    (((cd_metric h).matrix_inv hd).matrix_elem i k).smul
      ((contDiffAt_pi.mp (contDiffAt_pi.mp (cd_F ha) i) j).matrix_mulVec
        (contDiffAt_pi.mp (cd_e h) k))

lemma F_congr (ha : A =ᶠ[𝓝 x] B) : F A x = F B x := by
  funext i j
  rw [F, F, ha.eq_of_nhds, ha.pd_eq, ha.pd_eq]

lemma K_congr (ha : A =ᶠ[𝓝 x] B) : K A x = K B x := by
  unfold K
  rw [F_congr ha]

lemma L_congr (ha : A =ᶠ[𝓝 x] B) : L A x = L B x := by
  unfold L
  rw [ha.eq_of_nhds, F_congr ha]

lemma Normal.congr (ha : Normal A x) (h : B =ᶠ[𝓝 x] A) : Normal B x :=
  ⟨(K_congr h).trans ha.k, (L_congr h).trans ha.l⟩

lemma F_antisymm (A : Conn) (x : V 4) (i j : Fin 4) : F A x i j = -F A x j i := by
  ext
  simp only [F, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply]
  rarith

lemma skew_F (ha : DifferentiableAt ℝ A x)
    (hs : ∀ᶠ z in 𝓝 x, ∀ i, skew (A z i)) (i j : Fin 4) :
    skew (F A x i j) := by
  have hd (i j) : skew (pd i A x j) := by
    rw [← pd_apply ha]
    exact skew_pd (differentiableAt_pi.mp ha j) (hs.mono fun _ h => h j)
  rw [F, add_sub_assoc]
  exact ((hd i j).sub (hd j i)).add ((hs.self_of_nhds i).comm (hs.self_of_nhds j))

lemma Regular.skew_F (ha : Regular A 1 x) (i j : Fin 4) : skew (F A x i j) :=
  Cartan.skew_F (ha.cd.differentiableAt one_ne_zero)
    (ha.eventually_good.mono fun _ h => h.sk) i j

lemma D_comm (ha : DifferentiableAt ℝ A x) (hu : ContDiffAt ℝ 2 u x) (i j : Fin 4) :
    D A (fun z => D A u z j) x i - D A (fun z => D A u z i) x j = F A x i j *ᵥ u x := by
  have hu₁ := hu.differentiableAt (by decide)
  have h (i j : Fin 4) :
      pd i (fun z => D A u z j) x =
        pd i (pd j u) x + (pd i A x j *ᵥ u x + A x j *ᵥ pd i u x) := by
    have hdu := (hu.pd j (m := 1) le_rfl).differentiableAt one_ne_zero
    have haj := differentiableAt_pi.mp ha j
    simp only [D]
    rw [pd_fun_add hdu (haj.matrix_mulVec hu₁), pd_matrix_mulVec haj hu₁, pd_apply ha]

  conv => lhs; lhs; rw [D, h]
  conv => lhs; rhs; rw [D, h]
  rw [pd_comm hu i j]
  simp only [D, mulVec_add, mulVec_mulVec, F, sub_mulVec, add_mulVec]
  funext l
  simp only [Pi.add_apply, Pi.sub_apply]
  rarith

lemma F_mulVec_of_parallel (ha : DifferentiableAt ℝ A x) (hu : ContDiffAt ℝ 2 u x)
    (hp : ∀ᶠ z in 𝓝 x, D A u z = 0) (i j : Fin 4) :
    F A x i j *ᵥ u x = 0 := by
  have hd (k) : D A (fun z => D A u z k) x = 0 :=
    D_zero_of_ev (hp.mono fun _ h => congrFun h k)
  rw [← D_comm ha hu, hd, hd, Pi.zero_apply, Pi.zero_apply, sub_self]

lemma D_e_comm (ha : DifferentiableAt ℝ A x) (i j : Fin 4) :
    D A (fun z => e (A z) j) x i - D A (fun z => e (A z) i) x j = K A x i j := by
  simpa only [D_X, K] using D_comm ha (contDiffAt_const (c := X)) i j

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan
