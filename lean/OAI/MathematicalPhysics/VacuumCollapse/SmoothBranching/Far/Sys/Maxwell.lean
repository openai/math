module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Sys.DN
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen

/-!
# Far system: curvature in the moving frame; system slots

Here we finish deriving the raw field equations. We organize the divided
Weyl tensor in symmetric Maxwell pairs, and display the boost correction
to connection coefficients when translating covariant derivatives into
component derivatives. We define the slots and assign the scaling and damping
parameters. We settle everything to do with the principal part,
and the regularity at initialization.

* `NS`: Schouten transport.
* `dW`: component derivatives of the divided Weyl tensor.
* `maxwell`: symmetric angular system for the covariant derivatives,
  with algebraic properties of its coefficients.
* `rep`: representing any Weyl component by an ingoing or outgoing
  slot, according to boost.
* `Seed.regular_input`: regular dependence on physical inputs.
* `profile`, `good`, `supports`: the system, given source terms with
  required properties (grading and `SourceOk`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Sys

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix RealArith TensorRing.Gen
open Coord _root_.Filter _root_.Matrix
open scoped Matrix.Norms.Elementwise _root_.ContDiff Topology
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

/-- Divided Weyl tensor `W = Weyl / Y` in the moving frame. -/
def W (i j k l : Idx) (X : Data) (z : V 4) :=
  ex z * eval4 (dStar X.K z) (e i X z) (e j X z) (e k X z) (e l X z)

def Idx.boost : Idx → ℤ
  | .L => 1
  | .N => -1
  | .S _ => 0

lemma Idx.dual_boost (i : Idx) : i.dual.boost = -i.boost := by cases i <;> rfl
lemma Idx.dual_sign (i : Idx) : i.dual.sign = i.sign := by cases i <;> rfl
lemma Idx.sign_sq (i : Idx) : i.sign * i.sign = 1 := by cases i <;> simp [Idx.sign]

/-- Remove the diagonal boost when differentiating along N. -/
def connHat (m i j : Idx) (X : Data) (z : V 4) :=
  Γ m i j X z - gram i j * i.boost * e m X z 1

/-- Contract for a connection-coefficient correction in one slot. -/
def corr (m i : Idx) (a : Idx → Field) (X : Data) (z : V 4) :=
  ∑ p, p.sign * connHat m i p X z * a p.dual X z

variable {X : Data} {z : V 4}

private lemma corr_eq (m i) (a : Idx → Field) :
    corr m i a X z = (∑ p, p.sign * Γ m i p X z * a p.dual X z) -
      i.boost * e m X z 1 * a i X z := by
  have e' : (∑ p, p.sign * (gram i p * i.boost * e m X z 1) * a p.dual X z) =
      i.boost * e m X z 1 * a i X z := by
    simp only [gram, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Idx.dual_dual, Idx.dual_sign]
    rw [← mul_assoc, ← mul_assoc, i.sign_sq, one_mul]
  rw [← e', corr]
  unfold connHat
  tensor_ring!

namespace Physical

variable (h : Physical X z)
include h

lemma cdS (i j) : ContDiffAt ℝ 1 (S i j X) z :=
  cd_bil (h.m3.schouten_contDiffAt le_rfl) (h.ce1 i) (h.ce1 j)

variable [CurvatureAPI] [BianchiAPI]

lemma NS (i j) :
    diff .N (S i j) X z - ((i.boost + j.boost : ℤ) : ℝ) * (f (X.K z))⁻¹ * S i j X z =
      W .N i .N j X z +
      z 0 * (∑ p, p.sign * S i p.dual X z * S p j X z) +
      corr .N i (S · j) X z + corr .N j (S i) X z := by
  rw [corr_eq, corr_eq, Int.cast_add, ← N1 (K := X.K) (z := z)]
  have d :
      diff .N (S i j) X z =
        (∑ k, ∑ p, ∑ q, nabla X.K (schouten X.K) z k p q *
          N X.K z k * e i X z p * e j X z q) +
        bil (schouten X.K z) (conn .N i X z) (e j X z) +
        bil (schouten X.K z) (e i X z) (conn .N j X z) :=
    D_bil_cov X.K h.diff_s (h.de i) (h.de j) _
  rw [d]
  simp only [S, W, e_N, eval4, bil, mulVec, dotProduct, h.conn_eq]
  have inv (p q) := (h.inv_eq p q).symm
  tensor_ring! [h.transport, inv]

end Physical

lemma eval4_smul' (r : ℝ) (T : T4 4) (a b c d : V 4) :
    eval4 (r • T) a b c d = r * eval4 T a b c d := by
  simp only [eval4, Pi.smul_apply]
  tensor_ring!

namespace Physical

variable (h : Physical X z)
include h

lemma W_mul (i j k l) :
    z 0 * W i j k l X z = eval4 (weyl X.K z) (e i X z) (e j X z) (e k X z) (e l X z) := by
  rw [W, dStar, eval4_smul', ← mul_assoc, mul_comm (z 0), ← y_eq, mul_inv_cancel_left₀ h.yn]

lemma curv (i j k l) :
    riemannApply X.K z (e i X z) (e j X z) (e k X z) (e l X z) =
      z 0 * W i j k l X z +
        (gram i k * S j l X z + gram j l * S i k X z -
         gram i l * S j k X z - gram j k * S i l X z) := by
  rw [h.W_mul]
  simp only [riemannApply, eval4, weyl, Pi.sub_apply, kulkarni,
    ← h.pair, S, bil, mulVec, dotProduct]
  tensor_ring!

variable [CurvatureAPI]

lemma W_left (i j k l) : W i j k l X z = -W j i k l X z := by
  apply mul_left_cancel₀ h.pos.ne'
  rw [mul_neg, h.W_mul, h.W_mul]
  simp only [eval4]
  tensor_ring! [h.m2.weyl_skew_left]

lemma W_swap (i j k l) : W i j k l X z = W k l i j X z := by
  apply mul_left_cancel₀ h.pos.ne'
  rw [h.W_mul, h.W_mul]
  simp only [eval4]
  tensor_ring! [h.m2.weyl_swap]

lemma W_right (i j k l) : W i j k l X z = -W i j l k X z := by
  rw [h.W_swap, h.W_left, h.W_swap]

lemma W_diag (i j k) : W i j k k X z = 0 := by rarith [h.W_right i j k k]

end Physical

lemma cd_eval4 {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {r : ℕ∞ω} {x : G} {T : G → T4 4} {a b c d : G → V 4}
    (ht : ContDiffAt ℝ r T x)
    (ha : ContDiffAt ℝ r a x) (hb : ContDiffAt ℝ r b x)
    (hc : ContDiffAt ℝ r c x) (hd : ContDiffAt ℝ r d x) :
    ContDiffAt ℝ r (fun y ↦ eval4 (T y) (a y) (b y) (c y) (d y)) x := by
  simp only [contDiffAt_pi] at ht ha hb hc hd
  unfold eval4
  refine ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun j _ ↦
    ContDiffAt.sum fun k _ ↦ ContDiffAt.sum fun l _ ↦
      ((((ht i j k l).mul (ha i)).mul (hb j)).mul (hc k)).mul (hd l)

section
variable {T : V 4 → T4 4} {a b c d : VF}

private lemma pd_eval4 (ht : DifferentiableAt ℝ T z)
    (ha : DifferentiableAt ℝ a z) (hb : DifferentiableAt ℝ b z)
    (hc : DifferentiableAt ℝ c z) (hd : DifferentiableAt ℝ d z) (m : I) :
    pd m (fun y ↦ eval4 (T y) (a y) (b y) (c y) (d y)) z =
      eval4 (pd m T z) (a z) (b z) (c z) (d z) +
      eval4 (T z) (pd m a z) (b z) (c z) (d z) +
      eval4 (T z) (a z) (pd m b z) (c z) (d z) +
      eval4 (T z) (a z) (b z) (pd m c z) (d z) +
      eval4 (T z) (a z) (b z) (c z) (pd m d z) := by
  have da := differentiableAt_pi.mp ha
  have db := differentiableAt_pi.mp hb
  have dc := differentiableAt_pi.mp hc
  have dd := differentiableAt_pi.mp hd
  have dt := ht
  simp only [differentiableAt_pi] at dt
  simp (disch := repeat' first
      | intro _
      | apply DifferentiableAt.fun_sum
      | apply DifferentiableAt.fun_mul
      | exact da _ | exact db _ | exact dc _ | exact dd _ | exact dt _ _ _ _)
    only [eval4, pd_fun_sum, pd_fun_mul, pd_component4 ht, pd_apply ha,
      pd_apply hb, pd_apply hc, pd_apply hd]
  tensor_ring!

private lemma D_eval4 (K : V 4 → M) (ht : DifferentiableAt ℝ T z)
    (ha : DifferentiableAt ℝ a z) (hb : DifferentiableAt ℝ b z)
    (hc : DifferentiableAt ℝ c z) (hd : DifferentiableAt ℝ d z) (v : V 4) :
    D (fun y ↦ eval4 (T y) (a y) (b y) (c y) (d y)) z v =
      (∑ n, v n * eval4 (nabla4 K T z n) (a z) (b z) (c z) (d z)) +
      eval4 (T z) (cov K a z v) (b z) (c z) (d z) +
      eval4 (T z) (a z) (cov K b z v) (c z) (d z) +
      eval4 (T z) (a z) (b z) (cov K c z v) (d z) +
      eval4 (T z) (a z) (b z) (c z) (cov K d z v) := by
  simp only [D_sum, pd_eval4 ht ha hb hc hd]
  simp only [eval4, nabla4, cov, Pi.add_apply, D_sum, Finset.sum_apply,
    Pi.smul_apply, christApply]
  tensor_ring!

end

/-- Frame components of the covariant derivative of the divided Weyl. -/
def DW (m i j k l : Idx) (X : Data) (z : V 4) :=
  ex z * ∑ n, e m X z n * eval4 (nabla4 X.K (dStar X.K) z n)
    (e i X z) (e j X z) (e k X z) (e l X z)

namespace Physical

variable (h : Physical X z)
include h

lemma cdW (i j k l) : ContDiffAt ℝ 1 (W i j k l X) z :=
  cd_ex.mul (cd_eval4 h.cd_dStar (h.ce1 i) (h.ce1 j) (h.ce1 k) (h.ce1 l))

private lemma dt_diff : DifferentiableAt ℝ (dStar X.K) z :=
  h.cd_dStar.differentiableAt one_ne_zero

private lemma d_raw (m i j k l) :
    diff m (W i j k l) X z =
      e m X z 1 * W i j k l X z + DW m i j k l X z +
      (∑ p, p.sign * Γ m i p X z * W p.dual j k l X z) +
      (∑ p, p.sign * Γ m j p X z * W i p.dual k l X z) +
      (∑ p, p.sign * Γ m k p X z * W i j p.dual l X z) +
      (∑ p, p.sign * Γ m l p X z * W i j k p.dual X z) := by
  have cev := cd_eval4 h.cd_dStar (h.ce1 i) (h.ce1 j) (h.ce1 k) (h.ce1 l)
  unfold diff W
  rw [D_mul diff_ex (cev.differentiableAt one_ne_zero), D_ex,
    D_eval4 X.K h.dt_diff (h.de i) (h.de j) (h.de k) (h.de l)]
  have eq (i) : cov X.K (e i X) z (e m X z) = conn m i X z := rfl
  simp only [DW, eq, eval4, h.conn_eq]
  tensor_ring!

lemma dW (m i j k l) :
    diff m (W i j k l) X z -
      ((i.boost + j.boost + k.boost + l.boost + 1 : ℤ) : ℝ) *
        e m X z 1 * W i j k l X z =
      DW m i j k l X z +
      corr m i (W · j k l) X z +
      corr m j (W i · k l) X z +
      corr m k (W i j · l) X z +
      corr m l (W i j k) X z := by
  simp only [corr_eq, Int.cast_add, Int.cast_one, h.d_raw]
  rarith

variable [CurvatureAPI]

private lemma star_swap (i j k l) :
    dStar X.K z i j k l = dStar X.K z k l i j := by
  simp only [dStar, Pi.smul_apply]; rw [h.m2.weyl_swap]

private lemma nabla_swap (m i j k l) :
    nabla4 X.K (dStar X.K) z m i j k l = nabla4 X.K (dStar X.K) z m k l i j := by
  have dp (i j k l) :
      pd m (dStar X.K) z i j k l = pd m (dStar X.K) z k l i j := by
    rw [← pd_component4 h.dt_diff, ← pd_component4 h.dt_diff]
    exact Filter.EventuallyEq.pd_eq (h.near.mono fun _ hx ↦ hx.star_swap i j k l)
  simp only [nabla4]
  tensor_ring! [h.star_swap, dp]

lemma DW_skew (m i j k l) :
    DW m i j k l X z = -DW m j i k l X z := by
  have sk := nabla4_skew_left X.K h.dt_diff (by
    filter_upwards [h.near] with _ hx i j k l
    simp only [dStar, Pi.smul_apply]
    rw [hx.m2.weyl_skew_left, smul_neg])
  simp only [DW, eval4]
  tensor_ring! [sk]

variable [BianchiAPI]

lemma DW_div (j k l) :
    ∑ i, i.sign * DW i.dual i j k l X z = 0 := by
  have inv (p q) := (h.inv_eq p q).symm
  have dv := h.einstein.div_divided h.yn (R := dStar X.K) .rfl
  simp only [DW, eval4]
  tensor_ring! [inv, dv]

private lemma closed_coord (m i j k l) :
    nabla4 X.K (dStar X.K) z m i j k l =
      -nabla4 X.K (dStar X.K) z i j m k l - nabla4 X.K (dStar X.K) z j m i k l := by
  rw [h.nabla_swap, h.nabla_swap i, h.nabla_swap j]
  rarith [h.einstein.closed_divided h.yn (R := dStar X.K) .rfl k l m i j]

lemma DW_closed (m i j k l) :
    DW m i j k l X z + DW i j m k l X z + DW j m i k l X z = 0 := by
  simp only [DW, eval4]
  conv_lhs =>
    enter [1, 1, 2, 2, _, 2, 2, _, 2, _, 2, _, 2, _]
    rw [h.closed_coord]
  tensor_ring!

end Physical

/-! ### Maxwell pairs

One block is indexed by bivectors `P∧a` (`ray`) paired with `P∧Q`
(`rho`) and with the screen area (`phi`). Here `P = L`, `Q = N` in
the block with flag true, opposite in the other. Thus rho and phi are
duplicated as system variables. Per angular direction each row has a
single angular neighbor within its block.

For example in the first block the equation for ray uses its N derivative,
and the equations for rho and phi use their L derivatives.
-/

def dir (incoming : Bool) : Idx := if incoming then .N else .L

inductive Row
  | ray (c : Bool) (i : Fin 2)
  | rho (c : Bool)
  | phi (c : Bool)
  deriving DecidableEq, Fintype

namespace Row

def fst : Row → Idx
  | .ray c _ | .rho c => dir (!c)
  | .phi _ => .S 0

def snd : Row → Idx
  | .ray _ i => .S i
  | .rho c => dir c
  | .phi _ => .S 1

def incoming : Row → Bool
  | .ray c _ => c
  | .rho c | .phi c => !c

def boost (r : Row) := r.fst.boost + r.snd.boost

def weight : Row → ℝ
  | .ray .. => 2
  | .rho _ | .phi _ => 1

def next (a : Fin 2) : Row → Row
  | .ray c i => if i = a then .rho c else .phi c
  | .rho c => .ray c a
  | .phi c => .ray c (if a = 0 then 1 else 0)

def coeff (a : Fin 2) : Row → ℝ
  | .ray _ i => if i = a ∨ a = 0 then 1 / 2 else -(1 / 2)
  | .rho _ => 1
  | .phi _ => if a = 0 then 1 else -1

lemma weight_pos (r : Row) : 0 < r.weight := by cases r <;> norm_num [weight]

lemma sym (a : Fin 2) (r : Row) :
    r.weight * coeff a r = (next a r).weight * coeff a (next a r) := by
  cases r with
  | ray _ i => fin_cases a <;> fin_cases i <;> norm_num [next, weight, coeff]
  | _ => fin_cases a <;> norm_num [next, weight, coeff]

lemma next_next (a : Fin 2) (r : Row) : next a (next a r) = r := by
  revert r a; decide

lemma next_incoming (a : Fin 2) (r : Row) : (next a r).incoming = !r.incoming := by
  revert r a; decide

lemma next_boost (a : Fin 2) (r : Row) :
    (next a r).boost = r.boost + (dir r.incoming).boost := by
  revert r a; decide

lemma boost_range (r : Row) :
    (if r.incoming then 0 else -1) ≤ r.boost ∧
    r.boost ≤ (if r.incoming then 1 else 0) := by
  revert r; decide

end Row

private lemma pair_eq (U : Idx → Idx → Idx → ℝ)
    (sk : ∀ m i j, U m i j = -U m j i)
    (cl : ∀ m i j, U m i j + U i j m + U j m i = 0)
    (dv : ∀ j, ∑ i : Idx, i.sign * U i.dual i j = 0)
    (r : Row) :
    U (dir r.incoming) r.fst r.snd =
      ∑ a : Fin 2, r.coeff a * U (.S a) (r.next a).fst (r.next a).snd := by
  have dg (m i) : U m i i = 0 := by rarith [sk m i i]
  simp only [Idx.sum, Idx.sign, Idx.dual, Fin.sum_univ_two] at dv
  have dv' (c : Bool) (j) :
      U (dir c) (dir (!c)) j + U (dir (!c)) (dir c) j =
        U (.S 0) (.S 0) j + U (.S 1) (.S 1) j := by
    cases c <;> simp only [Bool.not_false, Bool.not_true, dir, ↓reduceIte,
      Bool.false_eq_true] <;> rarith [dv j]
  cases r with
  | phi c =>
    simp [Row.incoming, Row.fst, Row.snd, Row.coeff, Row.next, Fin.sum_univ_two]
    rarith [cl (dir (!c)) (.S 0) (.S 1), sk (.S 0) (.S 1) (dir (!c))]
  | rho c =>
    simp [Row.incoming, Row.fst, Row.snd, Row.coeff, Row.next, Fin.sum_univ_two]
    rarith [dv' c (dir (!c)), dg (dir c) (dir (!c)),
      sk (dir (!c)) (dir c) (dir (!c)),
      sk (.S 0) (.S 0) (dir (!c)), sk (.S 1) (.S 1) (dir (!c))]
  | ray c i =>
    have hu (j) :
        2 * U (dir c) (dir (!c)) j =
          U j (dir (!c)) (dir c) + U (.S 0) (.S 0) j + U (.S 1) (.S 1) j := by
      rarith [cl (dir c) (dir (!c)) j, dv' c j, sk (dir (!c)) j (dir c), sk j (dir c) (dir (!c))]
    fin_cases i <;> simp [Row.incoming, Row.fst, Row.snd, Row.coeff, Row.next, Fin.sum_univ_two]
    · rarith [hu (.S 0), dg (.S 0) (.S 0), sk (.S 1) (.S 1) (.S 0)]
    · rarith [hu (.S 1), dg (.S 1) (.S 1)]

lemma Physical.maxwell [CurvatureAPI] [BianchiAPI] (h : Physical X z)
    (r : Row) (k l) :
    DW (dir r.incoming) r.fst r.snd k l X z =
      ∑ a : Fin 2, r.coeff a * DW (.S a) (r.next a).fst (r.next a).snd k l X z :=
  pair_eq (fun m i j ↦ DW m i j k l X z)
    (fun m i j ↦ h.DW_skew m i j k l) (fun m i j ↦ h.DW_closed m i j k l)
    (fun j ↦ h.DW_div j k l) r

lemma Idx.boost_range (i : Idx) : -1 ≤ i.boost ∧ i.boost ≤ 1 := by revert i; decide

lemma pair_range {i j : Idx} (h : i ≠ j) :
    -1 ≤ i.boost + j.boost ∧ i.boost + j.boost ≤ 1 := by revert i j; decide

def boost4 (i j k l : Idx) : ℤ := i.boost + j.boost + k.boost + l.boost

lemma boost4_range {i j k l : Idx} (h : i ≠ j) (h' : k ≠ l) :
    -2 ≤ boost4 i j k l ∧ boost4 i j k l ≤ 2 := by
  have := pair_range h; have := pair_range h'
  unfold boost4
  omega

private lemma pair_rep {i j : Idx} {c : Bool} (h : i ≠ j)
    (hc : if c then 0 ≤ i.boost + j.boost else i.boost + j.boost ≤ 0) :
    ∃ r : Row, r.incoming = c ∧ r.boost = i.boost + j.boost ∧
      ((r.fst = i ∧ r.snd = j) ∨ (r.fst = j ∧ r.snd = i)) := by
  revert i j c; decide

section
variable [CurvatureAPI]

private lemma rep' {i j k l : Idx} {c : Bool} (h : i ≠ j) (h' : k ≠ l)
    (hc : if c then 0 ≤ i.boost + j.boost else i.boost + j.boost ≤ 0) :
    ∃ (r t : Row) (s : ℝ), r.incoming = c ∧ r.boost + t.boost = boost4 i j k l ∧
      ∀ X z, Physical X z → W i j k l X z = s * W r.fst r.snd t.fst t.snd X z := by
  obtain ⟨r, hr, hr', hrp⟩ := pair_rep h hc
  obtain ⟨t, -, ht', htp⟩ := pair_rep (c := decide (0 ≤ k.boost + l.boost)) h'
    (by simp only [decide_eq_true_eq]; split <;> omega)
  have b : r.boost + t.boost = boost4 i j k l := by unfold boost4; omega
  rcases hrp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases htp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨r, t, 1, hr, b, fun _ _ _ ↦ by rw [one_mul]⟩
  · exact ⟨r, t, -1, hr, b, fun _ _ hv ↦ by rw [hv.W_right, neg_one_mul]⟩
  · exact ⟨r, t, -1, hr, b, fun _ _ hv ↦ by rw [hv.W_left, neg_one_mul]⟩
  · exact ⟨r, t, 1, hr, b, fun _ _ hv ↦ by rw [hv.W_left, hv.W_right, neg_neg, one_mul]⟩

lemma rep {i j k l : Idx} {c : Bool} (h : i ≠ j) (h' : k ≠ l)
    (hc : if c then -1 ≤ boost4 i j k l else boost4 i j k l ≤ 1) :
    ∃ (r t : Row) (s : ℝ), r.incoming = c ∧ r.boost + t.boost = boost4 i j k l ∧
      ∀ X z, Physical X z → W i j k l X z = s * W r.fst r.snd t.fst t.snd X z := by
  by_cases hm : if c then 0 ≤ i.boost + j.boost else i.boost + j.boost ≤ 0
  · exact rep' h h' hm
  unfold boost4 at hc
  obtain ⟨r, t, s, h1, h2, h3⟩ := rep' (c := c) h' h (by split_ifs at hc hm ⊢ <;> omega)
  refine ⟨r, t, s, h1, ?_, fun X z hv ↦ (hv.W_swap ..).trans (h3 X z hv)⟩
  unfold boost4 at h2 ⊢
  omega

end

/-! ### System slots and powers

Weights in the two systems. In the Weyl arrays the index is boost
(`2` down to `-2`); extreme boosts are available only on one side.
The Schouten array goes from `2` down to `0`, since negative boost
vanishes.

```
                       d=false         d=true
Weyl incoming       41 25 12 9 -    25 12  9 9 -
Weyl outgoing        - 33 17 4 1     - 17  4 1 1
Schouten            25  9  2         9  6  2
chi                    10               0
```

All other slots have zero power. The shift and the N rotation
are marked as vanishing to additional order 16 on the reference
solution.

To symmetrize after scaling we include a factor of exp(F / 2) on
outgoing Weyl slots.
-/

/-- The connection slots use i = N or screen, j = L or screen,
and k screen. -/
inductive Slot
  | weyl (r t : Row)
  | sch (i j : Idx)
  | gamma (i j : Option (Fin 2)) (a : Fin 2)
  | frame (a b : Fin 2)
  | co (a b : Fin 2)
  | shift (a : Fin 2)
  | lapse
  deriving DecidableEq, Fintype

def fstIdx : Option A → Idx
  | none => .N
  | some a => .S a

def sndIdx : Option A → Idx
  | none => .L
  | some a => .S a

def qIn (d : Bool) (v : ℤ) : ℕ :=
  if v = 2 then (if d then 25 else 41)
  else if v = 1 then (if d then 12 else 25)
  else if v = 0 then (if d then 9 else 12) else 9

def qW (d inc : Bool) (v : ℤ) : ℕ :=
  if inc then qIn d v else qIn d (v + 1) - 8

def tierW (v : ℤ) : ℕ := if v = 2 ∨ v = -2 then 1 else 0

def qS (d : Bool) (v : ℤ) : ℕ :=
  if v = 2 then (if d then 9 else 25)
  else if v = 1 then (if d then 6 else 9) else 2

def tierS (v : ℤ) : ℕ :=
  if v = 2 then 1 else if v = 1 then 0 else 2

def qG (d : Bool) (v : ℤ) : ℕ := if d = false ∧ v = 1 then 10 else 0
def tierG (d : Bool) (v : ℤ) : ℕ := if d = false ∧ v = 1 then 2 else 0

namespace Slot

def raw : Slot → Field
  | .weyl r t => W r.fst r.snd t.fst t.snd
  | .sch i j => S i j
  | .gamma i j a => Γ (fstIdx i) (sndIdx j) (.S a)
  | .frame a c => E a c
  | .co a c => H a c
  | .shift a => b a
  | .lapse => F

def incoming : Slot → Bool
  | .weyl r _ => r.incoming
  | .sch .. => true
  | _ => false

def outWave : Slot → Bool
  | .weyl r _ => !r.incoming
  | _ => false

def factor (i : Slot) (t : ℝ) : ℝ := if i.outWave then Real.exp (t / 2) else 1

def q (d : Bool) : Slot → ℕ
  | .weyl r t => qW d r.incoming (r.boost + t.boost)
  | .sch i j => qS d (i.boost + j.boost)
  | .gamma i j _ => qG d ((fstIdx i).boost + (sndIdx j).boost)
  | _ => 0

def tier (d : Bool) : Slot → ℕ
  | .weyl r t => tierW (r.boost + t.boost)
  | .sch i j => tierS (i.boost + j.boost)
  | .gamma i j _ => tierG d ((fstIdx i).boost + (sndIdx j).boost)
  | _ => 0

def extra : Slot → Bool
  | .shift _ | .gamma none (some _) _ => true
  | _ => false

def refPow (d : Bool) (i : Slot) : ℕ :=
  q d i + if i.extra then 16 else 0

def p : Slot → ℤ
  | .weyl r t => if r.incoming then r.boost + t.boost + 1 else 0
  | .sch i j => i.boost + j.boost
  | _ => 0

def damp (d : Bool) (i : Slot) : ℝ := q d i / (8 : ℝ) - 2 * p i

def weight : Slot → ℝ
  | .weyl r _ => r.weight
  | _ => 1

def next (a : A) : Slot → Slot
  | .weyl r t => .weyl (r.next a) t
  | i => i

def coeff (a : A) : Slot → ℝ
  | .weyl r _ => r.coeff a
  | _ => 0

/-- Target power for grading the raw RHS. -/
def target (d : Bool) (i : Slot) : ℕ := i.q d + if i.incoming then 0 else 16

lemma q_le_refPow (d : Bool) (i : Slot) : q d i ≤ refPow d i := Nat.le_add_right ..

def eighths (d : Bool) (i : Slot) : ℤ :=
  q d i - 16 * i.p + if i.incoming then (if d then 24 else 8) else 0

def wave : Slot → Bool
  | .weyl .. => true
  | _ => false

lemma numbers (d : Bool) (i : Slot) :
    i.tier d ≤ 2 ∧ i.tier d ≤ i.q d ∧
    (i.incoming = true → 2 ≤ i.q d) ∧
    i.tier d ≤ i.eighths d ∧
    (i.tier d = 2 → 2 < i.eighths d) ∧
    ((i.incoming = true ∨ i.wave = true) → 0 < i.eighths d) := by
  cases i <;> decide +revert

lemma tier_le_q (d : Bool) (i : Slot) : i.tier d ≤ i.q d := (i.numbers d).2.1

lemma coeff_wave (a : A) (i : Slot) (h : i.coeff a ≠ 0) : i.wave = true := by
  cases i <;> simp [coeff, wave] at *

private lemma qW_gap (d c : Bool) (r t : ℤ) :
    qW d c (r + t) + (if c then 0 else 16) =
      qW d (!c) (r + (dir c).boost + t) + 8 := by
  have h (v) : 8 ≤ qIn d v := by unfold qIn; split_ifs <;> decide
  unfold qW
  cases c <;> simp only [dir, Bool.not_false, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, Idx.boost]
  · rw [show r + 1 + t = r + t + 1 by omega]
    have := h (r + t + 1); omega
  · rw [show r + -1 + t + 1 = r + t by omega]
    have := h (r + t); omega

lemma target_next (a : A) (i : Slot) (d : Bool) (h : i.wave = true) :
    i.target d = (i.next a).q d + 8 := by
  cases i <;> simp only [wave, Bool.false_eq_true] at h
  simp only [target, q, next, incoming, Row.next_incoming, Row.next_boost]
  exact qW_gap ..

lemma next_prop (a : A) (i : Slot) (h : i.wave = true) :
    i.outWave = (!i.incoming) ∧ (i.next a).outWave = i.incoming := by
  cases i <;> simp_all [wave, outWave, incoming, next, Row.next_incoming]

lemma next_next (a : A) (i : Slot) : next a (i.next a) = i := by
  cases i <;> simp [next, Row.next_next]

lemma sym (a : A) (i : Slot) :
    i.weight * i.coeff a = (i.next a).weight * (i.next a).coeff a := by
  cases i with
  | weyl r t => exact r.sym a
  | _ => rfl

lemma weight_pos (i : Slot) : 0 < i.weight := by
  cases i with
  | weyl r t => exact r.weight_pos
  | _ => exact one_pos

lemma p_zero (i : Slot) (h : i.incoming = false) : i.p = 0 := by
  cases i <;> simp_all [incoming, p]

lemma out_false (i : Slot) (h : i.incoming = true) : i.outWave = false := by
  cases i <;> simp_all [incoming, outWave]

lemma cd_factor (i : Slot) : ContDiff ℝ ∞ i.factor := by
  unfold factor
  split_ifs
  · exact (contDiff_id.div_const _).exp
  · exact contDiff_const

lemma factor_mul (i : Slot) (t : ℝ) : i.factor (-t) * i.factor t = 1 := by
  unfold factor
  split_ifs
  · rw [neg_div, Real.exp_neg, inv_mul_cancel₀ (Real.exp_ne_zero _)]
  · exact one_mul _

end Slot

abbrev State := Slot → ℝ

def state (d : Bool) (X : Data) (z : V 4) : State := fun i ↦
  η (z 0) ^ i.q d * i.factor (F X z) * i.raw X z

def packing (d : Bool) : Packing Slot := fun K E ↦ state d ⟨K, E⟩

lemma state_F (d : Bool) : state d X z .lapse = F X z := by
  change η _ ^ 0 * 1 * F X z = _
  rw [pow_zero, one_mul, one_mul]
lemma state_E (d : Bool) (a c) : state d X z (.frame a c) = E a c X z := by
  change η _ ^ 0 * 1 * E _ _ _ _ = _
  rw [pow_zero, one_mul, one_mul]
lemma state_b (d : Bool) (a) : state d X z (.shift a) = b a X z := by
  change η _ ^ 0 * 1 * b _ _ _ = _
  rw [pow_zero, one_mul, one_mul]

private lemma raw_congr {Y : Data} (hk : X.K =ᶠ[𝓝 z] Y.K) (he : X.E =ᶠ[𝓝 z] Y.E)
    (i : Slot) : i.raw X z = i.raw Y z := by
  have fe (j) : e j X =ᶠ[𝓝 z] e j Y := by
    filter_upwards [hk, he] with _ hx hx'
    rw [e, hx, hx', ← e]
  have cg (p q) : conn p q X z = conn p q Y z := by
    simp only [conn, cov, D_congr (fe q),
      (fe p).eq_of_nhds, (fe q).eq_of_nhds]
    unfold christApply; rw [christ_congr hk]
  have eg (j) := (fe j).eq_of_nhds
  cases i <;> simp only [Slot.raw, Γ, S, E, H, b, F, W, dStar, cg, eg,
    hk.eq_of_nhds, he.eq_of_nhds, weyl_congr hk, schouten_congr hk]

lemma state_congr (d : Bool) {Y : Data} (hk : X.K =ᶠ[𝓝 z] Y.K) (he : X.E =ᶠ[𝓝 z] Y.E) :
    state d X z = state d Y z := by
  funext i
  rw [state, state, raw_congr hk he, F, hk.eq_of_nhds]; rfl

namespace Physical

variable (h : Physical X z)
include h

lemma cd_raw (i : Slot) : ContDiffAt ℝ 1 (i.raw X) z := by
  cases i with
  | weyl r t => exact h.cdW _ _ _ _
  | sch i j => exact h.cdS i j
  | gamma => exact h.cd_Γ _ _ _
  | frame => exact (h.cd_E _ _).of_le (by decide)
  | co => exact (h.cdH _ _).of_le (by decide)
  | shift => exact (h.cdb _).of_le (by decide)
  | lapse => exact h.cdF.of_le (by decide)

lemma cd_factor (i : Slot) : ContDiffAt ℝ 1 (fun x ↦ i.factor (F X x)) z :=
  (i.cd_factor.of_le (by decide)).contDiffAt.comp z (h.cdF.of_le (by decide))

lemma cd_eta : ContDiffAt ℝ 1 (fun x ↦ η (x 0)) z :=
  show ContDiffAt ℝ 1 (η ∘ fun x ↦ x 0) z from
  (contDiffAt_η h.pos).comp z (cd_proj 0)

lemma cd_state (d : Bool) : ContDiffAt ℝ 1 (state d X) z :=
  contDiffAt_pi.mpr fun i ↦ ((h.cd_eta.pow (i.q d)).mul (h.cd_factor i)).mul (h.cd_raw i)

end Physical

/-! ### Regularity at initialization

We exhibit expressions on regular geometric jets yielding the state,
apart from reference powers and a single division by Y.
-/

namespace Seed

def y (s : Inputs) := s.1
def m (s : Inputs) := s.2.1
def frame (s : Inputs) := s.2.2.1
def connection (s : Inputs) := s.2.2.2.1
def derivFrame (s : Inputs) := s.2.2.2.2.1
def curv (s : Inputs) := s.2.2.2.2.2.1
def sch (s : Inputs) := s.2.2.2.2.2.2

def lapse (s : Inputs) := Real.log (f (m s))

def vec (i) (s : Inputs) := basis (y s) (m s) (frame s) i

def ch (i j : Idx) (s : Inputs) : V 4 :=
  fun k ↦ ∑ p, ∑ q, connection s k p q * vec i s p * vec j s q

def der (i : Idx) (j : Option A) (s : Inputs) : V 4 :=
  match j with
  | none => 0
  | some a => up ((∑ p, vec i s p • derivFrame s p) a)

def value : Slot → Inputs → ℝ
  | .weyl r t, s =>
    eval4 (curv s) (vec r.fst s) (vec r.snd s) (vec t.fst s) (vec t.snd s)
  | .sch i j, s => bil (sch s) (vec i s) (vec j s)
  | .gamma i j a, s =>
    bil (m s) (der (fstIdx i) j s + ch (fstIdx i) (sndIdx j) s) (vec (.S a) s)
  | .frame a c, s => frame s a c
  | .co a c, s => coframe (m s) (frame s) a c
  | .shift a, s => bsh (m s) a
  | .lapse, s => lapse s

def num (i : Slot) (s : Inputs) : ℝ :=
  i.factor (lapse s) * (if i.wave ∨ i.extra then 1 else y s) * value i s

def jet (X : Data) (z : V 4) := inputJet X.K X.E z

lemma value_reg (he : DifferentiableAt ℝ X.E z) (i : Slot) (hi : i.wave = false) :
    value i (jet X z) = i.raw X z := by
  have d (k : Idx) (j : Option A) :
      der k j (jet X z) = D (e (sndIdx j) X) z (e k X z) := by
    cases j with
    | none =>
      rw [sndIdx, e_L, D_const]; rfl
    | some a =>
      rw [sndIdx, Physical.D_screen he, D_sum]
      rfl
  cases i with
  | weyl => simp [Slot.wave] at hi
  | gamma => rw [value, d]; rfl
  | _ => rfl

lemma value_wave (h : Physical X z) (i : Slot) (hi : i.wave = true) :
    value i (jet X z) = z 0 * i.raw X z := by
  cases i <;> simp only [Slot.wave, Bool.false_eq_true] at hi
  rw [Slot.raw, h.W_mul]; rfl

lemma num_eq (h : Physical X z) (i : Slot) (d : Bool) :
    state d X z i = η (z 0) ^ i.refPow d * num i (jet X z) / z 0 := by
  rw [eq_div_iff h.pos.ne', state, Slot.refPow, pow_add, num,
    show lapse (jet X z) = F X z from rfl, show y (jet X z) = z 0 from rfl]
  cases hi : i.wave with
  | true =>
    have no : i.extra = false := by cases i <;> simp [Slot.wave] at hi; rfl
    rw [value_wave h i hi, no]
    simp only [Bool.false_eq_true, ↓reduceIte, pow_zero, true_or]
    rarith
  | false =>
    rw [value_reg h.dE i hi]
    simp only [Bool.false_eq_true, false_or]
    split
    · rw [η_pow h.pos]; rarith
    · rw [pow_zero]; rarith

lemma num_zero (h : RegularBoundary X.K X.E z) (i : Slot) :
    num i (jet X z) = 0 := by
  have hw (r t) : value (.weyl r t) (jet X z) = 0 := by
    rw [value, show curv (jet X z) = 0 from h.weyl]
    simp only [eval4, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
  rw [num]
  cases hi : i.wave with
  | true =>
    cases i <;> simp only [Slot.wave, Bool.false_eq_true] at hi
    rw [hw, mul_zero]
  | false =>
    simp only [Bool.false_eq_true, false_or]
    split
    · rename_i hx
      rw [value_reg (h.frame_cd.differentiableAt (by decide)) i hi]
      have hr : i.raw X z = 0 := by
        cases i with
        | shift a => exact congrFun (h.shape.self_of_nhds h.boundary).2 a
        | gamma j k a =>
          cases j <;> cases k <;> simp [Slot.extra] at hx
          exact Γ_boundary h _ _
        | _ => simp [Slot.extra] at hx
      rw [hr, mul_zero]
    · rw [show y (jet X z) = 0 from h.boundary, mul_zero, zero_mul]

lemma cd_value (i : Slot) (s : Inputs) (hd : (σ (m s)).det ≠ 0)
    (hp : 0 < f (m s)) : ContDiffAt ℝ ∞ (value i) s := by
  have h := contDiffAt_id (𝕜 := ℝ) (n := ∞) (x := s)
  have hy : ContDiffAt ℝ ∞ y s := h.fst
  have hm : ContDiffAt ℝ ∞ m s := h.snd.fst
  have he : ContDiffAt ℝ ∞ frame s := h.snd.snd.fst
  have hl : ContDiffAt ℝ ∞ lapse s := (cd_f hm).log hp.ne'
  have hv (j) : ContDiffAt ℝ ∞ (vec j) s := cd_basis hy hm he hd hp.ne' j
  have ha (j k) := contDiffAt_pi.mp (hv j) k
  have h2 := h.snd.snd.snd
  have hc (j k) : ContDiffAt ℝ ∞ (ch j k) s := by
    have c : ContDiffAt ℝ ∞ connection s := h2.fst
    simp only [contDiffAt_pi] at c
    exact contDiffAt_pi.mpr fun l ↦ ContDiffAt.sum fun p _ ↦ ContDiffAt.sum fun q _ ↦
      ((c l p q).mul (ha j p)).mul (ha k q)
  have hd' (j k) : ContDiffAt ℝ ∞ (der j k) s := by
    have d : ContDiffAt ℝ ∞ derivFrame s := h2.snd.fst
    have de : ContDiffAt ℝ ∞ (fun x ↦ ∑ p, vec j x p • derivFrame x p) s :=
      ContDiffAt.sum fun p _ ↦ (ha j p).smul (contDiffAt_pi.mp d p)
    cases k with
    | none => exact contDiffAt_const
    | some a =>
      exact contDiffAt_const.tx (contDiffAt_const.tx
        (contDiffAt_pi.mpr fun c ↦ de.matrix_elem a c))
  have h3 := h2.snd.snd
  cases i with
  | weyl r t =>
    have hW : ContDiffAt ℝ ∞ curv s := h3.fst
    exact cd_eval4 hW (hv r.fst) (hv r.snd) (hv t.fst) (hv t.snd)
  | sch j k =>
    have hS : ContDiffAt ℝ ∞ sch s := h3.snd
    exact cd_bil hS (hv j) (hv k)
  | gamma j k a =>
    exact cd_bil hm ((hd' (fstIdx j) k).add (hc (fstIdx j) (sndIdx k))) (hv (.S a))
  | frame a c => exact he.matrix_elem a c
  | co a c => exact (cd_H hm he).matrix_elem a c
  | shift a => exact contDiffAt_pi.mp (cd_b hm hd) a
  | lapse => exact hl

lemma cd_num (i : Slot) (s : Inputs) (hd : (σ (m s)).det ≠ 0)
    (hp : 0 < f (m s)) : ContDiffAt ℝ ∞ (num i) s := by
  have hm : ContDiffAt ℝ ∞ m s := contDiffAt_id.snd.fst
  have hl : ContDiffAt ℝ ∞ lapse s := (cd_f hm).log hp.ne'
  refine ContDiffAt.mul (ContDiffAt.mul (i.cd_factor.contDiffAt.comp s hl) ?_) (cd_value i s hd hp)
  by_cases hi : i.wave ∨ i.extra
  · simp only [hi, ↓reduceIte]
    exact contDiffAt_const
  · simp only [hi, ↓reduceIte]
    exact contDiffAt_id.fst

lemma regular_input (d : Bool) {P : Profile Slot} (hr : P.r = Slot.refPow d) :
    P.RegularInput (packing d) := by
  intro i
  refine ⟨num i, cd_num i, fun K E z hp h ↦ ?_,
    fun K E _ h ↦ num_zero (X := ⟨K, E⟩) h i⟩
  rw [hr]
  exact num_eq (X := ⟨K, E⟩) (Physical.mk' hp h) i d

end Seed

/-! ### Rescaling the principal part

Here we settle everything to do with the principal part and reduce the
remaining PDE identity to showing that a certain expression `error`,
scaled by a target power of η, has the right factorization.
-/

def twist (m : Idx) (i : Slot) (X : Data) (z : V 4) : ℝ :=
  diff m i.raw X z - i.p * e m X z 1 * i.raw X z +
    (if i.outWave then diff m F X z / 2 else 0) * i.raw X z

def error (i : Slot) (X : Data) (z : V 4) : ℝ :=
  twist (dir i.incoming) i X z - ∑ a, i.coeff a * twist (.S a) (i.next a) X z

def pref (i : Slot) (t : ℝ) : ℝ :=
  2 * (if i.incoming then Real.exp t else 1) * i.factor t

def angular (b : A) (s : State) (i j : Slot) : ℝ :=
  ∑ a, if j = i.next a then
    2 * Real.exp (s .lapse / 2) * i.coeff a * s (.frame a b) else 0

abbrev Input := ℝ × State

def profile (d : Bool) (source : Input → State) : Profile Slot where
  incoming := Slot.incoming
  tier := Slot.tier d
  r := Slot.refPow d
  damp := Slot.damp d
  weight := Slot.weight
  bIx := Slot.shift
  EIx := Slot.frame
  FIx := .lapse
  A := angular
  src := fun y s ↦ source (y, s)

lemma D_eta_pow (hz : 0 < z 0) (q : ℕ) (v : V 4) :
    D (fun x ↦ η (x 0) ^ q) z v = q / 16 * (z 0)⁻¹ * v 0 * η (z 0) ^ q := by
  have eq (y) : η y ^ q = Real.exp ((q / 16) * Real.log y) := by
    rw [η, Y2s, ← Real.exp_nat_mul]
    congr 1; rarith
  simp only [eq]
  have d := ((diff_proj 0 (z := z)).hasFDerivAt.log hz.ne').const_mul ((q : ℝ) / 16)
  rw [D, d.exp.fderiv]
  change Real.exp _ * ((q / 16) * ((z 0)⁻¹ * D _ z v)) = _
  rw [D_proj]
  rarith

lemma cd_pref (i : Slot) : ContDiff ℝ ∞ (pref i) := by
  unfold pref
  refine (contDiff_const.mul ?_).mul i.cd_factor
  split_ifs
  · exact contDiff_id.exp
  · exact contDiff_const

namespace Physical
variable (h : Physical X z)
include h

private lemma D_factor (i : Slot) (m : Idx) :
    D (fun x ↦ i.factor (F X x)) z (e m X z) =
      i.factor (F X z) * (if i.outWave then diff m F X z / 2 else 0) := by
  unfold Slot.factor
  split_ifs
  · have d := ((h.cdF.differentiableAt (by decide)).hasFDerivAt.const_mul (2 : ℝ)⁻¹).exp
    simp only [div_eq_inv_mul]
    rw [D, d.fderiv]
    rfl
  · rw [D_const, mul_zero]

variable (d : Bool)

private lemma D_state (m : Idx) (i : Slot) :
    D (state d X) z (e m X z) i =
      ((i.q d : ℝ) / 16 * (z 0)⁻¹ * e m X z 0 + i.p * e m X z 1) * state d X z i +
      η (z 0) ^ i.q d * i.factor (F X z) * twist m i X z := by
  rw [← D_app ((h.cd_state d).differentiableAt one_ne_zero)]
  have d1 := (h.cd_eta.pow (i.q d)).differentiableAt one_ne_zero
  have d2 := (h.cd_factor i).differentiableAt one_ne_zero
  have d12 : DifferentiableAt ℝ (fun x ↦ η (x 0) ^ i.q d * i.factor (F X x)) z := d1.mul d2
  unfold state
  rw [D_mul d12 ((h.cd_raw i).differentiableAt one_ne_zero), D_mul d1 d2,
    D_eta_pow h.pos, h.D_factor, twist]
  unfold diff
  rarith

private lemma incoming (i : Slot) (hi : i.incoming = true) :
    2 * D (state d X) z (T X.K z) i =
      -(i.damp d) * state d X z i +
      pref i (F X z) * η (z 0) ^ i.target d * twist .N i X z := by
  have ht :
      D (state d X) z (T X.K z) i = f (X.K z) * D (state d X) z (e .N X z) i := by
    rw [h.t_eq, D, map_smul]; rfl
  rw [ht, h.D_state, e_N, N0, N1]
  simp only [Slot.damp, Slot.target, pref, hi, ↓reduceIte, add_zero, h.expF]
  tensor_ring! [mul_inv_cancel₀ h.fp.ne', mul_inv_cancel₀ h.pos.ne']

private lemma outgoing (i : Slot) (hi : i.incoming = false) :
    2 * z 0 * D (state d X) z L i =
      -(i.damp d) * state d X z i +
      pref i (F X z) * η (z 0) ^ i.target d * twist .L i X z := by
  rw [show L = e .L X z from rfl, h.D_state]
  simp only [Slot.damp, Slot.target, pref, hi, Bool.false_eq_true, ↓reduceIte,
    e_L, L0, L1, pow_add, η_pow h.pos, i.p_zero hi, Int.cast_zero]
  tensor_ring! [mul_inv_cancel₀ h.pos.ne']

omit h in
private lemma D_expand (s : V 4 → State) (v : V 4) (i) :
    D s z v i = v 0 * pd 0 s z i +
      (v 1 * pd 1 s z i + ∑ a : Fin 2, v a.succ.succ * pd a.succ.succ s z i) := by
  rw [D_sum, Finset.sum_apply, Fin.sum_univ_succ, Fin.sum_univ_succ]
  rfl

private lemma transport_scaled (i : Slot) :
    (-2 * z 0) * pd 0 (state d X) z i +
      (if i.incoming then
        2 * (pd 1 (state d X) z i +
          ∑ a, state d X z (.shift a) * pd a.succ.succ (state d X) z i) else 0) =
      -(i.damp d) * state d X z i +
      pref i (F X z) * η (z 0) ^ i.target d * twist (dir i.incoming) i X z := by
  cases hi : i.incoming with
  | false =>
    rw [ite_eq_right (by decide), add_zero, show dir false = .L from rfl,
      ← h.outgoing d i hi, D_L, Pi.neg_apply]
    rarith
  | true =>
    rw [ite_eq_left rfl, show dir true = .N from rfl, ← h.incoming d i hi,
      D_expand, T, nvec_zero, nvec_one]
    simp only [nvec, tx_succ, state_b, b]
    rarith

private lemma D_ang (a : A) (i : Slot) :
    (∑ b, E a b X z * pd b.succ.succ (state d X) z i) =
      η (z 0) ^ i.q d * i.factor (F X z) * twist (.S a) i X z := by
  simpa only [E, D_expand, e_S, zero_mul, zero_add, mul_zero, up, tx_one, tx_zero, tx_succ]
    using h.D_state d (.S a) i

omit h in
private lemma sum_ang (s : State) (ds : A → State) (i : Slot) :
    (∑ b, ∑ j, angular b s i j * ds b j) =
    (∑ a, 2 * Real.exp (s .lapse / 2) * i.coeff a * (∑ b, s (.frame a b) * ds b (i.next a))) := by
  simp only [angular, Finset.sum_mul, ite_mul, zero_mul]
  conv_lhs =>
    enter [2, b]
    rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  tensor_ring!

omit h in
private lemma pref_next (i : Slot) (hi : i.wave = true) (t a) :
    pref i t = 2 * Real.exp (t / 2) * (i.next a).factor t := by
  obtain ⟨hi₁, hi₂⟩ := i.next_prop a hi
  have he : Real.exp (t / 2) * Real.exp (t / 2) = Real.exp t := by
    rw [← Real.exp_add, add_halves]
  simp only [pref, Slot.factor, hi₁, hi₂]
  cases i.incoming <;> simp [mul_assoc, he]

private lemma ang_scaled (i : Slot) :
    η (z 0) ^ 8 * (∑ b, ∑ j, angular b (state d X z) i j *
      pd b.succ.succ (state d X) z j) =
    pref i (F X z) * η (z 0) ^ i.target d *
      ∑ a, i.coeff a * twist (.S a) (i.next a) X z := by
  rw [sum_ang (ds := fun b ↦ pd b.succ.succ (state d X) z), Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [state_E, state_F, h.D_ang]
  by_cases ha : i.coeff a = 0
  · rw [ha]; rarith
  have hw := i.coeff_wave a ha
  rw [i.target_next a d hw, pref_next i hw _ a, pow_add]
  rarith

end Physical

def SourceOk (d : Bool) (source : Input → State) : Prop :=
  ∀ (X : Data) (z : V 4), Physical X z → ∀ i : Slot,
    source (η (z 0), state d X z) i =
      -(i.damp d) * state d X z i +
      pref i (F X z) * η (z 0) ^ i.target d * error i X z

set_option backward.isDefEq.respectTransparency.types false in
theorem system_at {d : Bool} {source : Input → State} (hs : SourceOk d source)
    (h : Physical X z) : (profile d source).At (state d X) z := by
  intro i
  simp only [profile, h.transport_scaled, h.ang_scaled, hs X z h, error]
  rarith

variable {d : Bool} {source : Input → State}

theorem supports (hs : SourceOk d source) : (profile d source).Supports (packing d) where
  congr {K K' E E' _} h h' := state_congr d (X := ⟨K, E⟩) (Y := ⟨K', E'⟩) h h'
  physical {K E _} hz hf := by
    have h := Physical.mk' (X := ⟨K, E⟩) hz hf
    exact ⟨h.cd_state d, system_at hs h, state_E d, state_b d, state_F d⟩

private lemma smooth_angular (b : A) : ContDiff ℝ ∞ (angular b) := by
  refine contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ ?_
  unfold angular
  refine ContDiff.sum fun a _ ↦ ?_
  by_cases h : j = i.next a
  · simp only [ite_eq_left h]
    exact ((contDiff_const.mul (((contDiff_apply ..).div_const _).exp)).mul
      contDiff_const).mul (contDiff_apply ..)
  · simp only [ite_eq_right h]
    exact contDiff_const

private lemma sym_angular (b : A) (s : State) (i j : Slot) :
    i.weight * angular b s i j = j.weight * angular b s j i := by
  rw [angular, angular, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases h : j = i.next a
  · subst j
    rw [i.next_next, ite_eq_left rfl, ite_eq_left rfl]
    tensor_ring! [i.sym a]
  · have hn : i ≠ j.next a := by intro e; apply h; rw [e, j.next_next]
    rw [ite_eq_right h, ite_eq_right hn, mul_zero, mul_zero]

set_option backward.isDefEq.respectTransparency.types false in
private lemma norm_damp (i : Slot) :
    (profile d source).normalized d i = i.eighths d / (8 : ℝ) := by
  simp only [Profile.normalized, profile, rate, Slot.eighths, Slot.damp]
  split_ifs <;> push_cast <;> rarith

theorem good (hs : ContDiff ℝ ∞ source) (hf : Nonempty (profile d source).Factors) :
    (profile d source).Good d where
  tier_le i := (i.numbers d).1
  tier_r i := (i.tier_le_q d).trans (i.q_le_refPow d)
  incoming_r i hi := ((i.numbers d).2.2.1 hi).trans (i.q_le_refPow d)
  shift_r _ := (by decide : 1 ≤ (0 + 16 : ℕ))
  damp_le i := by
    rw [norm_damp]; refine div_le_div_of_nonneg_right ?_ (by norm_num)
    change (i.tier d : ℝ) ≤ _
    exact_mod_cast (i.numbers d).2.2.2.1
  damp_lt i hi := by
    rw [norm_damp]; refine div_lt_div_of_pos_right ?_ (by norm_num)
    exact_mod_cast (i.numbers d).2.2.2.2.1 hi
  damp_pos i hi := by
    rw [norm_damp]; refine div_pos ?_ (by norm_num)
    exact_mod_cast (i.numbers d).2.2.2.2.2 (Or.inl hi)
  weight_pos := Slot.weight_pos
  smooth_A := smooth_angular
  smooth_src := hs
  sym := sym_angular
  zero i hi b s j := by
    rw [norm_damp] at hi
    change angular b s i j = _
    have eq (a) : i.coeff a = 0 := by
      by_contra hn
      have he : (0 : ℝ) < i.eighths d := by
        exact_mod_cast (i.numbers d).2.2.2.2.2 (Or.inr (i.coeff_wave a hn))
      exact (div_pos he (by norm_num : (0 : ℝ) < 8)).ne' hi
    simp [angular, eq]
  congr X Y he hl b := by
    simp only [profile] at *
    funext i j
    simp only [angular, he, hl]
  factors := hf

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Sys
