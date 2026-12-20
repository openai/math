module
public import OAI.NumberTheory.BSD.C07.Trial.Rig
import OAI.NumberTheory.BSD.C06.Poly.Calc
import OAI.NumberTheory.BSD.AG.Widths.Scale

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07.Trial.EulerProof

open EP FMat

variable {r : Rig} {W : Width} {P : Poly}

/-- PSD Cauchy-Schwarz at width W. -/
def CS (P : Poly) (W : Width) : Prop :=
  ∀ {x y : MarkRow}, RealRow .E x → RealRow .E y →
    ((e x y • P) W) ^ 2 ≤ 4 * (u x • P) W * (u y • P) W

section

variable {x y : MarkRow}

lemma e_outer_invariant (hx : RealRow .E x) (hy : RealRow .E y) (P : Poly)
    (W : Width) (q : ℝ) :
    (e x y • P) (W + q • outer x) = (e x y • P) W := by
  rw [← shift_apply', ← mul_smul, mul_comm, e_mul_shift hx hy]

private lemma vanish {a b : ℝ} (K : ℝ)
    (h : ∀ t : ℚ, 0 < (t : ℝ) → (a + t * b) ^ 2 ≤ K * t)
    (r : ℝ) : a + r * b = 0 := by
  have hb : b = 0 := by
    by_contra hb
    obtain ⟨t, ht⟩ := exists_rat_gt (max 0 ((K - 2 * a * b) / b^2))
    obtain ⟨hp, he⟩ := max_lt_iff.mp ht
    have he' := (div_lt_iff₀ (sq_pos_of_ne_zero hb)).mp he
    linarith only [mul_lt_mul_of_pos_left he' hp, h t hp, sq_nonneg a]
  rw [hb, mul_zero, add_zero]
  simp only [hb, mul_zero, add_zero] at h
  by_contra ha
  have ha' := sq_pos_of_ne_zero ha
  have hk : 0 < K := by simpa using ha'.trans_le (h 1 (by simp))
  obtain ⟨t, hp, ht⟩ := exists_rat_btwn (div_pos ha' hk)
  exact not_lt.mpr (h t hp) ((lt_div_iff₀' hk).mp ht)

/-- Kill a probe/base edge. x,z are probe axes, y is in the base.
The edge is independent of the x entry, affine in the z entry. On
equal positive entries t, CS bounds its square by O(t). -/
lemma edge_zero (hx : RealRow .E x) (hy : RealRow .E y)
    {z : MarkRow} (hz : RealRow .E z)
    (f g : ℝ)
    (h : ∀ {i j : ℚ}, 0 < i → 0 < j →
      let V := W + ((i : ℝ) • outer z + (j : ℝ) • outer x)
      CS P V ∧ P V = f * ((i : ℝ) + j) ∧ P (V + outer y) = g * ((i : ℝ) + j))
    (r s : ℝ) :
    (e x y • P) (W + (r • outer z + s • outer x)) = 0 := by
  rw [← add_assoc, e_outer_invariant hx hy, Poly.add_smul_outer _ hz.sqRow]
  apply vanish (8 * f * (g - f))
  intro t ht
  rw [Rat.cast_pos] at ht
  obtain ⟨hs, hv, hy'⟩ := h ht ht
  have hx' := (h ht (add_pos ht one_pos)).2.1
  rw [Rat.cast_add, Rat.cast_one, add_smul, one_smul,
    ← add_assoc (_ • outer _), ← add_assoc] at hx'
  have hh := hs hx hy
  rw [u_eq hx.sqRow, u_eq hy.sqRow] at hh
  simp only [sub_smul, one_smul, Poly.sub_apply, shift_apply'] at hh
  rw [hx', hy', hv, ← add_assoc W, e_outer_invariant hx hy,
    Poly.add_smul_outer _ hz.sqRow] at hh
  exact hh.trans_eq (by ring)

end

def loc (r : Rig) (W : Width) (i j x y : ℚ) : Width :=
  W + r.diag i j + r.tip x y

section
variable (r) (W) (i j x y : ℚ)

lemma loc_y (t : ℚ) :
    loc r W i j x y + (t : ℝ) • outer r.y.row = loc r W (i + t) j x y := by
  unfold loc Rig.diag
  rw [Rat.cast_add, add_smul]
  abel

lemma loc_y₁ :
    loc r W i j x y + outer r.y.row = loc r W (i + 1) j x y := by
  simpa only [Rat.cast_one, one_smul] using loc_y r W i j x y 1

lemma real_y : RealRow .E r.y.row := r.good_y.1.toRealRow

lemma loc_z (t : ℚ) :
    loc r W i j x y + (t : ℝ) • outer r.z.row = loc r W i (j + t) x y := by
  unfold loc Rig.diag
  rw [Rat.cast_add, add_smul]
  abel

lemma loc_z₁ :
    loc r W i j x y + outer r.z.row = loc r W i (j + 1) x y := by
  simpa only [Rat.cast_one, one_smul] using loc_z r W i j x y 1

lemma real_z : RealRow .E r.z.row := r.good_z.1.toRealRow

lemma loc_u (t : ℚ) :
    loc r W i j x y + (t : ℝ) • outer r.u.row = loc r W i j (x + t) y := by
  unfold loc Rig.tip
  rw [Rat.cast_add, add_smul]
  abel

lemma loc_u₁ :
    loc r W i j x y + outer r.u.row = loc r W i j (x + 1) y := by
  simpa only [Rat.cast_one, one_smul] using loc_u r W i j x y 1

lemma real_u : RealRow .E r.u.row := r.good_u.1.toRealRow

lemma loc_v (t : ℚ) :
    loc r W i j x y + (t : ℝ) • outer r.v.row = loc r W i j x (y + t) := by
  unfold loc Rig.tip
  rw [Rat.cast_add, add_smul]
  abel

lemma loc_v₁ :
    loc r W i j x y + outer r.v.row = loc r W i j x (y + 1) := by
  simpa only [Rat.cast_one, one_smul] using loc_v r W i j x y 1

lemma real_v : RealRow .E r.v.row := r.good_v.1.toRealRow

end

/-- Split-diagonal hypotheses at width W. -/
def Steep (r : Rig) (P : Poly) (W : Width) (f : ℚ → ℚ → ℝ) : Prop :=
  ∀ {i j x y : ℚ}, 0 ≤ i → 0 ≤ j → 0 < x → 0 < y →
    CS P (loc r W i j x y) ∧ P (loc r W i j x y) = f i j * ((x : ℝ) + y)

def cup (r : Rig) : Op := e r.z.row r.u.row * e r.v.row r.y.row

lemma cup_on (r : Rig) : (cup r).On r.scope := by
  apply Op.On.mul <;> apply Op.On.e <;> apply Axis.support_row_subset <;> simp

private lemma cup_shift {x y z w : MarkRow}
    (hx : RealRow .E x) (hy : RealRow .E y)
    (hz : RealRow .E z) (hw : RealRow .E w) (i j : ℝ) :
    ((e x y * e z w) • P) (W + (i • outer x + j • outer z)) = ((e x y * e z w) • P) W := by
  rw [← shift_apply', ← mul_smul, mul_comm, shift_add, mul_mul_mul_comm,
    e_mul_shift hx hy, e_mul_shift hz hw]

lemma cup_diag (r : Rig) (P : Poly) (W : Width) (i j : ℝ) :
    (cup r • P) (W + r.diag i j) = (cup r • P) W := by
  rw [cup, e_comm r.v.row, mul_comm]
  exact cup_shift (real_y _) (real_v _) (real_z _) (real_u _) _ _

lemma cup_tip (r : Rig) (P : Poly) (W : Width) (i j : ℝ) :
    (cup r • P) (W + r.tip i j) = (cup r • P) W := by
  rw [cup, e_comm r.z.row]
  exact cup_shift (real_u _) (real_z _) (real_v _) (real_y _) _ _

lemma cup_loc (r : Rig) (P : Poly) (W : Width) (i j x y : ℚ) :
    (cup r • P) (loc r W i j x y) = (cup r • P) W := by
  rw [loc, cup_tip, cup_diag]

local notation "δr" => (δ : ℝ)

lemma rayY (r : Rig) (d : Dial) (σ : Bool) (P : Poly) (V : Width) :
    P (V + r.rayY d σ) =
    (1 - 2 * δr) * P V + δr * P (V + (d.aq : ℝ) • outer r.y.row) +
      δr * P (V + outer r.v.row) +
      (δr * d.r * sign σ) * (e r.v.row r.y.row • P) V := by
  have ss : sign σ ^ 2 = 1 := by cases σ <;> simp
  rw [Rig.rayY,
    P.add_smul_outer (((real_y r).smul _).sub ((real_v r).smul _)).sqRow,
    u_sub, u_smul, u_smul, ss, e_smul_left, e_smul_right, e_comm,
    P.add_smul_outer r.y.sqRow, P.add_outer r.v.sqRow, Dial.aq, Rat.cast_pow]
  simp only [add_smul, smul_assoc, Poly.add_apply, Poly.smul_apply]
  ring

lemma rayZ (r : Rig) (d : Dial) (P : Poly) (V : Width) :
    P (V + r.rayZ d true) =
    (1 - 2 * δr) * P V + δr * P (V + (d.cq : ℝ) • outer r.z.row) +
      δr * P (V + outer r.u.row) -
      (δr * d.s) * (e r.z.row r.u.row • P) V := by
  rw [Rig.rayZ, sign_true, one_smul,
    P.add_smul_outer (((real_z r).smul _).add (real_u r)).sqRow,
    u_add, u_smul, e_smul_left,
    P.add_smul_outer r.z.sqRow, P.add_outer r.u.sqRow, Dial.cq, Rat.cast_pow]
  simp only [sub_smul, add_smul, smul_assoc, Poly.sub_apply, Poly.add_apply, Poly.smul_apply]
  ring

/-- The pure term. -/
def blend (d : Dial) (f : ℚ → ℚ → ℝ) : ℝ :=
  (2 - 2 * δr) * f 0 0 +
  (2 * δr - δr^2) * (f d.aq 0 + f 0 d.cq) +
  (2 * δr^2) * f d.aq d.cq

def coef (d : Dial) : ℝ := δr^2 * d.r * d.s

namespace Steep

variable {f : ℚ → ℚ → ℝ}
variable (h : Steep r P W f) {i j x y : ℚ}
include h

lemma edgeY (x y : ℚ) (hi : 0 ≤ i) (hj : 0 ≤ j) :
    (e r.v.row r.y.row • P) (loc r W i j x y) = 0 := by
  apply edge_zero (real_v _) (real_y _) (real_u _) (f i j) (f (i+1) j)
  intro t s ht hs
  change CS P (loc r W i j t s) ∧ P (loc r W i j t s) = _ ∧
    P (loc r W i j t s + outer r.y.row) = _
  rw [loc_y₁]
  exact ⟨(h hi hj ht hs).1, (h hi hj ht hs).2, (h (add_nonneg hi zero_le_one) hj ht hs).2⟩

lemma edgeZ (x y : ℚ) (hi : 0 ≤ i) (hj : 0 ≤ j) :
    (e r.z.row r.u.row • P) (loc r W i j x y) = 0 := by
  rw [e_comm, loc, Rig.tip, add_comm (_ • outer _)]
  apply edge_zero (real_u _) (real_z _) (real_v _) (f i j) (f i (j+1))
  intro t s ht hs
  rw [add_comm (_ • outer _), add_comm (t : ℝ)]
  change CS P (loc r W i j s t) ∧ P (loc r W i j s t) = _ ∧
    P (loc r W i j s t + outer r.z.row) = _
  rw [loc_z₁]
  exact ⟨(h hi hj hs ht).1, (h hi hj hs ht).2, (h hi (add_nonneg hj zero_le_one) hs ht).2⟩

lemma legZ (d : Dial) (hi : 0 ≤ i) (hj : 0 ≤ j) (hx : 0 < x) (hy : 0 < y) :
    P (loc r W i j x y + r.rayZ d true) =
    f i j * ((1 - δr) * ((x : ℝ) + y) + δr) +
      δr * f i (j + d.cq) * ((x : ℝ) + y) := by
  rw [rayZ,loc_z,loc_u₁,h.edgeZ x y hi hj,(h hi hj hx hy).2,(h hi hj (add_pos hx one_pos) hy).2,
    (h hi (add_nonneg hj d.cq_pos.le) hx hy).2,Rat.cast_add,Rat.cast_one]
  ring

lemma legZ_edge (d : Dial) (x y : ℚ) (hi : 0 ≤ i) (hj : 0 ≤ j) :
    (e r.v.row r.y.row • P) (loc r W i j x y + r.rayZ d true) =
      -(δr * d.s) * (cup r • P) W := by
  rw [rayZ,loc_z,loc_u₁,h.edgeY x y hi hj,
    h.edgeY _ _ hi (add_nonneg hj d.cq_pos.le), h.edgeY _ _ hi hj,
    ← mul_smul, ← cup, cup_loc]
  ring

theorem leg (d : Dial) (σ : Bool) :
    P (W + r.step d σ) = blend d f - sign σ * coef d * (cup r • P) W := by
  have loc₀ : loc r W 0 0 1 1 = W + r.shaft := by simp [loc,Rig.diag,Rig.shaft]
  rw [Rig.step, ← add_assoc, ← add_assoc, ← loc₀, add_right_comm, rayY,
    h.legZ_edge d _ _ le_rfl le_rfl, add_right_comm _ _ (_ • outer _),
    add_right_comm _ _ (outer _), loc_y, zero_add, loc_v₁,
    h.legZ d le_rfl le_rfl one_pos (by norm_num), h.legZ d d.aq_pos.le le_rfl one_pos (by norm_num),
    h.legZ d le_rfl le_rfl one_pos (by norm_num)]
  simp only [blend, coef, zero_add, Rat.cast_add, Rat.cast_one]
  ring

theorem sum (d : Dial) :
    ∑ σ : Bool, P (W + r.step d σ) = 2 * blend d f := by
  rw [Fintype.sum_bool, h.leg, h.leg, sign_true, sign_false]
  ring

end Steep

/-! ## Using the identity on an entire base scope -/

def brew (r : Rig) (d : Dial) : Op :=
  let s (i j : ℚ) := shift (r.diag i j)
  (2 - 2 * δr) • s 0 0 +
  (2 * δr - δr^2) • (s d.aq 0 + s 0 d.cq) +
  (2 * δr^2) • s d.aq d.cq

lemma brew_on (r : Rig) (d : Dial) : (brew r d).On r.base := by
  have h (i j : ℚ) : (shift (r.diag i j)).On r.base := .shift (r.diag_in ..)
  exact .add (.add (.smul (h _ _) _) (.smul (.add (h _ _) (h _ _)) _)) (.smul (h _ _) _)

lemma brew_apply (r : Rig) (d : Dial) (P : Poly) (W : Width) :
    (brew r d • P) W = blend d (fun i j => P (W + r.diag i j)) := by
  simp only [brew, blend, add_smul, smul_assoc, Poly.add_apply, Poly.smul_apply, shift_apply']

def draught (r : Rig) (d : Dial) (σ : Bool) (P Q : Poly) : Poly :=
  brew r d • P - (sign σ * coef d) • (cup r • Q)

/-- `P` before and `Q` after adjoining a probe. On the entire scope of `P`,
the two-shifted value reads a linear combination of values of `P`, plus a double-bracket term. -/
def Infuse (s : Scope) (r : Rig) (P Q : Poly) : Prop :=
  ∀ (d : Dial) (σ : Bool) {W : Width}, W.In s →
    (shift (r.step d σ) • Q) W = (draught r d σ P Q) W

namespace Infuse

variable {s : Scope} {P Q P' Q' : Poly}

lemma sub (h : Infuse s r P Q) (h' : Infuse s r P' Q') :
    Infuse s r (P-P') (Q-Q') := by
  intro d σ W hW
  rw [smul_sub, Poly.sub_apply, h d σ hW, h' d σ hW]
  simp only [draught, smul_sub, Poly.sub_apply]
  abel

lemma op (h : Infuse s r P Q) {a : Op} (ha : a.On s) :
    Infuse s r (a • P) (a • Q) := by
  intro d σ W hW
  have k := ha.congr fun _ hV => h d σ (hW.add hV)
  rw [smul_comm _ a, k, draught, draught, smul_sub, smul_comm a (brew _ _),
    smul_comm a (_ * _ : ℝ), smul_comm a (cup r)]

lemma eval (h : Infuse s r P Q) (d : Dial) (σ : Bool) (hW : W.In s) :
    Q (W + r.step d σ) =
      (brew r d • P) W - sign σ * coef d * (cup r • Q) W := by
  rw [← shift_apply', h d σ hW, draught, Poly.sub_apply, Poly.smul_apply]

lemma sum (h : Infuse s r P Q) (d : Dial) (hW : W.In s) :
    ∑ σ : Bool, Q (W + r.step d σ) = 2 * (brew r d • P) W := by
  rw [Fintype.sum_bool, h.eval d _ hW, h.eval d _ hW, sign_true, sign_false]
  ring

lemma diff (h : Infuse s r P Q) (d : Dial) (hW : W.In s) :
    ∑ σ : Bool, sign σ * Q (W + r.step d σ) = (-2 * coef d) * (cup r • Q) W := by
  rw [Fintype.sum_bool, h.eval d _ hW, h.eval d _ hW, sign_true, sign_false]
  ring

variable {t : Scope} {r' : Rig}

lemma pair_sum {R : Poly}
    (h : Infuse s r P Q) (h' : Infuse t r' Q R)
    (ht : r.scope ⊆ t) (hs : r'.base ⊆ s)
    (hW : W.In s) (hW' : W.In t) (d d' : Dial) :
    ∑ σ, ∑ σ', R (W + r.step d σ + r'.step d' σ') =
      4 * ((brew r d * brew r' d') • P) W := by
  simp_rw [h'.sum _ (hW'.add ((r.step_in _ _).mono ht))]
  rw [← Finset.mul_sum, (h.op ((brew_on r' d').mono hs)).sum d hW, mul_smul]
  ring

lemma pair_diff {R : Poly}
    (h : Infuse s r Q R) (h' : Infuse t r' P R)
    (ht : r.scope ⊆ t) (hs : r'.scope ⊆ s)
    (hW : W.In s) (hW' : W.In t) (d d' : Dial) :
    ∑ σ, ∑ σ', (sign σ * sign σ' * R (W + r.step d σ + r'.step d' σ')) =
      (4 * coef d * coef d') * ((cup r * cup r') • R) W := by
  simp_rw [mul_assoc (sign _) (sign _), ← Finset.mul_sum,
    h'.diff _ (hW'.add ((r.step_in _ _).mono ht)),
    mul_left_comm (sign _) (-2 * _)]
  rw [← Finset.mul_sum, (h.op ((cup_on r').mono hs)).diff d hW, mul_smul]
  ring

end Infuse

end OAI.NumberTheory.BSD.C07.Trial.EulerProof
