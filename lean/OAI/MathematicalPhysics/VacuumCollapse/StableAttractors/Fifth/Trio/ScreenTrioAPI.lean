module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Trio.ScreenTrio
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotFine
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzFrames -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcChord -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.GeoTensorSymBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Split planes: geometry and tame calculus

Null target `k`; split between two beam carriers `A,B`. Complete the
three null covectors to a coframe `frame`, Lorentz up to dilation, so
`k = e₀ + e₁` while the carriers have lines `e₀ ± e₃`. In that frame
the first part of a split is

    (e₀ + e₃)/2 + X e₁ + Y e₂.

We verify:

* The Lorentz algebra (`Good.frame`); in particular completing with the
  explicit axial normal `e₂` via adjugate and scalar normalization (Gram
  minor calculation).
* This parametrizes the split plane bijectively (`total`, `Good.ortho`,
  `Good.read_part` and `Good.part_read`).
* Regularity: unit symbolic bounds near regular data, giving in particular
  `Regular.sym_part`, `Regular.part_close`, `Regular.bd_read`.
* On `Box` the squared lengths are units (`Regular.mag_part`).

This feeds both admissible directions for Send (vertical segments of split
parameters give Gram determinants, `Good.gram`) and polarization control
(vary horizontally instead).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Trio

set_option autoImplicit false

noncomputable section

open scoped Dominance
open scoped Matrix
open scoped Accelerate FastAdditive

/-! ## Algebra -/

section

variable (T : Trio)

public theorem total (xy : X 2) : T.part xy false + T.part xy true = T.k := /-impl-/ by
  simp only [part, Xcoord, Ycoord, e1, e0]
  module

/-- Homogeneity of the parametrization (even at negative multiples). -/
public theorem radial_part (c : ℝ) (xy : X 2) (i : Bool) :
    part (T.g, T.A, T.B, c • T.k) xy i = c • T.part xy i := /-impl-/ by
  let S : Trio := (T.g, T.A, T.B, c • T.k)
  have ax (j : Bool) : S.axisPart j = c • T.axisPart j := by
    have beam (j : Bool) : S.beam j = T.beam j := by cases j <;> rfl
    simp only [axisPart, beam, show S.k = c • T.k from rfl,
      dot, Mat.bil_smul_right, smul_eq_mul, mul_div_assoc, mul_smul]
    rfl
  have e₀ : S.e0 = c • T.e0 := by simp only [e0, ax, smul_add]
  have e₁ : S.e1 = c • T.e1 := by rw [e1, e1, e₀, smul_sub]
  have e₃ : S.e3 = c • T.e3 := by simp only [e3, ax, smul_sub]
  have e₂ : S.e2 = c • T.e2 := by
    have g : S.g = T.g := rfl
    have three : S.three = c • T.three := by
      funext j
      simp only [Pi.smul_apply, Trio.three, e₀, e₁, e₃]
      fin_cases j <;> try rfl
      exact (smul_zero c).symm
    have nor : S.normal = c^3 • T.normal := by
      rw [normal, normal, three, Mat.toMatrix_smul, Matrix.adjugate_smul, ← Mat.mv_smul, g,
        Fintype.card_fin]
      rfl
    have sq : S.C = c^2 * T.C := by
      simp only [C, dot, g, show S.A = T.A from rfl, show S.B = T.B from rfl,
        show S.k = c • T.k from rfl, Mat.bil_smul_right, smul_eq_mul]
      ring
    rw [e2, e2, nor, sq, g, smul_smul, smul_smul]
    congr 1
    rw [mul_left_comm _ (c^2), mul_inv, show c^3 = c^2*c by ring]
    by_cases hc : c = 0
    · simp [hc]
    · rw [mul_mul_mul_comm, inv_mul_cancel₀ (pow_ne_zero _ hc), one_mul, mul_comm]
  change S.part xy i = _
  rw [part, part, e₁, e₂, ax]
  module

-- begin internal

/-- Half-axis multiplier in the given beam normalization. -/
def factor (i : Bool) : ℝ :=
  T.dot (T.beam (!i)) T.k / T.dot T.A T.B

lemma mul_beam (i : Bool) : T.factor i • T.beam i = T.axisPart i := rfl

variable (x y z : X 4) (a : ℝ)

lemma add_l : T.dot (x + y) z = T.dot x z + T.dot y z := Mat.bil_add_left ..
lemma add_r : T.dot x (y + z) = T.dot x y + T.dot x z := Mat.bil_add_right ..
lemma sub_l : T.dot (x - y) z = T.dot x z - T.dot y z := Mat.bil_sub_left ..
lemma sub_r : T.dot x (y - z) = T.dot x y - T.dot x z := Mat.bil_sub_right ..
lemma smul_l : T.dot (a • x) y = a * T.dot x y := Mat.bil_smul_left ..
lemma smul_r : T.dot x (a • y) = a * T.dot x y := Mat.bil_smul_right ..

lemma pull_coframe (U : Mat 4) (i j : Fin 4) :
    T.g.inv.pull U.tp i j = T.dot (U i) (U j) := by
  rw [dot, Mat.bil_eq_dot]; rfl

lemma ax_k (i : Bool) : T.dot (T.axisPart i) T.k = -T.C / 2 := by
  cases i <;> simp only [axisPart, Bool.not_false, Bool.not_true, beam, smul_l, C] <;> ring

lemma four (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> simp

-- end internal

end

/-! ### The Gram matrix -/

namespace Good

variable {T : Trio} (h : T.Good)
include h

-- begin internal

lemma swap (x y : X 4) : T.dot x y = T.dot y x :=
  h.lorentz.symm.inv.bil _ _

lemma factor_ne (i : Bool) : T.factor i ≠ 0 :=
  div_ne_zero (by cases i; exact h.Bk; exact h.Ak) h.AB

lemma ax_null (i : Bool) : T.dot (T.axisPart i) (T.axisPart i) = 0 := by
  have hh : T.dot (T.beam i) (T.beam i) = 0 := by cases i; exact h.A; exact h.B
  rw [← mul_beam, smul_l, smul_r, hh, mul_zero, mul_zero]

lemma ax_cross : T.dot (T.axisPart false) (T.axisPart true) = -T.C / 2 := by
  simp only [axisPart, Bool.not_false, Bool.not_true, beam, smul_l, smul_r, C]
  field_simp [h.AB]

lemma ax_cross' : T.dot (T.axisPart true) (T.axisPart false) = -T.C / 2 :=
  (h.swap ..).trans h.ax_cross

lemma ax_e1 (i : Bool) : T.dot (T.axisPart i) T.e1 = 0 := by
  cases i <;>
    simp only [e1, e0, sub_r, add_r, h.ax_null, ax_k T, h.ax_cross, h.ax_cross'] <;> ring

lemma e1_ax (i : Bool) : T.dot T.e1 (T.axisPart i) = 0 :=
  (h.swap ..).trans (h.ax_e1 i)

lemma e1_sq : T.dot T.e1 T.e1 = T.C := by
  conv_lhs => rhs; rw [e1, e0]
  rw [sub_r, add_r, h.e1_ax, h.e1_ax, e1, e0, sub_l, add_l, h.k, ax_k T, ax_k T]
  ring

-- end internal

public theorem pos : 0 < T.C := /-impl-/ by
  have ne : T.C ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h.Ak) h.Bk) h.AB
  have hx : T.axisPart false ≠ 0 := by
    intro hh
    have d := ax_k T false
    rw [hh, dot, Mat.bil_zero_left] at d
    apply ne
    linarith only [d]
  rw [← h.e1_sq] at ne ⊢
  exact lt_of_le_of_ne (h.lorentz.inv.nonneg (h.ax_null false).le hx (h.ax_e1 _)) ne.symm

-- begin internal

lemma gram_slot {x : X 4} {r : ℝ}
    (ha : ∀ i, T.dot (T.axisPart i) x = 0) (hb : T.dot T.e1 x = 0) (hs : T.dot x x = r)
    (i j : Fin 4) :
    T.dot (![T.e0, T.e1, x, T.e3] i) (![T.e0, T.e1, x, T.e3] j) =
    if i = j then ![-T.C, T.C, r, T.C] i else 0 := by
  have ha' (i) : T.dot x (T.axisPart i) = 0 := (h.swap ..).trans (ha i)
  have hb' : T.dot x T.e1 = 0 := (h.swap ..).trans hb
  rcases four i with rfl | rfl | rfl | rfl <;> rcases four j with rfl | rfl | rfl | rfl <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, Fin.reduceEq,
      e0, e3, add_l, add_r, sub_l, sub_r, h.ax_null, h.ax_cross, h.ax_cross', h.e1_ax,
      h.ax_e1, h.e1_sq, ha, hb, ha', hb', hs, add_zero, zero_add, sub_zero, sub_self] <;> ring

/- The missing orthogonal vector: its square is a Gram minor. -/

lemma adj_inv :
    T.g.inv.toMatrix.adjugate = T.g.det⁻¹ • T.g.toMatrix := by
  have can : T.g.toMatrix * T.g.inv.toMatrix = 1 := by
    rw [← Mat.toMatrix_mm, Mat.mm_inv h.lorentz.det, Mat.toMatrix_one]
  rw [← one_mul T.g.inv.toMatrix.adjugate, ← can, mul_assoc, Matrix.mul_adjugate,
    Matrix.mul_smul, mul_one, ← Mat.det, Mat.det_inv]

lemma normal_sq : T.dot T.normal T.normal = -T.g.det * T.C^3 := by
  let w : X 4 := fun i => T.three.toMatrix.adjugate i 2
  let M := (T.g.inv.pull T.three.tp).toMatrix
  have diag : M = Matrix.diagonal ![-T.C, T.C, 0, T.C] := by
    ext i j
    rw [show M i j = _ from pull_coframe T T.three i j, Matrix.diagonal_apply]
    have z (x : X 4) : T.dot x 0 = 0 := Mat.bil_zero_right ..
    exact h.gram_slot (fun _ => z _) (z _) (z _) i j
  have minor : M.adjugate 2 2 = -(T.C^3) := by
    rw [diag, Matrix.adjugate_diagonal, Matrix.diagonal_apply_eq,
      show Finset.univ.erase (2 : Fin 4) = {0, 1, 3} by decide]
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    change -T.C * (T.C*T.C) = _
    ring
  have a : M.adjugate 2 2 = T.g.det⁻¹ * (w ⬝ᵥ T.normal) := by
    dsimp only [M, Mat.pull]
    rw [Mat.tp_tp, Mat.toMatrix_mm, Mat.toMatrix_mm, Mat.toMatrix_tp,
      Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib, ← Matrix.adjugate_transpose,
      h.adj_inv, mul_assoc, Matrix.smul_mul, Matrix.mul_smul]
    rfl
  rw [dot, Mat.bil_eq_dot]
  have eq : T.g.inv.mv T.normal = w := Mat.inv_mv_mv h.lorentz.det w
  rw [eq, dotProduct_comm]
  rw [minor] at a
  rw [neg_mul, ← mul_neg, a, ← mul_assoc, mul_inv_cancel₀ h.lorentz.det, one_mul]

lemma ortho_three (i : Fin 4) (hi : i ≠ 2) : T.dot (T.three i) T.e2 = 0 := by
  rw [e2, smul_r, dot, Mat.bil_eq_dot, normal, Mat.inv_mv_mv h.lorentz.det]
  change _ * (T.three.toMatrix * T.three.toMatrix.adjugate) i 2 = _
  rw [Matrix.mul_adjugate, Matrix.smul_apply, Matrix.one_apply_ne hi, smul_zero, mul_zero]

lemma e1_e2 : T.dot T.e1 T.e2 = 0 :=
  h.ortho_three 1 (by decide)

lemma ax_e2 (i : Bool) : T.dot (T.axisPart i) T.e2 = 0 := by
  have a : T.dot T.e0 T.e2 = 0 := h.ortho_three 0 (by decide)
  have b : T.dot T.e3 T.e2 = 0 := h.ortho_three 3 (by decide)
  rw [e0, add_l] at a
  rw [e3, sub_l] at b
  cases i <;> linarith only [a, b]

lemma e2_ax (i : Bool) : T.dot T.e2 (T.axisPart i) = 0 :=
  (h.swap ..).trans (h.ax_e2 i)

lemma e2_e1 : T.dot T.e2 T.e1 = 0 :=
  (h.swap ..).trans h.e1_e2

lemma e2_sq : T.dot T.e2 T.e2 = T.C := by
  have hd : 0 < -T.g.det := neg_pos.mpr h.lorentz.det_neg
  have hc := h.pos
  rw [e2, smul_l, smul_r, h.normal_sq]
  field_simp
  rw [Real.sq_sqrt hd.le]

lemma diag (i j : Fin 4) :
    T.dot (T.frame i) (T.frame j) =
    if i = j then ![-T.C, T.C, T.C, T.C] i else 0 :=
  h.gram_slot h.ax_e2 h.e1_e2 h.e2_sq i j

-- end internal

public theorem frame (i j : Fin 4) : T.dot (T.frame i) (T.frame j) = T.C * mink 3 i j := /-impl-/ by
  rw [h.diag, mink]
  split
  · rcases four i with rfl | rfl | rfl | rfl
    · exact (mul_neg_one T.C).symm
    all_goals exact (mul_one T.C).symm
  · rw [mul_zero]

-- begin internal

lemma injective {x y : X 4}
    (hxy : ∀ i, T.dot (T.frame i) x = T.dot (T.frame i) y) : x = y := by
  let U := T.frame.mm T.g.inv
  have eq : (U.mm T.frame.tp).toMatrix = Matrix.diagonal ![-T.C, T.C, T.C, T.C] := by
    ext i j
    dsimp only [U]
    rw [Mat.toMatrix_apply, Mat.mm_assoc, Matrix.diagonal_apply]
    rw [← h.diag, dot, Mat.bil_eq_dot]
    rfl
  have hd : (U.mm T.frame.tp).det ≠ 0 := by
    rw [Mat.det, eq, Matrix.det_diagonal, Fin.prod_univ_four]
    change -T.C * T.C * T.C * T.C ≠ 0
    simp [h.pos.ne']
  rw [Mat.det_mm, mul_ne_zero_iff] at hd
  apply Mat.mv_injective hd.1
  dsimp only [U]
  rw [Mat.mm_mv, Mat.mm_mv]
  funext i
  have hi := hxy i
  rw [dot, Mat.bil_eq_dot, Mat.bil_eq_dot] at hi
  exact hi

/-! ### Splits -/

lemma ax_part (xy : X 2) (i j : Bool) :
    T.dot (T.axisPart i) (T.part xy j) = T.dot (T.axisPart i) (T.axisPart j) := by
  rw [part, add_r, add_r, smul_r, smul_r, h.ax_e1, h.ax_e2, mul_zero, mul_zero, add_zero, add_zero]

lemma e1_part (xy : X 2) (i : Bool) :
    T.dot T.e1 (T.part xy i) = Xcoord xy i * T.C := by
  rw [part, add_r, add_r, smul_r, smul_r, h.e1_ax, h.e1_e2, h.e1_sq, mul_zero, add_zero, zero_add]

lemma e2_part (xy : X 2) (i : Bool) :
    T.dot T.e2 (T.part xy i) = Ycoord xy i * T.C := by
  rw [part, add_r, add_r, smul_r, smul_r, h.e2_ax, h.e2_e1, h.e2_sq, mul_zero, add_zero, zero_add]

lemma dot_parts (x y : X 2) (i j : Bool) :
    T.dot (T.part x i) (T.part y j) = T.dot (T.axisPart i) (T.axisPart j) +
      T.C * (Xcoord x i * Xcoord y j + Ycoord x i * Ycoord y j) := by
  rw [part, add_l, add_l, smul_l, smul_l, h.ax_part, h.e1_part, h.e2_part]
  ring

-- end internal

public theorem ortho (xy : X 2) (i : Bool) : T.dot (T.beam i) (T.part xy i) = 0 := /-impl-/ by
  have a := (h.ax_part xy i i).trans (h.ax_null i)
  rw [← mul_beam, smul_l] at a
  exact (mul_eq_zero.mp a).resolve_left (h.factor_ne i)

public theorem dot_part (x y : X 2) (i : Bool) :
    T.dot (T.part x i) (T.part y i) =
      T.C * (Xcoord x i * Xcoord y i + Ycoord x i * Ycoord y i) := /-impl-/ by
  rw [h.dot_parts, h.ax_null, zero_add]

public theorem read_part (xy : X 2) : T.read (T.part xy false) = xy := /-impl-/ by
  rw [read, h.e1_part, h.e2_part, mul_div_cancel_right₀ _ h.pos.ne',
    mul_div_cancel_right₀ _ h.pos.ne']
  funext i; fin_cases i <;> rfl

public theorem part_read {a b : X 4} (ha : T.dot T.A a = 0) (hb : T.dot T.B b = 0)
    (hs : a + b = T.k) :
    T.part (T.read a) false = a ∧ T.part (T.read a) true = b := /-impl-/ by
  have total := (total T (T.read a)).trans hs.symm
  suffices h1 : T.part (T.read a) false = a from
    ⟨h1, add_left_cancel ((congrArg (· + _) h1.symm).trans total)⟩
  have L : T.dot (T.axisPart false) (T.part (T.read a) false) = T.dot (T.axisPart false) a := by
    rw [← mul_beam, smul_l, smul_l, h.ortho, beam, ha]
  have R : T.dot (T.axisPart true) (T.part (T.read a) false) = T.dot (T.axisPart true) a := by
    rw [← mul_beam, smul_l, smul_l]
    have q := congrArg (T.dot (T.beam true)) total
    rw [add_r, add_r, h.ortho, beam, hb, add_zero, add_zero] at q
    rw [beam, q]
  apply h.injective
  intro i
  rcases four i with rfl | rfl | rfl | rfl
  · change T.dot T.e0 _ = T.dot T.e0 _
    rw [e0, add_l, add_l, L, R]
  · change T.dot T.e1 _ = T.dot T.e1 _
    rw [h.e1_part]
    exact div_mul_cancel₀ _ h.pos.ne'
  · change T.dot T.e2 _ = T.dot T.e2 _
    rw [h.e2_part]
    exact div_mul_cancel₀ _ h.pos.ne'
  · change T.dot T.e3 _ = T.dot T.e3 _
    rw [e3, sub_l, sub_l, L, R]

public theorem gram (x y : X 2) (i : Bool) (hx : x 0 = y 0) :
    T.dot (T.part x i) (T.part x i) * T.dot (T.part y i) (T.part y i) -
      T.dot (T.part x i) (T.part y i) ^ 2 =
      (T.C * Xcoord x i * (x 1 - y 1)) ^ 2 := /-impl-/ by
  have h0 : Xcoord y i = Xcoord x i := by cases i <;> simp [Xcoord, hx]
  rw [h.dot_part, h.dot_part, h.dot_part, h0]
  cases i <;> simp only [Ycoord] <;> ring

end Good

/-! ## Estimates

For the rational/sqrt expressions in regular trios, it is efficient to
first prove all jets tame in the data variables at and near the evaluation
point; the symbolic, size and stability estimates all follow.
-/

variable {K : Scale}

section

variable {E α : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E α] {x : ℋ E}

-- begin internal

section
variable {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f g : ℋ (E → F)} {a b : ℋ (E → ℝ)}

/-- Unit symbolic bounds throughout the power-small neighborhood. -/
def Flat (K : Scale) (x : ℋ E) (f : ℋ (E → F)) : Prop :=
  ∀ y : ℋ E, K.Fine 0 (y - x) → K.g.Sym ⊤ f y (fun _ => 1) 1

namespace Flat

lemma sym (h : Flat K x f) : K.g.Sym ⊤ f x (fun _ => 1) 1 :=
  h x (by simp only [sub_self]; dominance)

lemma val (h : Flat K x f) : K.Bd 0 (f x) := by
  dominance only [h.sym.val]

lemma close [Fintype α] (h : Flat K x f) {y : ℋ E}
    {d : ℝ} (hd : d < 0) (hy : K.Bd d (y - x)) : K.Bd d (f y - f x) := by
  apply Scale.Bd.of_dom
  exact hy.dom.one_segment fun z hz =>
    ((h z (by dominance only [hy.segment_left hz, hd])).lower le_top).drift

lemma lo [Fintype α] (h : Flat K x f) (hx : K.Lo 0 (f x)) {y : ℋ E}
    (hy : K.Fine 0 (y - x)) : K.Lo 0 (f y) := by
  obtain ⟨e, he, hy⟩ := hy.exists_bd
  dominance only [hx, he, h.close (neg_neg_of_pos he) hy]

lemma inv [Fintype α] (ha : Flat K x a) (hx : K.Lo 0 (a x)) :
    Flat K x (fun y => (a y)⁻¹) := by
  intro y hy
  have hl := ha.lo hx hy
  simpa only [inv_one] using (ha y hy).inv (by dominance) (by dominance)

lemma sqrt_pos [Fintype α] (ha : Flat K x a) (hx : K.Lo 0 (a x))
    (hp : Ev (0 < a x)) : Flat K x (fun y => √(a y)) := by
  intro y hy
  obtain ⟨e, he, hye⟩ := hy.exists_bd
  have b := ha.close (neg_neg_of_pos he) hye
  have ht := ha y hy
  have pos : Ev (0 < a y) := by
    have : Ev (‖a y - a x‖ < ‖a x‖) := by dominance
    filter_upwards [this, hp] with _ hb hp
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hp] at hb
    linarith only [(abs_lt.mp hb).1]
  refine (ht.drift.sqrt (by dominance) pos).mono ?_
  dominance only [ht.val, pos]

lemma const (v : F) : Flat K x (fun _ => v) :=
  fun _ _ => Gauge.Sym.const (by dominance)

lemma id (hx : K.Bd 0 x) : Flat K x (fun y => y) := by
  intro y hy
  refine Gauge.Drift.sym (Gauge.Drift.of_linear (ContinuousLinearMap.id ℝ E) ?_) ?_
  · intro i; dominance
  · dominance

lemma asym {β : Type} [Fintype α] [Axes G β] {g : ℋ (G → E)} {z : ℋ G}
    {c : β → ℝ} (hf : Flat K (g z) f) (hg : K.ASym c 0 g z) :
    K.ASym c 0 (fun y => f (g y)) z := by
  simp only [Scale.ASym, Real.rpow_zero] at hg ⊢
  exact hf.sym.comp hg.drift.fits_one

lemma add (hf : Flat K x f) (hg : Flat K x g) : Flat K x (fun y => f y + g y) :=
  fun y hy => (hf y hy).add (hg y hy)

lemma neg (hf : Flat K x f) : Flat K x (fun y => -f y) :=
  fun y hy => (hf y hy).neg

lemma sub (hf : Flat K x f) (hg : Flat K x g) : Flat K x (fun y => f y - g y) :=
  fun y hy => (hf y hy).sub (hg y hy)

lemma mul (ha : Flat K x a) (hb : Flat K x b) : Flat K x (fun y => a y * b y) :=
  fun y hy => by simpa only [one_mul] using (ha y hy).mul (hb y hy)

lemma sq (ha : Flat K x a) : Flat K x (fun y => a y ^ 2) := by
  simpa only [pow_two] using ha.mul ha

lemma div [Fintype α] (ha : Flat K x a) (hb : Flat K x b) (hx : K.Lo 0 (b x)) :
    Flat K x (fun y => a y / b y) := by
  simpa only [div_eq_mul_inv] using ha.mul (hb.inv hx)

lemma smul (ha : Flat K x a) (hf : Flat K x f) : Flat K x (fun y => a y • f y) :=
  fun y hy => by simpa only [one_mul] using (ha y hy).smul (hf y hy)

lemma fst {f : ℋ (E → F × G)} (hf : Flat K x f) : Flat K x (fun y => (f y).1) :=
  fun y hy => (hf y hy).fst

lemma snd {f : ℋ (E → F × G)} (hf : Flat K x f) : Flat K x (fun y => (f y).2) :=
  fun y hy => (hf y hy).snd

variable {β : Type} [Fintype β]

lemma apply {f : ℋ (E → β → F)} (hf : Flat K x f) (i : β) : Flat K x (fun y => f y i) :=
  fun y hy => (hf y hy).apply i

lemma pi {f : ℋ (E → β → F)} (hf : ∀ i, Flat K x (fun y => f y i)) : Flat K x f :=
  fun y hy => Gauge.Sym.pi (fun i => hf i y hy)

variable {m : ℋ (E → Mat 4)} {u v : ℋ (E → X 4)}

lemma det (hm : Flat K x m) : Flat K x (fun y => (m y).det) :=
  fun y hy => by simpa only [one_pow] using (hm y hy).det

lemma mv (hm : Flat K x m) (hu : Flat K x u) : Flat K x (fun y => (m y).mv (u y)) :=
  fun y hy => by simpa only [one_mul] using (hm y hy).mv (hu y hy)

lemma bil (hm : Flat K x m) (hu : Flat K x u) (hv : Flat K x v) :
    Flat K x (fun y => (m y).bil (u y) (v y)) :=
  fun y hy => by simpa only [one_mul] using (hm y hy).bil (hu y hy) (hv y hy)

lemma adj (hm : Flat K x m) (i j : Fin 4) :
    Flat K x (fun y => (m y).toMatrix.adjugate i j) := by
  simp only [Matrix.adjugate_apply]
  let M : ℋ (E → Mat 4) := fun y => (m y).toMatrix.updateRow j (Pi.single i 1)
  suffices h : Flat K x M from h.det
  refine pi (fun k => ?_)
  by_cases he : k = j
  · subst k
    simp only [M, Matrix.updateRow_self]
    exact const _
  · simp only [M, Matrix.updateRow_ne he]
    exact hm.apply k

lemma mat_inv [Fintype α] (hm : Flat K x m) (hx : K.Lo 0 (m x).det) :
    Flat K x (fun y => (m y).inv) := by
  refine pi (fun i => pi (fun j => ?_))
  simp only [Mat.inv, Matrix.inv_def, Ring.inverse_eq_inv]
  exact (hm.det.inv hx).mul (hm.adj i j)

end Flat
end

-- end internal

namespace Regular

variable {T : ℋ Trio} (h : Regular K T)
include h

-- begin internal

-- Arbitrary axes for data-variable calculus.

local instance : Axes (Mat 4) (Fin (Module.finrank ℝ (Mat 4))) :=
  Axes.ofBasis (Module.finBasis ℝ (Mat 4))

/- Magnitudes in preparation for dividing by C. -/

lemma magnitudes :
    K.Bd 0 T.g.inv ∧ K.Mag 0 (T.dot T.A T.B) ∧ K.Mag 0 (T.dot T.A T.k) ∧
    K.Mag 0 (T.dot T.B T.k) := by
  have f := Flat.id h.bd
  have u := f.fst.mat_inv h.det
  have a := f.snd.fst
  have b := f.snd.snd.fst
  have k := f.snd.snd.snd
  exact ⟨u.val, ⟨(u.bil a b).val, h.AB⟩, ⟨(u.bil a k).val, h.Ak⟩, ⟨(u.bil b k).val, h.Bk⟩⟩

lemma mag_factor (i : Bool) : K.Mag 0 (T.factor i) := by
  cases i <;>
    simp only [factor, Bool.not_false, Bool.not_true, beam] <;>
    dominance only [h.magnitudes]

-- end internal

public theorem mag_C : K.Mag 0 T.C := /-impl-/ by
  unfold C
  dominance only [h.magnitudes]

-- begin internal

/- Geometry is flat in the data. -/

section
omit h
variable [Fintype α] {t : ℋ (E → Trio)}
    (hf : Flat K x t) (ht : Regular K (t x))
include ht hf

lemma inv_flat : Flat K x (fun y => (t y).g.inv) :=
  hf.fst.mat_inv ht.det

lemma C_flat : Flat K x (fun y => (t y).C) := by
  have hu := inv_flat hf ht
  have a := hf.snd.fst
  have b := hf.snd.snd.fst
  have k := hf.snd.snd.snd
  exact (((Flat.const (-2 : ℝ)).mul (hu.bil a k)).mul (hu.bil b k)).div (hu.bil a b) ht.AB

lemma ax_flat (i : Bool) : Flat K x (fun y => (t y).axisPart i) := by
  have hu := inv_flat hf ht
  have a := hf.snd.fst
  have b := hf.snd.snd.fst
  have k := hf.snd.snd.snd
  have bm (j : Bool) : Flat K x (fun y => (t y).beam j) := by cases j; exact a; exact b
  exact ((hu.bil (bm _) k).div (hu.bil a b) ht.AB).smul (bm i)

lemma frame_flat : Flat K x (fun y => (t y).frame) := by
  have a := ax_flat hf ht false
  have b := ax_flat hf ht true
  have h0 : Flat K x (fun y => (t y).e0) := a.add b
  have h1 : Flat K x (fun y => (t y).e1) := hf.snd.snd.snd.sub h0
  have h3 : Flat K x (fun y => (t y).e3) := a.sub b
  have m : Flat K x (fun y => (t y).three) := by
    apply Flat.pi
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact Flat.const (0 : X 4)
    · exact h3
  have g : Flat K x (fun y => (t y).g) := hf.fst
  have n : Flat K x (fun y => (t y).normal) :=
    g.mv (Flat.pi (fun i => m.adj i 2))
  have pos := ht.good.mono (fun h => neg_pos.mpr h.lorentz.det_neg)
  have d := g.det.neg.sqrt_pos (by dominance only [ht.det]) pos
  have h2 : Flat K x (fun y => (t y).e2) :=
    ((d.mul (C_flat hf ht)).inv (by dominance only [ht.det, pos, ht.mag_C])).smul n
  apply Flat.pi
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

lemma part_flat {xy : ℋ (E → X 2)} (hx : Flat K x xy) (i : Bool) :
    Flat K x (fun y => (t y).part (xy y) i) := by
  have h := frame_flat hf ht
  have u : Flat K x (fun y => Xcoord (xy y) i) := by
    cases i
    · exact hx.apply 0
    · exact (Flat.const (1 : ℝ)).sub (hx.apply 0)
  have v : Flat K x (fun y => Ycoord (xy y) i) := by
    cases i
    · exact hx.apply 1
    · exact (hx.apply 1).neg
  exact ((ax_flat hf ht i).add (u.smul (h.apply 1))).add (v.smul (h.apply 2))

lemma read_flat {v : ℋ (E → X 4)} (hv : Flat K x v) :
    Flat K x (fun y => (t y).read (v y)) := by
  have h := frame_flat hf ht
  have u := inv_flat hf ht
  have c := C_flat hf ht
  apply Flat.pi
  intro i
  fin_cases i
  · exact (u.bil (h.apply 1) hv).div c ht.mag_C.lo
  · exact (u.bil (h.apply 2) hv).div c ht.mag_C.lo

end

lemma split_flat {xy : ℋ (X 2)} (hx : K.Bd 0 xy) (i : Bool) :
    Flat K (T, xy) (fun p => p.1.part p.2 i) := by
  have b : K.Bd 0 (T, xy) := h.bd.prodMk hx
  have w := Flat.id b
  exact part_flat w.fst h w.snd i

lemma part_close_both {S : ℋ Trio} {x y : ℋ (X 2)} (hx : K.Bd 0 x) (i : Bool)
    {d : ℝ} (hd : d < 0) (hS : K.Bd d (S - T)) (hy : K.Bd d (y - x)) :
    K.Bd d (S.part y i - T.part x i) :=
  (h.split_flat hx i).close (y := (S, y)) hd (hS.prodMk hy)

-- end internal

/-! ### Consequences -/

section
omit h
variable {f : ℋ (E → Trio)} {xy : ℋ (E → X 2)} {c : α → ℝ}

public theorem sym_frame (hg : Regular K (f x)) (hf : K.ASym c 0 f x) :
    K.ASym c 0 (fun y => (f y).frame) x := /-impl-/
  (frame_flat (Flat.id hg.bd) hg).asym (g := f) hf

public theorem sym_part (hg : Regular K (f x)) (hf : K.ASym c 0 f x)
    (hx : K.ASym c 0 xy x) (i : Bool) :
    K.ASym c 0 (fun y => (f y).part (xy y) i) x := /-impl-/ by
  have both := hf.prodMk hx
  have b : K.Bd 0 (xy x) := by dominance only [hx.val]
  exact (hg.split_flat b i).asym (g := fun y => (f y, xy y)) both

end

public theorem bd_read {a : ℋ (X 4)} (ha : K.Bd 0 a) : K.Bd 0 (T.read a) := /-impl-/ by
  have b : K.Bd 0 (T, a) := h.bd.prodMk ha
  have w := Flat.id b
  exact (read_flat w.fst h w.snd).val

public theorem bd_part {xy : ℋ (X 2)} (hx : K.Bd 0 xy) (i : Bool) :
    K.Bd 0 (T.part xy i) := /-impl-/
  (h.split_flat hx i).val

public theorem part_close {S : ℋ Trio} {xy : ℋ (X 2)} (hx : K.Bd 0 xy) (i : Bool)
    {d : ℝ} (hd : d < 0) (hS : K.Bd d (T - S)) : K.Bd d (T.part xy i - S.part xy i) := /-impl-/ by
  have a := h.part_close_both (S := S) (y := xy) hx i hd (by simpa using hS.neg)
    (by simp only [sub_self]; dominance)
  simpa using a.neg

end Regular
end

/-! ## Split box margins -/

-- begin internal

def Q (x : X 2) (i : Bool) : ℝ :=
  Xcoord x i * Xcoord x i + Ycoord x i * Ycoord x i

lemma mag_Icc (K : Scale) {a b : ℝ} {x : ℋ ℝ} (ha : 0 < a) (hx : Ev (x ∈ Set.Icc a b)) :
    K.Mag 0 x := by
  have lo : Ev (‖a‖ ≤ ‖x‖) :=
    hx.mono fun h => by rw [Real.norm_of_nonneg ha.le]; exact h.1.trans (le_abs_self _)
  have hi : Ev (‖x‖ ≤ ‖b‖) :=
    hx.mono fun h => by rw [Real.norm_of_nonneg (ha.le.trans h.1)]; exact h.2.trans (le_abs_self _)
  dominance

lemma mag_coord (K : Scale) {x : ℋ (X 2)} (hx : Ev (Box x)) (i : Fin 2) : K.Mag 0 (x i) :=
  mag_Icc K (by norm_num) (hx.mono fun h => h i)

lemma mag_Q (K : Scale) {x : ℋ (X 2)} (hx : Ev (Box x)) (i : Bool) : K.Mag 0 (Q x i) := by
  cases i <;> simp only [Q, Xcoord, Ycoord, ← pow_two] <;>
    dominance! only [mag_coord K hx 0, mag_coord K hx 1]

lemma bd_xy (K : Scale) {x : ℋ (X 2)} (hx : Ev (Box x)) : K.Bd 0 x :=
  Scale.Bd.pi (fun i => (mag_coord K hx i).bd)

-- end internal

public theorem Regular.mag_part {T : ℋ Trio} (h : Regular K T) {xy : ℋ (X 2)}
    (hx : Ev (Box xy)) (i : Bool) :
    K.Mag 0 (T.dot (T.part xy i) (T.part xy i)) := /-impl-/ by
  have eq : Ev (T.dot (T.part xy i) (T.part xy i) = T.C * Q xy i) :=
    h.good.mono fun hg => hg.dot_part _ _ _
  dominance only [eq, h.mag_C, mag_Q K hx i]

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Trio
