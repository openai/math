module
public import OAI.NumberTheory.BSD.C07.Trial.Euler.Leg
public import OAI.NumberTheory.BSD.C07.Melt.Coin
import OAI.NumberTheory.BSD.C06.Poly.Calc

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07.Trial.EulerProof

open EP MeasureTheory

local notation "Base" => ℝ × ℝ

def Integrates (μ : Measure Base) : Prop :=
  ∀ {f : Base → ℝ}, Continuous f → Integrable f μ

def cream (d : Dial) (g : Option ℝ) (i j : ℚ) (z : Base) : ℝ :=
  g.elim ((d.a + i) * (d.c + j))
    (fun e => d.D e z.1 z.2 * ((d.c + j) + Real.exp z.1 * (d.a + i)))

lemma cream_some (d : Dial) (e : ℝ) (i j : ℚ) (z : Base) :
    cream d e i j z =
      d.D e z.1 z.2 * ((d.c + j) + Real.exp z.1 * (d.a + i)) := rfl

lemma cream_cont (d : Dial) (g : Option ℝ) (i j : ℚ) :
    Continuous (cream d g i j) := by
  cases g with
  | none => exact continuous_const
  | some e =>
    unfold cream
    simp only [Option.elim_some, Dial.D]
    fun_prop (disch := intros; positivity)

lemma blend_cream (d : Dial) (g : Option ℝ) (z : Base) :
    blend d (fun i j => cream d g i j z) = 64 * d.a * d.c * d.pulse g z := by
  cases g with
  | none =>
    simp only [blend, cream, Option.elim_none, Dial.pulse_none, Dial.a, Dial.c,
      Rat.cast_zero, add_zero]
    ring
  | some e =>
    rw [Dial.pulse_some, Dial.A, mul_div_cancel₀ _ (mul_ne_zero
      (mul_ne_zero (by norm_num) d.a_pos.ne') d.c_pos.ne')]
    simp only [blend, cream_some, Rat.cast_zero, add_zero, Dial.a, Dial.c]
    ring

lemma blend_congr (d : Dial) {f g : ℚ → ℚ → ℝ}
    (h : ∀ {i j}, 0 ≤ i → 0 ≤ j → f i j = g i j) :
    blend d f = blend d g := by
  rw [blend, blend, h le_rfl le_rfl, h d.aq_pos.le le_rfl, h le_rfl d.cq_pos.le,
    h d.aq_pos.le d.cq_pos.le]

lemma blend_mul_right (d : Dial) (f : ℚ → ℚ → ℝ) (c : ℝ) :
    blend d (fun i j => f i j * c) = blend d f * c := by
  unfold blend
  simp only [add_mul, mul_assoc]

lemma blend_mul (d : Dial) (f : ℚ → ℚ → ℝ) (c : ℝ) :
    blend d (fun i j => c * f i j) = c * blend d f := by
  simp_rw [mul_comm c, blend_mul_right]

variable {μ : Measure Base} {P : Poly} {W : Width} {K : ℝ} {r r' : Rig}
variable {d d' : Dial} {g : Option ℝ} {e e' : ℝ}

lemma blend_integral (d : Dial) (f : ℚ → ℚ → Base → ℝ)
    (h : ∀ i j, Integrable (f i j) μ) :
    blend d (fun i j => ∫ z, f i j z ∂μ) = ∫ z, blend d (fun i j => f i j z) ∂μ := by
  unfold blend
  have h₁ := (h 0 0).const_mul (2 - 2 * (δ : ℝ))
  have h₂ := ((h d.aq 0).fun_add (h 0 d.cq)).const_mul (2 * (δ : ℝ) - (δ : ℝ)^2)
  have h₃ := (h d.aq d.cq).const_mul (2 * (δ : ℝ)^2)
  rw [integral_add (h₁.fun_add h₂) h₃, integral_add h₁ h₂]
  simp only [integral_const_mul, integral_add (h _ _) (h _ _)]

/-- One trial: `cream` density to unsigned shifted volume. -/
lemma single (hm : Integrates μ)
    (h : Steep r P W (fun i j => d.a⁻¹ * ∫ z, cream d g i j z ∂μ)) :
    ∑ σ, P (W + r.step d σ) = 2 * (64 * d.c) * ∫ z, d.pulse g z ∂μ := by
  rw [h.sum, blend_mul, blend_integral _ _ (fun i j => hm (cream_cont d g i j))]
  simp_rw [blend_cream, integral_const_mul]
  field_simp [d.a_pos.ne']

/-- One trial weighted diagonal law. -/
structure CupLaw (μ : Measure Base) (K : ℝ) (P : Poly) (W : Width)
    (r : Rig) (d : Dial) (e : ℝ) (X : Base → ℝ) : Prop where
  hm : Integrates μ
  cont : Continuous X
  diag {i j : ℚ} (hi : 0 ≤ i) (hj : 0 ≤ j) :
    P (W + r.diag i j) = K * ∫ z, cream d e i j z * X z ∂μ

namespace CupLaw

variable {X : Base → ℝ}
variable (h : CupLaw μ K P W r d e X)
include h

lemma blend_eq :
    (brew r d • P) W =
      (K * (64 * d.a * d.c)) * ∫ z, d.pulse e z * X z ∂μ := by
  rw [brew_apply, blend_congr d (fun hi hj => h.diag hi hj), blend_mul,
    blend_integral d (fun i j z => cream d e i j z * X z)
      (fun _ _ => h.hm ((cream_cont ..).mul h.cont))]
  simp_rw [blend_mul_right, blend_cream, mul_assoc (64 * d.a * d.c),
    integral_const_mul]
  exact (mul_assoc ..).symm

private lemma diff {i j i' j' : ℚ}
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hi' : 0 ≤ i') (hj' : 0 ≤ j')
    {f : Base → ℝ} (hf : ∀ z, cream d e i j z - cream d e i' j' z = f z) :
    P (W + r.diag i j) - P (W + r.diag i' j') = K * ∫ z, f z * X z ∂μ := by
  have hx (i j : ℚ) : Integrable (fun z => cream d e i j z * X z) μ :=
    h.hm ((cream_cont ..).mul h.cont)
  rw [h.diag hi hj, h.diag hi' hj', ← mul_sub, ← integral_sub (hx ..) (hx ..)]
  simp_rw [← sub_mul, hf]

lemma vert :
    (u r.y.row • P) W =
      K * ∫ z, Real.exp z.1 * d.D e z.1 z.2 * X z ∂μ := by
  have hv := h.diff (zero_le_one) le_rfl le_rfl le_rfl
    (f := fun z => Real.exp z.1 * d.D e z.1 z.2) (fun z => by
      simp only [cream_some, Rat.cast_zero, Rat.cast_one, add_zero]; ring)
  rw [u_eq (.axis _), sub_smul, Poly.sub_apply, one_smul, shift_apply']
  simpa only [Rat.cast_zero,Rat.cast_one,Rig.diag,zero_smul,one_smul,add_zero] using hv

private lemma horiz' {i : ℚ} (hi : 0 ≤ i) :
    (u r.z.row • P) (W + (i : ℝ) • FMat.outer r.y.row) =
      K * ∫ z, d.D e z.1 z.2 * X z ∂μ := by
  have hv := h.diff hi zero_le_one hi le_rfl
    (f := fun z => d.D e z.1 z.2) (fun z => by
      simp only [cream_some, Rat.cast_zero, Rat.cast_one, add_zero]; ring)
  rw [u_eq (.axis _), sub_smul, Poly.sub_apply, one_smul, shift_apply', add_assoc]
  simpa only [Rat.cast_zero,Rat.cast_one,Rig.diag,zero_smul,one_smul,add_zero] using hv

lemma horiz :
    (u r.z.row • P) W =
      K * ∫ z, d.D e z.1 z.2 * X z ∂μ := by
  simpa only [Rat.cast_zero, zero_smul, add_zero] using h.horiz' le_rfl

lemma zero :
    ((u r.y.row * u r.z.row) • P) W = 0 := by
  rw [mul_smul, u_eq (.axis r.y), sub_smul, Poly.sub_apply, one_smul, shift_apply',
    h.horiz, sub_eq_zero]
  simpa only [Rat.cast_one, one_smul] using h.horiz' zero_le_one

end CupLaw

def squares (r r' : Rig) : Op :=
  (u r.y.row + u r'.y.row) * (u r.z.row + u r'.z.row)

def bracket (r r' : Rig) : Op :=
  EP.e r.z.row r'.z.row * EP.e r.y.row r'.y.row

def Mix (P : Poly) (r r' : Rig) : Prop :=
  ∀ t : ℤˣ,
    (u (((t : ℤ) : ℂ) • r.y.row + r'.y.row) *
     u (((t : ℤ) : ℂ) • r.z.row + r'.z.row)) • P = 0

lemma Mix.solve (h : Mix P r r') :
    bracket r r' • P = -(squares r r' • P) := by
  have hp := h 1
  have hn := h (-1)
  simp only [Units.val_neg,Units.val_one,Int.cast_neg,Int.cast_one,
    one_smul,neg_smul,u_add,u_neg,e_neg_left] at hp hn
  have hj := congrArg₂ (· + ·) hp hn
  rw [add_zero, ← add_smul] at hj
  have he : (2 : ℝ) • ((bracket r r' + squares r r') • P) = 0 := by
    rw [two_smul, ← add_smul]
    convert hj using 2
    unfold bracket squares
    ring
  rw [eq_neg_iff_add_eq_zero, ← add_smul]
  exact (smul_eq_zero.mp he).resolve_left (by norm_num)

structure TwoLaw (μ : Measure Base) (K : ℝ) (P : Poly) (W : Width)
    (r r' : Rig) (d d' : Dial) (e e' : ℝ) : Prop where
  hm : Integrates μ
  diag {i j i' j' : ℚ} (hi : 0 ≤ i) (hj : 0 ≤ j)
    (hi' : 0 ≤ i') (hj' : 0 ≤ j') :
    P (W + r.diag i j + r'.diag i' j') =
      K * ∫ z, cream d e i j z * cream d' e' i' j' z ∂μ

namespace TwoLaw

variable (h : TwoLaw μ K P W r r' d d' e e')
include h

lemma swap : TwoLaw μ K P W r' r d' d e' e where
  hm := h.hm
  diag hi hj hi' hj' := by
    rw [add_right_comm, h.diag hi' hj' hi hj]
    simp_rw [mul_comm (cream d e ..)]

lemma right {i j : ℚ} (hi : 0 ≤ i) (hj : 0 ≤ j) :
    CupLaw μ K P (W + r.diag i j) r' d' e' (cream d e i j) where
  hm := h.hm
  cont := cream_cont ..
  diag hi' hj' := by
    rw [h.diag hi hj hi' hj']
    simp_rw [mul_comm (cream d e ..)]

lemma right_zero :
    ((u r'.y.row * u r'.z.row) • P) W = 0 := by
  simpa only [Rat.cast_zero,Rig.diag,zero_smul,add_zero] using (h.right le_rfl le_rfl).zero

lemma right_brew :
    CupLaw μ (K * (64 * d'.a * d'.c)) (brew r' d' • P) W r d e (d'.pulse e') where
  hm := h.hm
  cont := d'.pulse_continuous e'
  diag hi hj := by
    rw [(h.right hi hj).blend_eq]
    simp_rw [mul_comm (d'.pulse ..)]

lemma right_horizontal :
    CupLaw μ K (u r'.z.row • P) W r d e (fun z => d'.D e' z.1 z.2) where
  hm := h.hm
  cont := by unfold Dial.D; fun_prop (disch := intros; positivity)
  diag hi hj := by
    rw [(h.right hi hj).horiz]
    simp_rw [mul_comm (d'.D ..)]

lemma cross :
    ((u r.y.row * u r'.z.row) • P) W =
      K * ∫ z, Real.exp z.1 * d.D e z.1 z.2 * d'.D e' z.1 z.2 ∂μ := by
  rw [mul_smul,h.right_horizontal.vert]

lemma bracket_eq (hm : Mix P r r') :
    (bracket r r' • P) W =
      (-2 * K) * ∫ z, Real.exp z.1 * d.D e z.1 z.2 * d'.D e' z.1 z.2 ∂μ := by
  rw [hm.solve]
  simp only [squares, add_mul, mul_add, add_smul, Poly.neg_apply, Poly.add_apply]
  rw [h.swap.right_zero,h.right_zero,h.cross,h.swap.cross]
  simp_rw [mul_right_comm _ (d'.D ..) (d.D ..)]
  ring

lemma brew_pair :
    ((brew r d * brew r' d') • P) W =
      (K * d.a * d'.a * d.c * d'.c * 64 * 64) *
      ∫ z, d.A e z.1 z.2 * d'.A e' z.1 z.2 ∂μ := by
  rw [mul_smul, h.right_brew.blend_eq]
  simp only [Dial.pulse_some]
  congr 1
  ring

end TwoLaw

lemma coef_eq (d : Dial) : coef d = d.b * 64 * d.a * d.c := by
  rw [coef, Dial.b, d.a_eq, d.c_eq]
  have hr := d.r_pos
  have hs := d.s_pos
  field_simp

lemma TwoLaw.scaleV (h : TwoLaw μ K P W r r' d d' e e') (hm : Mix P r r') :
    (4 * coef d * coef d') * (-2 * (bracket r r' • P) W) =
      16 * d.b * d'.b * (K * d.a * d'.a * d.c * d'.c * 64 * 64) *
      ∫ z, Real.exp z.1 * d.D e z.1 z.2 * d'.D e' z.1 z.2 ∂μ := by
  rw [coef_eq d, coef_eq d', h.bracket_eq hm]
  ring

end OAI.NumberTheory.BSD.C07.Trial.EulerProof
