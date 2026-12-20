module

public import OAI.NumberTheory.RankCircuits.Scene
public import OAI.NumberTheory.RankCircuits.Momentum.Defs
public import OAI.NumberTheory.Transcendence.Tensor.Price

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped RealInnerProductSpace
open OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.BSD.RADCOM.Fan

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev Base := FloorSpace E
abbrev Tilt := Plane →ₗᵢ[ℝ] Base

def zen : Plane := EuclideanSpace.single 0 1
def rad : Plane := EuclideanSpace.single 1 1

def core : Base := Scene.up E
abbrev z (ι : Tilt) : Base := ι zen
abbrev r (ι : Tilt) : Base := ι rad

def slanted (ι : Tilt) : Prop :=
  core = (1/2 : ℝ) • r ι - (Real.sqrt 3 / 2) • z ι

structure Ap where
  v : ℝ
  eps : ℝ
  v_pos : 0 < v
  eps_pos : 0 < eps
  v_le : v ≤ 1/100
  eps_le : eps ≤ 1/4

namespace Ap

variable (A : Ap)

/-- Wedge edge slopes. -/
def left : ℝ := -(A.eps * A.v / (1-A.eps))
def right : ℝ := (1+A.eps) * A.v

def wedge (ι : Tilt) : Set Base :=
  {q | A.left * ⟪r ι, q⟫ < ⟪z ι, q⟫ ∧ ⟪z ι, q⟫ < A.right * ⟪r ι, q⟫}

/-- Source-band scale factors. -/
def lo : ℝ := 1/2 - 2*A.v
def hi : ℝ := 1/2 + 2*A.v

/-- Gaussian content in direction d. -/
def content (ι : Tilt) (d : Base) : ℝ :=
  Real.sqrt (2 * Real.pi) *
    ∫ q in A.wedge ι, ⟪d, q⟫ ∂(ProbabilityTheory.stdGaussian Base)

/-- Wedge mass in *core* coordinates. -/
def mass (ι : Tilt) : ℝ := A.content ι core

end Ap

/-- One sampling grid, common to all requests. -/
structure Grid where
  n : ℕ
  pos : 0 < n
  tilt : Fin n → Tilt
  slanted (i) : slanted (tilt i)

instance (g : Grid) : NeZero g.n := ⟨g.pos.ne'⟩

/-- Anti-concentration guarantee for sampling the given aperture. -/
def Grid.Fits (g : Grid) (C : ℝ) (A : Ap) : Prop :=
  ∀ q : Base, (Nat.card {i // q ∈ A.wedge (g.tilt i)} : ℝ) ≤ g.n * (C * A.v)

/-! ## Elementary pointwise geometry -/

@[simp] lemma norm_zen : ‖zen‖ = 1 := by simp [zen]
@[simp] lemma norm_rad : ‖rad‖ = 1 := by simp [rad]
@[simp] lemma inner_rad_zen : ⟪rad, zen⟫ = 0 := by
  simp [rad, zen, EuclideanSpace.inner_single_left]
@[simp] lemma inner_zen_rad : ⟪zen, rad⟫ = 0 := real_inner_comm .. |>.trans inner_rad_zen

lemma norm_r (ι : Tilt) : ‖r ι‖ = 1 := by simp [r]
lemma norm_z (ι : Tilt) : ‖z ι‖ = 1 := by simp [z]
lemma inner_r_z (ι : Tilt) : ⟪r ι, z ι⟫ = 0 := by simp [r, z]
lemma inner_z_r (ι : Tilt) : ⟪z ι, r ι⟫ = 0 := by simp [r, z]

@[simp] lemma norm_core : ‖core‖ = 1 := by
  simp [core, Scene.up]
lemma inner_core (q : Base) : ⟪core, q⟫ = q.fst := by
  simp [WithLp.prod_inner_apply, core, Scene.up]

lemma slanted.eq {ι : Tilt} (h : slanted ι) (q : Base) :
    q.fst = 1/2 * ⟪r ι, q⟫ - Real.sqrt 3 / 2 * ⟪z ι, q⟫ := by
  rw [← inner_core, h, inner_sub_left, real_inner_smul_left, real_inner_smul_left]

namespace Ap

variable (A : Ap)

lemma pos : 0 < 1 - A.eps := by linarith [A.eps_le]

lemma third_le_lo : 1/3 ≤ A.lo := by unfold lo; linarith [A.v_le]
lemma lo_pos : 0 < A.lo := lt_of_lt_of_le (by norm_num) A.third_le_lo
lemma lo_lt_hi : A.lo < A.hi := by unfold lo hi; linarith [A.v_pos]
lemma hi_pos : 0 < A.hi := A.lo_pos.trans A.lo_lt_hi

lemma left_neg : A.left < 0 :=
  neg_neg_of_pos (div_pos (mul_pos A.eps_pos A.v_pos) A.pos)

lemma neg_left_le : -A.left ≤ (2*A.eps)*A.v := by
  rw [left, neg_neg, div_le_iff₀ A.pos, mul_assoc 2, mul_right_comm]
  -- compare via 1 ≤ 2*(1-eps)
  calc
    _ = 1 * (A.eps * A.v) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [A.eps_le])
      (mul_pos A.eps_pos A.v_pos).le

lemma right_pos : 0 < A.right :=
  mul_pos (by linarith [A.eps_pos]) A.v_pos

lemma right_le : A.right ≤ 2*A.v :=
  mul_le_mul_of_nonneg_right (by linarith [A.eps_le]) A.v_pos.le

lemma neg_left_le_right : -A.left ≤ A.right :=
  A.neg_left_le.trans (mul_le_mul_of_nonneg_right (by linarith [A.eps_le]) A.v_pos.le)

lemma slope_lt : A.left < A.right := A.left_neg.trans A.right_pos

lemma slope_width : A.right - A.left ≤ (1+3*A.eps)*A.v := by
  unfold right; linarith [A.neg_left_le]

lemma isOpen_wedge (ι : Tilt) : IsOpen (A.wedge ι) := by
  simp only [wedge, ofPred_and]; apply IsOpen.inter <;> apply isOpen_lt <;> fun_prop

variable {ι : Tilt} {q : Base}

lemma smul_mem_wedge {t : ℝ} (ht : 0 < t) : t • q ∈ A.wedge ι ↔ q ∈ A.wedge ι := by
  simp only [wedge, mem_ofPred_eq, real_inner_smul_right, mul_left_comm _ t, mul_lt_mul_iff_right₀ ht]

lemma r_pos (hq : q ∈ A.wedge ι) : 0 < ⟪r ι, q⟫ := by
  by_contra! h
  exact (hq.1.trans hq.2).not_ge (mul_le_mul_of_nonpos_right A.slope_lt.le h)

lemma abs_z_lt_right (hq : q ∈ A.wedge ι) : |⟪z ι, q⟫| < A.right * ⟪r ι, q⟫ :=
  abs_lt.mpr ⟨lt_of_le_of_lt (by
    rw [← neg_mul]
    exact mul_le_mul_of_nonneg_right (neg_le.mp A.neg_left_le_right) (A.r_pos hq).le)
    hq.1, hq.2⟩

lemma abs_z_lt (hq : q ∈ A.wedge ι) : |⟪z ι, q⟫| < 2*A.v * ⟪r ι, q⟫ :=
  (A.abs_z_lt_right hq).trans_le (mul_le_mul_of_nonneg_right A.right_le (A.r_pos hq).le)


lemma fst_range (hi : slanted ι) (hq : q ∈ A.wedge ι) :
    A.lo * ⟪r ι, q⟫ < q.fst ∧ q.fst < A.hi * ⟪r ι, q⟫ := by
  have hs : Real.sqrt 3 / 2 ≤ 1 := by
    have e : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    linarith
  have : |Real.sqrt 3 / 2 * ⟪z ι, q⟫| < 2*A.v * ⟪r ι, q⟫ := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.sqrt 3 / 2)]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs).trans_lt (A.abs_z_lt hq)
  rw [hi.eq, lo, Ap.hi]
  constructor <;> linarith [abs_lt.mp this]

lemma fst_pos (hi : slanted ι) (hq : q ∈ A.wedge ι) : 0 < q.fst :=
  (mul_pos A.lo_pos (A.r_pos hq)).trans (A.fst_range hi hq).1

lemma r_lt (hi : slanted ι) (hq : q ∈ A.wedge ι) : ⟪r ι, q⟫ < 3*q.fst := by
  have := (mul_le_mul_of_nonneg_right A.third_le_lo (A.r_pos hq).le).trans_lt
    (A.fst_range hi hq).1
  linarith

lemma fst_band {a b : ℝ} (hi : slanted ι) (hq : q ∈ A.wedge ι)
    (hr : ⟪r ι, q⟫ ∈ Icc a b) : q.fst ∈ Ioo (A.lo * a) (A.hi * b) :=
  ⟨(mul_le_mul_of_nonneg_left hr.1 A.lo_pos.le).trans_lt (A.fst_range hi hq).1,
    (A.fst_range hi hq).2.trans_le (mul_le_mul_of_nonneg_left hr.2 A.hi_pos.le)⟩

variable {D T : ℝ}

private lemma f_expr (ι : Tilt) (q : Base) (h : A.v * D = T) :
    (1-A.eps) * (D * ⟪z ι, q⟫) + A.eps * (T * ⟪r ι, q⟫) =
    ((1-A.eps)*D) * (⟪z ι, q⟫ - A.left * ⟪r ι, q⟫) := by
  have hx : -(1-A.eps) * A.left = A.eps*A.v := by
    unfold left
    rw [neg_mul_neg, mul_div_cancel₀ _ A.pos.ne']
  subst T
  linear_combination -D * ⟪r ι, q⟫ * hx


lemma abs_Dz (hD : 0 < D) (h : A.v * D = T) (hq : q ∈ A.wedge ι) :
    |D * ⟪z ι, q⟫| < 2*T * ⟪r ι, q⟫ := by
  rw [abs_mul, abs_of_pos hD]
  calc
    _ < D * (2*A.v * ⟪r ι, q⟫) := mul_lt_mul_of_pos_left (A.abs_z_lt hq) hD
    _ = _ := by rw [← h]; ring

lemma f_pos (hD : 0 < D) (h : A.v * D = T) (hq : q ∈ A.wedge ι) :
    0 < (1-A.eps) * (D * ⟪z ι, q⟫) + A.eps * (T * ⟪r ι, q⟫) := by
  rw [A.f_expr _ _ h]
  exact mul_pos (mul_pos A.pos hD) (sub_pos.mpr hq.1)

lemma f_lt (hD : 0 < D) (h : A.v * D = T) (hq : q ∈ A.wedge ι) :
    (1-A.eps) * (D * ⟪z ι, q⟫) + A.eps * (T * ⟪r ι, q⟫) < 2*T * ⟪r ι, q⟫ := by
  have hT : 0 < T := h ▸ mul_pos A.v_pos hD
  linarith [
    mul_lt_mul_of_pos_left (abs_lt.mp (A.abs_Dz hD h hq)).2 A.pos,
    mul_pos A.eps_pos (mul_pos hT (A.r_pos hq))]

lemma gap (hi : slanted ι) (hD : 0 < D) (h : A.v * D = T) {M : ℝ} (hM : T ≤ M)
    (hq : q ∈ A.wedge ι) :
    (1-A.eps) * (D * ⟪z ι, q⟫) + A.eps * (T * ⟪r ι, q⟫) ≤
        -(D * ⟪z ι, q⟫) + 32*M*q.fst ∧
    -(D * ⟪z ι, q⟫) + 32*M*q.fst ≤ 64*M*q.fst := by
  have hT : 0 < T := h ▸ mul_pos A.v_pos hD
  have h1 := mul_lt_mul_of_pos_left (A.r_lt hi hq) hT
  have h2 := mul_le_mul_of_nonneg_right hM (A.fst_pos hi hq).le
  have h3 := mul_pos hT (A.fst_pos hi hq)
  constructor <;> linarith [A.f_lt hD h hq, abs_lt.mp (A.abs_Dz hD h hq)]

lemma f_off (hD : 0 < D) (h : A.v * D = T) (hq : q ∉ A.wedge ι) :
    (1-A.eps) * (D * ⟪z ι, q⟫) + A.eps * (T * ⟪r ι, q⟫) ≤
    ((1-A.eps^2/2) * (D * ⟪z ι, q⟫))⁺ := by
  rcases le_or_gt ⟪z ι, q⟫ (A.left * ⟪r ι, q⟫) with hz | hz
  · rw [A.f_expr _ _ h]
    exact (mul_nonpos_of_nonneg_of_nonpos (mul_pos A.pos hD).le (sub_nonpos.mpr hz)).trans
      (posPart_nonneg _)
  refine le_trans ?_ (le_posPart _)
  suffices A.eps * (T * ⟪r ι, q⟫) ≤ (A.eps-A.eps^2/2) * (D * ⟪z ι, q⟫) by
    linarith
  have hn : 0 ≤ A.eps-A.eps^2/2 := by
    linarith [A.eps_pos, mul_pos A.eps_pos A.pos]
  have hT : 0 < T := h ▸ mul_pos A.v_pos hD
  rcases le_total ⟪r ι, q⟫ 0 with hr | hr
  · have hz0 := (mul_nonneg_of_nonpos_of_nonpos A.left_neg.le hr).trans_lt hz
    exact (mul_nonpos_of_nonneg_of_nonpos A.eps_pos.le
      (mul_nonpos_of_nonneg_of_nonpos hT.le hr)).trans (mul_nonneg hn (mul_pos hD hz0).le)
  have hrz : A.right * ⟪r ι, q⟫ ≤ ⟪z ι, q⟫ :=
    le_of_not_gt (fun h' => hq ⟨hz, h'⟩)
  calc
    _ ≤ ((A.eps-A.eps^2/2)*(1+A.eps)) * (T * ⟪r ι, q⟫) :=
      mul_le_mul_of_nonneg_right (by
        linarith [mul_pos (sq_pos_of_pos A.eps_pos) A.pos]) (mul_nonneg hT.le hr)
    _ = (A.eps-A.eps^2/2) * (D * (A.right * ⟪r ι, q⟫)) := by rw [← h, right]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrz hD.le) hn

end Ap
end OAI.NumberTheory.BSD.RADCOM.Fan
