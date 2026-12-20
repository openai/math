module

public import OAI.NumberTheory.BSD.RADCOM.C05.Frames.Flat
public import OAI.NumberTheory.BSD.RADCOM.C05.Frames.Hat

/-!
# Matrix directions from signs

The sign perturbation directions Q are rank-one projectors summing uniformly
to a multiple of I. We need superadditivity when adding all these directions;
we give a finite bound for the loss. The bound is quite wasteful (all subsets
of the sign cube) but it's needed to be small only for fixed size, and
only after averaging over Gaussian columns.

-/

@[expose] public section
noncomputable section

open Filter
open scoped RealInnerProductSpace Topology

namespace OAI.NumberTheory.BSD.RADCOM.Frames

open OAI.NumberTheory.BSD.RADCOM.Gauss OAI.NumberTheory.RankCircuits.Growth

universe u v w

open Room Arena.Valid
open scoped Fast Matrix Matrix.Norms.Frobenius Gauss.SignMetric MatMeasure

variable {κ : Bool → ℝ} {m : ℕ}

/-! ## Directions -/

open PermCharge

def signUnit (q : Sign m) := (Real.sqrt m)⁻¹ • signVec q

def dir (q : Sign m) : Mat m := outer (signUnit q)

@[fun_prop] theorem ple_dir : Pleasant (dir (m := m)) := .finite _

theorem signVec_dot (q : Sign m) : signVec q ⬝ᵥ signVec q = m := by
  simp [dotProduct]

theorem signUnit_dot (hm : 0 < m) (q : Sign m) : signUnit q ⬝ᵥ signUnit q = 1 := by
  rw [signUnit, smul_dotProduct, dotProduct_smul, signVec_dot, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, ← sq, inv_pow, Real.sq_sqrt (by positivity), inv_mul_cancel₀ (by positivity)]

theorem dir_norm (hm : 0 < m) (q : Sign m) : ‖dir q‖ = 1 :=
  outer_norm (signUnit_dot hm q)

theorem dir_psd (q : Sign m) : (dir q).PosSemidef := outer_psd _

theorem dir_symm (q : Sign m) : (dir q).IsSymm := outer_symm _

theorem avg_outer_sign : avg (signLaw m) (fun q => outer (signVec q)) = 1 := by
  ext i j
  calc
    _ = avg (signLaw m) (fun q => outer (signVec q) i j) :=
      (avg_linear _ (Matrix.entryLinearMap ℝ ℝ i j) _).symm
    _ = _ := by rw [Matrix.one_apply]; exact sign_snd ..

theorem dir_outer (q : Sign m) :
    dir q = (m : ℝ)⁻¹ • outer (signVec q) := by
  rw [dir, signUnit, outer, Matrix.smul_vecMulVec, Matrix.vecMulVec_smul,
    smul_smul, ← sq, inv_pow, Real.sq_sqrt (by positivity)]
  rfl

theorem avg_dir : avg (signLaw m) dir = (m : ℝ)⁻¹ • 1 := by
  rw [avg_congr dir_outer, avg_smul, avg_outer_sign]

namespace Compass

def count (m : ℕ) : ℝ := Fintype.card (Sign m)

def step (m : ℕ) : ℝ := m / count m

def chain (s : Finset (Sign m)) := ∑ q ∈ s, step m • dir q

theorem count_pos : 0 < count m := by unfold count; positivity

theorem step_nn : 0 ≤ step m :=
  div_nonneg (Nat.cast_nonneg _) count_pos.le

theorem avg_sum (F : Sign m → ℝ) :
    m * avg (signLaw m) F = ∑ q, step m * F q := by
  rw [uniform_avg_eq, smul_eq_mul, ← Finset.mul_sum, ← mul_assoc]
  rw [step, count, div_eq_mul_inv]

theorem chain_psd (s : Finset (Sign m)) : (chain s).PosSemidef :=
  Matrix.posSemidef_sum _ fun _ _ => (dir_psd _).smul step_nn

theorem chain_norm (hm : 0 < m) (s : Finset (Sign m)) : ‖chain s‖ ≤ m := by
  calc
    _ ≤ ∑ _q ∈ s, step m := norm_sum_le_of_le _ fun q _ => by
      rw [norm_smul, Real.norm_of_nonneg step_nn, dir_norm hm, mul_one]
    _ ≤ ∑ _q : Sign m, step m :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => step_nn)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← count, step,
        mul_div_cancel₀ _ count_pos.ne']

theorem chain_univ (hm : 0 < m) : chain (m := m) Finset.univ = 1 := by
  rw [chain, ← Finset.smul_sum, step, div_eq_mul_inv, mul_smul, count, ← uniform_avg_eq,
    avg_dir, smul_inv_smul₀ (by positivity)]

end Compass

/-! ## Loss -/

open Compass

namespace Arena

variable (A : Arena κ) (h : A.Grade)

/-- Sum over directions and subsets. The loss uses count² times this;
the cost for pairings with unit vectors then scales as √loss. -/
def indexLoss (C : Mat m →ₗ[ℝ] A.U) (B : Mat m) :=
  ∑ s : Finset (Sign m), ∑ q : Sign m,
    2 * (step m * A.excess h (C (B + chain s)) (C (dir q)))

def loss (C : Mat m →ₗ[ℝ] A.U) (B : Mat m) :=
  count m ^ 2 * A.indexLoss h C B

variable [A.Valid] (C : Mat m →ₗ[ℝ] A.U) (B : Mat m)

theorem indexLoss_nn : 0 ≤ A.indexLoss h C B :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (by norm_num) (mul_nonneg step_nn (A.excess_nn ..))

theorem loss_nn : 0 ≤ A.loss h C B :=
  mul_nonneg (sq_nonneg _) (A.indexLoss_nn ..)

@[fun_prop] theorem ple_loss : Pleasant (A.loss h C) := by
  unfold loss indexLoss; fun_prop

@[fun_prop] theorem ple_loss_design {r : ℕ} (f : Half r →ₗ[ℝ] Half r →ₗ[ℝ] A.U)
    {X : Type*} [PseudoMetricSpace X] [Zero X]
    {w : X → Col r m} {b : X → Mat m} (hw : Pleasant w) (hb : Pleasant b) :
    Pleasant (fun x => A.loss h (design f (w x)) (b x)) := by
  unfold loss indexLoss; fun_prop

theorem excess_step_le (s : Finset (Sign m)) (q : Sign m) :
    2 * A.excess h (C (B + chain s)) (C (step m • dir q)) ≤ A.indexLoss h C B := by
  let F s q := 2 * (step m * A.excess h (C (B + chain s)) (C (dir q)))
  have hn s q : 0 ≤ F s q :=
    mul_nonneg (by norm_num) (mul_nonneg step_nn (A.excess_nn ..))
  rw [map_smul, A.excess_smul _ step_nn]
  exact (Finset.single_le_sum (f := F s) (fun _ _ => hn ..) (Finset.mem_univ q)).trans
    (Finset.single_le_sum (f := fun s => ∑ q, F s q)
      (fun _ _ => Finset.sum_nonneg fun _ _ => hn ..) (Finset.mem_univ s))

/-- Add all sign directions. -/
theorem add_dirs (hm : 0 < m) (Y : (A.room h).F) :
    A.p h (C B) ⬝ Y + m * avg (signLaw m) (fun q => A.p h (C (dir q)) ⬝ Y) ≤
      A.p h (C (B+1)) ⬝ Y + Real.sqrt (A.loss h C B) * ‖Y‖ := by
  let F X := A.p h (C X) ⬝ Y
  let e := Real.sqrt (A.indexLoss h C B) * ‖Y‖
  have add (s : Finset (Sign m)) (q) (hq : q ∉ s) :
      F (B + chain s) + step m * F (dir q) ≤ F (B + chain (insert q s)) + e := by
    have hc : B + chain (insert q s) = B + chain s + step m • dir q := by
      unfold chain
      rw [Finset.sum_insert hq]
      abel
    have hs : step m * F (dir q) = F (step m • dir q) := by
      unfold F
      rw [map_smul, A.p_scale _ step_nn, dot_scale _ step_nn]
    rw [hc, hs]
    unfold F
    rw [map_add C (B + chain s)]
    exact (A.sector_p ..).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (A.excess_step_le ..)) (nn Y)))
  have le (s : Finset (Sign m)) :
      F B + ∑ q ∈ s, step m * F (dir q) ≤ F (B + chain s) + s.card * e := by
    induction s using Finset.induction with
    | empty => simp [chain]
    | @insert q s hq ih =>
      rw [Finset.sum_insert hq, Finset.card_insert_of_notMem hq, Nat.cast_add, Nat.cast_one]
      linarith only [ih, add s q hq]
  rw [Compass.avg_sum, loss, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq count_pos.le, mul_assoc]
  simpa only [chain_univ hm, Finset.card_univ, count] using le Finset.univ

end Arena

/-! ## Expected loss -/

namespace Plan

variable {A : Arena κ} {r : ℕ} (p : Plan A r)

/-- Explicit loss bound. -/
def lossCap (m : ℕ) (R : ℝ) :=
  count m ^ 2 * ((Fintype.card (Finset (Sign m)) : ℝ) * (count m *
    (2 * (step m * p.flatCap m (R+m)))))

theorem avg_loss [A.Valid] (hm : 0 < m)
    {B : Mat m} (hb : B.PosSemidef) {R : ℝ} (hR : ‖B‖ ≤ R) :
    avg (gauss _) (fun w => A.loss p.h (design p.cxy w) B) ≤ p.lossCap m R := by
  simp only [Arena.loss, Arena.indexLoss, avg_pull, lossCap]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  calc
    _ ≤ ∑ _s : Finset (Sign m), ∑ _q : Sign m, 2 * (step m * p.flatCap m (R+m)) := by
      refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun q _ => ?_
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (p.defect_le (signUnit_dot hm q) (hb.add (chain_psd s))
          ((norm_add_le ..).trans (add_le_add hR (chain_norm hm s)))) step_nn) (by norm_num)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, count]

end Plan

theorem Balanced.lossCap {u : Line} {A : ℕ → Arena κ} [∀ n, (A n).Valid]
    {r : ℕ → ℕ} {p : Plans A r} (b : Balanced u p) (m) (R) :
    u.g (fun n => (p n).lossCap m R) ≺ 1 := by
  gtrop u [b.flatCap m (R+m)] with [Plan.lossCap]

/-! ## Bounding the compressed slope: ingredients -/

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem sign_avg_quad (Q : QuadraticMap ℝ (Half m) E) :
    avg (signLaw m) (fun q => Q (signVec q)) = avg (gauss _) (fun x => Q x) := by
  conv_lhs => arg 2; ext q; rw [quad_pi]
  rw [gauss_quad_pi]
  simp only [avg_pull, sign_snd, ite_smul, one_smul, zero_smul]
  simp [associated_self]

theorem sign_split (Q : QuadraticMap ℝ (Param m) E) :
    avg (signLaw m) (fun q => Q (signDiag q)) +
        avg (signLaw m) (fun q => Q (signVec q, -signVec q)) =
      avg (gauss _) (fun z => Q z) + avg (gauss _) (fun z => Q z) := by
  have h (x y) : Q (x,y) + Q (x,-y) = (Q (x,0) + Q (0,y)) + (Q (x,0) + Q (0,y)) := by
    rw [show (x,y) = (x,0)+(0,y) by simp,
      show (x,-y) = (x,0)-(0,y) by simp, quad_add, quad_sub]
    abel
  have h' :
      avg (signLaw m) (fun q => Q (signVec q,0) + Q (0,signVec q)) =
        avg (gauss _) (fun z => Q z) := by
    rw [avg_add, gauss_quad_prod]
    exact congrArg₂ _ (sign_avg_quad (Q.comp (LinearMap.inl ..)))
      (sign_avg_quad (Q.comp (LinearMap.inr ..)))
  rw [← avg_add, ← h', ← avg_add]
  exact avg_congr fun q => h _ _

end

variable {A : Arena κ}

namespace Shape

variable (w : Shape A m)

/-- Bias test (from the positive-sign diagonal). -/
def bias :=
  avg (signLaw m) (fun q => w.test false (signDiag q)) +
    avg (signLaw m) (fun q => w.test true (signDiag q))

/-- Compatible design. -/
def Compatible (C : Mat m →ₗ[ℝ] A.U) : Prop :=
  ∀ q, C (dir q) = w.c (signDiag q)

theorem Compatible.hatC {w : Shape A m} {C : Mat m →ₗ[ℝ] A.U} (h : w.Compatible C) :
    w.hatC = (m : ℝ)⁻¹ • C 1 := by
  simp only [Shape.hatC, ← h _, avg_pull, avg_dir, map_smul]

end Shape

namespace Plan

variable (p : Plan A m)

def hatCal (i : Bool) :=
  avg (signLaw m) (fun q => dist (p.G i (signDiag q)) (p.pc (signDiag q)) ^ 2)

/-- Penalty for estimating the bias slope. -/
def biasCost (C : Mat m →ₗ[ℝ] A.U) :=
  8 * ((‖C 1‖ ^ 2 + A.loss p.h C 0) / (m : ℝ)^2 + (p.hatCal false + p.hatCal true))

variable [A.Valid]

omit [A.Valid] in
theorem hatCal_nn (i) : 0 ≤ p.hatCal i := unn fun _ => sq_nonneg _

theorem biasCost_nn (C) : 0 ≤ p.biasCost C := by
  have := A.loss_nn p.h C 0
  have := p.hatCal_nn false
  have := p.hatCal_nn true
  unfold biasCost
  positivity

theorem d_bias (hm : 0 < m) {C} (hc : p.Compatible C) (Y : p.R.F) :
    A.d p.h Y p.bias ≤ p.biasCost C + ‖Y‖ ^ 2 / 2 := by
  let a := avg (signLaw m) (fun q => p.pc (signDiag q) ⬝ Y)
  let r := ‖C 1‖
  let s := Real.sqrt (A.loss p.h C 0)
  have h : m * a ≤ (r + s) * ‖Y‖ := by
    have h0 : A.p p.h 0 = 0 := Room.norm_eq_zero.mp (by simp)
    have add := A.add_dirs p.h C 0 hm Y
    simp only [hc _, map_zero, h0, zeroL, zero_add] at add
    apply add.trans
    rw [add_mul, show r = ‖A.p p.h (C 1)‖ by simp [r]]
    exact add_le_add (cs ..) le_rfl
  have h' : 2 * a ≤ 8 * ((r ^ 2 + A.loss p.h C 0) / (m : ℝ)^2) + ‖Y‖^2 / 4 := by
    have ha : a ≤ (r / m + s / m) * ‖Y‖ := by
      rw [← add_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm a]
      exact h
    have hs : s ^ 2 = A.loss p.h C 0 := Real.sq_sqrt (A.loss_nn ..)
    rw [← hs, add_div (r ^ 2), ← div_pow, ← div_pow]
    linarith only [ha, sq_nonneg (r / m - ‖Y‖/8), sq_nonneg (s / m - ‖Y‖/8)]
  have d (i) :
      A.d p.h Y (avg (signLaw m) (fun q => p.test i (signDiag q))) ≤
        a + (8 * p.hatCal i + ‖Y‖^2 / 8) := by
    unfold a hatCal
    rw [← avg_linear, ← avg_const (signLaw m) (‖Y‖^2/8),
      ← avg_const_mul, ← avg_add, ← avg_add]
    refine umono fun q => (A.d_le _ (p.good_test ..) Y).trans ?_
    let x := p.G i (signDiag q)
    let y := p.pc (signDiag q)
    change x ⬝ Y ≤ y ⬝ Y + (8 * dist x y ^ 2 + ‖Y‖ ^ 2 / 8)
    linarith only [Room.diff x y Y, sq_nonneg (dist x y - ‖Y‖/4), sq_nonneg (dist x y)]
  rw [Shape.bias, map_add, biasCost]
  linarith only [d false, d true, h']

end Plan

end OAI.NumberTheory.BSD.RADCOM.Frames
