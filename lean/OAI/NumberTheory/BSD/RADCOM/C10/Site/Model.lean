module

public import OAI.NumberTheory.BSD.RADCOM.C10.Site.Geometry
public import OAI.NumberTheory.BSD.RADCOM.HMat.DetBlock
import OAI.NumberTheory.BSD.RADCOM.HMat.Tactic

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Isle

open scoped Quaternion

section algebra

variable {I J : Type} [Finite I] [Finite J]
  {S : HMat I} {D : HMat J}

theorem switch_det (hS : S.PosDef) (hD : D.PosDef) (b : QMat I J) :
    S.det * (D + S⁻¹.pull b).det = D.det * (S + D⁻¹.push b).det := by
  simpa [HMat.det, HMat.mat_inv] using
    (QMat.gdet_block hS.isUnit b (-b.adj) D.mat).symm.trans
      (QMat.gdet_block' _ _ _ hD.isUnit)

theorem switch_inv (hS : S.PosDef) (hD : D.PosDef) (b : QMat I J) :
    (S + D⁻¹.push b)⁻¹ =
      S⁻¹ - (D + S⁻¹.pull b)⁻¹.pull (b.adj * S⁻¹.mat) := by
  have ht : (D + S⁻¹.pull b).PosDef := hD.of_le (le_add_of_nonneg_right
    (HMat.pull_nonneg hS.inv.nonneg _))
  apply HMat.ext
  rw [HMat.mat_inv]
  apply QMat.inv_eq_of_mul_eq_one
  hmat [hS.mul_inv, ht.mul_inv, hD.mul_inv]

end algebra

abbrev Mat := HMat Bool
abbrev Axes := Bool ⊕ Bool

def both : Mat := (QMat.unitCol false + QMat.unitCol true).cov

def act : QMat Bool Axes := QMat.select Sum.inl

def D : HMat Axes :=
  HMat.block 1 1 (1 + (1 + both)⁻¹)

def offset : Mat := D⁻¹.push act

theorem one_both_pd : (1 + both).PosDef :=
  HMat.posDef_one.of_le (le_add_of_nonneg_right (QMat.cov_nonneg _))

theorem D_pd : D.PosDef := by
  refine HMat.posDef_block_iff.mpr ⟨HMat.posDef_one, ?_⟩
  have h1 : (1 : Mat)⁻¹ = 1 := HMat.ext QMat.inv_one
  simpa [HMat.schur, h1] using one_both_pd.inv

theorem offset_nonneg : 0 ≤ offset := HMat.push_nonneg D_pd.inv.nonneg _

theorem offset_eq : offset = (2 : ℝ) • 1 + both := by
  have he : D⁻¹ = HMat.block (1 + (1 + both)) (-(1 + both).mat) (1 + both) := by
    apply HMat.ext
    rw [HMat.mat_inv]
    apply QMat.inv_eq_of_mul_eq_one
    unfold D; hmat [one_both_pd.mul_inv]
  rw [offset, he, act]
  hmat

theorem both_apply (i j : Bool) : both i j = 1 := by
  cases i <;> cases j <;>
    simp [both, QMat.mul_apply, QMat.unitCol_apply, QMat.unitRow_apply,
      finsum_eq_sum_of_fintype]

theorem both_sq : both.mat * both.mat = (2 : ℝ) • both.mat := by
  apply QMat.ext
  intro i j
  simp [QMat.mul_apply, both_apply, finsum_eq_sum_of_fintype, two_smul]

def goal (a : ℕ) (S : Mat) : ℝ := (S + offset).det ^ a

def drift (a : ℕ) (S : Mat) : Mat := (a : ℝ) • (S + offset)⁻¹

def proj (a : ℕ) : Mat := drift a (base Bool)

theorem add_offset_pd {S : Mat} (hS : S.PosDef) : (S + offset).PosDef :=
  hS.of_le (le_add_of_nonneg_right offset_nonneg)

theorem goal_pos {S : Mat} (hS : S.PosDef) (a : ℕ) : 0 < goal a S :=
  pow_pos (add_offset_pd hS).det_pos a

theorem drift_nonneg {S : Mat} (hS : S.PosDef) (a : ℕ) : 0 ≤ drift a S :=
  smul_nonneg (Nat.cast_nonneg _) (add_offset_pd hS).inv.nonneg

theorem proj_off (a : ℕ) : ‖proj a false true‖ = (a : ℝ) / 35 := by
  have he : (base Bool + offset)⁻¹ = (1/5 : ℝ) • 1 - (1/35 : ℝ) • both := by
    apply HMat.ext
    rw [HMat.mat_inv]
    apply QMat.inv_eq_of_mul_eq_one
    rw [offset_eq]; unfold base; hmat [both_sq]
  simp [proj, drift, he, QMat.one_apply, both_apply, norm_smul, div_eq_mul_inv]

/-- Recalibrated section after removing pins. -/
def priorD (S : Mat) : HMat Axes := D + S⁻¹.pull act

theorem priorD_pd {S : Mat} (hS : S.PosDef) : (priorD S).PosDef :=
  D_pd.of_le (le_add_of_nonneg_right (HMat.pull_nonneg hS.inv.nonneg _))

theorem priorD_det {S : Mat} (hS : S.PosDef) :
    S.det * (priorD S).det = D.det * (S + offset).det :=
  switch_det hS D_pd _

def rim (S : Mat) (x : QCol Bool) : QCol Axes := act.adj * S⁻¹.mat * x

def last (a : ℕ) (S : Mat) (x : QCol Bool) : ℝ :=
  S⁻¹.quad x - (drift a S).quad x / a

theorem schur_last {a : ℕ} (ha : 0 < a) {S : Mat} (hS : S.PosDef) (x : QCol Bool) :
    (priorD S).schur (rim S x) (HMat.scalar (last a S x)) = 0 := by
  have ha' := Nat.cast_pos (α := ℝ) |>.mpr ha
  rw [HMat.schur_scalar, last, drift, HMat.smul_quad, mul_div_cancel_left₀ _ ha'.ne',
    offset, switch_inv hS D_pd act, HMat.sub_quad, HMat.pull_quad,
    sub_sub_cancel, priorD, rim, sub_self, HMat.scalar_zero]

def copies (a : ℕ) : ℝ := (a.factorial : ℝ) ^ Nat.card Axes

def scale (a : ℕ) : ℝ := copies a * D.det ^ a

theorem scale_pos (a : ℕ) : 0 < scale a :=
  mul_pos (pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) _) (pow_pos D_pd.det_pos _)

section Individuals

/-- Vertex axes. -/
abbrev Leaves (a : ℕ) := Axes × Fin a

def wish : HMat Axes := D + (8 : ℝ) • act.sq

theorem wish_pd : wish.PosDef :=
  D_pd.of_le (le_add_of_nonneg_right (smul_nonneg (by norm_num) act.sq_nonneg))

theorem wish_zero {i j : Bool} (h : i ≠ j) :
    wish (.inl i) (.inl j) = 0 ∧ wish (.inl i) (.inr j) = 0 := by
  have hs : act.sq = HMat.block 1 0 0 := by unfold act; hmat
  simp [wish, hs, D, QMat.one_apply, h]

variable (a : ℕ)

/-- Individual-query mask. -/
def mask : QMat Bool (Leaves a) :=
  act * (QMat.select (Prod.fst : Leaves a → Axes)).adj

theorem mask_apply (i : Bool) (j : Leaves a) :
    mask a i j = if Sum.inl i = j.1 then 1 else 0 := by
  simp [mask, act, QMat.select_apply]

/-- Width diagonal. -/
def board : HMat (Leaves a) :=
  HMat.diag fun i => wish.diagonal i.1

/-- Offdiagonal background. -/
def net : HMat (Leaves a) :=
  wish.select Prod.fst - board a

theorem net_diag (i : Leaves a) : net a i i = 0 := by
  simp [net, board]

theorem net_offdiag {i j : Leaves a} (h : i ≠ j) : net a i j = wish i.1 j.1 := by
  simp [net, board, QMat.diag_apply, h]

/-- Residual at installed pins. -/
def installed : HMat (Leaves a) :=
  board a - (8 : ℝ) • (mask a).sq

theorem installed_net : installed a + net a = D.select Prod.fst := by
  rw [installed, net, wish, HMat.add_select, HMat.smul_select]
  have h : act.sq.select (Prod.fst : Leaves a → Axes) = (mask a).sq := by
    unfold mask; hmat
  rw [h]; abel

/-- Residual before pins. -/
def early (S : Mat) : HMat (Leaves a) :=
  installed a + S⁻¹.pull (mask a)

theorem early_net (S : Mat) :
    early a S + net a = (priorD S).select Prod.fst := by
  rw [early, add_right_comm, installed_net, priorD, HMat.add_select,
    mask, HMat.pull_mul, HMat.pull_adj]
  rfl

/-- Before pins, plus a shortened query. -/
def bordered (S : Mat) (x : QCol Bool) : HMat (Leaves a ⊕ Unit) :=
  (early a S).aug ( (mask a).adj * S⁻¹.mat * x ) (last a S x)

theorem bordered_net (S : Mat) (x : QCol Bool) :
    bordered a S x + (net a).aug 0 0 =
      ((priorD S).aug (rim S x) (last a S x)).select (Sum.map Prod.fst id) := by
  have h : (mask a).adj * S⁻¹.mat * x =
      QMat.select (Prod.fst : Leaves a → Axes) * rim S x := by
    simp [mask, rim, QMat.mul_assoc]
  rw [bordered, h]
  apply HMat.ext_apply
  rintro (i|_) (j|_)
  · simpa using congrArg (fun A : HMat _ => A i j) (early_net a S)
  all_goals simp

end Individuals
end OAI.NumberTheory.BSD.RADCOM.C10.Isle
