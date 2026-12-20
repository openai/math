module
public import OAI.NumberTheory.BSD.RADCOM.HMat.Positive

/-!
# Determinant: continuity, products, change of variables
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open scoped Quaternion

open scoped Topology
open Filter

variable {ι κ γ : Type}

instance [IsEmpty ι] : Subsingleton (QMat ι κ) :=
  ⟨by intro _ _; ext i : 1; exact isEmptyElim i⟩

instance [IsEmpty κ] : Subsingleton (QMat ι κ) :=
  ⟨by intro _ _; ext i j : 1; exact isEmptyElim j⟩

instance [IsEmpty ι] : Subsingleton (HMat ι) :=
  ⟨fun _ _ => HMat.ext (Subsingleton.elim _ _)⟩

namespace QMat

theorem colMap_mul (X : QMat ι κ) (Y : QMat κ γ) :
    (X * Y).colMap = X.colMap ∘ₗ Y.colMap :=
  LinearMap.ext fun _ => mul_assoc ..

variable [Finite ι]

@[fun_prop] theorem continuous_gdet : Continuous (gdet (γ := ι)) := by
  change Continuous (fun X => Real.sqrt (Real.sqrt |(mulL (γ := Unit) X).det|))
  exact ((ContinuousLinearMap.continuous_det.comp mulL.continuous).abs.sqrt).sqrt

@[simp] theorem gdet_adj (X : QMat ι ι) : X.adj.gdet = X.gdet := by
  let b := stdOrthonormalBasis ℝ (QCol ι)
  have h : LinearMap.toMatrix b.toBasis b.toBasis X.adj.colMap =
      (LinearMap.toMatrix b.toBasis b.toBasis X.colMap).transpose := by
    ext i j
    simp only [LinearMap.toMatrix_apply, Matrix.transpose_apply,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.repr_apply_apply, colMap_apply]
    rw [← inner_mul_left, real_inner_comm]
  unfold gdet
  rw [← LinearMap.det_toMatrix b.toBasis, h, Matrix.det_transpose,
    LinearMap.det_toMatrix]

theorem gdet_mul_comm [Finite κ] (X : QMat ι κ) (Y : QMat κ ι)
    (h : Nat.card ι = Nat.card κ) :
    (X * Y).gdet = (Y * X).gdet := by
  have e : Module.finrank ℝ (QCol ι) = Module.finrank ℝ (QCol κ) := by
    simp [QCol, finrank, h]
  let b := Module.finBasisOfFinrankEq ℝ (QCol ι) e
  let c := Module.finBasis ℝ (QCol κ)
  rw [gdet, gdet, colMap_mul, colMap_mul,
    ← LinearMap.det_toMatrix b, ← LinearMap.det_toMatrix c,
    LinearMap.toMatrix_comp _ c, LinearMap.toMatrix_comp _ b,
    Matrix.det_mul, Matrix.det_mul, _root_.mul_comm]

theorem gdet_smul (t : ℝ) (X : QMat ι ι) :
    (t • X).gdet = |t| ^ Nat.card ι * X.gdet := by
  have e : (t • X).colMap = t • X.colMap := LinearMap.ext fun _ => smul_mul ..
  have d : Module.finrank ℝ (QCol ι) = Nat.card ι * 2 * 2 := by
    simp [QCol, finrank]; ring
  rw [gdet, gdet, e, LinearMap.det_smul, d, abs_mul, abs_pow,
    pow_mul, pow_mul, Real.sqrt_mul (_root_.sq_nonneg _),
    Real.sqrt_sq (_root_.sq_nonneg _), Real.sqrt_mul (_root_.sq_nonneg _),
    Real.sqrt_sq (pow_nonneg (abs_nonneg _) _)]

@[simp] theorem gdet_zero [Nonempty ι] : (0 : QMat ι ι).gdet = 0 := by
  simpa [Nat.card_pos.ne'] using gdet_smul 0 (1 : QMat ι ι)

theorem gdet_of_isEmpty [IsEmpty ι] (X : QMat ι ι) : X.gdet = 1 := by
  rw [Subsingleton.elim X 1, gdet_one]

@[simp] theorem gdet_inv (X : QMat ι ι) : X⁻¹.gdet = X.gdet⁻¹ := by
  cases isEmpty_or_nonempty ι
  · simp [gdet_of_isEmpty]
  by_cases h : IsUnit X
  · apply eq_inv_of_mul_eq_one_left
    rw [← gdet_mul, inv_mul h, gdet_one]
  · simp [inv_eq_zero_of_not_isUnit h, gdet_eq_zero.mpr h]

theorem vol_eq (X : QMat ι ι) : X.vol = X.gdet ^ 2 := by
  change (X.adj * X).gdet = _
  rw [gdet_mul, gdet_adj, pow_two]

@[simp] theorem vol_pos {X : QMat κ ι} : 0 < X.vol ↔ X.IsFullCol := by
  rw [← HMat.posDef_sq_iff, HMat.posDef_iff_nonneg_and_det_pos,
    and_iff_right X.sq_nonneg]
  rfl

theorem vol_eq_zero {X : QMat κ ι} : X.vol = 0 ↔ ¬ X.IsFullCol := by
  rw [← vol_pos, not_lt, le_antisymm_iff, and_iff_left X.vol_nonneg]

theorem vol_adj [Finite κ] (X : QMat ι κ)
    (h : Nat.card ι = Nat.card κ) :
    X.adj.vol = X.vol := by
  change (X.adj.adj * X.adj).gdet = _
  rw [adj_adj, gdet_mul_comm X X.adj h]; rfl

@[simp] theorem vol_one : (1 : QMat ι ι).vol = 1 := by simp [vol_eq]

end QMat

namespace HMat

variable [Finite ι] {A : HMat ι}

theorem det_eq_zero : A.det = 0 ↔ ¬ IsUnit A.mat := QMat.gdet_eq_zero

theorem detP_le_det (A : HMat ι) : A.detP ≤ A.det := by
  rw [detP]; split
  · exact le_rfl
  exact A.det_nonneg

theorem detP_of_nonneg (ha : 0 ≤ A) : A.detP = A.det := by
  by_cases h : A.PosDef
  · exact h.detP_eq
  rw [detP_of_not_posDef h, eq_comm, det_eq_zero]
  simpa [posDef_iff_nonneg_and_isUnit, ha] using h

@[simp] theorem detP_one : (1 : HMat ι).detP = 1 := by
  rw [posDef_one.detP_eq, det_one]

@[simp] theorem det_zero [Nonempty ι] : (0 : HMat ι).det = 0 := QMat.gdet_zero

@[simp] theorem detP_zero [Nonempty ι] : (0 : HMat ι).detP = 0 := by
  rw [detP_of_nonneg le_rfl, det_zero]

theorem det_of_isEmpty [IsEmpty ι] (A : HMat ι) : A.det = 1 :=
  QMat.gdet_of_isEmpty _

theorem detP_of_isEmpty [IsEmpty ι] (A : HMat ι) : A.detP = 1 := by
  rw [Subsingleton.elim A 1, detP_one]

@[fun_prop] theorem continuous_det : Continuous (det (ι := ι)) := by
  unfold det; fun_prop

@[fun_prop] theorem continuous_detP : Continuous (detP (ι := ι)) := by
  -- Closed pasting on PSD and complement of PD.
  have h₁ : ContinuousOn detP {A : HMat ι | 0 ≤ A} :=
    continuous_det.continuousOn.congr (fun _ h => detP_of_nonneg h)
  have h₂ : ContinuousOn detP {A : HMat ι | A.PosDef}ᶜ :=
    continuousOn_const.congr (fun _ h => detP_of_not_posDef h)
  rw [← continuousOn_univ]
  refine (h₁.union_of_isClosed h₂ isClosed_Ici isOpen_posDef.isClosed_compl).mono ?_
  intro A _
  by_cases h : A.PosDef
  · exact .inl h.nonneg
  · exact .inr h

theorem det_smul (t : ℝ) (A : HMat ι) :
    (t • A).det = |t| ^ Nat.card ι * A.det := QMat.gdet_smul t _

theorem detP_smul {t : ℝ} (ht : 0 ≤ t) (A : HMat ι) :
    (t • A).detP = t ^ Nat.card ι * A.detP := by
  by_cases h : A.PosDef
  · rw [detP_of_nonneg (smul_nonneg ht h.nonneg), h.detP_eq, det_smul,
      abs_of_nonneg ht]
  rw [detP_of_not_posDef h, mul_zero, detP_eq_zero]
  intro h'
  apply h
  intro x hx
  have hx' := h' hx
  rw [smul_quad] at hx'
  exact pos_of_mul_pos_right hx' ht

@[simp] theorem det_inv (A : HMat ι) : A⁻¹.det = A.det⁻¹ := QMat.gdet_inv _

theorem posDef_inv : A⁻¹.PosDef ↔ A.PosDef := by
  refine ⟨fun h => ?_, PosDef.inv⟩
  have hu : IsUnit A.mat := det_pos.mp (by simpa using h.det_pos)
  have he : A⁻¹⁻¹ = A := ext (QMat.inv_inv hu)
  rw [← he]
  exact h.inv

@[simp] theorem detP_inv (A : HMat ι) : A⁻¹.detP = A.detP⁻¹ := by
  by_cases h : A.PosDef
  · rw [h.inv.detP_eq, h.detP_eq, det_inv]
  · rw [detP_of_not_posDef (posDef_inv.not.mpr h), detP_of_not_posDef h, inv_zero]

variable [Finite κ]

theorem posDef_pull_iff_of_card {X : QMat ι κ} (h : Nat.card ι = Nat.card κ) :
    (A.pull X).PosDef ↔ A.PosDef ∧ X.IsFullCol := by
  constructor
  · intro hp
    have hx := isFullCol_of_posDef_pull hp
    have he : Module.finrank ℝ (QCol κ) = Module.finrank ℝ (QCol ι) := by
      simp [QCol, QMat.finrank, h]
    have hs : Function.Surjective X.colMap :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hx.injective
    refine ⟨?_,hx⟩
    intro y hy
    obtain ⟨x, rfl⟩ := hs y
    rw [QMat.colMap_apply, ← pull_quad]
    exact hp (fun h => hy (by rw [h, map_zero]))
  · exact fun h => h.1.pull h.2

theorem det_pull (A : HMat ι) (X : QMat ι κ) (h : Nat.card ι = Nat.card κ) :
    (A.pull X).det = A.det * X.vol := by
  rw [det, mat_pull, QMat.mul_assoc, QMat.gdet_mul_comm _ _ h.symm,
    QMat.mul_assoc, QMat.gdet_mul, QMat.gdet_mul_comm X _ h]
  rfl

theorem detP_pull (A : HMat ι) (X : QMat ι κ) (h : Nat.card ι = Nat.card κ) :
    (A.pull X).detP = A.detP * X.vol := by
  by_cases ha : A.PosDef
  · rw [ha.detP_eq, detP_of_nonneg (pull_nonneg ha.nonneg _), det_pull _ _ h]
  · rw [detP_of_not_posDef ha, zero_mul, detP_eq_zero, posDef_pull_iff_of_card h]
    exact fun h => ha h.1

theorem det_push (A : HMat ι) (X : QMat κ ι) (h : Nat.card ι = Nat.card κ) :
    (A.push X).det = A.det * X.vol := by
  rw [← pull_adj, det_pull _ _ h, QMat.vol_adj X h.symm]

theorem detP_push (A : HMat ι) (X : QMat κ ι) (h : Nat.card ι = Nat.card κ) :
    (A.push X).detP = A.detP * X.vol := by
  rw [← pull_adj, detP_pull _ _ h, QMat.vol_adj X h.symm]

theorem det_pull_square (A : HMat ι) (X : QMat ι ι) :
    (A.pull X).det = A.det * X.gdet ^ 2 := by rw [det_pull _ _ rfl, QMat.vol_eq]

theorem detP_pull_square (A : HMat ι) (X : QMat ι ι) :
    (A.pull X).detP = A.detP * X.gdet ^ 2 := by rw [detP_pull _ _ rfl, QMat.vol_eq]

end HMat

namespace QMat

variable [Finite ι]

@[fun_prop] theorem continuous_vol : Continuous (vol (κ := κ) (ι := ι)) := by
  unfold vol; fun_prop

theorem det_sq (X : QMat κ ι) : X.sq.det = X.vol := rfl

@[simp] theorem detP_sq (X : QMat κ ι) : X.sq.detP = X.vol :=
  HMat.detP_of_nonneg X.sq_nonneg

theorem vol_mul [Finite γ] (X : QMat κ ι) (Y : QMat ι γ)
    (h : Nat.card ι = Nat.card γ) :
    (X * Y).vol = X.vol * Y.vol := by
  rw [vol, sq_mul, HMat.det_pull _ _ h]
  rfl

end QMat

end OAI.NumberTheory.BSD.RADCOM
