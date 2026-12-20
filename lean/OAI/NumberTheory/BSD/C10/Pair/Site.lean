module
import OAI.NumberTheory.BSD.C09.Quaternion.Schur
public import OAI.NumberTheory.BSD.C10.DSL.Sum
public import OAI.NumberTheory.BSD.C10.Stage.Power
public import OAI.NumberTheory.BSD.C10.Pair.Geometry
public import OAI.NumberTheory.BSD.C10.Pair.Noise

@[expose] public noncomputable section

open Function Set
open scoped Quaternion Matrix

namespace OAI.NumberTheory.BSD.C10.Pair
open QHerm

/-- The permanent auxiliary group. -/
@[implicit_reducible] def aux : AuxGroup := ⟨1, fun _ => 1, 2, by norm_num⟩

@[implicit_reducible] def perms (I : Idx) : Listd AuxGroup := ⟨I, fun _ => aux⟩
@[implicit_reducible] def pack (I : Idx) : Pack palette := .ofAux _ (perms I)

@[implicit_reducible] def siteCfg : Cfg :=
  .ofAux palette (.of Bool) (perms .unit) fun _ =>
    ⟨fun _ => true, fun _ _ _ => Subsingleton.elim (α := Fin 1) _ _⟩

def hi : Unit → Bool := fun _ => true
def lo : Unit → Bool := fun _ => false
def oneBool : Bool ≃ Unit × Bool := (Equiv.punitProd Bool).symm

theorem siteCfg_R : siteCfg.R = qpush hi := by
  refine Matrix.ext fun i j => ?_
  cases i with
  | true =>
    simp [qpush_apply, hi]
    exact siteCfg.R_in j (0 : Fin 1)
  | false =>
    simp [qpush_apply, hi]
    exact siteCfg.R_out (by rintro ⟨_,h⟩; cases h)

theorem inv_two {I : Type} [DecidableEq I] [Fintype I] :
    ((2:ℝ) • (1:QHerm I))⁻¹ = (1/2:ℝ) • 1 := by
  apply QHerm.ext
  have h : ((2:ℝ) • (1:QHerm I)).PD := pd_one.smul (by norm_num)
  apply h.isUnit.mul_left_cancel
  rw [h.mul_inv, smul_m, smul_m, one_m, Matrix.smul_mul, Matrix.one_mul]
  module

theorem precision_lower :
    ((2:ℝ) • (1:QHerm Bool))⁻¹ ≤ siteCfg.precision := by
  have hD : siteCfg.D = (2:ℝ) • (1:QHerm Unit) := diagonal_const 2
  have hs : (1:QHerm Unit).cong (qpush hi) ≤ 1 := by
    suffices (1:QHerm Bool) - (1:QHerm Unit).cong (qpush hi) = (1:QHerm Unit).cong (qpush lo) by
      rw [← sub_nonneg, this]; exact cong_nonneg zero_le_one _
    ext i j : 2
    simp [Matrix.mul_apply, qpush_apply, hi, lo, Matrix.one_apply]
    cases i <;> cases j <;> simp
  rw [Config.precision, hD, inv_two, inv_two, siteCfg_R, cong_smul]
  apply le_sub_iff_add_le.mpr
  refine (add_le_add_right (smul_le_smul_of_nonneg_left hs (by norm_num : 0 ≤ (1/2:ℝ))) _).trans ?_
  rw [← add_smul]; norm_num

theorem siteCfg_good : siteCfg.precision.PD :=
  (pd_one.smul (by norm_num)).inv.mono precision_lower

@[implicit_reducible] def site : PConfig :=
  ⟨siteCfg, ⟨fun i => Empty.elim i⟩, siteCfg_good⟩

theorem site_floor : site.floor ≤ (2:ℝ) • (1:QHerm Bool) := by
  have h : ((2:ℝ) • (1:QHerm Bool)).PD := pd_one.smul (by norm_num)
  exact ((inv_le_inv_iff site.good h.inv).mpr precision_lower).trans_eq h.inv_inv

/-- The one-site motion. -/
def siteB : Matrix Bool Unit ℍ := (motion Unit).submatrix oneBool id

/-- The one-site baseline covariance. -/
def siteX (θ : Θ) : QHerm Bool :=
  (cov (home (fun _ : Unit => θ))).submatrix oneBool

theorem siteX_cont : Continuous siteX := by
  have h : Continuous (fun θ => cov (home (fun _ : Unit => θ))) :=
    cov_continuous.comp (home_continuous.comp (by fun_prop))
  unfold siteX; fun_prop

theorem siteX_ok (θ : Θ) : site.OK (siteX θ) := by
  have h := (room_home (fun _ : Unit => θ)).margin.submatrix oneBool.injective
  rw [submatrix_sub, submatrix_smul, submatrix_one oneBool oneBool.injective] at h
  exact h.mono (sub_le_sub_left site_floor _)

/-- The sample dependence in the baseline covariance. -/
theorem siteX_eq (θ φ : Θ) :
    siteX θ + (diagonal (fun _ => (φ:ℝ) - θ)).cong siteB = siteX φ := by
  have h : home (fun _ : Unit => φ) =
      home (fun _ => θ) + diagonal (fun _ => (φ:ℝ) - θ) := by
    rw [home, home, ← diagonal_add]; congr 1; funext; dsimp; ring
  rw [siteX, siteX, h, cov_add, submatrix_add]
  congr 1


theorem blockHerm_scalar {I A : Type} [Fintype I] [Fintype A]
    [DecidableEq I] [DecidableEq A] (c : ℝ) :
    blockHerm (fun _ : I => c • (1:QHerm A)) = c • 1 := by
  exact QHerm.ext ((pieces_blockHerm _).unique (Pieces.one.smul c) Decomp.sectR)

/-- The one-site stage. -/
@[implicit_reducible] def root (N : Noise) : XStage .unit N.sample :=
  ⟨site, siteB, siteX, siteX_cont, siteX_ok⟩

variable (N : Noise) (I : Idx)

theorem pow_B : ((root N).pow I).B = motion I := by
  ext ⟨i,b⟩ j : 1
  rw [XStage.pow_B_apply]
  change (if _ then motion Unit ((),b) () else _) = _
  cases b <;> simp [motion, high, qpush_apply]

theorem pow_X (θ : I → Θ) :
    ((root N).pow I).X θ = cov (home θ) := by
  ext ⟨i,b⟩ ⟨j,c⟩ : 2
  rw [XStage.pow_X_apply]
  change (if i = j then (cov (home (fun _ : Unit => θ i))).m ((),b) ((),c) else _) = _
  cases b <;> cases c <;>
    simp [cov, order, home, Matrix.diagonal_apply, Matrix.one_apply]
  split <;> simp

theorem varX (θ : I → Θ) (Z : QHerm I) :
    ((root N).pow I).varX Z θ = cov (home θ + Z) := by
  rw [XStage.varX, pow_X, pow_B, cov_add]

variable {I}

theorem Room.ok {S : QHerm I} (h : Room S) : (site.pow I).OK (cov S) := by
  apply h.margin.mono
  apply sub_le_sub_left
  rw [PConfig.pow_floor, ← blockHerm_scalar]
  exact Finset.sum_le_sum fun _ _ => cong_le site_floor _

abbrev base := PConfig.blank .unit

def emb : base.Emb site where
  hom := site.cfg.ofBlank _ ⟨lo, injective_of_subsingleton lo⟩
  sep := {
    aux := by intro _ _ _ h; cases h
    ord := fun i => Empty.elim i
  }

theorem cov_base (S : QHerm I) :
    (cov S).submatrix (emb.pow I).anc = (10:ℝ) • 1 := by
  change ((cov S).submatrix (low I)).submatrix Prod.fst = _
  rw [cov_ll, submatrix_smul, submatrix_one _]
  exact fun _ _ h => Prod.ext h rfl

theorem motion_base (I : Idx) :
    (motion I).submatrix (emb.pow I).anc id = 0 := by
  exact Matrix.ext fun _ _ => motion_low _ _

def static (I : Idx) : QHerm (base.pow I).A := (10:ℝ) • 1

theorem static_ok (I : Idx) : (base.pow I).OK (static I) := by
  unfold static PConfig.OK
  rw [PConfig.pow_floor, PConfig.floor_blank, show blockHerm (fun _ : I => (1:QHerm base.A)) =
      1 by simpa using blockHerm_scalar (I := I) (A := base.A) 1,
    show (10:ℝ) • _ - _ = (9:ℝ) • _ by module]
  exact pd_one.smul (by norm_num)

end OAI.NumberTheory.BSD.C10.Pair
