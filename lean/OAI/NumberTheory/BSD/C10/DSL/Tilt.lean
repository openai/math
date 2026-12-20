module
public import OAI.NumberTheory.BSD.C10.DSL.PConfig
import OAI.NumberTheory.BSD.C09.Quaternion.Schur

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10.AuxList

open scoped Matrix Matrix.Norms.Frobenius Quaternion
open QHerm

variable {A B : Idx} (s : AuxList A)

def tilt (X : QHerm A) : QHerm A := (s.res X)⁻¹.cong s.R

def jet (X : QHerm A) : Matrix A A ℍ := 1 + X.m * (s.tilt X).m

theorem up_eq (X : QHerm A) : s.up X = X + (s.tilt X).cong X.m := by
  rw [tilt, cong_cong]
  rfl

theorem up_m (X : QHerm A) : (s.up X).m = s.jet X * X.m := by
  rw [up_eq, add_m, cong_m, herm, jet, Matrix.add_mul, Matrix.one_mul]

theorem up_m' (X : QHerm A) : (s.up X).m = X.m * (s.jet X)ᴴ := by
  rw [← herm (s.up X), up_m, Matrix.conjTranspose_mul, herm]

theorem tilt_push (f : A ↪ B) (X : QHerm B) :
    (s.push B f).tilt X = (s.tilt (X.submatrix f)).cong (qpush f) := by
  rw [tilt, push_R, res_push, tilt, cong_cong]

theorem jet_push (f : A ↪ B) (X : QHerm B) :
    (qpush f)ᴴ * (s.push B f).jet X = s.jet (X.submatrix f) * (qpush f)ᴴ := by
  simp only [jet, tilt_push, cong_m, submatrix_m, submatrix_eq_qpush, Matrix.mul_add,
    Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]

theorem tilt_push_eval (f : A ↪ B) (X : QHerm B) (x : QCol B) :
    ((s.push B f).tilt X).eval x = (s.tilt (X.submatrix f)).eval (x.submatrix f id) := by
  rw [tilt_push, eval_cong, qpushH_mul]

theorem jet_push_mul {κ : Type*} (f : A ↪ B) (X : QHerm B) (M : Matrix B κ ℍ) :
    ((s.push B f).jet X * M).submatrix f id =
      s.jet (X.submatrix f) * M.submatrix f id := by
  rw [← qpushH_mul, ← Matrix.mul_assoc, jet_push, Matrix.mul_assoc, qpushH_mul]

@[fun_prop] theorem continuous_res : Continuous s.res := by
  unfold res; fun_prop

theorem isOpen_res : IsOpen {X | (s.res X).PD} := isOpen_pd.preimage s.continuous_res

theorem res_sub_res (X Y : QHerm A) :
    s.res X - s.res Y = (Y - X).cong s.Rᴴ := by
  rw [res, res, cong_sub]; abel

theorem res_anti : Antitone s.res :=
  fun _ _ h => sub_nonneg.mp <| by
    rw [res_sub_res]; exact cong_nonneg (sub_nonneg.mpr h) _

variable {X Y : QHerm A}

theorem pd_res_of_le (h : X ≤ Y) (hY : (s.res Y).PD) : (s.res X).PD :=
  hY.mono (s.res_anti h)

theorem continuousAt_tilt (hX : (s.res X).PD) : ContinuousAt s.tilt X := by
  have h : ContinuousAt (fun x => (s.res x)⁻¹) X :=
    hX.continuousAt_inv.comp s.continuous_res.continuousAt
  have := continuous_cong.continuousAt.comp (h.prodMk (continuousAt_const (y := s.R)))
  exact this

theorem continuousAt_jet (hX : (s.res X).PD) : ContinuousAt s.jet X := by
  have h : ContinuousAt (fun x => (s.tilt x).m) X :=
    continuous_m.continuousAt.comp (s.continuousAt_tilt hX)
  unfold jet
  exact continuousAt_const.add (continuous_m.continuousAt.mul h)

theorem continuousAt_up (hX : (s.res X).PD) : ContinuousAt s.up X := by
  have := continuous_cong.continuousAt.comp
    ((s.continuousAt_tilt hX).prodMk (continuous_m.continuousAt (x := X)))
  rw [funext s.up_eq]
  exact continuousAt_id.add this

theorem pd_D : s.D.PD := pd_diagonal s.pack.auxDiag_pos

@[simp] theorem res_zero : s.res 0 = s.D := by simp [res]

@[simp] theorem jet_zero : s.jet 0 = 1 := by simp [jet]

theorem tilt_nonneg (hX : (s.res X).PD) : 0 ≤ s.tilt X := cong_nonneg hX.inv.nonneg _

theorem le_up (hX : (s.res X).PD) : X ≤ s.up X :=
  le_add_of_nonneg_right (cong_nonneg hX.inv.nonneg _)

section Difference
variable (hX : (s.res X).PD) (hY : (s.res Y).PD)
include hX hY

theorem tilt_sub_tilt :
    (s.tilt X).m - (s.tilt Y).m = (s.tilt X).m * (X.m - Y.m) * (s.tilt Y).m := by
  have e : (s.res X)⁻¹.m - (s.res Y)⁻¹.m =
      (s.res X)⁻¹.m * (s.res Y - s.res X).m * (s.res Y)⁻¹.m := by
    rw [sub_m, Matrix.mul_sub, Matrix.sub_mul, hX.inv_mul, Matrix.one_mul,
      Matrix.mul_assoc, hY.mul_inv, Matrix.mul_one]
  rw [tilt, tilt, cong_m, cong_m, ← Matrix.sub_mul, ← Matrix.mul_sub, e, res_sub_res,
    cong_m, sub_m, Matrix.conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]

theorem jet_sub_jet :
    s.jet X - s.jet Y = s.jet X * (X.m - Y.m) * (s.tilt Y).m := by
  rw [jet, jet, Matrix.add_mul, Matrix.one_mul, Matrix.add_mul, Matrix.mul_assoc X.m,
    Matrix.mul_assoc X.m, ← s.tilt_sub_tilt hX hY, Matrix.mul_sub, Matrix.sub_mul]
  abel

theorem up_sub_up_m :
    (s.up X).m - (s.up Y).m = s.jet X * (X.m - Y.m) * (s.jet Y)ᴴ := by
  calc
    _ = s.jet X * (X.m - Y.m) + (s.jet X - s.jet Y) * Y.m := by
      rw [up_m, up_m, Matrix.mul_sub, Matrix.sub_mul]
      abel
    _ = _ := by
      rw [s.jet_sub_jet hX hY, Matrix.mul_assoc _ _ Y.m, jet, jet,
        Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
        herm, herm, Matrix.mul_add, Matrix.mul_one]

theorem up_sub_up :
    s.up Y - s.up X =
      ((Y - X) + (s.tilt Y).cong (Y - X).m).cong (s.jet X) := by
  have e : s.jet Y = s.jet X + s.jet X * (Y.m - X.m) * (s.tilt Y).m := by
    rw [← neg_sub X.m, Matrix.mul_neg, Matrix.neg_mul, ← s.jet_sub_jet hX hY]
    abel
  apply ext
  rw [sub_m, s.up_sub_up_m hY hX, e, Matrix.add_mul, cong_m, add_m, cong_m, herm,
    sub_m, Matrix.mul_add]
  simp only [Matrix.mul_assoc]

theorem cong_jet_le_up_sub :
    (Y - X).cong (s.jet X) ≤ s.up Y - s.up X := by
  rw [s.up_sub_up hX hY]
  exact cong_le (le_add_of_nonneg_right (cong_nonneg (s.tilt_nonneg hY) _)) _

end Difference

theorem jet_unwind (hX : (s.res X).PD) :
    s.jet X * (1 - X.m * (s.D⁻¹.cong s.R).m) = 1 := by
  have e := s.jet_sub_jet hX (Y := 0) (by rw [res_zero]; exact s.pd_D)
  rw [zero_m, sub_zero, jet_zero, tilt, res_zero] at e
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← e, sub_sub_cancel]

theorem isUnit_jet (hX : (s.res X).PD) : IsUnit (s.jet X) :=
  IsUnit.of_mul_eq_one _ (s.jet_unwind hX)

theorem up_mono (hY : (s.res Y).PD) (h : X ≤ Y) : s.up X ≤ s.up Y :=
  sub_nonneg.mp ((cong_nonneg (sub_nonneg.mpr h) _).trans
    (s.cong_jet_le_up_sub (s.pd_res_of_le h hY) hY))

theorem pd_up_sub (hY : (s.res Y).PD) (h : (Y - X).PD) : (s.up Y - s.up X).PD := by
  have hX := s.pd_res_of_le (sub_nonneg.mp h.nonneg) hY
  exact (h.cong (s.isUnit_jet hX)).mono (s.cong_jet_le_up_sub hX hY)

theorem pd_res_iff (hx : X.PD) :
    (s.res X).PD ↔ (X⁻¹ - s.D⁻¹.cong s.R).PD := by
  refine Iff.trans ?_ (and_iff_right s.pd_D)
  rw [← block_pd_iff_right, block_pd_iff_left, and_iff_right hx.inv, hx.inv_inv]
  rfl

theorem pd_up (hx : X.PD) (hX : (s.res X).PD) : (s.up X).PD := hx.mono (s.le_up hX)

theorem up_eq_inv (hx : X.PD) (hX : (s.res X).PD) :
    s.up X = (X⁻¹ - s.D⁻¹.cong s.R)⁻¹ := by
  have hp := (s.pd_res_iff hx).mp hX
  apply ext
  apply hp.isUnit.mul_right_cancel
  rw [hp.inv_mul, s.up_m, Matrix.mul_assoc, sub_m, Matrix.mul_sub, hx.mul_inv, s.jet_unwind hX]

theorem inv_up (hx : X.PD) (hX : (s.res X).PD) :
    (s.up X)⁻¹ = X⁻¹ - s.D⁻¹.cong s.R := by
  rw [s.up_eq_inv hx hX, ((s.pd_res_iff hx).mp hX).inv_inv]

section Omission

/-- Undoing an installation. -/
def down (Y : QHerm A) : QHerm A := -s.up (-Y)

theorem down_eq (Y : QHerm A) :
    s.down Y = Y - (s.D + Y.cong s.Rᴴ)⁻¹.cong (Y.m * s.R) := by
  have e : s.res (-Y) = s.D + Y.cong s.Rᴴ := by
    apply ext
    simp [res]
  apply ext
  simp [down, up, e]
  abel

theorem down_push (f : A ↪ B) (Y : QHerm B) :
    ((s.push B f).down Y).submatrix f = s.down (Y.submatrix f) :=
  congrArg Neg.neg (s.up_push f (-Y))

theorem pd_res_neg (hy : 0 ≤ Y) : (s.res (-Y)).PD :=
  s.pd_res_of_le (neg_nonpos.mpr hy) (by rw [res_zero]; exact s.pd_D)

private theorem pd_plus (hy : Y.PD) : (Y⁻¹ + s.D⁻¹.cong s.R).PD :=
  hy.inv.add_nonneg (cong_nonneg s.pd_D.inv.nonneg _)

theorem down_eq_inv (hy : Y.PD) :
    s.down Y = (Y⁻¹ + s.D⁻¹.cong s.R)⁻¹ := by
  have e := s.jet_unwind (s.pd_res_neg hy.nonneg)
  rw [neg_m, Matrix.neg_mul, sub_neg_eq_add] at e
  apply ext
  apply (s.pd_plus hy).isUnit.mul_right_cancel
  rw [(s.pd_plus hy).inv_mul, down, neg_m, s.up_m, neg_m, Matrix.mul_neg, neg_neg,
    Matrix.mul_assoc, add_m, Matrix.mul_add, hy.mul_inv, e]

theorem inv_down (hy : Y.PD) :
    (s.down Y)⁻¹ = Y⁻¹ + s.D⁻¹.cong s.R := by
  rw [s.down_eq_inv hy, (s.pd_plus hy).inv_inv]

theorem pd_down (hy : Y.PD) : (s.down Y).PD := by
  rw [s.down_eq_inv hy]
  exact (s.pd_plus hy).inv

theorem pd_res_down (hy : Y.PD) : (s.res (s.down Y)).PD := by
  rw [s.pd_res_iff (s.pd_down hy), s.inv_down hy, add_sub_cancel_right]
  exact hy.inv

theorem down_up (hx : X.PD) (hX : (s.res X).PD) : s.down (s.up X) = X := by
  rw [s.down_eq_inv (s.pd_up hx hX), s.inv_up hx hX, sub_add_cancel, hx.inv_inv]

theorem up_down (hy : Y.PD) : s.up (s.down Y) = Y := by
  rw [s.up_eq_inv (s.pd_down hy) (s.pd_res_down hy), s.inv_down hy, add_sub_cancel_right,
    hy.inv_inv]

theorem down_mono (hx : 0 ≤ X) (h : X ≤ Y) : s.down X ≤ s.down Y :=
  neg_le_neg (s.up_mono (s.pd_res_neg hx) (neg_le_neg h))

theorem pd_down_sub (hx : 0 ≤ X) (h : (Y - X).PD) : (s.down Y - s.down X).PD := by
  rw [down, down, neg_sub_neg]
  exact s.pd_up_sub (s.pd_res_neg hx) (by rwa [neg_sub_neg])

theorem continuousAt_down (hy : 0 ≤ Y) : ContinuousAt s.down Y :=
  ((s.continuousAt_up (s.pd_res_neg hy)).comp (f := Neg.neg) continuousAt_neg).neg

end Omission

end OAI.NumberTheory.BSD.C10.AuxList
