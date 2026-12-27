module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.DivBasics
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Table
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Geo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GeoExists

/-!
# Ordinary pencil and interpolation table at a given level
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common CategoryTheory

namespace BSD.P4.Interp

local notation "Ω" => AlgebraicClosure ℚ

open BSD.P2

namespace DivTable
variable {T : Tower}

section
variable (S : DivTable T) (n : ℕ+)

theorem exists_data :
    Nonempty (GPencilData (T.X n) (T.line n) (S.sec n) (T.liftSection n T.R)) :=
  GPencilData.exists _ _ _ _ (T.degree_line_pos n) (S.generate n)

def data : GPencilData (T.X n) (T.line n) (S.sec n) (T.liftSection n T.R) :=
  (S.exists_data n).some

/-- Ordinary pencil. -/
def pencil : Pencil := (S.data n).P

def point : (T.X n).pts Ω ≃ (S.pencil n).Point := (S.data n).points

theorem isGeom : (S.pencil n).IsGeom := (S.data n).isGeom

theorem coded : (S.pencil n).Coded := (S.data n).coded

theorem pencil_deg : (S.pencil n).deg = T.deg n := by
  exact_mod_cast (S.data n).deg_eq.trans (T.degree_line n)

/-- Width at power rate `w`. -/
def width (w : ℚ) : ℚ := w * (S.pencil n).deg

theorem width_eq (w : ℚ) : S.width n w = w * T.deg n := by rw [width,pencil_deg]

theorem width_pos {w : ℚ} (hw : 0 < w) : 0 < S.width n w := by
  rw [width_eq]
  exact mul_pos hw (by exact_mod_cast T.deg_pos n)

/-- Section coordinates at scale k. -/
abbrev Col (w : ℚ) (k : ℕ) := Masks.Col (S.pencil n) (S.width n w) k

theorem power (w : ℚ) (k : ℕ) :
    (S.pencil n).power (S.width n w) k = ⌊w * k⌋₊ := by
  unfold Pencil.power width
  rw [pencil_deg, mul_right_comm,
    mul_div_cancel_right₀ _ (by exact_mod_cast (T.deg_pos n).ne')]

end

variable (U S : DivTable T)

def depth (w : ℚ) {n : ℕ+} (a : U.Index n) : ℝ := w * (a.mult : ℝ)

theorem depth_pos {w : ℚ} (hw : 0 < w) {n : ℕ+} (a : U.Index n) : 0 < U.depth w a :=
  mul_pos (by exact_mod_cast hw) (by exact_mod_cast a.pos)

theorem total (n : ℕ+) (w : ℚ) :
    ∑ a : U.Index n, U.depth w a = (S.width n w : ℝ) := by
  unfold depth
  rw [width_eq, ← Finset.mul_sum, ← Nat.cast_sum, sum_mult_index]
  norm_cast

variable (n : ℕ+) (w : ℚ)

/-- The ordinary table U on sections, using pencil S/R. -/
def table : Masks.Table (S.pencil n) (S.width n w) (U.Index n) where
  pt a := S.point n a.pt
  dep := U.depth w

@[simp] theorem table_pt (a : U.Index n) : (U.table S n w).pt a = S.point n a.pt := rfl

@[simp] theorem table_dep (a : U.Index n) : (U.table S n w).dep a = U.depth w a := rfl

end DivTable
end BSD.P4.Interp

end OAI.NumberTheory.BirchSwinnertonDyer
