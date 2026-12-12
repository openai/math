module

public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.PolynomialCover
public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.Reindex
public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.SignTwist
public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.InductionTheorem

/-!
# The induced sign coefficient
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Coefficients

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems OAI.NumberTheory.Transcendence.MumfordTate.Spec
open Matrix

namespace Clean.Data

variable (D : Data)

lemma two_allowed : IsUnit (D.source.poly.eval₂ (RingHom.id D.E) (fun _ => 2)) := by
  rw [isUnit_iff_ne_zero, ← map_ne_zero (algebraMap D.E ℂ), MvPolynomial.hom_eval₂]
  simp only [map_ofNat]
  exact D.cut_two

/-- Evaluation at 2 upstairs. -/
def here : D.J.A →+* D.E := D.source.lift _ _ D.two_allowed

lemma here_t : D.here D.t = 2 := D.source.lift_X _ _ D.two_allowed ()

lemma here_base (z : D.E) : D.here (algebraMap D.E D.J.A z) = z :=
  D.source.lift_base _ _ D.two_allowed z

lemma here_x : D.here (D.g.f.ψ D.x) = D.b := by
  change D.here (algebraMap D.H.A D.J.A D.x) = _
  rw [D.x_map, D.map_f, D.here_t]
  simp [b,f]

def num : D.J.Aˣ := (D.x_unit.map D.g.f.ψ).unit

def den : D.J.Aˣ :=
  ((Plain.unit_hall D.J (D.f' D.t)).mpr (fun y => by
    change y.toRingHom _ ≠ 0
    rw [D.map_f']
    exact D.f'_ne _ (D.ft_good y).1 (D.ft_good y).2)).unit

/-- Normalizing constant. -/
def scalar : D.Eˣ := Units.map D.here.toMonoidHom (D.den / D.num)

def k : ℂ := algebraMap D.E ℂ D.scalar.val

lemma k_ne : D.k ≠ 0 := (map_ne_zero _).mpr D.scalar.ne_zero

/-- Radicand. -/
def rad : D.J.Aˣ := Units.map (algebraMap D.E D.J.A).toMonoidHom D.scalar * (D.num / D.den)

lemma rad_here : D.here D.rad.val = 1 := by
  change D.here (algebraMap D.E D.J.A _ * _) = _
  rw [map_mul, here_base]
  change D.here (D.den / D.num).val * _ = _
  rw [← map_mul, ← Units.val_mul, ← inv_div D.num D.den, inv_mul_cancel, Units.val_one, map_one]

def w : D.J.Mark → ℂ := Sign.root D.rad

lemma w_cont : Continuous D.w := Sign.continuous_root D.rad

lemma T_ne (m) : D.T m ≠ 0 :=
  fun e => (D.ft_good _).1 ((congrArg D.f e).trans D.f_zero)

lemma slope_ne (m) : D.f' (D.T m) ≠ 0 :=
  D.f'_ne _ (D.ft_good _).1 (D.ft_good _).2

lemma root_formula (m) :
    D.w m ^ 2 = D.k * (D.f (D.T m) * (D.f (D.T m) - D.c)) / D.f' (D.T m) := by
  apply (eq_div_iff (D.slope_ne m)).mpr
  rw [w, Sign.root_sq, T, ← map_f']
  change D.J.eval m D.rad.val * D.J.eval m D.den.val = _
  rw [← map_mul, ← Units.val_mul, rad, mul_assoc, div_mul_cancel, Units.val_mul, map_mul]
  congr 1
  · exact (D.J.loc m).commutes D.scalar.val
  · change D.J.eval m (algebraMap D.H.A D.J.A (D.x * (D.x - _))) = _
    have c : D.J.eval m (algebraMap D.E D.J.A (D.c : D.E)) = D.c :=
      ((D.J.loc m).commutes _).trans (map_ratCast (algebraMap D.E ℂ) _)
    rw [map_mul (algebraMap ..), map_sub, x_map, map_base, map_mul, map_sub, map_f, c]

/-- Upstairs. -/
def W : Coeff D.J Unit := (Coeff.plain _ _).twist D.rad

lemma W_good : D.W.Good := (Coeff.plain_good _ _).twist _

lemma W_P (m) : (D.W.P m).val = D.w m • 1 := rfl

lemma W_rich : FlagGeneration.CurveDetection.Rich D.W.toArithmeticSystem := by
  rw [EtaleBasis.rich_iff]
  refine top_unique (fun x _ => ?_)
  have : x = (x () ()) • (1 : Matrix Unit Unit ℂ) := by ext ⟨⟩ ⟨⟩; simp
  rw [this]
  exact (EtaleBasis.algebra _).smul_mem (one_mem _) _

abbrev n := D.I × Unit

/-- Downstairs. -/
def U : Coeff D.H D.n := D.g.coeff D.W

lemma U_good : D.U.Good := D.g.good _ D.W_good

lemma U_Q : D.U.B.Q = 1 := by
  change OAI.Analysis.MatrixNorm.rowBlockDiagonal (fun _ => (Coeff.plain D.J Unit).B.Q) = _
  rw [Coeff.plain_Q, OAI.Analysis.MatrixNorm.rowBlockDiagonal_one]

def index : D.n ≃ D.I := Equiv.prodPUnit _

def V : Coeff D.H D.I := D.U.reindexZero D.index

lemma V_good : D.V.Good := D.U.reindexZero_good _ D.U_good D.U_Q

end Clean.Data
end OAI.AlgebraicGeometry.ZilberPink.Coefficients
