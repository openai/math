module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Solar
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lat.LatPeek
public import OAI.NumberTheory.Langlands.LMS.JAPI
public import OAI.NumberTheory.Langlands.Port.PortSys
import OAI.NumberTheory.Langlands.Port.PortLatSimilarity
import OAI.NumberTheory.Langlands.ArithPortBasic
import OAI.NumberTheory.Langlands.Port.PortStrip
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SolarLayer
import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.PairInd
import OAI.NumberTheory.Langlands.CAT0RadialCalculus

/-! # Indicator pricing at an arithmetic place -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization

open Place

variable {R : Arith} [LMS.CompletionTheory.{0}] [LengthComplete R.G]
    {v : R.Place} (s : Specialization v) [s.Good] (A : Row R.B)

/-- Total prism J on an indicator, taking the point in probability units. -/
@[expose] noncomputable def returnJ (z : v.system A) (X : A.bdl.Cut) : ℝ :=
  (s.prismSystem A).J (.ind X) ⟨z⟩

theorem returnJ_pt {a b : ℝ} {x : v.Lat A.bdl} (hx : x.Between a b) (X : A.bdl.Cut) :
    s.returnJ A x.pt X =
      Ranked.rk (s.strip a b A.bdl X ⊓ x) - a * (A.dim - Ranked.rk X) := by
  rw [mul_comm]
  exact s.J_lat A hx.le x hx.lo hx.hi X

theorem d_returnJ (x : v.Lat A.bdl) (X : A.bdl.Cut) :
    x.form.d X = A.bdl.d X + ↑(v.weight * s.returnJ A x.pt X) :=
  s.d_J_lat A x X

variable [LMS.JTheory.{0}]

theorem returnJ_eq (z : v.system A) (X : A.bdl.Cut) :
    s.returnJ A z X = A.dim * s.solar.J (A.ofScore (.ind X)) z := by
  rw [← s.prismSystem_J, Row.toScore_ofScore]
  rfl

@[simp] theorem returnJ_zero (X : A.bdl.Cut) : s.returnJ A 0 X = 0 := by
  rw [returnJ_eq, s.solar.laws.J_zero_right, mul_zero]

theorem returnJ_shift (z : v.system A) (t : ℝ) (X : A.bdl.Cut) :
    s.returnJ A (BT.shift z t) X = s.returnJ A z X + t * Ranked.rk X := by
  rw [returnJ_eq, s.solar.laws.J_shift_right, returnJ_eq, mul_add, mul_left_comm A.dim t,
    ← Row.mean_toScore, Row.toScore_ofScore, Score2.toScore_ind, Score.mean_ind]

theorem returnJ_sub_le (z w : v.system A) (X : A.bdl.Cut) :
    s.returnJ A z X - s.returnJ A w X ≤ √(A.dim * Ranked.rk X) * dist z w := by
  rw [returnJ_eq, returnJ_eq, ← mul_sub]
  refine (mul_le_mul_of_nonneg_left (s.solar.laws.J_lip_right _ z w) A.dim_pos.le).trans ?_
  rw [← mul_assoc]
  have he : Ranked.rk X = A.dim * dist (A.ofScore (.ind X)) 0 ^ 2 := by
    rw [← pairing_self, ← Row.pairing_toScore, Row.toScore_ofScore, Score2.pairing_eq,
      Score2.toScore_ind, Score.ind_pair_ind, inf_idem]
  rw [he, ← mul_assoc, ← sq, ← mul_pow, Real.sqrt_sq (mul_nonneg A.dim_pos.le dist_nonneg)]

theorem continuous_returnJ (X : A.bdl.Cut) :
    Continuous (fun z => s.returnJ A z X) :=
  (LipschitzWith.of_dist_le_mul (K := ⟨_, Real.sqrt_nonneg _⟩) (fun z w => by
    rw [Real.dist_eq]
    exact abs_sub_le_iff.mpr ⟨s.returnJ_sub_le A z w X,
      by rw [dist_comm]; exact s.returnJ_sub_le A w z X⟩)).continuous

variable {A}

theorem returnJ_port {B : Row R.B} (p : Port A.obj B.obj) (z : v.system A) (X : A.bdl.Cut) :
    s.returnJ B (p.sys v z) (p.cut (A := A.bdl) (B := B.bdl) X) =
      (B.dim / A.dim) * s.returnJ A z X := by
  induction z using (v.denseRange_pt A).induction_on with
  | hp =>
    exact isClosed_eq ((s.continuous_returnJ B _).comp (p.continuous_sys v))
      (continuous_const.mul (s.continuous_returnJ A _))
  | ih x =>
    obtain ⟨a,b,hx⟩ := x.exists_between
    let q : BPort A.bdl B.bdl := p
    have hp : (q.lat x).Between a b := by
      refine ⟨hx.le, ?_, ?_⟩
      · rw [← q.lat_scalar]
        exact q.lat_mono hx.lo
      · rw [← q.lat_scalar]
        exact q.lat_mono hx.hi
    have hr : Ranked.rk (q.cut X) = (B.dim / A.dim) * Ranked.rk X :=
      q.rank_cut A.rank_pos_bdl X
    rw [Port.sys_pt, s.returnJ_pt B hp, s.returnJ_pt A hx, hr, ← q.lat_strip, ← q.lat_inf,
      q.rank_lat A.rank_pos_bdl, A.rank_bdl, B.rank_bdl,
      mul_sub (B.dim / A.dim), mul_left_comm (B.dim / A.dim) a,
      mul_sub (B.dim / A.dim), div_mul_cancel₀ _ A.dim_pos.ne']

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
