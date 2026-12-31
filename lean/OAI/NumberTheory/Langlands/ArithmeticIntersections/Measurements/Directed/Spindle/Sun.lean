module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle.Vapor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Axis
public import Mathlib.Analysis.InnerProductSpace.Basic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.BookLemmas
import OAI.NumberTheory.Langlands.ScoreAlgebra

/-! # Antipodal Gaussian assignments -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle

variable {I N : Type} {c : Clock I}
variable {D : Ac.{0}} [Tensor D] [Abel D] [Measured D] [LengthComplete D] [TensorMeasured D]
variable {F : Frame c D}

omit [TensorMeasured D] in
theorem opposed_symm {x y : Assignment F} (e : x + y = 0) : y + x = 0 := by
  rw [← e]
  refine Assignment.ext fun X ↦ ?_
  exact Score2.ext (congrArg Score.ge (add_comm (y.flag X).toScore (x.flag X).toScore))

theorem opposed_iff {x y : Assignment F} (p : Assignment.Wedge x y) :
    x + y = 0 ↔ p.u + p.v = 0 := by
  rw [← show p.put (p.u + p.v) = x + y by
    rw [p.put_add p.u_mem p.v_mem, p.put_u, p.put_v], ←p.put_zero]
  constructor
  · intro e
    have h := p.d_put (p.add_mem p.u_mem p.v_mem) p.zero_mem
    rw [e, Assignment.d_self, sub_zero] at h
    exact norm_eq_zero.mp h.symm
  · intro e
    rw [e]

/-- A family of antipodal unit assignments. -/
structure Sun (F : Frame c D) (N : Type) where
  valid : F.Valid
  unit : N → Assignment F
  gaussian_unit (i) : (unit i).Gaussian 1
  opp {i j} : i ≠ j → unit i + unit j = 0

namespace Sun

variable (s : Sun F N)

def put : RayStar N → Assignment F
| .center => 0
| .tip i r _ => (s.unit i).scale r

lemma zero : s.put 0 = 0 := rfl

lemma ray (i) {r} (hr : 0 ≤ r) : s.put (.ray i r) = (s.unit i).scale r := by
  rcases hr.eq_or_lt with rfl|h
  · simp only [RayStar.ray, lt_self_iff_false, ↓reduceDIte, s.zero]
    exact Assignment.ext fun X ↦ Score2.ext (congrArg Score.ge (Score.scale_zero _).symm)
  · rw [RayStar.ray, dite_eq_left h]; rfl

lemma dilate {t} (ht : 0 ≤ t) (x : RayStar N) :
    s.put (x.dilate t) = (s.put x).scale t := by
  cases x with
  | center => exact Assignment.ext fun X ↦ Score2.ext (congrArg Score.ge (Score.zero_scale _).symm)
  | tip i r hr =>
    rw [RayStar.dilate, ray _ _ (mul_nonneg ht hr.le)]
    exact Assignment.ext fun X ↦ Score2.ext (congrArg Score.ge (Score.scale_scale _ hr.le ht).symm)

private lemma on_line (a : Apt N) (p : Assignment.Wedge (s.unit a.pos) (s.unit a.neg)) (x : ℝ) :
    x • p.u ∈ p.S ∧ p.put (x • p.u) = s.put (a.star x) := by
  rcases le_total 0 x with h|h
  · exact ⟨p.smul_mem h p.u_mem, by
      rw [p.put_smul h p.u_mem, p.put_u, Apt.star_of_nonneg _ h, s.ray _ h]⟩
  · have hop : p.u = -p.v :=
      eq_neg_of_add_eq_zero_left ((opposed_iff p).mp (s.opp a.ne.symm))
    rw [hop, smul_neg, ← neg_smul]
    exact ⟨p.smul_mem (neg_nonneg.mpr h) p.v_mem, by
      rw [p.put_smul (neg_nonneg.mpr h) p.v_mem, p.put_v,
        Apt.star_of_nonpos _ h, s.ray _ (neg_nonneg.mpr h)]⟩

variable [PairAPI.{0}]

lemma add (a : Apt N) (x y : ℝ) :
    s.put (a.star (x+y)) = s.put (a.star x) + s.put (a.star y) := by
  obtain ⟨p⟩ := (PairAPI.pair s.valid (s.gaussian_unit a.pos) (s.gaussian_unit a.neg)).wedge
  have l := s.on_line a p
  rw [← (l _).2, add_smul, p.put_add (l x).1 (l y).1, (l x).2, (l y).2]

lemma linear (a : Apt N) (x y t u : ℝ) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    s.put (a.star (t*x+u*y)) =
      (s.put (a.star x)).scale t + (s.put (a.star y)).scale u := by
  rw [add, ← dilate _ ht, ← dilate _ hu,
    RayStar.dilate_star ht, RayStar.dilate_star hu]

lemma dist (a : Apt N) (x y : ℝ) :
    (s.put (a.star x)).d (s.put (a.star y)) = ‖x-y‖ := by
  obtain ⟨p⟩ := (PairAPI.pair s.valid (s.gaussian_unit a.pos) (s.gaussian_unit a.neg)).wedge
  have hu := Assignment.Wedge.norm_u s.valid p (s.gaussian_unit a.pos)
  have hn : ‖p.u‖ = 1 := by nlinarith [norm_nonneg p.u]
  have l := s.on_line a p
  rw [← (l x).2, ← (l y).2, p.d_put (l x).1 (l y).1, ←sub_smul, norm_smul, hn, mul_one]

lemma gaussian (x : RayStar N) : ∃ v, (s.put x).Gaussian v := by
  cases x with
  | center => exact ⟨_, Vapor.gaussian_zero s.valid⟩
  | tip i _ hr =>
    exact ⟨_, (PairAPI.pair s.valid (s.gaussian_unit i) (s.gaussian_unit i)).scale_left _ hr.le⟩

end Sun
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle
