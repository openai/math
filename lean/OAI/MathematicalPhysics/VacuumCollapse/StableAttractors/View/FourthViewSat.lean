module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPowerBall
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra

/-!
# Power balls for fields

With countably many axes, if the complement of the view domain is
`Sat` (countable intersection of internal sets), each fixed bound
in `Band` or `Low` is also a `Sat` condition. Thus these power balls
have `IsSat`, for completeness modulo negligible terms.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View

set_option autoImplicit false

open scoped Sat.Tactic

variable {K : Scale} {E : Type} (F : Type) {ι : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

-- Proof fields via tactics to keep algebra as a private dependency.

/-- Band ball (so moderate elements are the fields with cap x;
negligible elements are null). -/
def ball (d : View K E) (n : ℕ) (x : ℝ) : PowerBall K (E → F) where
  Bd b f := d.Band n x b f
  zero := by exact Band.zero
  add := by exact Band.add
  smul := by exact fun hc h => Band.const_smul h hc
  mono := by exact Band.grow
  congr := by exact Band.congr

/-- Fixed-order ball. -/
def lowBall (d : View K E) (n : ℕ) : PowerBall K (E → F) where
  Bd b f := d.Low n b f
  zero := by exact Low.zero
  add := by exact Low.add
  smul := by exact fun hc h => Low.const_smul h hc
  mono := by exact Low.grow
  congr := by exact Low.congr

variable {F}

lemma ball_negl {d : View K E} {n : ℕ} {x : ℝ} {f : ℋ (E → F)} :
    (d.ball F n x).Negl f ↔ d.Null f :=
  (null_iff_band n x).symm

lemma ball_modt {d : View K E} {n : ℕ} {x : ℝ} {f : ℋ (E → F)} :
    (d.ball F n x).Modt f ↔ d.Cap x f := by
  constructor
  · rintro ⟨_, h⟩
    exact Band.cap h
  · rintro ⟨_, h⟩
    exact ⟨_, h.trade n⟩

section

variable {I : ℋ (Type*)} {S : (ℋ I) → Scale} {d : ∀ i : ℋ I, View (S i) E}
  {f : (ℋ I) → ℋ (E → F)}

@[sat_rule]
lemma sat_null_of_sat_low
    (h : ∀ n m : ℕ, Sat fun i : ℋ I => (d i).Low n (-(m : ℝ)) (f i)) :
    Sat fun i : ℋ I => (d i).Null (f i) := by
  refine (Sat.all fun n => Sat.all (h n)).iff fun _ => ⟨?_, fun h _ _ => h _ _⟩
  intro hf n b
  obtain ⟨m, hm⟩ := exists_nat_gt (-b)
  exact (hf n m).grow (neg_le.mpr hm.le)

@[sat_rule]
lemma sat_not_past {t : (ℋ I) → ℋ ℝ}
    (h : ∀ q : {q : ℚ // (q : ℝ) < 0},
      Sat fun i : ℋ I => ¬ Ev (t i ≤ (q.val : ℝ) * Real.log (S i).val)) :
    Sat fun i : ℋ I => ¬ (S i).Past (t i) := by
  refine (Sat.all h).iff fun i => ⟨?_, fun hn q hq => hn ⟨_, q.property, hq⟩⟩
  rintro h' ⟨c, hc, ht⟩
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hc
  apply h' ⟨q, hq'⟩
  evt [ht]
  exact ht.trans (mul_le_mul_of_nonneg_right hq.le (Real.log_nonneg (S i).one_lt.le))

end

variable {d : View K E} {n : ℕ} {x b : ℝ}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι] in
@[sat_rule]
lemma sat_bd {A : Type} [Norm A] (hd : Sat fun y : ℋ E => ¬ d.has y) :
    Sat fun f : ℋ (E → A) => d.Bd b f := by sati

variable [Countable ι]

@[sat_rule]
lemma sat_low (hd : Sat fun y : ℋ E => ¬ d.has y) :
    Sat fun f : ℋ (E → F) => d.Low n b f := by sati

@[sat_rule]
lemma sat_band (hd : Sat fun y : ℋ E => ¬ d.has y) :
    Sat fun f : ℋ (E → F) => d.Band n x b f := by sati

lemma sat_null (hd : Sat fun y : ℋ E => ¬ d.has y) :
    Sat fun f : ℋ (E → F) => d.Null f := by sati

lemma isSat_ball (hd : Sat fun y : ℋ E => ¬ d.has y) :
    (d.ball F n x).IsSat :=
  fun _ => sat_band hd

lemma isSat_lowBall (hd : Sat fun y : ℋ E => ¬ d.has y) :
    (d.lowBall F n).IsSat :=
  fun _ => sat_low hd

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View
