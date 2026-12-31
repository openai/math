module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.Room
public import OAI.Probability.Langlands.CallConvolution
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.Mist.MistGap
import OAI.Geometry.Langlands.RelativeDisplacement

/-!
# Convolutions in the air
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.Room

open Geometry.Langlands Probability.Langlands

open _root_.Filter Topology MeasureTheory Mist Room EN Lab

variable {K : LabelKit} {G : Geo K}

def Independent (R : Room G) : Prop :=
  ∀ {A B} (x y : R.base A) (a b : R.base B),
    displacement (R.tensor x a) (R.tensor y b) = displacement x y ∗ displacement a b

variable {R : Room G} {I : Type*} {U : Ultrafilter I}

lemma Independent.pair (h : R.Independent) {A B : Lab K}
    (x y : R.air U A) (a b : R.air U B) :
    displacement (R.pair x a) (R.pair y b) = displacement x y ∗ displacement a b := by
  apply displacement_eq _ _ (integrable_id_conv (integrable_displacement ..)
    (integrable_displacement ..))
  intro t
  apply eq_of_forall_dist_le
  intro ε hε
  have he : 0 < ε/3 := by linarith
  obtain ⟨i,hx,ha,ht⟩ := ((gap_uniform (dew_spec y).rep (dew_spec x).rep he).and
    ((gap_uniform (dew_spec b).rep (dew_spec a).rep he).and
      (gap_uniform (rep_pair R (dew_spec y) (dew_spec b)).rep
                   (rep_pair R (dew_spec x) (dew_spec a)).rep he))).exists
  have e := abs_callPayoff_conv_sub_le
    (integrable_displacement (dew x i) (dew y i)) (integrable_displacement x y)
    (integrable_displacement (dew a i) (dew b i)) (integrable_displacement a b)
    (a := ε/3) (b := ε/3)
    (fun r => by simpa only [callPayoff_displacement] using (hx r).le)
    (fun r => by simpa only [callPayoff_displacement] using (ha r).le) t
  rw [← h, callPayoff_displacement, displacement_univ, displacement_univ,
    Mist.mass, R.mass A, R.mass B, one_mul] at e
  rw [Real.dist_eq, abs_le]
  rw [abs_le] at e
  specialize ht t
  rw [abs_lt] at ht
  constructor <;> linarith

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.Room
