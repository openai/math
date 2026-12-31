module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Capsule.Common
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TiltTensor
import OAI.NumberTheory.Langlands.Score.PairLayer
import OAI.Probability.Langlands.Call
import OAI.NumberTheory.Langlands.Degree.HNMean
import OAI.NumberTheory.Langlands.Degree.HN
import OAI.NumberTheory.Langlands.ScoreDegree

/-!
# Direct presentation of tilt convolution
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Capsule

open Probability.Langlands

open Arith _root_.MeasureTheory Set
open scoped Ac

variable {R : Arith} [Coherent R]

lemma bill_eq (A : R.Bundle) {fs} (hf : ∀ F ∈ fs, Score.FiniteStep F)
    (X : A.Cut) : bill A fs X = A.tilt fs X := by
  rw [bill, Bundle.tilt, Degree.add_apply, Bundle.degree_apply]
  congr 1
  induction fs with
  | nil => simp
  | cons F fs ih =>
    have h := (hf F (by simp)).bounded.l2.l1
    simp only [List.map_cons, List.sum_cons, EReal.coe_add, Degree.add_apply,
      Score.degree_apply h, (Score.pair_ind_by_layer h X).2,
      ih (fun _ h' => hf _ (List.mem_cons_of_mem _ h'))]
    rfl

lemma slope (A : R.Bundle) {fs} (hf : ∀ F ∈ fs, Score.FiniteStep F) :
    Slope A fs (A.tilt fs).hn.law where
  finite := inferInstance
  integrable := Degree.hn_l1 _
  mass := by rw [Score.law_real_univ]; simp; rfl
  mean := by
    rw [bill_eq A hf]
    change ((A.tilt fs).hn.mean : EReal) = _
    rw [Degree.mean_hn, Degree.coe_total]
  call t := by
    let D := A.tilt fs
    simp_rw [bill_eq A hf]
    change IsGreatest (range (D.net t)) ↑(callPayoff _ _)
    rw [← Degree.profit_eq_callPayoff]
    refine ⟨⟨_, D.net_hn_ge t⟩, ?_⟩
    rintro _ ⟨X, rfl⟩
    exact D.net_le_profit t _

lemma Slope.unique {A : R.Bundle} {fs} {μ ν} (h : Slope A fs μ) (k : Slope A fs ν) : μ = ν := by
  have := h.finite
  have := k.finite
  exact measure_ext_of_callPayoff h.integrable k.integrable fun t =>
    EReal.coe_eq_coe_iff.mp ((h.call t).unique (k.call t))

theorem tilts_iff : Tilts R ↔ TiltConvolution R := by
  constructor
  · intro h A B fs gs hs p f g
    have k := p.finiteStep f g
    exact h A B p f g k _ _ _ (slope A f) (slope B g) (slope _ k)
  · intro h A B fs gs hs p f g k μ ν κ m n z
    rw [m.unique (slope A f), n.unique (slope B g), z.unique (slope _ k)]
    exact h A B p f g

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Capsule
