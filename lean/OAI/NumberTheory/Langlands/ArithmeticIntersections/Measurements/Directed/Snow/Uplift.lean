module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Mountain
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Snow
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.KernelAPI
import OAI.Probability.Langlands.CappedBasic

/-!
# Euclidean prices from decks
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Snow

open Probability.Langlands

open _root_.MeasureTheory Pricing

lemma low {m : ℝ} :
    thermal (ENNReal.ofReal m • Measure.dirac 0) 0 ≤ 0 := by
  refine (Capped.thermal_zero_le ?_ (a := 0)).mpr ?_
  · exact ⟨⟨by simp⟩, 0, by simp⟩
  · simp

lemma warm {m d : ℝ} (hm : 0 < m) :
    ⊥ < thermal (ENNReal.ofReal m • Measure.dirac 0) d := by
  by_cases h : d = 0
  · subst d
    refine lt_of_le_of_lt bot_le
      ((Capped.lt_thermal_zero ?_ (a := -1)).mpr ?_)
    · exact ⟨⟨by simp⟩, 0, by simp⟩
    · simpa [callPayoff_smul_measure, callPayoff_dirac, hm.le]
  · simp [thermal, h, thermalZ, integral_smul_measure, hm.le, hm.ne']
    rw [← WithBot.coe_mul]
    exact WithBot.bot_lt_coe _

public theorem uplift [KernelAPI] {C : Ac.{0}} [Tensor C] [QLinear C] [Abel C] [Measured C]
    [TensorMeasured C] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {I : Type} {t : Timer I} {b : Deck I C E}
    (hb : b.Law t (kit C)) (read : b.obs.base = scroll C)
    (hw : b.WireLaw t (kit C) dist)
    (hd : HasDuels t (kit C) b.obs) :
    Mountain C E := by
  let g : Gap E := ⟨dist, fun _ _ ↦ dist_nonneg, dist_comm, dist_self⟩
  have cone : Eucone g.d Set.univ id :=
    ⟨trivial, by simp, by simp, rfl, fun {_ _} _ _ => dist_eq_norm ..⟩
  obtain ⟨_, _, H⟩ := KernelAPI.issue t g
  obtain ⟨p, hp⟩ := H hb hw hd
  refine ⟨p.score, ?_, hp.cheap, fun x y ↦ hp.cone_width cone (Set.mem_univ x)
    (Set.mem_univ y), ?_, ?_⟩
  · have e : (fun _ ↦ True) = (kit C).good := by
      ext; simp [good]
    rw [e]
    exact hp.scoreLaw.law
  · intro X Y f c d
    rw [Price.size, hp.pair (good C _) (good C _) le_rfl, sub_self, read]
    exact low
  · intro X hX s u h c d
    rw [hp.pair (good C _) (good C _) h, read]
    simp only [scroll, Length.rk_aid]
    exact warm hX

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Snow
