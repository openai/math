module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Loop
public import OAI.AlgebraicGeometry.ZilberPink.Grid.Disk.Gaussian
import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.CenterMeans
import OAI.NumberTheory.Transcendence.PeriodBounds.Arena.CalculusProofs

/-!
Two-point Jensen extraction, adapting PeriodBounds.HodgeGrids.Proof.EdgeInterpolation penalization.

This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.PairedDisks
open OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.CAT MeasureTheory
open OAI.Analysis.Harmonic
open scoped OAI.Analysis.Harmonic OAI.NumberTheory.Transcendence.Schanuel Alphabet
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds

def hub (e : Engine) (j : Region) (u v : C(Circle, PairRoll e)) :=
  Arena.D (wCenter (loopRestrict (j.all _) u)) (wCenter (loopRestrict (j.all _) v))

private lemma extract (bad) (cost : circleMeasure.real bad ≤ 1/2)
    (f : Circle → ℝ) (hf : Continuous f)
    (c : ℝ) (le : c ≤ ∫ z, f z ∂OAI.Analysis.Harmonic.circleMeasure) :
    ∃ z y, y ∉ bad ∧ 2*c ≤ f z + f y + 1 := by
  obtain ⟨z,_,hz⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hf.continuousOn
  have ix := loop_integrable hf
  let D := 2*(f z - c) + 1
  have hD : 0 ≤ D := by
    obtain ⟨a,h⟩ := exists_integral_le ix
    exact add_nonneg (mul_nonneg zero_le_two
      (sub_nonneg.mpr (le.trans (h.trans (hz (Set.mem_univ a)))))) zero_le_one
  have m := measurableSet_toMeasurable OAI.Analysis.Harmonic.circleMeasure bad
  have iy := (integrable_const (μ := OAI.Analysis.Harmonic.circleMeasure) D).indicator m
  obtain ⟨y,h⟩ := exists_integral_le (ix.sub iy)
  rw [integral_sub' ix iy, integral_indicator_const _ m, smul_eq_mul, Pi.sub_apply] at h
  have q : circleMeasure.real (toMeasurable OAI.Analysis.Harmonic.circleMeasure bad) ≤ 1/2 := by
    simpa [Measure.real] using cost
  have lower := (sub_le_sub le (mul_le_mul_of_nonneg_right q hD)).trans h
  have g : y ∉ toMeasurable OAI.Analysis.Harmonic.circleMeasure bad := by
    intro j
    rw [Set.indicator_of_mem j] at lower
    have : f y ≤ f z := hz (Set.mem_univ y)
    dsimp [D] at lower
    linarith
  refine ⟨z,y,fun b => g (subset_toMeasurable OAI.Analysis.Harmonic.circleMeasure bad b), ?_⟩
  rw [Set.indicator_of_notMem g] at lower
  dsimp [D] at lower
  linarith

private lemma boundary_raw {A : Arena} {X : Type} [AddCommGroup X] [Alphabet X]
    (f g : C(Circle, A X)) (bad)
    (cost : circleMeasure.real bad ≤ 1/2) :
    ∃ z y, y ∉ bad ∧
      2 * Arena.D (wCenter f) (wCenter g) ≤ Arena.D (f z) (g z) + Arena.D (f y) (g y) + 1 := by
  have h : Continuous (fun z => Arena.defect id (g z) (f z)) :=
    let k := (Arena.continuous_defect (A := A) id).comp (g.continuous.prodMk f.continuous)
    k
  have l := Arena.defect_wCenter id g f
  exact extract bad cost _ h _ l

theorem boundary (e : Engine) (j : Region) (u v : C(Circle, PairRoll e)) (bad)
    (cost : circleMeasure.real bad ≤ 1/2) :
    ∃ z y, y ∉ bad ∧
      2 * hub e j u v ≤ toll e j (u z) (v z) + toll e j (u y) (v y) + 1 := by
  let f := loopRestrict (j.all _) u
  let g := loopRestrict (j.all _) v
  obtain ⟨z,y,hy,d⟩ := boundary_raw f g bad cost
  exact ⟨z,y,hy,by simpa only [f,g,loopRestrict_apply,toll,hub] using d⟩

end OAI.AlgebraicGeometry.ZilberPink.Grid.PairedDisks
