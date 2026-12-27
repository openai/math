module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.Uniform
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.RankZero


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation

open Filter Set

open Common P4 P5 P3.Potential Real MeasureTheory
open scoped Topology ComplexOrder

open SampleSeed

variable {ι : Type*} [Fintype ι] {X Y : ι → EC ℚ} {n : ι → ℤ}

private lemma relative_via_rankzero (hr : gap X n = 0)
    (hg : ∀ i, (X i).Twin (Y i))
    (hY : ∀ i, (Y i).rank = 0) :
    Verified X n := by
  let Z := Sum.elim X Y
  let m := Sum.elim n (-n)
  let B := Basin.chosen
  have g : gap Z m = 0 := by
    simpa [gap, Z, m, Fintype.sum_sum_type, hY] using hr
  have d : ∑ i, m i * B.degree (Z i).toGS = 0 := by
    simp [m,Z,Fintype.sum_sum_type,fun i => B.degree_eq_of_geom (hg i).geom]
  obtain ⟨ho,hc⟩ := (relativeSamples B).verified (by
    rintro (i|i)
    · exact ⟨_,hg i,hY i⟩
    · exact EC.hasPeer_zero (hY i)) (by simp [m,Fintype.sum_sum_type]) g d
  have hz (i) := rankZero.goal _ (hY i)
  rw [g] at ho
  refine ⟨?_,?_⟩
  · rw [hr]
    simpa [m,Z,an,Fintype.sum_sum_type,fun i => (hz i).1,hY] using ho
  · apply mul_right_cancel₀ (norm_ne_zero_iff.mpr (lead_ne Y (-n)))
    simpa [lead,m,Z,Fintype.prod_sum_type,← fun i => (hz i).2] using hc

theorem relative_verified (X : ι → EC ℚ) (n : ι → ℤ) (hp : ∀ i, (X i).HasPeer)
    (hr : gap X n = 0) : Verified X n := by
  choose Y hg hY using hp
  exact relative_via_rankzero hr hg hY

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation
