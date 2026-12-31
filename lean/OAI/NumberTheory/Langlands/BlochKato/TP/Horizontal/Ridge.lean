module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Comb

import OAI.NumberTheory.Langlands.Profile.Mass

/-!
# The total pressure budget of a comb
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal

open Light


namespace Ridge

section
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

private lemma moment (f : Profile K) : f.moment = (f.weight 1).mass := by
  simp [Profile.moment, Profile.mass]

lemma nn (f : Profile K) : 0 ≤ f.mass + f.moment := by
  rw [moment]
  exact add_nonneg (Profile.mass_nonneg _) (Profile.mass_nonneg _)

lemma moment_nonneg (f : Profile K) : 0 ≤ f.moment := by
  rw [moment]; exact Profile.mass_nonneg _

lemma moment_le {f g : Profile K} (h : f ≤ g) : f.moment ≤ g.moment := by
  rw [moment, moment]
  apply Profile.mass_le_mass
  intro z
  exact mul_le_mul_of_nonneg_left (h z) (Real.exp_pos _).le

end

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

variable {R : Rates K} {c : Comb K}

lemma sum_teeth (ok : c.OK R) : ∑ i, c.F i ≤ c.P := by
  intro z
  rw [Profile.sum_apply]
  by_cases nz : ∃ i, c.F i z ≠ 0
  · obtain ⟨i,hi⟩ := nz
    rw [Finset.sum_eq_single i _ (by simp)]
    · exact ok.le i z
    · intro j _ ji
      by_contra hj
      exact Set.disjoint_left.mp (ok.sep ji) (subset_tsupport _ hj) (subset_tsupport _ hi)
  · push Not at nz
    simp [nz]

lemma total (ok : c.OK R) :
    |∑ i, ((c.F i).mass + (c.F i).moment)| ≤ c.P.mass + c.P.moment := by
  rw [abs_of_nonneg (Finset.sum_nonneg (fun _ _ => nn _)), Finset.sum_add_distrib]
  refine add_le_add (by simpa using Profile.mass_le_mass (sum_teeth ok)) ?_
  simp only [moment, ← Profile.mass_sum]
  apply Profile.mass_le_mass
  intro z
  have t := mul_le_mul_of_nonneg_left (sum_teeth ok z) (Real.exp_pos z.1.toAdd).le
  simpa only [Profile.sum_apply, Profile.weight_apply, one_mul, Finset.mul_sum] using t

end Ridge

end OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal
