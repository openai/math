module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Peel.Geo
public import OAI.NumberTheory.Langlands.BlochKato.TP.Peel.Shore.Pass
import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Film.Lit.Hyphen
import OAI.NumberTheory.Langlands.BlochKato.TP.Light.CombPie

/-!
# AV Peel: detecting good teeth

For P9 TP.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Peel

open scoped NNReal
open Studio Light

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

open Finset

variable {R : Rates K} {c : Comb K} (hc : c.OK R)

private lemma teeth_gentle (hc : c.OK R) (I : Finset c.I) : Gentle (∑ i ∈ I, c.F i) := by
  classical
  induction I using Finset.induction_on with
  | empty => rw [sum_empty]; exact .zero
  | @insert i I hi ih => rw [sum_insert hi]; exact (hc.small _).gentle.add ih

namespace Code

variable {J : Type} (a : Code c J)

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
lemma split (p j) : a.piece p j false + a.piece p j true = a.total := by
  simpa [piece, total] using sum_filter_add_sum_filter_not a.good
    (fun i => a.bit p j i = false) c.F

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
lemma le_piece (p j) {i} (hi : i ∈ a.good) {b} (e : a.bit p j i = b) :
    c.F i ≤ a.piece p j b :=
  single_le_sum (fun _ _ => zero_le) (mem_filter.mpr ⟨hi, e⟩)

include hc

lemma total_le : a.total ≤ c.P :=
  (sum_le_sum_of_subset (subset_univ _)).trans hc.sum_le

lemma gentle : Gentle a.total := teeth_gentle hc _

end Code

include hc

namespace Shore

lemma Z_teeth [R.Valid] {s : Shore K} (l : s.film.Lit R)
    {f g} {z : s.A} (hz : z ∈ s.W f g) (I : Finset c.I)
    (h : ∀ i ∈ I, z ∈ s.Z f g (c.F i)) :
    z ∈ s.Z f g (∑ i ∈ I, c.F i) := by
  classical
  induction I using Finset.induction_on with
  | empty => rwa [sum_empty, Z_zero l]
  | @insert i I hi ih =>
    rw [sum_insert hi]
    have dry : c.F i ⊓ (∑ j ∈ I, c.F j) = 0 := by
      refine le_antisymm ?_ zero_le
      intro x
      rw [Profile.inf_apply, Profile.sum_apply]
      by_cases e : c.F i x = 0
      · exact (min_le_left ..).trans e.le
      refine (min_le_right ..).trans (sum_eq_zero (fun j hj => ?_)).le
      by_contra d
      have ne : i ≠ j := ne_of_mem_of_not_mem hj hi |>.symm
      exact Set.disjoint_left.mp (hc.sep ne) (subset_tsupport _ e) (subset_tsupport _ d)
    rw [forall_mem_insert] at h
    exact (l.hyphenAway (hc.small i).gentle (teeth_gentle hc I) dry _ _).ge ⟨h.1, ih h.2⟩

end Shore

end OAI.NumberTheory.Langlands.BlochKato.TP.Peel
