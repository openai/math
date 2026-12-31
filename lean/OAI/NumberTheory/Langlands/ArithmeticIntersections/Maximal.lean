module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.RankAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Joint
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeTrivial
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.Bars
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid.Generic
import OAI.NumberTheory.Langlands.Profile.Mass

/-! Maximal evaluation rank on disjoint bands. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

lemma mass_sup_boxes {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
    {L : ℝ} {ι : Type*} (s : Finset ι) (B : ι → Box L)
    (disj : (s : Set ι).Pairwise (fun i j => Disjoint (B i).band.region (B j).band.region)) :
    (s.sup (fun i => (B i).profile (G := G))).mass = ∑ i ∈ s, (B i).mass := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Profile.mass_zero
  | @insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sum_insert hi]
    let f (k : ι) := (B k).profile (G := G)
    have p : ∀ j ∈ s, f i ⊓ f j = ⊥ := by
      intro j hj
      apply bot_unique
      intro z
      have m := disj (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hj)
        (by rintro rfl; contradiction)
      change min ((B i).bar .univ z) ((B j).bar .univ z) ≤ 0
      by_cases h : z.1.toAdd ∈ (B i).band.region
      · apply min_le_of_right_le
        exact (Box.bar_notMem _ _ (fun hx => Set.disjoint_left.mp m h hx.1)).le
      · exact min_le_of_left_le (Box.bar_notMem _ _ (fun hx => h hx.1)).le
    have bot : f i ⊓ s.sup f = 0 :=
      (Finset.disjoint_sup_right.mpr (fun j hj => disjoint_iff.mpr (p j hj))).eq_bot
    have add := Profile.mass_sup_add_mass_inf (f i) (s.sup f)
    rw [bot, Profile.mass_zero, add_zero] at add
    unfold f at add
    rw [add, Box.mass_profile, ih (fun _ hj _ hk =>
      disj (Finset.mem_insert_of_mem hj) (Finset.mem_insert_of_mem hk))]

namespace Tape.Valid

variable {R : Arith} [LengthComplete R.G] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable [HaveTapeRank] [PNT.PrimeTheorem]
variable (ht : t.Valid) {w : ℝ} (hw : 0 ≤ w)
  {ι : Type*} (s : Finset ι) (B : ι → Box L)
  (disj : (s : Set ι).Pairwise (fun i j => Disjoint (B i).band.region (B j).band.region))
include ht hw disj

lemma rank_ev_inf :
    rk (s.inf fun i => (t.evG (B i) w).ker) =
      t.mult * max (w - ∑ i ∈ s, (B i).mass) 0 := by
  have v := ht.trivial_phase Unit
  have h := v.interpolates hw (s.sup fun i => (B i).profile)
  rw [(v.label.kernel_laws ht hw).finset_sup, mass_sup_boxes s B disj] at h
  simpa only [v.label.kernel_profile ht hw] using h

lemma joint_ev (le : ∑ i ∈ s, (B i).mass ≤ w) :
    Joint s (fun i => t.evG (B i) w) := by
  rw [(Joint.generic _ _).2]
  change ∑ i ∈ s, (t.S (B i) w).rank ≤
    (t.T w).rank - rk (s.inf fun i => (t.evG (B i) w).ker)
  simp only [ht.rankS, ht.rank hw, ← Finset.mul_sum, ht.rank_ev_inf hw s B disj,
    max_eq_left (sub_nonneg.mpr le), mul_sub, sub_sub_cancel, le_refl]

end Tape.Valid
end OAI.NumberTheory.Langlands.ArithmeticIntersections
