module
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch.Axle

/-! # Route of star arcs -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch

open DC Function Studio

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]


lemma arcs_price (P : Packets K) (b : ℕ → ℝ) {i : ℕ} {L : Finset ℕ} (hi : i ∉ L)
    {c : ℕ → Seam K} (hc : ∀ j ∈ L, Bud (c j)) :
    ∃ l : Route (Pole K) (Seam K), l.Legal (shortRoad K) ∧
      l.cuts = arcs i L c ∧ l.pay = L ∧ l.used ⊆ insert i L ∧
      l.fee (P.bed b) = ∏ j ∈ L, (c j).mass := by
  induction L using Finset.induction_on with
  | empty => exact ⟨.nil, by simp [Route.fee]⟩
  | @insert j L hj ih =>
    obtain ⟨l,leg,cuts,pay,used,fee⟩ := ih (by grind) (fun k hk => hc k (by simp [hk]))
    refine ⟨.cons (.edge j i (c j)) l,
      ⟨⟨by grind,hc j (by simp)⟩,?_,leg⟩,
      by simp [arcs_insert,cuts], by simp [pay], ?_,
      by simp [Route.fee,Job.fee,hj,fee]⟩
    · simpa using show j ∉ l.used by grind
    · rw [Route.used, Job.used_edge]; grind

lemma twist_axes (B : Bunch K) (d) :
    (B.twist d).axes ⊆ B.axes := by
  apply Twist.axes_sub_subset
  · rw [Twist.axes_neg]
    exact ((Job.tag (S := Seam K) B.i (Pole.pin K (jet d))).axes_subset).trans
      (by simp [Bunch.axes])

  · apply Twist.axes_sum_subset
    intro j hj
    exact (Job.edge (P := Pole K) j B.i (B.p j)).axes_subset.trans
      (by simp [Bunch.axes, Finset.insert_subset_iff,hj])

lemma twist_snd (B : Bunch K) (d) :
    (B.twist d).2 = -(pricks B.i B.leaves B.p).2 := by
  change -0 - _ = _
  simp

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch
