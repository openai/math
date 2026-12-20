module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusGraphDetection.Charged
public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusGraphDetection.PairSize

/-!
# The gap assuming the vacuum bound

Compare a charged and a vacuum configuration. By the respective
dimension bounds on the answers, we get a rank gap up to the variation
of `raw + tailDim`. This variation has the right sign by our hypotheses
on the branch dimensions and pair/full graph defects.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Detection

open Module
open scoped TensorProduct

variable {k C ι : Type} [Field k] [CommRing C] [Algebra k C] {q : ℕ}

namespace Stage

variable (s : Stage k C q) [FiniteDimensional k C]

private lemma flip {x y r a b : ℝ} (hx : x + a = r) (hy : y + b = r) (h : b ≤ a) : x ≤ y := by
  have e : x + b ≤ y + b := le_trans (add_le_add le_rfl h) (le_of_eq (hx.trans hy.symm))
  exact le_of_add_le_add_right e

lemma baseline_le {κ : Type} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    {S : Slots k C q ι} {T : Slot k C κ}
    (h : Better s T S) :
    ratio ι (q+1) (s.raw S + s.tailDim ι) ≤
      ratio κ (q+1) (s.raw (fun _ => T) + s.tailDim κ) := by
  simp only [raw, tailDim, map_add, map_sum]
  refine add_le_add (add_le_add ?_ (Finset.sum_le_sum ?_))
    (Finset.sum_le_sum (fun a _ => s.ratio_tail_le a.room_le))
  · simp only [W, finrank_pi_fintype, map_sum, ratio_U]; exact le_rfl
  intro c _
  cases c with
  | cross i j a => exact s.ratio_strips_le a.room_le h j.property.symm
  | pair j t u =>
    exact flip (s.ratio_pairR j S) (s.ratio_pairR j (fun _ => T))
      (mul_le_mul_of_nonneg_left (h.pair j j.property) (pow_nonneg (Nat.cast_nonneg _) _))
  | full t => exact flip (s.ratio_fullR S) (s.ratio_fullR (fun _ => T)) h.graph

lemma gap
    (vac : ∀ {κ : Type} [Fintype κ] (S : Slot k C κ) (v : Vacuum s S), Nonempty v.σ →
      finrank k (s.answers (fun _ => S)) + s.tailDim κ + Fintype.card v.σ ^ (q+1) ≤
        s.padding (fun _ => S)) :
    UniformGap s := by
  obtain ⟨test, rank⟩ := s.systemTest
  refine ⟨test, ?_⟩
  intro κ ι _ _ _ _ T S v hc h hpos
  have hne : Nonempty v.σ := by
    by_contra he
    have : IsEmpty v.σ := ⟨fun x => he ⟨x⟩⟩
    simp [Vacuum.density] at hpos
  have lo : test.rank S ≤ s.raw S + s.tailDim ι := by
    have := rank S
    have := s.charged_bound S hc
    omega
  have hi : s.raw (fun _ => T) + s.tailDim κ + Fintype.card v.σ ^ (q+1) ≤
      test.rank (fun _ => T) := by
    have := rank (fun _ => T)
    have := vac T v hne
    omega
  have ed : v.density^(q+1) = ratio κ (q+1) (Fintype.card v.σ ^ (q+1)) := by
    rw [Vacuum.density, div_pow, ratio_apply, Nat.cast_pow]
  rw [ed]
  exact (add_le_add ((ratio_mono lo).trans (s.baseline_le h)) le_rfl).trans (by
    rw [← map_add]
    exact ratio_mono hi)

end Stage
end OAI.AlgebraicGeometry.FunctionFieldBSD.Detection
