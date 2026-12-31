module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPMass

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TriangleJoin
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Ivl.CutCylSize
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.StripPack.DarbouxLower
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CellOps
import OAI.NumberTheory.Langlands.Profile.ConvDense

/-!
# Strengthening access to substrips
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι : Type} {S : Space}

variable {s t : Strip G} {f : Profile G}

private theorem test_mono (test : Test f s t) {r : Strip G} (le : r.profile ≤ s.profile) :
    Test f r t := by
  have sub (x) (h : x ∈ r.cell.set) : x ∈ s.cell.set ∧ r.age ≤ s.age := by
    have a := le x
    rw [Strip.profile_apply, Strip.profile_apply, indicator_of_mem h] at a
    by_cases k : x ∈ s.cell.set
    · rw [indicator_of_mem k] at a
      exact ⟨k, a⟩
    · rw [indicator_of_notMem k] at a
      exact (r.pos.not_ge a).elim
  obtain ⟨x, m⟩ := r.cell.nonempty
  intro y hy z hz
  obtain ⟨c, a, b⟩ := test y (closure_mono (fun _ h => (sub _ h).1) hy) z hz
  exact ⟨c, lt_of_le_of_lt
    (add_le_add le_rfl (div_le_div_of_nonneg_right (sub x m).2 (scale_pos _).le)) a, b⟩

namespace Slots.Pair

open Langlands

variable {A : Slots G ι S} {P Q : Chart G ι} (h : A.Pair P Q)
  {D : Cut S} {i : ι} {Y : MP G ι} {r : ℝ}

include h

private theorem sup_rect (f g : Profile G) :
    A.rect P Q (.single i (f ⊔ g)) Y =
      A.rect P Q (.single i f) Y ⊔ A.rect P Q (.single i g) Y := by
  classical
  rw [← h.rect_sup_left]
  have e : Finsupp.single i (f ⊔ g) = Finsupp.single i f ⊔ Finsupp.single i g := by
    refine Finsupp.ext fun j => ?_
    by_cases hj : i = j <;> simp [hj]
  rw [e]

private theorem rect_gap (f g : Profile G) :
    (A.rect P Q (.single i f) Y).gap (A.rect P Q (.single i g) Y) ≤
      dist f g * min (max Q.width 0) Y.mass := by
  rw [(A.box P Q).gap_eq_size_sup_sub, ← sup_rect h,
    h.size_rect, h.size_rect, MP.mass_single, MP.mass_single, ← sub_mul]
  refine mul_le_mul_of_nonneg_right ?_ (le_min (le_max_right ..) (MP.mass_nonneg Y))
  rcases le_total (max P.width 0) g.mass with e | e
  · rw [min_eq_left e]
    exact (sub_nonpos.mpr (min_le_left ..)).trans dist_nonneg
  · rw [min_eq_right e]
    refine le_trans (sub_le_sub (min_le_right ..) le_rfl) ?_
    rw [Profile.mass_sup, add_sub_cancel_right]
    exact Profile.mass_sub_le_dist ..

private theorem pack_gap (d : (A.box P Q).lo ≤ D) (B : StripPack G)
    (k : ∀ j, (A.rect P Q (.single i (B.strip j).profile) Y).gap D ≤ (B.strip j).mass * r) :
    (A.rect P Q (.single i B.profile) Y).gap D ≤ B.profile.mass * r := by
  rw [StripPack.mass_profile, Finset.sum_mul, StripPack.profile_eq_sup]
  generalize (Finset.univ : Finset B.ι) = u
  classical
  induction u using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty, Finset.sum_empty]
    change (A.rect P Q (.single i 0) Y).gap D ≤ _
    rw [Finsupp.single_zero, h.rect_zero_left, Cut.gap_eq_zero.mpr d]
  | insert j u m ih =>
    rw [Finset.sup_insert, Finset.sum_insert m, sup_rect h]
    refine le_trans ?_ (add_le_add (k j) ih)
    nth_rw 1 [← sup_idem D]
    exact Cut.gap_sup ..

variable [SecondCountableTopology G] [T2Space G]

omit h in
private theorem approx_from_under_strip {g : Profile G} (gs : g ≤ s.profile) {ε} (he : 0 < ε) :
    ∃ B : StripPack G, B.profile ≤ s.profile ∧ B.profile.mass ≤ g.mass ∧
      dist g B.profile ≤ ε := by
  obtain ⟨f, hf, m, _, k⟩ := g.exists_jordan_approx (half_pos he)
  obtain ⟨B, _, le, d⟩ := StripPack.exists_minorant
    ((hf.inf s.jordan_profile).mono fun _ h => h.lowerSemicontinuousAt)
    (P := fun _ => True) (fun _ => ⟨univ, univ_mem, fun _ _ => trivial⟩) (half_pos he)
  refine ⟨B, le.trans inf_le_right, ?_, ?_⟩
  · rw [← m]
    exact Profile.mass_le_mass (le.trans inf_le_left)
  · have a : dist (f ⊓ s.profile) g ≤ dist f g := by
      simpa only [inf_eq_left.mpr gs] using Profile.dist_inf_le f g s.profile
    rw [dist_comm]
    refine (dist_triangle _ (f ⊓ s.profile) _).trans ?_
    linarith only [a, k, d]

theorem access_subprofile (hr : 0 ≤ r) (d : (A.box P Q).lo ≤ D)
    (access : ∀ u : Strip G, Test f u t → (A.tile P Q i u t).gap D ≤ u.mass * r)
    (test : Test f s t) {g} (gs : g ≤ s.profile) :
    (A.rect P Q (.single i g) (.single i t.profile)).gap D ≤ g.mass * r := by
  let y : MP G ι := .single i t.profile
  let w := min (max Q.width 0) y.mass
  have hw : 0 ≤ w := le_min (le_max_right ..) (MP.mass_nonneg _)
  have id : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_right nhdsWithin_le_nhds
  have lim := (id.mul_const w).add_const (g.mass * r)
  rw [zero_mul, zero_add] at lim
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with ε he
  obtain ⟨B, u, m, k⟩ := approx_from_under_strip gs he
  refine (Cut.gap_triangle _ (A.rect P Q (.single i B.profile) y) _).trans
    (add_le_add ((rect_gap h ..).trans (mul_le_mul_of_nonneg_right k hw))
      ((pack_gap h d B ?_).trans (mul_le_mul_of_nonneg_right m hr)))
  rw [StripPack.profile_eq_sup] at u
  exact fun j => access _ (test_mono test ((Finset.le_sup
    (f := fun j => (B.strip j).profile) (Finset.mem_univ j)).trans u))

end Slots.Pair
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
