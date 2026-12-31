module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TriangleJoin
import OAI.NumberTheory.Langlands.Profile.Translate
import OAI.NumberTheory.Langlands.Profile.ZoomBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ThinTest
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.Burst
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutSize
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotPack

/-!
# Elementary lower bound for triangles

We peel off a small first-axis strip paired with a second-axis slot (a
rectangle made out of strict tests). Project to the residual width; we
still see a triangle by using the remaining infinite epochs. Iterate to
decrease the first width down to the moment. On the residual, reverse the
axes and do the same to decrease all the way to zero.

This works without generation or indiscernibility.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι : Type} {S : Space}

namespace Slots.Pair

open Langlands

variable {A : Slots G ι S} {P Q : Chart G ι} (h : A.Pair P Q)
    {f : Profile G} {E : Set ι}
include h

/-- Project to any residual width; still see the triangle on the epochs
disjoint from the cuts. -/
theorem project_le (f : Profile G) {X Y : MP G ι} {F}
    (sub : F ⊆ E) (d : ∀ i ∈ F, X i = 0 ∧ Y i = 0) :
    (A.box (P.cut X) (Q.cut Y)).size (A.triOn (P.cut X) (Q.cut Y) f F) ≤
      (A.triOn P Q f E).gap (A.box (P.cut X) (Q.cut Y)).lo := by
  rw [h.mds.triOn_cut h.mobile h.sep f d, Ivl.size_def, ← Cut.gap_eq]
  exact Cut.gap_mono_left (A.triOn_mono P Q le_rfl sub) _

private abbrev size (A : Slots G ι S) (P Q : Chart G ι) (f : Profile G) (E : Set ι) :=
  (A.box P Q).size (A.triOn P Q f E)

private theorem peel {X Y : MP G ι}
    (e : A.rect P Q X Y ≤ A.triOn P Q f E)
    (small : X.mass ≤ max P.width 0)
    {F} (sub : F ⊆ E) (d : ∀ i ∈ F, X i = 0) :
    size A (P.cut X) Q f F + X.mass * min (max Q.width 0) Y.mass ≤
      size A P Q f E := by
  have a := h.project_le f (Y := 0) sub (fun i hi => ⟨d i hi, rfl⟩)
  have b : A.rect P Q X Y ≤ (A.box (P.cut X) (Q.cut 0)).lo :=
    sup_le ((Cut.tensor_mono le_rfl (A.slot_le Q Y)).trans le_sup_left)
      (h.mds.box_cut X 0).lo_le
  rw [Q.cut_zero] at a b
  rw [(A.box P Q).gap_eq_size_sub_size] at a
  have k := (A.box P Q).size_mono (le_inf e b)
  rw [h.size_rect, min_eq_right small] at k
  exact (add_le_add le_rfl k).trans (le_sub_iff_add_le.mp a)

/-- Fresh strips peelable against the union of all strips of a tested pack. -/
theorem test_rect (s : Strip G) (B : StripPack G)
    (k : ∀ r, Test f s (B.strip r)) {i} (hi : i ∈ E) :
    A.rect P Q (.single i s.profile) (.single i B.profile) ≤ A.triOn P Q f E :=
  (h.rect_join_right (r := (· ≤ A.triOn P Q f E)) (A.has_triOn ..).1 sup_le _).pack B
    (fun r => A.tile_le_triOn P Q hi (k r))

private theorem peel_many (s : Strip G) (B : StripPack G)
    (k : ∀ r, Test f s (B.strip r)) (hE : E.Infinite)
    (n : ℕ) (small : n * s.profile.mass ≤ max P.width 0) :
    ∃ P', A.Pair P' Q ∧ max P'.width 0 = max P.width 0 - n * s.profile.mass ∧
      ∃ F : Set ι, F.Infinite ∧
        size A P' Q f F + n * s.profile.mass * min (max Q.width 0) B.profile.mass ≤
          size A P Q f E := by
  induction n generalizing P E with
  | zero => exact ⟨P, h, by simp, E, hE, by simp⟩
  | succ n ih =>
      obtain ⟨i, hi⟩ := hE.nonempty
      let X : MP G ι := Finsupp.single i s.profile
      rw [Nat.cast_succ, add_mul, one_mul] at small ⊢
      have ns := mul_nonneg (Nat.cast_nonneg n) s.profile.mass_nonneg
      have sx : s.profile.mass ≤ max P.width 0 := (le_add_of_nonneg_left ns).trans small
      have mx : X.mass = s.profile.mass := MP.mass_single ..
      have w : max (P.cut X).width 0 = max P.width 0 - s.profile.mass := by
        rw [P.width_cut, mx]
        rcases le_total 0 P.width with g|g
        · rw [max_eq_left g] at sx
          rw [max_eq_left (sub_nonneg.mpr sx), max_eq_left g]
        · rw [max_eq_right g] at sx
          rw [le_antisymm sx s.profile.mass_nonneg, sub_zero, sub_zero]
      have hh : A.Pair (P.cut X) Q := ⟨h.mds, h.mobile, h.sep⟩
      obtain ⟨P', h', width, F, hF, nxt⟩ := ih hh (hE.sdiff (finite_singleton i))
        (by rw [w]; exact le_sub_iff_add_le.mpr small)
      refine ⟨P', h', by rw [width, w]; abel, F, hF, ?_⟩
      have first := h.peel (X := X) (h.test_rect s B k hi) (mx.le.trans sx)
        (show E \ {i} ⊆ E from sdiff_subset)
        (fun _ hj => Finsupp.single_eq_of_ne hj.2)
      rw [mx, MP.mass_single] at first
      rw [add_mul, ← add_assoc]
      exact (add_le_add nxt le_rfl).trans first

variable [T2Space G] [SecondCountableTopology G]

private theorem lower_step (hf : f.Jordan) (hE : E.Infinite)
    {a b : ℝ} (ha : 0 ≤ a) (hap : a ≤ max P.width 0)
    (r : ∀ P', A.Pair P' Q → max P'.width 0 = max P.width 0 - a →
      ∀ F : Set ι, F.Infinite → b ≤ size A P' Q f F) :
    b + a * min (max Q.width 0) f.mass ≤ size A P Q f E := by
  have approx (ε : ℝ) (hε : 0 < ε) :
      b + a * min (max Q.width 0) (f.mass - ε) ≤ size A P Q f E := by
    obtain ⟨B, _, g, k⟩ := exists_pack_test hf 1 hε
    simp only [inv_one, Profile.right_one] at k
    obtain ⟨s, J, j, _, m⟩ := MP.burst_fill k hE ha
    rw [MP.burst_mass] at m
    obtain ⟨P', p, w, F, hF, next'⟩ := h.peel_many s B j hE _ (m.le.trans hap)
    rw [m] at w next'
    exact (add_le_add (r _ p w _ hF)
      (mul_le_mul_of_nonneg_left (min_le_min le_rfl g.le) ha)).trans next'
  let v (ε : ℝ) := b + a * min (max Q.width 0) (f.mass - ε)
  have c : ContinuousWithinAt v (Ioi 0) 0 := by unfold v; fun_prop
  simpa [v] using le_of_tendsto c ((eventually_mem_nhdsWithin).mono approx)

private theorem lower_mass (hf : f.Jordan) (hE : E.Infinite) :
    max P.width 0 * min (max Q.width 0) f.mass ≤ size A P Q f E := by
  rw [← zero_add (_ * _)]
  exact h.lower_step hf hE (le_max_right ..) le_rfl
    (fun _ _ _ _ _ => (A.has_triOn ..).size_nonneg)

private theorem lower_moment (hf : f.Jordan) (hE : E.Infinite) :
    max Q.width 0 * min (max P.width 0) f.moment ≤ size A P Q f E := by
  have a := h.symm.lower_mass hf.dual hE
  rw [size, A.triOn_dual, A.box_comm, Profile.mass_dual] at a
  exact a

omit h in
private theorem residual (x : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    max (x - r) 0 = max x 0 - min (max x 0) r := by
  grind

/-- Triangle bound, using only MDS and wire symmetry. -/
theorem lower_triOn (hf : f.Jordan) (hE : E.Infinite) :
    max P.width 0 * max Q.width 0 - max (P.width - f.moment) 0 * max (Q.width - f.mass) 0 ≤
      (A.box P Q).size (A.triOn P Q f E) := by
  let u := min (max P.width 0) f.moment
  have hu : 0 ≤ u := le_min (le_max_right ..) f.moment_nonneg
  have hp : 0 ≤ max P.width 0 - u := sub_nonneg.mpr (min_le_left ..)
  rw [residual P.width f.moment_nonneg, residual Q.width f.mass_nonneg]
  refine le_trans (le_of_eq ?_) (h.lower_step hf hE hp (sub_le_self _ hu)
    (b := max Q.width 0 * u) ?_)
  · unfold u; ring
  intro P' h' w F hF
  have b := h'.lower_moment hf hF
  rw [w, sub_sub_cancel, min_eq_left (show u ≤ _ from min_le_right ..)] at b
  exact b

variable [Infinite ι]

theorem lower_tri (hf : f.Jordan) :
    max P.width 0 * max Q.width 0 - max (P.width - f.moment) 0 * max (Q.width - f.mass) 0 ≤
      (A.box P Q).size (A.tri P Q f) :=
  h.lower_triOn hf infinite_univ

theorem lower_project (hf : f.Jordan) (X Y) :
    max (P.width - X.mass) 0 * max (Q.width - Y.mass) 0 -
      max (P.width - X.mass - f.moment) 0 * max (Q.width - Y.mass - f.mass) 0 ≤
      (A.tri P Q f).gap (A.kernel P Q f X Y) := by
  have e := (X.support.finite_toSet.union Y.support.finite_toSet).infinite_compl
  have k := (h.cut X Y).lower_triOn hf e
  rw [P.width_cut, Q.width_cut] at k
  have d : (A.tri P Q f).gap (A.kernel P Q f X Y) =
      (A.tri P Q f).gap (A.box (P.cut X) (Q.cut Y)).lo := by
    rw [Slots.kernel, Cut.gap, Cut.gap, ← inf_assoc, inf_idem]
  rw [d]
  refine k.trans (h.project_le f (subset_univ _) ?_)
  intro i hi
  exact ⟨Finsupp.notMem_support_iff.mp (fun a => hi (.inl a)),
    Finsupp.notMem_support_iff.mp (fun a => hi (.inr a))⟩

end Slots.Pair
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
