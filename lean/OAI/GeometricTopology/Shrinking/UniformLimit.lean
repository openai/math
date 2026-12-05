module

public import OAI.GeometricTopology.Shrinking.Diagram

namespace OAI

@[expose] public section

namespace GeometricTopology.Shrinking
open Set Function Topology TopologicalSpace Filter Metric
set_option autoImplicit false
noncomputable section
variable {X Y Z ι : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
 [CompactSpace X] [CompactSpace Y]

/-- Limit argument for all-sizes relation refinement. -/
def HasSmallFibers (N : Set (X × Y)) (ε : ℝ) := ∀ ⦃x x' y⦄, (x, y) ∈ N → (x', y) ∈ N → dist x x' < ε

/-- This argument could be reused with other measurable conditions open on the fibers. -/
theorem open_thickening {F : Set (X × Y)} (c : IsClosed F) {ε : ℝ} (h : HasSmallFibers F ε) :
    ∃ U, IsOpen U ∧ F ⊆ U ∧ HasSmallFibers U ε := by
  let B : Set ((X × Y) × (X × Y)) := {z | ¬(z.1.2 = z.2.2 ∧ ε ≤ dist z.1.1 z.2.1)}
  have W : IsOpen B := ((isClosed_eq (continuous_snd.comp continuous_fst)
    (continuous_snd.comp continuous_snd)).inter (isClosed_le continuous_const
    ((continuous_fst.comp continuous_fst).dist (continuous_fst.comp continuous_snd)))).isOpen_compl
  have J : F ×ˢ F ⊆ B := by
    rintro ⟨⟨x, b⟩, ⟨y, a⟩⟩ ⟨t, v⟩ ⟨w, u⟩; obtain rfl : b = a := w; exact (h t v).not_ge u
  obtain ⟨A, C, a, t, u, v, r⟩ := generalized_tube_lemma c.isCompact c.isCompact W J
  refine ⟨A ∩ C, a.inter t, subset_inter u v, fun x x' y k u => ?_⟩
  exact lt_of_not_ge (fun m => r (show ((x, y), (x', y)) ∈ _ from ⟨k.1, u.2⟩) ⟨rfl, m⟩)

-- consider a family of closed, onto correspondences; can shrink left/right within any open
-- neighborhood preserving protection. Nested intersection argument; no need converge pointwise.
theorem relation_limit {R : ι → Set (X × Y)} {s : ι} {K U : Set (X × Y)}
    (c : ∀ i, IsClosed (R i)) (a : ∀ i (x : X), ∃ y : Y, (x, y) ∈ R i)
    (b : ∀ i (y : Y), ∃ x : X, (x, y) ∈ R i) (m : ∀ i, K ⊆ R i) (o : IsOpen U) (u : R s ⊆ U)
    (d : ∀ ε > 0, ∀ i, ∀ V, IsOpen V → R i ⊆ V → ∃ j, R j ⊆ V ∧ HasSmallFibers (R j) ε)
    (d' : ∀ ε > 0, ∀ i, ∀ V, IsOpen V → R i ⊆ V → ∃ j, R j ⊆ V ∧ HasSmallFibers (Prod.swap ⁻¹' R j) ε) :
    ∃ r : CompactGraph (univ : Set X) (univ : Set Y), K ⊆ r.graph ∧ r.graph ⊆ U := by
  classical
  let S := { x : ι × Set (X × Y) // IsOpen x.2 ∧ R x.1 ⊆ x.2 }
  let ε (n : ℕ) := 1 / (n+1 : ℝ)
  have w (n : ℕ) (A : S) : ∃ B : S, closure B.val.2 ⊆ A.val.2 ∧ HasSmallFibers (closure B.val.2) (ε n) ∧
      HasSmallFibers (Prod.swap ⁻¹' closure B.val.2) (ε n) := by
    have p : 0 < ε n := by unfold ε; positivity
    obtain ⟨i, f, h⟩ := d (ε n) p A.val.1 A.val.2 A.prop.1 A.prop.2
    obtain ⟨v, t, V, H⟩ := open_thickening (c i) h
    obtain ⟨j, e, g⟩ := d' (ε n) p i _ (t.inter A.prop.1) (subset_inter V f)
    obtain ⟨W, w, S', L⟩ := open_thickening ((c j).preimage continuous_swap) g
    obtain ⟨F, K', u, Y⟩ := normal_exists_closure_subset (c j)
      ((t.inter A.prop.1).inter (w.preimage continuous_swap))
      (subset_inter e (fun x v => S' (show x.swap ∈ _ from Prod.swap_swap x ▸ v))) -- specifies preimage inference?
    refine ⟨⟨(j, F), K', u⟩, fun _ z => (Y z).1.2,
      fun x x' v h k => H (Y h).1.1 (Y k).1.1, fun x x' v h k => ?_⟩
    exact L (Y (show (v, x) ∈ closure F from h)).2 (Y (show (v, x') ∈ closure F from k)).2
  choose next e l r using w
  let φ : ℕ → S := fun n => Nat.rec (next 0 ⟨(s, U), o, u⟩) (fun n p => next (n+1) p) n
  let D (n : ℕ) := closure (φ n).val.2
  let C := ⋂ n, D n
  have j (n : ℕ) : R (φ n).val.1 ⊆ D n := subset_trans (φ n).prop.2 subset_closure
  have A (n : ℕ) : D (n+1) ⊆ D n := subset_trans (e (n+1) (φ n)) subset_closure
  have t (n : ℕ) : HasSmallFibers (D n) (ε n) := by cases n with
    | zero => exact l 0 ⟨(s, U), o, u⟩
    | succ n => exact l (n+1) (φ n)
  have t' (n : ℕ) : HasSmallFibers (Prod.swap ⁻¹' D n) (ε n) := by cases n with
    | zero => exact r 0 ⟨(s, U), o, u⟩
    | succ n => exact r (n+1) (φ n)
  refine ⟨{
    rel := fun x y => (x, y) ∈ C
    compact := (isClosed_iInter (fun n => (show IsClosed (D n) from isClosed_closure))).isCompact
    source_iff := ?_
    target_iff := ?_
    injective_iff := ?_ }, ?_, ?_⟩
  · intro x; refine iff_of_true ?_ (mem_univ _)
    have h (n : ℕ) : IsClosed (Prod.mk x ⁻¹' D n) := isClosed_closure.preimage (Continuous.prodMk_right _)
    obtain ⟨y, f⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (fun n => Prod.mk x ⁻¹' D n)
      (fun n => (preimage_mono (f := Prod.mk x) (A n))) (fun n => (a (φ n).val.1 x).imp (fun y p => j n p))
      (h 0).isCompact h
    exact ⟨y, mem_iInter.mpr (fun n => mem_iInter.mp f n)⟩
  · intro y; refine iff_of_true ?_ (mem_univ _)
    have h (n : ℕ) : IsClosed ((fun x : X => (x, y)) ⁻¹' D n) := isClosed_closure.preimage (Continuous.prodMk_left _)
    obtain ⟨x, f⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (fun n => (fun x : X => (x, y)) ⁻¹' D n)
      (fun n => (preimage_mono (f := fun x : X => (x, y)) (A n)))
      (fun n => (b (φ n).val.1 y).imp (fun x p => j n p)) (h 0).isCompact h
    exact ⟨x, mem_iInter.mpr (fun n => mem_iInter.mp f n)⟩
  · intro x y x' y' h g; constructor
    · rintro rfl; by_contra u
      obtain ⟨n, k⟩ := exists_nat_one_div_lt (dist_pos.mpr u)
      exact k.not_ge (t' n (show (y, x) ∈ _ from mem_iInter.mp h n) (mem_iInter.mp g n)).le
    rintro rfl; by_contra u
    obtain ⟨n, k⟩ := exists_nat_one_div_lt (dist_pos.mpr u)
    exact k.not_ge (t n (mem_iInter.mp h n) (mem_iInter.mp g n)).le
  · exact subset_iInter (fun n => (m _).trans (j n))
  · exact (iInter_subset D 0).trans (e 0 ⟨(s, U), o, u⟩)

end
end GeometricTopology.Shrinking

end

end OAI
