module

public import OAI.DifferentialTopology.Handles.ResizeTrace

namespace OAI

@[expose] public section

/-! A descent criterion for an open smooth embedding from two pieces. -/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X Y Z W : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y] [TopologicalSpace Z] [SmoothRetract Z] [TopologicalSpace W] [SmoothRetract W]

variable {U : Set X} {V : Set Y}
    {a : X → Z} {b : Y → Z}
    {p : X → W} {q : Y → W}

lemma glue_open_embeddings [Nonempty W]
    (uo : IsOpen U) (vo : IsOpen V)
    (c : DiffeoOn a U) (d : DiffeoOn b V)
    (e : DiffeoOn p U) (f : DiffeoOn q V)
    (m : ∀ x ∈ U, ∀ y ∈ V, a x = b y ↔ p x = q y) :
    ∃ k : Z → W, DiffeoOn k (a '' U ∪ b '' V) ∧ EqOn (k ∘ a) p U ∧ EqOn (k ∘ b) q V := by
  have w z : ∃ r, (∀ x ∈ U, a x = z → r = p x) ∧ ∀ y ∈ V, b y = z → r = q y := by
    by_cases i : z ∈ a '' U
    · obtain ⟨x, g, rfl⟩ := i
      exact ⟨_, fun y h eq => congr_arg p (c.injOn g h eq.symm),
        fun y h eq => (m _ g _ h).mp eq.symm⟩
    by_cases j : z ∈ b '' V
    · obtain ⟨x, g, rfl⟩ := j
      exact ⟨_, fun y h eq => ((m _ h _ g).mp eq).symm,
        fun y h eq => congr_arg q (d.injOn g h eq.symm)⟩
    exact ⟨Classical.choice inferInstance, fun y h eq => (i ⟨y, h, eq⟩).elim,
      fun y h eq => (j ⟨y, h, eq⟩).elim⟩
  choose k h l using w
  have hx : EqOn (k ∘ a) p U := fun x g => h _ x g rfl
  have hy : EqOn (k ∘ b) q V := fun y g => l _ y g rfl
  refine ⟨k, ⟨?_,?_⟩, hx, hy⟩
  · rintro _ (⟨x, g, rfl⟩ | ⟨y, g, rfl⟩)
    · exact ((e.localDiffeoAt _ g).congrNear (hx.eventuallyEq_of_mem (uo.mem_nhds g))).descend_localDiffeoAt (c.localDiffeoAt _ g)
    · exact ((f.localDiffeoAt _ g).congrNear (hy.eventuallyEq_of_mem (vo.mem_nhds g))).descend_localDiffeoAt (d.localDiffeoAt _ g)
  · rintro _ (⟨x, g, rfl⟩ | ⟨x, g, rfl⟩) _ (⟨y, t, rfl⟩ | ⟨y, t, rfl⟩) z
    · exact congr_arg a (e.injOn g t ((hx g).symm.trans (z.trans (hx t))))
    · exact (m _ g _ t).mpr ((hx g).symm.trans (z.trans (hy t)))
    · exact ((m _ t _ g).mpr ((hx t).symm.trans (z.symm.trans (hy g)))).symm
    · exact congr_arg b (f.injOn g t ((hy g).symm.trans (z.trans (hy t))))

lemma panels_diffeo
    (uo : IsOpen U) (vo : IsOpen V)
    (c : DiffeoOn a U) (d : DiffeoOn b V)
    (e : DiffeoOn p U) (f : DiffeoOn q V)
    (m : ∀ x ∈ U, ∀ y ∈ V, a x = b y ↔ p x = q y)
    (g : a '' U ∪ b '' V = univ)
    (h : p '' U ∪ q '' V = univ) [Nonempty W] :
    ∃ k : Z ≃ₜ W, IsDiffeomorphism ⇑k ∧ EqOn (k ∘ a) p U ∧ EqOn (k ∘ b) q V := by
  obtain ⟨k, c, d, e⟩ := glue_open_embeddings uo vo c d e f m
  rw [g] at c
  have s : IsDiffeomorphism k := by
    refine ⟨fun z => c.localDiffeoAt _ trivial, injOn_univ.mp c.injOn,?_⟩
    rw [← range_eq_univ,← image_univ,← g, image_union,← image_comp,
      ← image_comp, image_congr d, image_congr e, h]
  exact ⟨s.toHomeomorph, s, d, e⟩

end DifferentialTopology.Handles

end

end

end OAI
