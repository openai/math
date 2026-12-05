module

public import OAI.DifferentialTopology.Handles.Pushout

/-! Construction of a compact Hausdorff pushout for two embeddings. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X Y L : Type}
 [TopologicalSpace X] [CompactSpace X] [T2Space X]
 [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
 [TopologicalSpace L] [CompactSpace L] [T2Space L]

variable {k : L → X} {l : L → Y}
omit [T2Space L]

lemma separation_of_compatible_functions (a : ContinuousInjection k) (b : ContinuousInjection l)
    {x y : X}
    (e : ∀ (f : C(X, ℝ)) (g : C(Y, ℝ)), (∀ t, f (k t) = g (l t)) → f x = f y) : x = y := by
  by_contra n
  obtain ⟨f, u, v,-⟩ := exists_continuous_zero_one_of_isClosed
    isClosed_singleton isClosed_singleton (disjoint_singleton.mpr n)
  obtain ⟨g, d⟩ := ContinuousMap.exists_extension' b.isClosedEmbedding (f.comp ⟨k, a.continuous⟩)
  have q := e f g (fun t => (congrFun d t).symm)
  rw [u (mem_singleton _), v (mem_singleton _)] at q
  exact zero_ne_one (α := ℝ) q

lemma make_gluedEmbeddings (a : ContinuousInjection k) (b : ContinuousInjection l) :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : T2Space W)
      (i : X → W) (j : Y → W), GluedEmbeddings k l i j := by
  let D := {t : C(X, ℝ) × C(Y, ℝ) // ∀ z, t.1 (k z) = t.2 (l z)}
  let W := D → ℝ
  let i (x : X) (t : D) := t.val.1 x
  let j (y : Y) (t : D) := t.val.2 y
  have p : ContinuousInjection i :=
    ⟨continuous_pi fun t => t.val.1.continuous, fun _ _ e =>
      separation_of_compatible_functions a b fun f g w => congrFun e (⟨(f, g), w⟩ : D)⟩
  have q : ContinuousInjection j :=
    ⟨continuous_pi fun t => t.val.2.continuous, fun _ _ e =>
      separation_of_compatible_functions b a fun f g w => congrFun e (⟨(g, f), fun z => (w z).symm⟩ : D)⟩
  have c (z) : i (k z) = j (l z) := funext fun t => t.property z
  refine ⟨W, inferInstance, inferInstance, i, j, p, q, fun x y => ⟨?_,?_⟩⟩
  · intro e
    suffices x ∈ range k by
      obtain ⟨z, rfl⟩ := this
      exact ⟨z, rfl, q.injective ((c z).symm.trans e)⟩
    by_contra n
    obtain ⟨f, u, v,-⟩ := exists_continuous_zero_one_of_isClosed
      a.isClosedEmbedding.isClosed_range isClosed_singleton (disjoint_singleton_right.mpr n)
    have t : f x = 0 := congrFun e
      (⟨(f, ContinuousMap.const _ 0), fun z => u ⟨z, rfl⟩⟩ : D)
    rw [v (mem_singleton _)] at t
    exact one_ne_zero (α := ℝ) t
  · rintro ⟨z, rfl, rfl⟩; exact c z

lemma exists_compactPushout (a : ContinuousInjection k) (b : ContinuousInjection l) :
    ∃ (W : CompactHausdorff) (i : X → W) (j : Y → W), CompactPushout k l i j := by
  obtain ⟨Z, t, h, i, j, w⟩ := make_gluedEmbeddings a b
  let K := range i ∪ range j
  have : CompactSpace K := isCompact_iff_compactSpace.mp
    ((isCompact_range w.leftInjection.continuous).union (isCompact_range w.rightInjection.continuous))
  have p (x) : i x ∈ K := .inl ⟨x, rfl⟩
  have q (y) : j y ∈ K := .inr ⟨y, rfl⟩
  refine ⟨compactHausdorff K, fun x => (⟨_, p x⟩ : K), fun y => (⟨_, q y⟩ : K),
    ⟨w.leftInjection.codRestrict p, w.rightInjection.codRestrict q,?_⟩, a, b,?_⟩
  · intro x y
    exact Subtype.ext_iff.trans (w.intersection x y)
  · intro ⟨u, e⟩
    rcases e with ⟨x, rfl⟩|⟨y, rfl⟩
    · exact .inl ⟨x, rfl⟩
    · exact .inr ⟨y, rfl⟩

variable {V M Z W A : Type}
 [TopologicalSpace V]
 [TopologicalSpace M]
 [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
 [TopologicalSpace W] [CompactSpace W] [T2Space W]
 [TopologicalSpace A] [CompactSpace A] [T2Space A]

variable {i : X → V} {j : Y → V}
         {p : M → Y} {q : M → Z} {t : V → W} {h : Z → W} {r : Y → A} {s : Z → A}

omit [CompactSpace X] [T2Space X] [T2Space Y] [CompactSpace L] [T2Space Z] [CompactSpace W]
    [T2Space W] [CompactSpace A] in
lemma CompactPushout.assoc (a : CompactPushout k l i j)
    (e : CompactPushout (j ∘ p) q t h) (c : CompactPushout p q r s) :
    ∃ u : A → W, CompactPushout k (r ∘ l) (t ∘ i) u ∧
      (∀ y, u (r y) = t (j y)) ∧ (∀ z, u (s z) = h z) := by
  have d : GluedEmbeddings p q (t ∘ j) h := by
    refine ⟨a.rightInjection.join e.leftInjection, e.rightInjection, ?_⟩
    intro y z
    simp only [comp_apply, e.intersection (j y) z, a.rightInjection.mem]
  obtain ⟨u, f, u1, u2⟩ := c.into d
  refine ⟨u, ⟨⟨a.leftInjection.join e.leftInjection, f,?_⟩, a.leftInterface, a.rightInterface.join c.leftInjection,?_⟩, u1, u2⟩
  · intro x m
    constructor
    · rcases c.cover m with ⟨y, rfl⟩|⟨z, rfl⟩
      · simp [u1, e.leftInjection.mem, c.leftInjection.mem, a.intersection x y]
      intro g
      obtain ⟨v, w, rfl⟩ := (e.intersection _ _).mp (g.trans (u2 z))
      obtain ⟨d, rfl, l0⟩ := (a.intersection _ _).mp w.symm
      exact ⟨d, rfl, (congr_arg r l0).trans (c.eqn v)⟩
    · rintro ⟨d, rfl, rfl⟩
      rw [comp_apply, comp_apply, u1, comp_apply, a.eqn]
  · intro w
    rcases e.cover w with ⟨d, rfl⟩|⟨z, rfl⟩
    · rcases a.cover d with ⟨x, rfl⟩|⟨y, rfl⟩
      · exact .inl ⟨x, rfl⟩
      · exact .inr ⟨_, u1 y⟩
    · exact .inr ⟨_, u2 z⟩

end DifferentialTopology.Handles

end

end

end OAI
