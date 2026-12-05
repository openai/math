module

public import OAI.GeometricTopology.EmbeddedArc.LocalMotion

namespace OAI

@[expose] public section

namespace GeometricTopology.EmbeddedArc
open Set Function Metric Filter Topology TopologicalSpace SmoothEmbedding Module
open scoped ContDiff NNReal unitInterval
set_option autoImplicit false
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] {o : E} {U V B A S : Set E}

/-!
Compressibility inside the parent: it's enough to have a graph already with a specified root,
and each (directed) edge with **homotopies** to neighborhoods of its previous subgraph, in the indicated
open set. Endpoints where it intersects the previous graph are recorded in P; in fact can
have a stick whose end cap is loose, etc. Takes any finite number of compactly parametrized
arcs here, regardless of size or branching at a vertex.
-/
inductive MovableSet (U : Set E) (o : E) : Set E → Prop
 | peg : o ∈ U → MovableSet U o {o}
 | tip {K} {f : ℝ → E} (P : Set ℝ) (p : IsCompact P) (t : P ⊆ parameterInterval) (a : MovableSet U o K) (h : SmoothArc f)
    (k : MapsTo f (parameterInterval \ P) Kᶜ)
    (load : ∀ D : Set E, IsOpen D → K ⊆ D → ∃ F : parameterPlane → E, ContinuousOn F parameterSquare ∧ MapsTo F parameterSquare U
       ∧ EqOn F (f ∘ Prod.snd) (fixedLocus P) ∧ MapsTo F terminalEdge D) : MovableSet U o (K ∪ arcImage f)

namespace MovableSet
variable (h : MovableSet U o A)
include h
omit [Nontrivial E] [FiniteDimensional ℝ E] in
lemma curveUnion : CurveUnion E A := by induction h with
  | peg d => exact CurveUnion.singleton _
  | tip P p t d h l T m => exact m.join (.one _ _ isCompact_Icc h.smoothNear)
omit [Nontrivial E] [FiniteDimensional ℝ E] in
lemma compact : IsCompact A := h.curveUnion.compact
omit [FiniteDimensional ℝ E] [Nontrivial E] in
lemma mem : o ∈ A := by induction h with
  | peg => rfl
  | tip P x t d c l T a => exact Or.inl a
omit [FiniteDimensional ℝ E] [Nontrivial E] in
lemma subset_region : A ⊆ U := by
 induction h with
 | peg v => exact singleton_subset_iff.mpr v
 | @tip A f P p t d c l T a =>
   obtain ⟨F, r, s, k,-⟩ := T univ isOpen_univ (subset_univ _)
   apply union_subset a; apply image_subset_iff.mpr; intro x v; rw [mem_preimage,← (show F (0, x) = f x from k (show (0, x) ∈ fixedLocus P from Or.inl ⟨rfl, v⟩))]
   exact s (show (0, x) ∈ parameterSquare from ⟨start_tick, v⟩)
omit [FiniteDimensional ℝ E] [Nontrivial E] in
lemma image (q : SmoothHomeomorph E) (u : MapsTo q U V) : MovableSet V (q o) (q '' A) := by
 induction h with
 | peg w => rw [image_singleton]; exact peg (u w)
 | @tip A f P p t d c l T a =>
   rw [image_union, arcImage,←image_comp]; exact tip P p t a (c.shift q)
     (fun _ d v => l d (q.homeomorph.injective.mem_set_image.mp v)) (fun D o j =>
      by obtain ⟨F, r, s, k, b⟩ := T (q ⁻¹' D) (o.preimage q.homeomorph.continuous) (image_subset_iff.mp j)
         exact ⟨q ∘ F, q.homeomorph.continuous.comp_continuousOn r, u.comp s, fun _ h => congrArg q (k h), b⟩)
omit [FiniteDimensional ℝ E] [Nontrivial E] in
lemma mono (u : U ⊆ V) : MovableSet V o A := by
 simpa [SmoothHomeomorph.identity] using (h.image (V := V) SmoothHomeomorph.identity (fun _ y => u y))

/-- Can tow, among other such sets. -/
theorem exists_displacement (n : 3<finrank ℝ E) (u : IsOpen U) (k : IsOpen B) (m : o ∈ B)
    (t : CurveUnion E S) (z : Disjoint S A) : ∃ r : SmoothHomeomorph E, r.SupportedIn (U\S) ∧ MapsTo r A B := by
 induction h with
 | peg d => exact ⟨_, SmoothHomeomorph.supported_identity, fun _ i => by rw [mem_singleton_iff] at i; exact i ▸ m⟩
 | @tip K f P C f' g h' h T R =>
   obtain ⟨e, c, j⟩ := R (z.mono_right subset_union_left)
   have x : MapsTo e U U := fun x t => ((c.mono sdiff_subset).mem_iff x).2 t
   obtain ⟨F, b, w, p, d⟩ := T (e ⁻¹' B) (k.preimage e.homeomorph.continuous) j
   obtain ⟨r, A, D⟩ := smooth_run (h'.shift e) (U := U) (F := e ∘ F) n f' C u k (t.join (g.curveUnion.shift e))
     (by
       intro y q H; rcases H with v|v
       · change e (f y) ∈ S at v
         have A : f y = e (f y) := e.homeomorph.injective (c.apply_of_notMem _ (x := e (f y)) (fun a => a.2 v)).symm
         exact disjoint_left.mp z v (A ▸ (Or.inr (show f y ∈ arcImage f from mem_image_of_mem _ q.1)))
       exact h q (e.homeomorph.injective.mem_set_image.mp v)) (e.homeomorph.continuous.comp_continuousOn b) (x.comp w)
        (fun _ h => congrArg e (p h)) (d)
   refine ⟨e.compose r, c.compose (A.mono (sdiff_subset_sdiff_right subset_union_left)),?_⟩
   refine (MapsTo.union (t := B) ?_ ?_)
   · intro x p; change r (e x) ∈ _; rw [A.apply_of_notMem _ (fun d => d.2 (Or.inr (mem_image_of_mem _ p)))]; exact j p
   rintro _ ⟨x, v, rfl⟩; exact D v
end MovableSet
end
end GeometricTopology.EmbeddedArc

end

end OAI
