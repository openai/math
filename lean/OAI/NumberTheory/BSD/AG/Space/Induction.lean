module
public import OAI.NumberTheory.BSD.AG.Space.QCS

/-!
# Affine union induction
-/

public section
namespace OAI.NumberTheory.BSD.AG

/-- To prove a property on the top open of a QCS space, prove it on
all sufficiently small affines and show that if it holds on two opens
and their intersection then it holds on their union. The union step
need only be proved when the first open is affine. -/
theorem QCS.induction_around {X : Space} [QCS X] (P : Open X → Prop)
    (bot : P ⊥)
    (small : ∀ p : Point X, ∃ U : Open X, p ∈ U ∧
      ∀ V ≤ U, Affine V.space → P V)
    (union : ∀ U V : Open X, Affine U.space → P U → P V → P (U ⊓ V) → P (U ⊔ V)) :
    P ⊤ := by
  have get (p : Point X) : ∃ U : Open X, p ∈ U ∧ Affine U.space ∧
      ∀ V ≤ U, Affine V.space → P V := by
    obtain ⟨W,h,hw⟩ := small p
    obtain ⟨U,hu,e,a⟩ := QCS.affine_basis (W.2.mem_nhds h)
    exact ⟨U,hu,a,fun V le => hw V (le.trans e)⟩
  choose U h a base using get
  have step (s : Finset (Point X)) :
      P (s.sup U) ∧ ∀ V : Open X, Affine V.space → P (V ⊓ s.sup U) := by
    induction s using Finset.cons_induction_on with
    | empty => simp [bot]
    | cons p s hp ih =>
      rw [Finset.sup_cons]
      refine ⟨union _ _ (a p) (base p _ le_rfl (a p)) ih.1 (ih.2 _ (a p)),?_⟩
      intro V av
      rw [inf_sup_left]
      have aw := QCS.affine_inf V (U p)
      refine union _ _ aw (base p _ inf_le_right aw) (ih.2 _ av) ?_
      rw [← inf_assoc,inf_eq_left.mpr (inf_le_left (a := V) (b := U p))]
      exact ih.2 _ aw
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover
    (fun p => (U p : Set (Point X))) (fun p => (U p).2)
    (fun p _ => Set.mem_iUnion.mpr ⟨p,h p⟩)
  have top : s.sup U = ⊤ := by
    refine top_unique ?_
    intro p _
    obtain ⟨q,hq⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ p))
    obtain ⟨hq,e⟩ := Set.mem_iUnion.mp hq
    exact (show U q ≤ s.sup U from Finset.le_sup hq) e
  rw [← top]
  exact (step s).1

theorem Affine.of_void {X : Space} (h : Point X → False) : Affine X := by
  have : Subsingleton (O X) :=
    ⟨fun _ _ => O.ext (Val.ext _ _ fun x => (h ⟨_,x⟩).elim)⟩
  exact affine_of_basicOpen ∅ (Subsingleton.elim _ _) (fun _ hx => hx.elim)

theorem Open.affine_bot (X : Space) : Affine (⊥ : Open X).space :=
  Affine.of_void (fun p => p.x.property)

end OAI.NumberTheory.BSD.AG
