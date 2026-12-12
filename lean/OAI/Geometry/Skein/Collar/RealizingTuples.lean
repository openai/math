import OAI.CategoryTheory.DG.ContextEvaluation
import OAI.CategoryTheory.DG.NormalizedSubstitution
import OAI.Geometry.ExoticSphere.Charge.VacuumPlacements
import OAI.Geometry.ExoticSphere.CollarSlots.PlacementWords
import OAI.Geometry.Skein.Collar.GuidedPaths

/-!
A compatible tuple of geometric expressions realizes a labeled family in the spatial diagram.
-/

namespace OAI.Geometry.Skein.Collar

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
set_option maxHeartbeats 60000

open _root_.CategoryTheory Category Function
open ExoticSphere.Decomposition EnhancedSewing ExoticSphere.CollarSlots
  ExoticSphere.CollarSlots.SlotAtlas OAI.CategoryTheory.DG ExoticSphere.SlotAction

variable {r : HeightSplitting} {p : SeamDecomposition r} {O : WestComplement p}
  {W : SlotAtlas O} {h : PhaseMode} {x : TermContext (BoundaryColor h)}
  {z : ContextPresentation Color} {c : Color}

structure RealizingTuple (W : SlotAtlas O) (x : TermContext (BoundaryColor h))
    (z : ContextPresentation Color) where
  expressions (i : z.ι) : Expression x.color (W.collarInput h (z.color i))
  disjointUses : Expression.disjointUses expressions

namespace RealizingTuple

private def reindex {I J : Type} {β : J → Type*} (e : I ≃ J) (f : ∀ i, β (e i)) (j : J) : β j :=
  e.apply_symm_apply j ▸ f (e.symm j)

private lemma reindex_apply {I J : Type} {β : J → Type*} (e : I ≃ J) (f : ∀ i, β (e i)) (i) :
    reindex e f (e i) = f i :=
  aux _ (e.symm_apply_apply i)
where
  aux (k) (q : k = i) : ((congrArg e q) ▸ f k : β (e i)) = f i := by cases q; rfl

private def label {a b : BoundaryColor h} (e : a = b) (f : Expression x.color b) :
    Expression x.color a :=
  e.symm ▸ f

private lemma used_label {a b : BoundaryColor h} (e : a = b) (f : Expression x.color b) :
    (label e f).used = f.used := by subst e; rfl

variable (t : RealizingTuple W x z)

def term (j : (W.normalizedInput h z).Pos) : Expression x.color ((W.normalizedInput h z).color j) :=
  reindex (β := fun j => Expression x.color ((W.normalizedInput h z).color j)) z.key
    (fun i => label (inputIndex z W h i) (t.expressions i)) j

private lemma input (i) :
    t.term (z.key i) = label (inputIndex z W h i) (t.expressions i) :=
  reindex_apply ..

lemma disjointUses_terms : Expression.disjointUses t.term := by
  intro j k b
  obtain ⟨i, rfl⟩ := z.key.surjective j
  obtain ⟨l, rfl⟩ := z.key.surjective k
  beta_reduce
  rw [input, input, used_label, used_label]
  exact fun p q => congrArg z.key (t.disjointUses p q)

def pullbackColor : x ⟶ W.normalizedInput h z :=
  ⟨fun j => (t.term j).erase, t.disjointUses_terms⟩

abbrev projectionAt (W : SlotAtlas O) (h : PhaseMode) (z : ContextPresentation Color) (i : z.ι) :
    W.normalizedInput h z ⟶ ctx⟦W.collarInput h (z.color i)⟧ :=
  (W.rename h).functor.map (z.contextMap (ContextPresentation.atom _) (z.projection i))

open OAI.CategoryTheory.DG.SubstitutionSystem SeamGrammar.Inset

private lemma normalizedTerm_asVar (V : TermContext Color) (j : V.Pos) (e : V.color j = c) :
    (W.rename h).normalizedTerm (V.asVar j c e) =
      (V.post (W.collarInput h)).normalize.asVar j _
        (((V.post (W.collarInput h)).normalize_color j).trans (congrArg (W.collarInput h) e)) := by
  subst e
  exact SubstitutionMap.normalizedTerm_var ..

private lemma operation_pin (i) :
    projectionAt W h z i =
      termArrow ((W.normalizedInput h z).asVar (z.key i) _ (inputIndex z W h i)) := by
  rw [projectionAt, SubstitutionMap.map_to_one, ContextPresentation.projection,
      ContextPresentation.contextMap_pick]
  exact congrArg _ (normalizedTerm_asVar z.ctx (z.key i) (z.spell i))

private lemma label_pin {b w} (i : w.Pos) (e : w.color i = b) (f : Expression x.color b)
    (g : x ⟶ w) (k : g.term i = (label e f).erase) :
    g ≫ termArrow (w.asVar i b e) = termArrow f.erase := by
  subst e; rw [← termArrow_comp]
  exact congrArg _ ((var_sub ..).trans k)

lemma pullbackColor_pin (i) :
    t.pullbackColor ≫ projectionAt W h z i = termArrow (t.expressions i).erase := by
  rw [operation_pin]
  exact label_pin _ _ _ _ (congrArg Expression.erase (input ..))

lemma pin_joint {f g : x ⟶ W.normalizedInput h z}
    (k : ∀ i, f ≫ projectionAt W h z i = g ≫ projectionAt W h z i) : f = g := by
  refine TermContext.hom_ext fun j => ?_
  obtain ⟨i, rfl⟩ := z.key.surjective j
  specialize k i
  rw [operation_pin] at k
  exact aux _ _ k
where
  aux (j) {a} (e : _ = a)
      (p : f ≫ termArrow ((W.normalizedInput h z).asVar j a e) =
        g ≫ termArrow ((W.normalizedInput h z).asVar j a e)) : f.term j = g.term j := by
    subst e
    exact (var_sub ..).symm.trans
      ((congrArg (fun h => h.term (0 : Fin 1)) p).trans (var_sub ..))

section

variable {f : z.toInputs ⟶ (ContextPresentation.atom c).toInputs} {e : Placements z c O}
  (d : W.Realized z c f e) (k : Inputs.Total f)

abbrev expressionFamily (h : PhaseMode) (d : W.Realized z c f e) (k : Inputs.Total f) :
    Placement (W.normalizedInput h z).color (W.collarInput h c) :=
  (d.placementFamily k h).term (0 : Fin 1)

def substitute : Expression x.color (W.collarInput h c) :=
  (expressionFamily h d k).expression.sub t.term t.disjointUses_terms

lemma erase_mount :
    termArrow (t.substitute d k).erase =
      t.pullbackColor ≫ (W.rename h).functor.map (z.contextMap (ContextPresentation.atom c) f) := by
  rw [← d.inducesMap k]
  exact (termArrow_eq ..).mpr (PlacementClass.sub_erase _ t.term t.disjointUses_terms).symm

def Legs {a b : BoundaryColor h} (g : Expression x.color a)
    (E : Manifold.Collars.OrientedEmbedding a.region.chamber.inside b.region.chamber.inside) (l)
    (u : Embedding (inputColor x.color l).region b.region) : Prop :=
  ∃ v, g.HasLeg l v ∧ v.ambient.comp E = u.ambient

private lemma label_legs {a b c : BoundaryColor h} (p : a = b) (g : Expression x.color b)
    (E : Manifold.Collars.OrientedEmbedding b.region.chamber.inside c.region.chamber.inside) (l)
      (u : Embedding _ c.region) :
    Legs (b := c) (label p g)
      ((same (congrArg (fun x => x.region.chamber.inside) p)).comp E) l u ↔
      Legs (b := c) g E l u := by subst p; rfl

private lemma legs_placement {b : BoundaryColor h} (a : Placement (W.normalizedInput h z).color b)
    (l) (u) :
    (a.expression.sub t.term t.disjointUses_terms).HasLeg l u ↔
      ∃ j, ∃ hj : j ∈ a.used, Legs (b := b) (t.term j) (a.leg hj).ambient l u := by
  constructor
  · rintro ⟨w, v, ⟨⟨j, hj⟩, g⟩, q, hq, wq⟩
    cases g
    exact ⟨j, hj, q, hq, congrArg Embedding.ambient wq⟩
  · rintro ⟨j, hj, q, hq, g⟩
    exact ⟨.v j, _, a.has hj, q, hq, Embedding.ext (congrArg Manifold.Collars.OrientedEmbedding.f
          g)⟩

lemma legs (l u) :
    (t.substitute d k).HasLeg l u ↔
      ∃ i, Legs (b := W.collarInput h c) (t.expressions i) (e i) l u := by
  rw [RealizingTuple.substitute, t.legs_placement]
  constructor
  · rintro ⟨j, hj, g⟩
    obtain ⟨i, rfl⟩ := z.key.surjective j
    rw [d.leg k, input] at g
    exact ⟨i, (label_legs ..).mp g⟩
  · rintro ⟨i, g⟩
    refine ⟨_, (d.has k h i).choose, ?_⟩
    rw [d.leg k, input]
    exact (label_legs ..).mpr g

lemma used (i) :
    (t.expressions i).used ⊆ (t.substitute d k).used := by
  rw [RealizingTuple.substitute, Expression.used_sub]
  intro j gj
  refine ⟨z.key i, ?_, ?_⟩
  · rw [Placement.used_expression]
    exact (d.has k h i).choose
  · rw [input, used_label]
    exact gj

lemma follow {y : TermContext (BoundaryColor h)} (s : RealizingTuple W y z)
    (g : ∀ i, Expression y.color (x.color i)) (hg : Expression.disjointUses g)
    (p : ∀ i, (t.expressions i).sub g hg = s.expressions i) :
    (t.substitute d k).sub g hg = s.substitute d k := by
  have e : (fun j => (t.term j).sub g hg) = s.term := by
    funext j
    obtain ⟨i, rfl⟩ := z.key.surjective j
    rw [input, input, ← p]
    exact aux ..

  refine Eq.trans (Expression.sub_sub _ _ t.disjointUses_terms _ hg (e.symm ▸ s.disjointUses_terms))
    ?_
  unfold RealizingTuple.substitute; simp only [e]
where
  aux {a b : BoundaryColor h} (p : a = b) (m : Expression x.color b) :
      (label p m).sub g hg = label p (m.sub g hg) := by subst p; rfl

end

open PhasedTangle

abbrev fill (W : SlotAtlas O) (h : PhaseMode) (z : ContextPresentation Color)
    (stubs : ∀ i, ClosedExpression (W.collarInput h (z.color i))) : RealizingTuple W
      (h := h) ctx⟦⟧ z :=
  ⟨stubs, fun {_ _ i} => Fin.elim0 i⟩

variable {f : z.toInputs ⟶ (ContextPresentation.atom c).toInputs} {e : Placements z c O}
  (t : RealizingTuple W (h := h) ctx⟦⟧ z)
  (d : W.Realized z c f e) (k : Inputs.Total f)

lemma forgetLabelsPhase (q : ∀ i, Expression.Vacuum (t.expressions i)) :
    t.substitute d k = ClosedExpression.vac _ rfl := by
  apply Expression.ext
  rw [ClosedExpression.vacuum_vac]
  refine Set.eq_empty_iff_forall_notMem.mpr ?_
  rintro ⟨l, g⟩ hg
  obtain ⟨i, v, hv, _⟩ := (t.legs d k l g).mp hg
  exact Set.eq_empty_iff_forall_notMem.mp (q i) _ hv

private lemma realization_eq :
    (decoratedTangle (ClosedExpression.wire (t.substitute d k))).field =
      (expressionFamily h d k).active.actOnField (fun j => (t.term j).actOnField 0) := by
  refine (Expression.configuration_field _).trans ?_
  rw [RealizingTuple.substitute, Expression.sub_actOnField, Expression.expression_actOnField]

private lemma label_look {a b : BoundaryColor h} (p : a = b) (g : ClosedExpression b)
    (E : Manifold.Collars.OrientedEmbedding b.region.chamber.inside (chamber O c).inside) (y)
    (q : gaugePull (Inner a.region.chamber)
      ((same (congrArg (fun x => x.region.chamber.inside) p)).comp E).f 1 y =
        (label (x := ctx⟦⟧) p g).actOnField 0) :
    gaugePull (Inner b.region.chamber) E.f 1 y = (decoratedTangle g.wire).field := by
  subst p
  exact q.trans (Expression.configuration_field (ι := Fin 0) g).symm

private lemma view (i) :
    gaugePull (Inner (chamber O (z.color i))) (e i).f 1 (decoratedTangle
        (ClosedExpression.wire (t.substitute d k))).field =
      (decoratedTangle (ClosedExpression.wire (t.expressions i))).field := by
  rw [realization_eq]
  apply label_look (O := O) (c := c) (inputIndex z W h i) _ (e i)
  rw [← input]
  have u := (d.has k h i).choose
  rw [← d.leg k h i u]
  exact (expressionFamily h d k).active.gaugePull_actOnField _ ⟨_, u⟩

private lemma off (y) (hy : ∀ i, y ∉ Set.range (e i).f) :
    (decoratedTangle (ClosedExpression.wire (t.substitute d k))).field y = 0 := by
  have q : y ∉ (expressionFamily h d k).active.covered := by
    intro g
    obtain ⟨⟨j, hj⟩, b, rfl⟩ := Set.mem_iUnion.mp g
    obtain ⟨i, rfl⟩ := z.key.surjective j
    apply hy i
    change ((expressionFamily h d k).leg hj).ambient.f b ∈ _
    rw [d.leg k]
    exact ⟨_, rfl⟩
  let n := fill W h z (fun _ => ClosedExpression.vac _ rfl)
  have m : ClosedExpression.wire (n.substitute d k) = emptyTangle := by
    rw [n.forgetLabelsPhase d k (fun _ => ClosedExpression.vacuum_vac ..)]
    exact ClosedExpression.wire_vac _
  suffices (decoratedTangle (ClosedExpression.wire (t.substitute d k))).field y =
      (decoratedTangle (ClosedExpression.wire (n.substitute d k))).field y by rw [this,m]; rfl
  rw [realization_eq, realization_eq, CompatibleEmbeddings.actOnField_of_not_covered _ _ q,
      CompatibleEmbeddings.actOnField_of_not_covered _ _ q]

lemma orbit :
    ExoticSphere.Charge.PhasedTangles.placedFamily h (fun i => chamber O (z.color i))
      (chamber O c) e
      (fun i => ClosedExpression.wire (t.expressions i)) (ClosedExpression.wire
          (t.substitute d k)) where
  frame i := congrArg Field.frame (t.view d k i)
  phase i := (div_one _).symm.trans (congrArg Field.phase (t.view d k i))
  off y hy := ⟨congrArg Fiber.frame (t.off d k y hy), congrArg Fiber.phase (t.off d k y hy)⟩

end RealizingTuple

end

end OAI.Geometry.Skein.Collar
