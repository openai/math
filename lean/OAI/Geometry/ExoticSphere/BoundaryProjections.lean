import OAI.CategoryTheory.DG.ContextSums
import OAI.CategoryTheory.DG.DerivedBimodule.MarkedClass
import OAI.Geometry.ExoticSphere.BigradedTrace.LabeledDiagram
import OAI.Geometry.ExoticSphere.RestorationSquare.Denominators

/-!
The two projections of a paired boundary context and the centrality of the induced morphisms.
-/

/-! ## Vacuum insertion and centrality of a leg -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass

variable {A B C D : Morita.DGAlgebra}
attribute [local irreducible] Morita.QuasiFunctor.compose Morita.Bimodule.comp

open _root_.CategoryTheory MonoidalCategory OAI.CategoryTheory.DG

lemma RestorationSquare.pair_identity_left (v : 𝟙_ Morita.DGAlgebra ⟶ B)
    (x : Morita.AlgebraCohomology A) :
    (DerivedBimodule.quasiFunctorClass (ho ((ρ_ A).inv ≫ A ◁ v))).algebraMap x =
      Morita.tensorClass x 1 := by
  have ch : Morita.DGAlgebra.chainMap ((ρ_ A).inv ≫ A ◁ v) = (A.leftFactor B ()).map () () := by
    apply CochainMap.eq_of_apply_eq
    intro y
    refine (congrArg (Morita.DGAlgebra.chainMap (A ◁ v))
        (CategoryTheory.DGCat.TensorUnit.rightUnitor_inv A.complex y)).trans ?_
    refine (Tensor.map_prod A.complex.id (Morita.DGAlgebra.chainMap v) y
        ((𝟙_ Morita.DGAlgebra).id ())).trans ?_
    exact congrArg ((product A.complex B.complex).e y) (CategoryTheory.DGCat.DGFunctor.map_unit v
        ())
  rw [DerivedBimodule.quasiFunctorClass_ho, ← Morita.includeLeft_apply]
  change (ofFunctor _).onCohomology x.val = _
  refine Eq.trans ?_ (Morita.toQuasiFunctor_cohomology (A.leftFactor B ()) () () x.val).symm
  rw [ofFunctor_onCohomology]
  exact congrArg (fun f => mapH f x.val) ch

lemma RestorationSquare.pair_identity_right (v : 𝟙_ Morita.DGAlgebra ⟶ A)
    (x : Morita.AlgebraCohomology B) :
    (DerivedBimodule.quasiFunctorClass (ho ((λ_ B).inv ≫ v ▷ B))).algebraMap x =
      Morita.tensorClass 1 x := by
  have ch : Morita.DGAlgebra.chainMap ((λ_ B).inv ≫ v ▷ B) = (A.rightFactor B ()).map () () := by
    apply CochainMap.eq_of_apply_eq
    intro y
    refine (Tensor.map_prod (Morita.DGAlgebra.chainMap v) B.complex.id
        ((𝟙_ Morita.DGAlgebra).id ()) y).trans ?_
    exact congrArg (fun a => (product A.complex B.complex).e a y)
      (CategoryTheory.DGCat.DGFunctor.map_unit v ())
  rw [DerivedBimodule.quasiFunctorClass_ho, ← Morita.includeRight_apply]
  change (ofFunctor _).onCohomology x.val = _
  refine Eq.trans ?_ (Morita.toQuasiFunctor_cohomology (A.rightFactor B ()) () () x.val).symm
  rw [ofFunctor_onCohomology]
  exact congrArg (fun f => mapH f x.val) ch

open SlotAction OAI.CategoryTheory.BigradedDG.Morita.TensorFractions
attribute [local instance] asGrammar

section
variable {K : Type} [LinearGrammar K] (F : SplitDiagram (TermContext K) Morita.DGAlgebra)
variable (a b : ContextPresentation K)

lemma RestorationSquare.tensor_commute (segal : F.Segal)
    {x : Morita.AlgebraCohomology (F.obj a.ctx)} (hx : RestorationSquare.EvenDiagonal x)
      (y : Morita.AlgebraCohomology (F.obj b.ctx)) :
    Commute
      ((DerivedBimodule.quasiFunctorClass (ho (F.totalMap a (a.sum b)
              (Inputs.total_left _ _)))).algebraMap x)
      ((DerivedBimodule.quasiFunctorClass (ho (F.totalMap b (a.sum b)
              (Inputs.total_right _ _)))).algebraMap y) := by
  have := WeakEq.isIso (F.segal_splitSum segal a b)
  unfold Commute SemiconjBy
  apply (DerivedBimodule.quasiFunctorClass_iso (ho (F.splitSum a b))).algebraMap_bijective.1
  rw [map_mul, map_mul]
  simp only [←comp_algebraMap, ←DerivedBimodule.quasiFunctorClass_comp, ←ho_comp, F.left_splitSum,
      F.right_splitSum,
    RestorationSquare.pair_identity_left, RestorationSquare.pair_identity_right]
  rw [pureTensor_mul x 1 1 y (.inl pure_one), pureTensor_mul _ _ _ _
      (.inr (RestorationSquare.evenDiagonal_iff.mp hx)),
    one_mul, mul_one, one_mul, mul_one]

theorem RestorationSquare.band_central (segal : F.Segal)
    {f : (a.sum b).toInputs ⟶ b.toInputs} (hf : Inputs.Total f)
    {l : a.ctx ⟶ b.ctx} (hl : Active l)
    (left : a.contextMap b (Inputs.left _ _ ≫ f) = l)
    (right : Inputs.right _ _ ≫ f = 𝟙 _)
    {x : Morita.AlgebraCohomology (F.obj a.ctx)} (hx : RestorationSquare.EvenDiagonal x)
      (y : Morita.AlgebraCohomology (F.obj b.ctx)) :
    Commute ((DerivedBimodule.quasiFunctorClass (ho (F.map hl))).algebraMap x) y := by

  have k :=
    (RestorationSquare.tensor_commute F a b segal hx y).map (DerivedBimodule.quasiFunctorClass
        (ho (F.totalMap (a.sum b) b hf))).algebraMap
  have lrun :
      F.totalMap a (a.sum b) (Inputs.total_left _ _) ≫ F.totalMap (a.sum b) b hf = F.map hl := by
    subst l
    rw [SplitDiagram.totalMap_comp]; rfl
  have rrun :
      F.totalMap b (a.sum b) (Inputs.total_right _ _) ≫ F.totalMap (a.sum b) b hf = 𝟙 _ := by
    rw [SplitDiagram.totalMap_comp, ← SplitDiagram.totalMap_id F b]
    exact F.totalMap_congr _ _ _ _ right
  simpa only [←comp_algebraMap, ←DerivedBimodule.quasiFunctorClass_comp, ←ho_comp, lrun, rrun,
      ho_id, DerivedBimodule.quasiFunctorClass_id, id_algebraMap] using k

end

open Incidence BigradedTrace

private abbrev RestorationSquare.singletonContext {K : Type} (c : K) :=
  ContextPresentation.ofCtx ctx⟦c⟧

private lemma RestorationSquare.head {K : Type} (c : K)
    (i : (RestorationSquare.singletonContext c).ι) :
    i = ⟨0, Nat.zero_lt_succ _⟩ := @Subsingleton.elim (Fin 1) _ _ _

private lemma RestorationSquare.singletonContext_line {K : Type} [LinearGrammar K]
    (x y : TermContext K)
    (f : (ContextPresentation.ofCtx x).toInputs ⟶ (ContextPresentation.ofCtx y).toInputs) :
    (ContextPresentation.ofCtx x).contextMap (ContextPresentation.ofCtx y) f = asHom f := by
  unfold ContextPresentation.contextMap ContextPresentation.fromContext
    ContextPresentation.toContext
  erw [Inputs.pick_id, Inputs.pick_id]
  rw [Category.id_comp, Category.comp_id]

variable (σ : Bool) (v : Set ExoticSphere.Incidence.Seam) (i : ExoticSphere.Incidence.Seam) (hi : i ∈ v) (l : IncidentSlots i)
local notation "aa" => RestorationSquare.singletonContext (VertexColor.band (signed := σ) (v := v))
local notation "c₂" => (VertexColor.vertex i hi : VertexColor σ v)
local notation "bb" => RestorationSquare.singletonContext c₂
local notation "ab" => ContextPresentation.sum aa bb
private abbrev RestorationSquare.z₀ : Fin 1 := (⟨0, Nat.zero_lt_succ _⟩ : Fin 1)

private def RestorationSquare.projectionOp : LinearGrammar.Op (ab).toInputs c₂ where
  vertexInput := some (.inr RestorationSquare.z₀)
  bandWord t := if t = l.val then [(.inl RestorationSquare.z₀, 1)] else []
  core := by
    intro j h
    obtain rfl := Option.some.inj h
    exact ⟨rfl, by simp⟩
  band := by
    intro t j z
    split
    · next h =>
        subst t
        simp only [List.mem_singleton, Prod.mk.injEq]
        rintro ⟨rfl, rfl⟩
        exact ⟨rfl, l.property, fun _ => rfl⟩
    · simp
  nodup := by intro t; split <;> simp [LinearWord]
  unique := by
    intro t t' _ _ _
    split <;> split <;> simp [*]

private def RestorationSquare.projection : (ab).toInputs ⟶ (bb).toInputs where
  term j := Fin.cases (RestorationSquare.projectionOp σ v i hi l) (fun k => Fin.elim0 k) j
  disjointInputs := fun {_ _ _} _ _ => @Subsingleton.elim (Fin 1) _ _ _

private theorem RestorationSquare.total_projection :
    Inputs.Total (RestorationSquare.projection σ v i hi l) := by
  rintro (j|j)
  · obtain rfl := RestorationSquare.head _ j
    refine ⟨RestorationSquare.z₀, .inr ⟨l.val, 1, ?_⟩⟩
    change _ ∈ if l.val = l.val then _ else []
    rw [ite_eq_left rfl]
    exact List.mem_singleton.mpr rfl
  · obtain rfl := RestorationSquare.head _ j
    exact ⟨RestorationSquare.z₀, .inl rfl⟩

private theorem RestorationSquare.projection_left :
    (aa).contextMap bb (Inputs.left (aa).toInputs (bb).toInputs ≫
        RestorationSquare.projection σ v i hi l) = legOp σ v i hi l := by
  rw [RestorationSquare.singletonContext_line]
  apply TermContext.hom_ext
  intro j
  obtain rfl := RestorationSquare.head c₂ j
  apply VertexOperation.ext
  · rfl
  funext t
  change [] ++ relabel
      (if t = l.val then [(.inl RestorationSquare.z₀, 1)] else [])
      (fun k => ((Inputs.left (aa).toInputs (bb).toInputs).term k).bandWord 0)
    = if t = l.val then [(RestorationSquare.z₀, 1)] else []
  split
  · rw [List.nil_append, relabel_cons, twist_one, relabel_nil, List.append_nil]
    change (VertexOperation.var (aa).color RestorationSquare.z₀).bandWord 0 = _
    rw [VertexOperation.bandWord_var, ite_eq_left ⟨rfl, rfl⟩]
  · rfl

private theorem RestorationSquare.projection_right :
    Inputs.right (aa).toInputs (bb).toInputs ≫ RestorationSquare.projection σ v i hi l = 𝟙 _ := by
  apply Inputs.hom_ext
  intro j
  obtain rfl := RestorationSquare.head _ j
  apply VertexOperation.ext
  · rfl
  funext t
  change (VertexOperation.var (bb).color RestorationSquare.z₀).bandWord t ++ relabel
      (if t = l.val then [(.inl RestorationSquare.z₀, 1)] else [])
      (fun k => ((Inputs.right (aa).toInputs (bb).toInputs).term k).bandWord 0)
    = (VertexOperation.var (bb).color RestorationSquare.z₀).bandWord t
  split
  · rw [relabel_cons, twist_one, relabel_nil, List.append_nil]
    exact List.append_nil _
  · exact List.append_nil _

variable {σ v}

theorem BigradedTrace.LabeledDiagram.leg_central {W : VertexColor σ v → Morita.DGAlgebra}
    (j : LabeledDiagram W)
    (k : ExoticSphere.Incidence.Seam) (h : k ∈ v) (s : IncidentSlots k)
    {x : Morita.AlgebraCohomology (W .band)} (hx : RestorationSquare.EvenDiagonal x)
      (y : Morita.AlgebraCohomology (W (.vertex k h))) :
    Commute ((DerivedBimodule.quasiFunctorClass (j.leg k h s)).algebraMap x) y := by
  rw [LabeledDiagram.leg, LabeledDiagram.run, DerivedBimodule.quasiFunctorClass_comp,
      DerivedBimodule.quasiFunctorClass_comp, comp_algebraMap, comp_algebraMap]
  obtain ⟨z, rfl⟩ :=
    (DerivedBimodule.quasiFunctorClass_iso (j.label (.vertex k h))).algebraMap_bijective.2 y
  exact (RestorationSquare.band_central j.diagram (RestorationSquare.singletonContext
        (.band : VertexColor σ v)) (RestorationSquare.singletonContext (.vertex k h)) j.segal
    (RestorationSquare.total_projection _ _ k h s) (leg_active _ _ k h s)
    (RestorationSquare.projection_left ..) (RestorationSquare.projection_right ..) (hx.map (DerivedBimodule.quasiFunctorClass (inv (j.label .band)))) z).map _

end

end OAI.Geometry.ExoticSphere
