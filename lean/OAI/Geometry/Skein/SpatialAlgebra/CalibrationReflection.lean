import OAI.Geometry.Skein.SpatialAlgebra.Calibration

/-!
Maps reversing chamber orientations transport global calibrations. Double reflection recovers the
original comparison.
-/

/-! Negative arrows between world casts. -/

namespace OAI.Geometry.Skein.SpatialAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG
open EnhancedSewing PhasedTangle CylinderMovie
open OAI.CategoryTheory.DG.DGCat

variable {h : PhaseMode} {P Q : Topology.Prism} {M N : Manifold.Collars.CollaredPiece 2}
variable {F G F' G' : GlobalDiagram h}
variable {b : Background h M} {c : Background h N} {a a' : Color (allSignatures h) P}

abbrev ReflectedMap (F G : GlobalDiagram h) := F ⟶ (reflect h).R.obj G

abbrev invert (F : GlobalDiagram h) : ReflectedMap ((reflect h).R.obj F) F := 𝟙 _

namespace ReflectedMap

variable (u : ReflectedMap F G)

abbrev reflectLabels : ReflectedMap (labelledDiagram F) (labelledDiagram G) :=
  HasObjectLabels.labelledDiagramFlip (i := reversal h) (renameMinus h) u

@[reassoc] lemma shade_ptr :
    u.reflectLabels ≫ (reflect h).R.map (labelInclusion G) = labelInclusion F ≫ u :=
  HasObjectLabels.labelledDiagramFlip_inclusion (i := reversal h) ..

lemma shade_sq {v : ReflectedMap G F} (e : u ≫ (reflect h).R.map v = (reflect h).step F) :
    u.reflectLabels ≫ (reflect h).R.map v.reflectLabels = (reflect h).step (labelledDiagram F) := by
  refine HasObjectLabels.labelledDiagram_turn_ext ?_
  let m := (reflect h).R.map ((reflect h).R.map (labelInclusion F))
  change (u.reflectLabels ≫ (reflect h).R.map v.reflectLabels) ≫ m = (reflect h).step
    (labelledDiagram F) ≫ m
  dsimp only [m]
  rw [assoc, ← (reflect h).R.map_comp, shade_ptr, (reflect h).R.map_comp,
    shade_ptr_assoc, e, (reflect h).natural]

lemma shade_square (v : ReflectedMap F' G') {f : F ⟶ F'} {g : G ⟶ G'}
    (e : f ≫ v = u ≫ (reflect h).R.map g) :
    labelledDiagramMap f ≫ v.reflectLabels = u.reflectLabels ≫ (reflect h).R.map
      (labelledDiagramMap g) := by
  let a := labelledDiagramMap f ≫ v.reflectLabels
  let b := u.reflectLabels ≫ (reflect h).R.map (labelledDiagramMap g)
  have m :
      a ≫ (reflect h).R.map (labelInclusion G') = b ≫ (reflect h).R.map (labelInclusion G') := by
    unfold a b
    rw [assoc, shade_ptr, HasObjectLabels.labelledDiagramMap_labelInclusion_assoc, assoc,
      ← Functor.map_comp, HasObjectLabels.labelledDiagramMap_labelInclusion, e,
      Functor.map_comp, shade_ptr_assoc]
  exact SplitDiagram.Hom.ext (funext fun x => HasObjectLabels.inclusion_flip_ext
    (HasObjectLabels.labelledDiagram_parallel a b x) (congrArg (fun k => SplitDiagram.Hom.app k x) m))

private lemma iso_of_sq (v : ReflectedMap G F)
    (e : u ≫ (reflect h).R.map v = (reflect h).step F)
    (d : v ≫ (reflect h).R.map u = (reflect h).step G) : IsIso u := by
  refine ⟨(reflect h).R.map v ≫ inv ((reflect h).step _),
    by rw [← assoc,e,IsIso.hom_inv_id],?_⟩
  rw [← cancel_mono ((reflect h).step _), id_comp,
    assoc, (reflect h).natural, assoc, IsIso.inv_hom_id_assoc,
    ← Functor.map_comp, d, (reflect h).map_step]

private lemma inverse_sq {C : Type*} [Category C] (T : InvolutionData C) {F G : C}
    (u : F ⟶ T.R.obj G) [IsIso u] : ∃ v : G ⟶ T.R.obj F,
    u ≫ T.R.map v = T.step F ∧ v ≫ T.R.map u = T.step G := by
  let v : G ⟶ T.R.obj F := T.step G ≫ T.R.map (inv u)
  have e : u ≫ T.R.map v = T.step F := by
    dsimp only [v]
    rw [Functor.map_comp, T.map_step, T.natural_assoc,
      ← Functor.map_comp, ← Functor.map_comp, IsIso.hom_inv_id,
      T.R.map_id, T.R.map_id, comp_id]
  have d : v ≫ T.R.map u = T.step G := by
    dsimp only [v]
    rw [assoc, ← Functor.map_comp, IsIso.inv_hom_id, T.R.map_id, comp_id]
  exact ⟨v, e, d⟩

instance [IsIso u] : IsIso u.reflectLabels := by
  obtain ⟨v, e, d⟩ := inverse_sq (reflect h) u
  change ReflectedMap G F at v
  exact iso_of_sq (F := labelledDiagram F) (G := labelledDiagram G) u.reflectLabels v.reflectLabels
    (u.shade_sq (v := v) e) (v.shade_sq (v := u) d)

abbrev ray (x : Index (allSignatures h)) :
    (labelledDiagram F).obj x ⟶ opp.obj ((labelledDiagram G).obj ((minus h).obj x)) :=
  u.reflectLabels.app x

instance [IsIso u] (x : Index (allSignatures h)) : IsIso (u.ray x) :=
  SplitDiagram.app_iso x

@[reassoc] lemma image_map {x y : Index (allSignatures h)} {f : x ⟶ y} (hf : Active f) :
    (labelledDiagram F).map hf ≫ u.ray y =
      u.ray x ≫ opp.map ((labelledDiagram G).map ((tight_minus h).active hf)) :=
  u.reflectLabels.natural hf

def headwise (a : Color (allSignatures h) P) :
    (fiber F a).toCategory ⟶ opp.obj (fiber G a.minus).toCategory :=
  liftToInduced (A := opp.obj ((labelledDiagram G).obj (singleton a.minus))) ObjectFamily.singleton
    (enterFiber F a ≫ u.ray _) ObjectFamily.minus (fun _ => rfl)

@[reassoc] lemma fiber_enter (a : Color (allSignatures h) P) :
    u.headwise a ≫ opp.map (enterFiber G a.minus) =
      enterFiber F a ≫ u.ray (singleton a) := rfl

instance [IsIso u] (a : Color (allSignatures h) P) : IsIso (u.headwise a) := by
  have : IsIso (u.headwise a ≫ opp.map (enterFiber G a.minus)) := by
    rw [fiber_enter]
    exact IsIso.comp_isIso
  exact IsIso.of_isIso_comp_right _ (opp.map (enterFiber G a.minus))

@[reassoc] lemma fiber_unary (f : SpatialAlgebra.Unary a a') :
    fiberUnary F f ≫ u.headwise a' =
      u.headwise a ≫ opp.map (fiberUnary G f.minus) := by
  rw [← cancel_mono (opp.map (enterFiber G a'.minus)), assoc, fiber_enter,
    fiberUnary_enter_assoc, image_map,
    assoc, ← opp.map_comp, fiberUnary_enter, opp.map_comp, fiber_enter_assoc]
  simp only [minus_toArrow]

@[reassoc] lemma fiber_pull (a : Color (allSignatures h) P) (r : Q ⟶ P) :
    fiberPull F a r ≫ u.headwise (a.pull r) =
      u.headwise a ≫ opp.map (fiberPull G a.minus r) := by
  erw [← cancel_mono (opp.map (enterFiber G (a.pull r).minus)), assoc, fiber_enter,
    fiberPull_enter_assoc, image_map,
    assoc, ← opp.map_comp, fiberPull_enter, opp.map_comp, fiber_enter_assoc]
  simp only [step_minus]

def flip (b : Background h M) :
    (actual F b).toCategory ⟶ opp.obj (actual G b.opposite).toCategory :=
  liftToInduced (A := opp.obj (fiber G (vertex b.opposite)).toCategory) ofObject
    (toVertexFiber F b ≫ u.headwise (vertex b))
    DecoratedTangle.opposite (fun _ => rfl)

@[reassoc] lemma flip_enter (b : Background h M) :
    u.flip b ≫ opp.map (toVertexFiber G b.opposite) =
      toVertexFiber F b ≫ u.headwise (vertex b) := rfl

instance [IsIso u] (b : Background h M) : IsIso (u.flip b) := by
  have : IsIso (u.flip b ≫ opp.map (toVertexFiber G b.opposite)) := by
    rw [flip_enter]
    exact IsIso.comp_isIso
  exact IsIso.of_isIso_comp_right _ (opp.map (toVertexFiber G b.opposite))

@[reassoc] lemma flip_push (f : PhasedTangle.Unary b c) :
    push F f ≫ u.flip c =
      u.flip b ≫ opp.map (push G f.opposite) := by
  erw [← cancel_mono (opp.map (toVertexFiber G c.opposite)), assoc, flip_enter,
    push_enter_assoc, fiber_unary,
    assoc, ← opp.map_comp, push_enter, opp.map_comp, flip_enter_assoc]
  rfl

@[reassoc] lemma flip_sample (a : Color (allSignatures h) P) (p : P) :
    sample F a p ≫ u.flip (a.signature p) =
      u.headwise a ≫ opp.map (sample G a.minus p) := by
  erw [← cancel_mono (opp.map (toVertexFiber G (a.signature p).opposite)), assoc, flip_enter,
    sample_enter_assoc, fiber_pull,
    assoc, ← opp.map_comp, sample_enter]

private lemma transfer {I : Sort*} (m : I → I)
    (A B : I → DGCat)
    (C D : I → DGCat)
    (f : ∀ i, A i ⟶ opp.obj (C (m i)))
    (g : ∀ i, B i ⟶ opp.obj (D (m i)))
    (f' : ∀ i, C i ⟶ opp.obj (A (m i)))
    (g' : ∀ i, D i ⟶ opp.obj (B (m i)))
    (k : ∀ i, A i ⟶ B i) [∀ i, IsIso (k i)]
    (l : ∀ i, C i ⟶ D i)
    (s : ∀ i, f i ≫ opp.map (l (m i)) = k i ≫ g i)
    (s' : ∀ i, f' i ≫ opp.map (k (m i)) = l i ≫ g' i)
    (i) (e : i = m (m i))
    (t : g i ≫ opp.map (g' (m i)) = opInvolution.step _ ≫
      eqToHom (congrArg (fun x => opp.obj (opp.obj (B x))) e)) :
    f i ≫ opp.map (f' (m i)) = opInvolution.step _ ≫
      eqToHom (congrArg (fun x => opp.obj (opp.obj (A x))) e) := by
  have se := s i =≫ opp.map (g' (m i))
  rw [assoc, assoc, t] at se
  have n (j : I) (a : i = j) :
      k i ≫ opInvolution.step _ ≫
        eqToHom (congrArg (fun x => opp.obj (opp.obj (B x))) a) =
      opInvolution.step _ ≫ eqToHom (congrArg (fun x => opp.obj (opp.obj (A x))) a) ≫
        opp.map (opp.map (k j)) := by
    cases a
    exact opInvolution.natural (k i)
  rw [← cancel_mono (opp.map (opp.map (k (m (m i))))), assoc,
    ← opp.map_comp, s', opp.map_comp, se, n _ e, assoc]

@[reassoc] lemma fiber_sq {v : ReflectedMap G F}
    (e : u ≫ (reflect h).R.map v = (reflect h).step F)
    (a : Color (allSignatures h) P) :
    u.headwise a ≫ opp.map (v.headwise a.minus) = opInvolution.step _ ≫
      eqToHom (congrArg (fun x => opp.obj (opp.obj (fiber F x).toCategory))
        a.minus_minus.symm) :=
  transfer Color.minus (fun x => (fiber F x).toCategory)
    (fun x => (labelledDiagram F).obj (singleton x))
    (fun x => (fiber G x).toCategory)
    (fun x => (labelledDiagram G).obj (singleton x))
    u.headwise (fun x => u.ray (singleton x))
    v.headwise (fun x => v.ray (singleton x))
    (enterFiber F) (enterFiber G) u.fiber_enter v.fiber_enter a a.minus_minus.symm
    ((congrArg (fun k => SplitDiagram.Hom.app k (singleton a)) (u.shade_sq e)).trans
        (opInvolution.diagramStep_app ..))

@[reassoc] lemma flip_sq {v : ReflectedMap G F}
    (e : u ≫ (reflect h).R.map v = (reflect h).step F)
    (b : Background h M) :
    u.flip b ≫ opp.map (v.flip b.opposite) = opInvolution.step _ ≫
      eqToHom (congrArg (fun x : Σ M, Background h M => opp.obj (opp.obj (actual F x.2).toCategory))
        (background_minus_minus b).symm) :=
  transfer (fun x : Σ M, Background h M => ⟨_, x.2.opposite⟩)
    (fun x => (actual F x.2).toCategory)
    (fun x => (fiber F (vertex x.2)).toCategory)
    (fun x => (actual G x.2).toCategory)
    (fun x => (fiber G (vertex x.2)).toCategory)
    (fun x => u.flip x.2) (fun x => u.headwise (vertex x.2))
    (fun x => v.flip x.2) (fun x => v.headwise (vertex x.2))
    (fun x => toVertexFiber F x.2) (fun x => toVertexFiber G x.2) (fun x => u.flip_enter x.2)
    (fun x => v.flip_enter x.2)
    ⟨_, b⟩ (background_minus_minus b).symm (u.fiber_sq e (vertex b))

section
variable (v : ReflectedMap F' G') {f : F ⟶ F'} {g : G ⟶ G'}
variable (e : f ≫ v = u ≫ (reflect h).R.map g)
include e

lemma fiber_square (a : Color (allSignatures h) P) :
    fiberMap f a ≫ v.headwise a =
      u.headwise a ≫ opp.map (fiberMap g a.minus) := by
  have sq (x) :
      (labelledDiagramMap f).app x ≫ v.ray x =
        u.ray x ≫ opp.map ((labelledDiagramMap g).app ((minus h).obj x)) :=
    congrArg (fun k => SplitDiagram.Hom.app k x) (u.shade_square v e)
  erw [← cancel_mono (opp.map (enterFiber G' a.minus)), assoc,
    v.fiber_enter, fiberMap_enter_assoc, sq,
    assoc, ← opp.map_comp, fiberMap_enter, opp.map_comp, u.fiber_enter_assoc]

lemma flip_square (b : Background h M) :
    actMap f b ≫ v.flip b = u.flip b ≫ opp.map (actMap g b.opposite) := by
  erw [← cancel_mono (opp.map (toVertexFiber G' b.opposite)), assoc,
    v.flip_enter, actMap_enter_assoc, u.fiber_square v e,
    assoc, ← opp.map_comp, actMap_enter, opp.map_comp, u.flip_enter_assoc]

end

variable (s : IsLocal F) (t : IsLocal G) {x y : DecoratedTangle b}

lemma prismTransport (p q : P) (n : ObjectFamily (constantColor b P)) :
    (CohomologyCat.Q.map (u.flip b)).arrowUnit (s.prismTransport p q n) =
      isLocalBack (t.says_prismTransport (b := b.opposite) p q n.minus) := by
  have a := (s.mat_prismTransport b p q).post (CohomologyCat.Q.map (u.flip b))
  have g :=
    (t.prismTransport_opp b.opposite p q).pre (CohomologyCat.Q.map (u.headwise (constantColor b P)))
  erw [← Functor.map_comp, ← Functor.map_comp, flip_sample, flip_sample,
    Functor.map_comp, Functor.map_comp] at a
  refine s.mat_prismTransport_ext a g (fun x => ?_) n
  rw [s.prismTransport_constantObject, map_one]
  exact (isLocalBack_one _ (t.prismTransport_constantObject p q x.opposite)).symm

lemma pathTransport (j : ObjectPath x y) :
    (CohomologyCat.Q.map (u.flip b)).arrowUnit (s.pathTransport j) =
      isLocalBack (t.says_pathTransport j.minus) :=
  (u.prismTransport s t _ _ (objectOverPath j)).trans
    (isLocalBack_congr _ (t.says_pathTransport j.minus) j.minus.start j.minus.finish)

open MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open OAI.CategoryTheory.DG.MarkedDG (strict strict_comp strict_tensor opp_strict)

section
variable {A B C X Y Z D : DGCat}
variable {A' B' C' X' Y' Z' D' : DGCat}

private lemma diskDecomposition
    (k : D ⟶ A ⊗ B) [IsIso (strict k)] (l : D ⟶ C)
    {k' : D' ⟶ A' ⊗ B'} [IsIso (strict k')] {l' : D' ⟶ C'}
    {a : A ⟶ DGCat.opp.obj A'} {b : B ⟶ DGCat.opp.obj B'}
    {c : C ⟶ DGCat.opp.obj C'} {d : D ⟶ DGCat.opp.obj D'}
    (p : d ≫ DGCat.opp.map k' ≫ δ DGCat.opp _ _ = k ≫ (a ⊗ₘ b))
    (q : l ≫ c = d ≫ DGCat.opp.map l') :
    pairedAction k l ≫ strict c =
      (strict a ⊗ₘ strict b) ≫ μ MarkedDG.opp A'.marked B'.marked ≫ MarkedDG.opp.map
        (pairedAction k' l') := by
  have e : (k ≫ (a ⊗ₘ b)) ≫ μ DGCat.opp _ _ = d ≫ DGCat.opp.map k' := by
    rw [← p, assoc, assoc, Functor.Monoidal.δ_μ, comp_id]
  erw [← cancel_epi (strict k), pairedAction_pre_assoc, ← strict_comp, q,
    ← strict_tensor, ← assoc, ← strict_comp,
    ← assoc, ← strict_comp _ (μ DGCat.opp A' B'), e,
    strict_comp d (DGCat.opp.map k'), ← opp_strict,
    assoc, ← MarkedDG.opp.map_comp, pairedAction_pre, opp_strict, strict_comp]

private lemma calibration
    (m : X.marked ⊗ Y.marked ⟶ Z.marked) (a : A ⟶ X) (b : B ⟶ Y) (c : C ⟶ Z) [IsIso c]
    {m' : X'.marked ⊗ Y'.marked ⟶ Z'.marked}
    {a' : A' ⟶ X'} {b' : B' ⟶ Y'} {c' : C' ⟶ Z'} [IsIso c']
    {u : A ⟶ DGCat.opp.obj A'} {v : B ⟶ DGCat.opp.obj B'} {w : C ⟶ DGCat.opp.obj C'}
    {x : X ⟶ DGCat.opp.obj X'} {y : Y ⟶ DGCat.opp.obj Y'} {z : Z ⟶ DGCat.opp.obj Z'}
    (p : u ≫ DGCat.opp.map a' = a ≫ x)
    (q : v ≫ DGCat.opp.map b' = b ≫ y)
    (r : w ≫ DGCat.opp.map c' = c ≫ z)
    (h : m ≫ strict z =
      (strict x ⊗ₘ strict y) ≫ μ MarkedDG.opp X'.marked Y'.marked ≫ MarkedDG.opp.map m') :
    pairAtFiber m a b c ≫ strict w =
      (strict u ⊗ₘ strict v) ≫ μ MarkedDG.opp A'.marked B'.marked ≫
        MarkedDG.opp.map (pairAtFiber m' a' b' c') := by
  rw [← cancel_mono (strict (DGCat.opp.map c')), assoc, ← strict_comp, r, strict_comp,
    pairAtFiber_comp_assoc, h, assoc, assoc, ← opp_strict, ← MarkedDG.opp.map_comp,
    pairAtFiber_comp m' a' b' c', MarkedDG.opp.map_comp, ← μ_natural_assoc,
    opp_strict, opp_strict,
    ← assoc, ← assoc (strict u ⊗ₘ _), tensorHom_comp_tensorHom,
    tensorHom_comp_tensorHom, ← strict_comp, ← strict_comp,
    ← p, ← q, strict_comp, strict_comp]

end

variable {d : Bool → Color (allSignatures h) P}
open BinaryArrow

lemma ray_split (d : Bool → Color (allSignatures h) P) :
    u.ray (binaryArrow d) ≫
      DGCat.opp.map ((labelledDiagram G).split (cuts (Color.minus ∘ d))) ≫ δ DGCat.opp _ _ =
    (labelledDiagram F).split (cuts d) ≫ (u.ray (singleton (d false)) ⊗ₘ u.ray
        (singleton (d true))) := by
  have e : (labelledDiagram G).split ((tight_minus h).cuts (cuts d)) =
      (labelledDiagram G).split (cuts (Color.minus ∘ d)) := by
    simp only [lhs, rhs, Shade.map_projectComponent]
  erw [← e]
  exact u.reflectLabels.split (cuts d)

lemma labeledPair (w : OperationFamily d a) :
    s.labeledPair w ≫ strict (u.ray (singleton a)) =
      (strict (u.ray (singleton (d false))) ⊗ₘ strict (u.ray (singleton (d true)))) ≫
      μ MarkedDG.opp ((labelledDiagram G).obj (singleton (d false).minus)).marked
        ((labelledDiagram G).obj (singleton (d true).minus)).marked ≫
      MarkedDG.opp.map (t.labeledPair w.minus) := by
  have := s.iso_split (cuts d)
  have := t.iso_split (cuts (Color.minus ∘ d))
  refine diskDecomposition _ _ (u.ray_split d) ?_
  rw [image_map]
  simp only [Shade.map_arrow]

lemma fiberPair (w : OperationFamily d a) :
    s.fiberPair w ≫ strict (u.headwise a) =
      (strict (u.headwise (d false)) ⊗ₘ strict (u.headwise (d true))) ≫
      μ MarkedDG.opp (fiber G (d false).minus).indexed (fiber G (d true).minus).indexed ≫
      MarkedDG.opp.map (t.fiberPair w.minus) :=
  calibration _ _ _ _ (u.fiber_enter _) (u.fiber_enter _) (u.fiber_enter _)
    (u.labeledPair s t w)

lemma pair {R : Bool → Manifold.Collars.CollaredPiece 2} {d : ∀ i, Background h (R i)}
    (w : Insertion d b) :
    s.pair w ≫ strict (u.flip b) =
      (strict (u.flip (d false)) ⊗ₘ strict (u.flip (d true))) ≫
      μ MarkedDG.opp (actual G (d false).opposite).indexed (actual G (d true).opposite).indexed ≫
      MarkedDG.opp.map (t.pair w.opposite) :=
  calibration _ _ _ _ (u.flip_enter _) (u.flip_enter _) (u.flip_enter _)
    (u.fiberPair s t (binaryAtVertex w))

end ReflectedMap

end

end OAI.Geometry.Skein.SpatialAlgebra

/-!
## Reflection of global calibration

Each correspondence of the global calibrations across a negative arrow is measured by
`CommutesWithReflection`.
-/

namespace OAI.Geometry.Skein.SpatialAlgebra

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG
open EnhancedSewing PhasedTangle Cylinder CylinderReparam CylinderMovie

variable {h : PhaseMode} {M N : Manifold.Collars.CollaredPiece 2} {F G F' G' : GlobalDiagram h}
variable {b : Background h M} {c : Background h N} {x y : DecoratedTangle b}
variable {A B : CylinderAlgebra h} {s : IsLocal F} {t : IsLocal G}

open OAI.CategoryTheory.DG.ArrowMonoid OAI.CategoryTheory.DG.ArrowUnit

def doubleOppositeMap (X : CohomologyCat) : X ⟶ CohomologyCat.opp.obj (CohomologyCat.opp.obj X) :=
  CohomologyCat.Q.map (DGCat.opInvolution.step X.dg.toCategory)

lemma doubleOppositeMap_map (X : CohomologyCat) {x y : X.Obj} (a : X.dg.cohomHom x y) :
    (doubleOppositeMap X).map a = a := by
  have e := congrArg (fun k => tag (k.map a)) (CohomologyCat.Q.map_id X.dg.toCategory)
  have g := tag_inj e
  exact g

@[reassoc] lemma doubleOppositeMap_natural {X Y : CohomologyCat} (f : X ⟶ Y) :
    f ≫ doubleOppositeMap Y = doubleOppositeMap X ≫ CohomologyCat.opp.map
      (CohomologyCat.opp.map f) := by
  refine CohomologyCat.ext (fun _ => rfl) (fun _ _ a => ?_)
  rw [CohomologyCat.comp_map, CohomologyCat.comp_map, doubleOppositeMap_map, doubleOppositeMap_map]
  rfl

structure IsInvolutive (g : Reflection A) : Prop where
  iso {M : Manifold.Collars.CollaredPiece 2} (b : Background h M) : IsIso (g.surface b)
  sq {M : Manifold.Collars.CollaredPiece 2} (b : Background h M) :
    g.surface b ≫ CohomologyCat.opp.map (g.surface b.opposite) =
      doubleOppositeMap _ ≫ eqToHom (congrArg (fun x : Σ M, Background h M =>
        CohomologyCat.opp.obj (CohomologyCat.opp.obj (A.homologyCategory x.2))) (background_minus_minus b).symm)

abbrev fiberMapAt {A B : CylinderAlgebra h} (f : AlgebraMap anywhere A B) (b : Background h M) :=
  f.surface (b := b) trivial

lemma flourish
    (f : ∀ {M : Manifold.Collars.CollaredPiece 2} (b : Background h M), A.homologyCategory b ⟶
        B.homologyCategory b)
    (obj : ∀ {M} (b : Background h M) x, (f b).obj x = x)
    (nat : ∀ {M N} {b : Background h M} {c : Background h N} (u : PhasedTangle.Unary b c),
      A.unary u ≫ f c = f b ≫ B.unary u)
    (tr : ∀ {M} {b : Background h M} {x y : DecoratedTangle b} (j : ObjectPath x y),
      (f b).arrowUnit (ofIso (A.iso j)) = ofIso (B.iso j)) :
    ∃ g : AlgebraMap anywhere A B, ∀ {M} (b : Background h M), fiberMapAt g b = f b := by
  let w {M} (b : Background h M) := HomologyFunctor.over (f b) id (obj b)
  have k {M} (b : Background h M) : (w b).hom = f b := HomologyFunctor.over_hom _ _ _

  refine ⟨⟨fun {_ b} _ => (w b).hom.map, fun {_ b _ _ _} _ => (w b).hom.map_mul,
    ?_, ?_⟩, k⟩
  · intro M N b c x y _ _ u a
    have e : A.unary u ≫ (w c).hom = (w b).hom ≫ B.unary u := by
      rw [k, k, nat]
    exact tag_inj (congrArg (fun g => tag (g.map a)) e)
  · intro M b x y _ j
    have e := tr j
    rw [← k] at e
    exact tag_inj (congrArg Units.val e)

section
variable (s t) (f : F ⟶ G)

lemma act_prismTransport {P : Topology.Prism} (p q : P) (n : ObjectFamily (constantColor b P)) :
    (CohomologyCat.Q.map (actMap f b)).arrowUnit (s.prismTransport p q n) =
      t.prismTransport (b := b) p q n := by
  have a := (s.mat_prismTransport b p q).post (CohomologyCat.Q.map (actMap f b))
  have g := (t.mat_prismTransport b p q).pre (CohomologyCat.Q.map (fiberMap f (constantColor b P)))
  erw [← Functor.map_comp, ← Functor.map_comp, actMap_sample, actMap_sample,
    Functor.map_comp, Functor.map_comp] at a
  refine s.mat_prismTransport_ext a g (fun x => ?_) n
  rw [s.prismTransport_constantObject, map_one]
  exact (t.prismTransport_constantObject p q x).symm

lemma act_pathTransport (j : ObjectPath x y) :
    (CohomologyCat.Q.map (actMap f b)).arrowUnit (s.pathTransport j) = t.pathTransport j :=
  act_prismTransport s t f _ _ (objectOverPath j)

end

namespace CalibrationMap

lemma sends (r : CalibrationMap A s) (j : ObjectPath x y) :
    (r.fiberMap b).arrowUnit (ofIso (A.iso j)) = s.pathTransport j :=
  (r.cylinderMap.tone_iso trivial j).trans (s.tone_iso j)

lemma Agrees.far {r : CalibrationMap A s} {v : CalibrationMap A t} {f : F ⟶ G}
    (e : r.Agrees v f) (l : HasUniqueExtension A) (b : Background h M) :
    r.fiberMap b ≫ CohomologyCat.Q.map (actMap f b) = v.fiberMap b := by
  obtain ⟨g, d⟩ := flourish (B := t.cylinderAlgebra)
    (fun x => r.fiberMap x ≫ CohomologyCat.Q.map (actMap f x))
    (fun _ _ => rfl)
    (by
      intro _ _ x y u
      rw [r.signal_assoc, assoc, t.unary_cylinderAlgebra,
        ← Functor.map_comp, ← Functor.map_comp, actMap_push])
    (by
      intro _ _ _ _ j
      rw [CohomologyCat.comp_arrowUnit, r.sends, t.tone_iso]
      exact act_pathTransport s t f j)
  have n : g = v.cylinderMap := l.local_ext fun x => (d x).trans (e x)
  rw [← d b, n]; rfl

end CalibrationMap

lemma actMap_id (F : GlobalDiagram h) (b : Background h M) : actMap (𝟙 F) b = 𝟙 _ := by
  rw [← cancel_mono (toVertexFiber F b), actMap_enter, id_comp, fiberMap_id, comp_id]

namespace ReflectedMap
variable (u : ReflectedMap F G)

def mirrorAt (b : Background h M) :
    (actual F b).asBimoduleObject ⟶ CohomologyCat.opp.obj (actual G b.opposite).asBimoduleObject :=
  CohomologyCat.Q.map (u.flip b)

instance [IsIso u] (b : Background h M) : IsIso (u.mirrorAt b) :=
  inferInstanceAs (IsIso (CohomologyCat.Q.map (u.flip b)))

lemma mirror_trace (s : IsLocal F) (t : IsLocal G) (j : ObjectPath x y) :
    (u.mirrorAt b).arrowUnit (s.pathTransport j) =
      ofIso (t.cylinderAlgebra.iso j.minus).symm.opp :=
  (u.pathTransport s t j).trans (isLocalBack_iso _ _ (t.tone_iso _))

@[reassoc] lemma mirror_unary (k : PhasedTangle.Unary b c) :
    CohomologyCat.Q.map (push F k) ≫ u.mirrorAt c =
      u.mirrorAt b ≫ CohomologyCat.opp.map (CohomologyCat.Q.map (push G k.opposite)) := by
  rw [mirrorAt, ← Functor.map_comp, flip_push, Functor.map_comp]
  rfl

@[reassoc] lemma mirror_square (v : ReflectedMap F' G') (f : F ⟶ F') (k : G ⟶ G')
    (e : f ≫ v = u ≫ (reflect h).R.map k) (b : Background h M) :
    CohomologyCat.Q.map (actMap f b) ≫ v.mirrorAt b =
      u.mirrorAt b ≫ CohomologyCat.opp.map (CohomologyCat.Q.map (actMap k b.opposite)) := by
  rw [mirrorAt, ← Functor.map_comp, u.flip_square v e, Functor.map_comp]
  rfl

lemma mirror_sq (v : ReflectedMap G F)
    (e : u ≫ (reflect h).R.map v = (reflect h).step F)
    (b : Background h M) :
    u.mirrorAt b ≫ CohomologyCat.opp.map (v.mirrorAt b.opposite) =
      doubleOppositeMap _ ≫ eqToHom (congrArg (fun x : Σ M, Background h M =>
        CohomologyCat.opp.obj (CohomologyCat.opp.obj (actual F x.2).asBimoduleObject)) (background_minus_minus b).symm) := by
  change CohomologyCat.Q.map (u.flip b) ≫ CohomologyCat.Q.map (DGCat.opp.map (v.flip b.opposite)) =
    _
  rw [← Functor.map_comp, u.flip_sq e, Functor.map_comp, eqToHom_map]
  rfl

lemma mirror_pre (v : ReflectedMap F' G) (f : F ⟶ F') (sq : f ≫ v = u) (b : Background h M) :
    CohomologyCat.Q.map (actMap f b) ≫ v.mirrorAt b = u.mirrorAt b := by
  rw [u.mirror_square v f (𝟙 G) (by rw [sq, CategoryTheory.Functor.map_id, comp_id]),
    actMap_id, CohomologyCat.Q.map_id]
  erw [CohomologyCat.opp.map_id, comp_id]

end ReflectedMap

variable (g : Reflection A)

@[reassoc] lemma unary_comp_surface (k : PhasedTangle.Unary b c) :
    A.unary k ≫ g.surface c =
      g.surface b ≫ CohomologyCat.opp.map (A.unary k.opposite) :=
  CohomologyCat.ext (fun _ => rfl) (fun _ _ a => by
    rw [CohomologyCat.comp_map, CohomologyCat.comp_map]
    change tag (CategoryTheory.BigradedDG.Morita.opposite _ (g.map (A.send k a))) = _
    rw [g.send]
    rfl)

lemma surface_arrowUnit_ofIso (j : ObjectPath x y) :
    (g.surface b).arrowUnit (ofIso (A.iso j)) =
      ofIso (A.iso j.minus).symm.opp :=
  Units.ext (by
    change tag (CategoryTheory.BigradedDG.Morita.opposite _ (g.map (A.trace j))) = _
    rw [g.trace]
    rfl)

lemma CalibrationMap.send_back (v : CalibrationMap A t) (j : ObjectPath x y) :
    (CohomologyCat.opp.map (v.fiberMap b)).arrowUnit (ofIso (A.iso j).symm.opp) =
      ofIso (t.cylinderAlgebra.iso j).symm.opp :=
  Units.ext (by
    change tag (CategoryTheory.BigradedDG.Morita.opposite _ (v.cylinderMap.map trivial
          (A.trace j.reverse))) = _
    rw [v.cylinderMap.trace]
    rfl)

def CommutesWithReflection (r : CalibrationMap A s) (v : CalibrationMap A t)
    (u : ReflectedMap F G) :
    Prop :=
  ∀ {M} (b : Background h M), r.fiberMap b ≫ u.mirrorAt b =
    g.surface b ≫ CohomologyCat.opp.map (v.fiberMap b.opposite)

namespace ReflectedCalibration
variable (v : CalibrationMap A t) (u : ReflectedMap F G) [IsIso u]

def reflectedMap (b : Background h M) : A.homologyCategory b ⟶ (actual F b).asBimoduleObject :=
  g.surface b ≫ CohomologyCat.opp.map (v.fiberMap b.opposite) ≫ inv (u.mirrorAt b)

@[reassoc] lemma strike_mirror (b : Background h M) :
    reflectedMap g v u b ≫ u.mirrorAt b =
      g.surface b ≫ CohomologyCat.opp.map (v.fiberMap b.opposite) := by
  rw [reflectedMap, assoc, assoc, IsIso.inv_hom_id, comp_id]

lemma strike_obj (b : Background h M) (x : DecoratedTangle b) : (reflectedMap g v u b).obj x = x :=
  congrArg (fun k => k.obj x) (IsIso.hom_inv_id (u.mirrorAt b))

lemma unary (k : PhasedTangle.Unary b c) :
    A.unary k ≫ reflectedMap g v u c =
      reflectedMap g v u b ≫ CohomologyCat.Q.map (push F k) := by
  rw [← cancel_mono (u.mirrorAt c), assoc, strike_mirror, unary_comp_surface_assoc,
    assoc, u.mirror_unary, strike_mirror_assoc,
    ← Functor.map_comp, v.signal, Functor.map_comp]

lemma trace (s : IsLocal F) (j : ObjectPath x y) :
    (reflectedMap g v u b).arrowUnit (ofIso (A.iso j)) = ofIso (s.cylinderAlgebra.iso j) := by
  rw [s.tone_iso, reflectedMap, CohomologyCat.comp_arrowUnit, surface_arrowUnit_ofIso,
      CohomologyCat.comp_arrowUnit, v.send_back,
    ← u.mirror_trace s t j, ← CohomologyCat.comp_arrowUnit, IsIso.hom_inv_id, CohomologyCat.id_arrowUnit]

end ReflectedCalibration

open ReflectedCalibration in
lemma over_mirror (s : IsLocal F) (v : CalibrationMap A t)
    (iso : ∀ b : Background h diskCylinder, IsIso (v.fiberMap b.opposite))
    (u : ReflectedMap F G) [IsIso u]
    (p : IsInvolutive g) :
    ∃ r : CalibrationMap A s, CommutesWithReflection g r v u := by
  obtain ⟨f, d⟩ := flourish (B := s.cylinderAlgebra) (reflectedMap g v u) (strike_obj g v u)
    (unary g v u) (trace g v u s)
  have a : f.FullyFaithfulOnDisks := fun b => by
    have := p.iso b
    change CohomologyCat.QuasiFullyFaithful (fiberMapAt f b)
    rw [d, reflectedMap]
    exact CohomologyCat.qff_of_iso _
  refine ⟨⟨f, a⟩, fun b => ?_⟩
  change fiberMapAt f b ≫ _ = _
  rw [d, strike_mirror]

namespace CommutesWithReflection
variable {g} {s' : IsLocal F'} {t' : IsLocal G'}
variable {r : CalibrationMap A s} {v : CalibrationMap A t} {u : ReflectedMap F G}
variable {r' : CalibrationMap A s'} {v' : CalibrationMap A t'} {u' : ReflectedMap F' G'}

lemma preserves (d : CommutesWithReflection g r v u) (d' : CommutesWithReflection g r' v' u')
    [IsIso u'] (l : HasUniqueExtension A) (f : F ⟶ F') (k : G ⟶ G')
    (sq : f ≫ u' = u ≫ (reflect h).R.map k) (e : v.Agrees v' k) :
    r.Agrees r' f := by
  intro b
  rw [← cancel_mono (u'.mirrorAt b), assoc, u.mirror_square u' f k sq,
    ← assoc, d, d', assoc, ← Functor.map_comp, e.far l]

lemma pre {p : ReflectedMap F' G} (d' : CommutesWithReflection g r' v p)
    (l : HasUniqueExtension A) (f : F ⟶ F')
    (sq : f ≫ p = u) (e : r.Agrees r' f) :
    CommutesWithReflection g r v u := by
  intro M b
  rw [← u.mirror_pre p f sq, ← assoc, e.far l, d']

lemma doubles {p : ReflectedMap G F} {q : ReflectedMap F' G} [IsIso p] [IsIso q]
    (hp : CommutesWithReflection g v r p) (hq : CommutesWithReflection g r' v q)
      (k : IsInvolutive g)
    (f : F ⟶ F') (sq : (f ≫ q) ≫ (reflect h).R.map p = (reflect h).step F) :
    r.Agrees r' f := by
  intro b
  let u : ReflectedMap F G := f ≫ q
  rw [← cancel_mono (q.mirrorAt b), assoc, u.mirror_pre q f rfl, hq]
  rw [← cancel_mono (CohomologyCat.opp.map (p.mirrorAt b.opposite)), assoc,
    u.mirror_sq p sq, assoc, ← Functor.map_comp, hp,
    Functor.map_comp, ← assoc (g.surface b), k.sq,
    assoc, doubleOppositeMap_natural_assoc]
  refine congrArg (_ ≫ ·) ?_
  exact eqToHom_naturality
    (f := fun x : Σ M, Background h M =>
      CohomologyCat.opp.obj (CohomologyCat.opp.obj (A.homologyCategory x.2)))
    (g := fun x : Σ M, Background h M =>
      CohomologyCat.opp.obj (CohomologyCat.opp.obj (actual F x.2).asBimoduleObject))
    (fun x => CohomologyCat.opp.map (CohomologyCat.opp.map (r.fiberMap x.2)))
    (background_minus_minus b).symm

end CommutesWithReflection

end

end OAI.Geometry.Skein.SpatialAlgebra
