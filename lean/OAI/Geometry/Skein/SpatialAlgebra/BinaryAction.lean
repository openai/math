import OAI.Geometry.Skein.SpatialAlgebra.BinaryArrow

/-!
A local spatial diagram acts on pairs of labeled objects by the induced binary operation.
-/

namespace OAI.Geometry.Skein.SpatialAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG MonoidalCategory
open EnhancedSewing PhasedTangle CylinderMovie
attribute [local instance] DGCat.relativeDK

open OAI.CategoryTheory.DG.MarkedDG (strict strict_comp strict_tensor Q)

section Pair
variable {A B C X Y Z : DGCat}
variable {A' B' C' X' Y' Z' : DGCat}

variable (m : X.marked ⊗ Y.marked ⟶ Z.marked)
variable (a : A ⟶ X) (b : B ⟶ Y) (c : C ⟶ Z) [IsIso c]

scoped instance isoStrict (f : A ⟶ B) [IsIso f] : IsIso (strict f) :=
  (inferInstanceAs (IsIso (Q.map f)))

/-- Transfer binary operation along `DGCat` arrows. -/
def pairAtFiber : A.marked ⊗ B.marked ⟶ C.marked :=
  (strict a ⊗ₘ strict b) ≫ m ≫ inv (strict c)

@[reassoc] lemma pairAtFiber_comp :
    pairAtFiber m a b c ≫ strict c =
      (strict a ⊗ₘ strict b) ≫ m := by
  rw [pairAtFiber, assoc, assoc, IsIso.inv_hom_id, comp_id]

lemma pairAtFiber_obj (i : A.Obj) (j : B.Obj) (k : C.Obj)
    (e : m.obj (a.obj i, b.obj j) = c.obj k) :
    (pairAtFiber m a b c).obj (i, j) = k :=
  (MarkedDG.obj_bij_of_iso (strict c)).injective <|
    (congrArg (fun f : A.marked ⊗ B.marked ⟶ Z.marked => f.obj (i, j))
        (pairAtFiber_comp m a b c)).trans e

@[reassoc] lemma pairAtFiber_natural
    {m' : X'.marked ⊗ Y'.marked ⟶ Z'.marked}
    {a' : A' ⟶ X'} {b' : B' ⟶ Y'} {c' : C' ⟶ Z'} [IsIso c']
    {u : A ⟶ A'} {v : B ⟶ B'} {w : C ⟶ C'}
    {x : X ⟶ X'} {y : Y ⟶ Y'} {z : Z ⟶ Z'}
    (p : u ≫ a' = a ≫ x)
    (q : v ≫ b' = b ≫ y)
    (r : w ≫ c' = c ≫ z)
    (h : m ≫ strict z = (strict x ⊗ₘ strict y) ≫ m') :
    pairAtFiber m a b c ≫ strict w =
      (strict u ⊗ₘ strict v) ≫ pairAtFiber m' a' b' c' := by
  rw [← cancel_mono (strict c'), assoc, ← strict_comp, r, strict_comp,
    pairAtFiber_comp_assoc, h, assoc, pairAtFiber_comp,
    ← assoc, ← assoc, tensorHom_comp_tensorHom,
    tensorHom_comp_tensorHom, ← strict_comp, ← strict_comp,
    ← p, ← q, strict_comp, strict_comp]

variable {D D' : DGCat}
variable (s : D ⟶ A ⊗ B) [IsIso (strict s)] (t : D ⟶ C)

def pairedAction : A.marked ⊗ B.marked ⟶ C.marked :=
  inv (strict s) ≫ strict t

@[reassoc] lemma pairedAction_pre :
    strict s ≫ pairedAction s t = strict t :=
  IsIso.hom_inv_id_assoc _ _

@[reassoc] lemma pairedAction_natural
    {s' : D' ⟶ A' ⊗ B'} [IsIso (strict s')] {t' : D' ⟶ C'}
    {u : A ⟶ A'} {v : B ⟶ B'} {w : C ⟶ C'} {d : D ⟶ D'}
    (p : s ≫ (u ⊗ₘ v) = d ≫ s')
    (q : t ≫ w = d ≫ t') :
    pairedAction s t ≫ strict w =
      (strict u ⊗ₘ strict v) ≫ pairedAction s' t' := by
  erw [← cancel_epi (strict s), pairedAction_pre_assoc, ← strict_comp, q,
    ← strict_tensor, ← assoc, ← strict_comp, p, strict_comp d s', assoc,
    pairedAction_pre, strict_comp]

lemma pairedAction_obj (i : D.Obj) :
    (pairedAction s t).obj (s.obj i) = t.obj i :=
  congrArg (fun f : D.marked ⟶ C.marked => f.obj i) (pairedAction_pre s t)

end Pair

variable {h : PhaseMode} {P : Topology.Prism} {U : Signatures h} {T : Decorations U}
variable {b : Bool → Color T P} {c : Color T P}

namespace IsLocal
variable {F : SpatialAlgebra.Diagram T} (s : IsLocal F)

include s in
lemma iso_split {x y z : Index T} {p : x ⟶ y} {q : x ⟶ z} (c : Cuts p q) :
    IsIso (strict ((HasObjectLabels.labelledDiagram F).split c)) :=
  (MarkedDG.qff_strict _ |>.mpr (s.labelledDiagram.segal c).1).isIso (actOnObjects_split c)

open BinaryArrow

def labeledPair (w : OperationFamily b c) :
    ((HasObjectLabels.labelledDiagram F).obj (singleton (b false))).marked ⊗
      ((HasObjectLabels.labelledDiagram F).obj (singleton (b true))).marked ⟶
      ((HasObjectLabels.labelledDiagram F).obj (singleton c)).marked :=
  have := s.iso_split (cuts b)
  pairedAction ((HasObjectLabels.labelledDiagram F).split (cuts b)) ((HasObjectLabels.labelledDiagram F).map (active w))

@[reassoc] lemma labeledPair_pre (w : OperationFamily b c) :
    strict ((HasObjectLabels.labelledDiagram F).split (cuts b)) ≫ s.labeledPair w =
      strict ((HasObjectLabels.labelledDiagram F).map (active w)) :=
  have := s.iso_split (cuts b)
  pairedAction_pre ..

lemma labeledPair_objectTuple (w : OperationFamily b c) (x : ObjectFamily (b false))
    (y : ObjectFamily (b true)) :
    (s.labeledPair w).obj (x.singleton, y.singleton) =
      (w.evaluate (both x y)).singleton := by
  let n : ObjectTuple (binaryArrow b) :=
    Fin.cases x (Fin.cases y (fun i => i.elim0))
  have := s.iso_split (cuts b)
  exact (pairedAction_obj ((HasObjectLabels.labelledDiagram F).split (cuts b)) ((HasObjectLabels.labelledDiagram F).map (active w)) n).trans
    (actOnObjects_arrow w n)

/-- Binary action at heads. -/
def fiberPair (w : OperationFamily b c) :
    (fiber F (b false)).indexed ⊗ (fiber F (b true)).indexed ⟶
      (fiber F c).indexed :=
  pairAtFiber (s.labeledPair w) (enterFiber F _) (enterFiber F _) (enterFiber F c)

@[reassoc] lemma fiberPair_enter (w : OperationFamily b c) :
    s.fiberPair w ≫ strict (enterFiber F c) =
      (strict (enterFiber F _) ⊗ₘ strict (enterFiber F _)) ≫ s.labeledPair w :=
  pairAtFiber_comp ..

lemma fiberPair_obj (w : OperationFamily b c) (x : ObjectFamily (b false))
    (y : ObjectFamily (b true)) :
    (s.fiberPair w).obj (x, y) = w.evaluate (both x y) :=
  pairAtFiber_obj (s.labeledPair w) (enterFiber F _) (enterFiber F _) (enterFiber F c)
    x y _ (s.labeledPair_objectTuple w x y)

end IsLocal

open BinaryArrow

namespace IsLocal
variable {F : SpatialAlgebra.Diagram T} (s : IsLocal F)
variable {h' : PhaseMode} {V : Signatures h'} {T' : Decorations V}
variable {Q : Topology.Prism} {b' : Bool → Color T' Q} {c' : Color T' Q}
variable {G : SpatialAlgebra.Diagram T'} (t : IsLocal G)

@[reassoc] lemma labeledPair_natural {f : OperationFamily b c} {g : OperationFamily b' c'}
    {u : (HasObjectLabels.labelledDiagram F).obj (singleton (b false)) ⟶ (HasObjectLabels.labelledDiagram G).obj (singleton (b' false))}
    {v : (HasObjectLabels.labelledDiagram F).obj (singleton (b true)) ⟶ (HasObjectLabels.labelledDiagram G).obj (singleton (b' true))}
    {w : (HasObjectLabels.labelledDiagram F).obj (singleton c) ⟶ (HasObjectLabels.labelledDiagram G).obj (singleton c')}
    {d : (HasObjectLabels.labelledDiagram F).obj (binaryArrow b) ⟶ (HasObjectLabels.labelledDiagram G).obj (binaryArrow b')}
    (p : (HasObjectLabels.labelledDiagram F).split (cuts b) ≫ (u ⊗ₘ v) = d ≫ (HasObjectLabels.labelledDiagram G).split (cuts b'))
    (q : (HasObjectLabels.labelledDiagram F).map (active f) ≫ w = d ≫ (HasObjectLabels.labelledDiagram G).map (active g)) :
    s.labeledPair f ≫ strict w = (strict u ⊗ₘ strict v) ≫ t.labeledPair g :=
  have := s.iso_split (cuts b)
  have := t.iso_split (cuts b')
  pairedAction_natural _ _ p q

end IsLocal

variable {R : Bool → Manifold.Collars.CollaredPiece 2} {M : Manifold.Collars.CollaredPiece 2}
variable {u : ∀ i, Background h (R i)} {v : Background h M}

abbrev binaryAtVertex (f : Insertion u v) :
    OperationFamily (fun i => vertex (u i)) (vertex v) :=
  constantFamilyOperationFamily Topology.Prism.unit f

namespace IsLocal
variable {F : GlobalDiagram h} (s : IsLocal F)

def pair (f : Insertion u v) :
    (actual F (u false)).indexed ⊗ (actual F (u true)).indexed ⟶
      (actual F v).indexed :=
  pairAtFiber (s.fiberPair (binaryAtVertex f))
    (toVertexFiber F _) (toVertexFiber F _) (toVertexFiber F v)

@[reassoc] lemma pair_enter (f : Insertion u v) :
    s.pair f ≫ strict (toVertexFiber F v) =
      (strict (toVertexFiber F _) ⊗ₘ strict (toVertexFiber F _)) ≫
        s.fiberPair (binaryAtVertex f) :=
  pairAtFiber_comp ..

lemma pair_obj (f : Insertion u v) (x : DecoratedTangle (u false)) (y : DecoratedTangle (u true)) :
    (s.pair f).obj (x, y) = f.insert (both x y) := by
  refine pairAtFiber_obj (s.fiberPair (binaryAtVertex f))
    (toVertexFiber F _) (toVertexFiber F _) (toVertexFiber F v) x y _
    ((s.fiberPair_obj (binaryAtVertex f) (ofObject x) (ofObject y)).trans ?_)
  have e : (both (X := fun i => ObjectFamily (vertex (u i))) (ofObject x) (ofObject y)) =
      (fun i => ofObject (both (X := fun i => DecoratedTangle (u i)) x y i)) :=
    funext (both rfl rfl)
  rw [e]
  rfl

end IsLocal

namespace ForgetPhase
variable {F : GlobalDiagram h} {G : GlobalDiagram .bare}
variable (e : ForgetPhase F G) (s : IsLocal F) (t : IsLocal G)
variable {b : Bool → Color (allSignatures h) P} {c : Color (allSignatures h) P}

@[reassoc] lemma labelledDiagram_cut (b : Bool → Color (allSignatures h) P) :
    (labelledDiagram F).split (cuts b) ≫
        (e.diagramArrow (singleton (b false)) ⊗ₘ e.diagramArrow (singleton (b true))) =
      e.diagramArrow (binaryArrow b) ≫
        (labelledDiagram G).split (cuts (Color.dim ∘ b)) := by
  refine (e.globalDiagramDim.split (cuts b)).symm.trans
    (congrArg (e.diagramArrow (binaryArrow b) ≫ ·) ?_)
  change (labelledDiagram G).split ((tight_dim h).cuts (cuts b)) = _
  simp only [dim_lhs, dim_rhs]

@[reassoc] lemma labeledPair (w : OperationFamily b c) :
    s.labeledPair w ≫ strict (e.diagramArrow (singleton c)) =
      (strict (e.diagramArrow (singleton (b false))) ⊗ₘ strict
          (e.diagramArrow (singleton (b true)))) ≫
        t.labeledPair ((ForgetfulDomain.all _).operationFamily w) := by
  refine s.labeledPair_natural t (f := w) (g := (ForgetfulDomain.all _).operationFamily w)
    (e.labelledDiagram_cut b) ?_
  rw [e.labelledDiagramArrow_natural]
  simp only [dim_arrow]

@[reassoc] lemma fiberPair (w : OperationFamily b c) :
    s.fiberPair w ≫ strict (e.fiberArrow c) =
      (strict (e.fiberArrow (b false)) ⊗ₘ strict (e.fiberArrow (b true))) ≫
        t.fiberPair ((ForgetfulDomain.all _).operationFamily w) :=
  pairAtFiber_natural _ _ _ _ (e.fiberArrow_enter _) (e.fiberArrow_enter _)
    (e.fiberArrow_enter c) (e.labeledPair s t w)

@[reassoc] lemma pair (f : Insertion u v) :
    s.pair f ≫ strict (e.forgetPhase v) =
      (strict (e.forgetPhase (u false)) ⊗ₘ strict (e.forgetPhase (u true))) ≫
        t.pair f.forget :=
  pairAtFiber_natural _ _ _ _ (e.forgetPhase_enter _) (e.forgetPhase_enter _)
    (e.forgetPhase_enter v) (e.fiberPair s t (binaryAtVertex f))

end ForgetPhase

end

end OAI.Geometry.Skein.SpatialAlgebra
