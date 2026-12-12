import OAI.CategoryTheory.DG.SegalKernel.DerivedPairings
import OAI.Geometry.ExoticSphere.Western.CornerEquivalence

/-!
Pointwise comparison across a change of base tracks the distinguished classes of the western
kernels.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Western.Compression
open _root_.CategoryTheory hiding Arrow
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.GrassmannH OAI.CategoryTheory.DG.SegalKernel
open Function

variable {V W : Type} {j : V → W}
    {A : AlgebraDiagram V DGCat} {B : AlgebraDiagram W DGCat} {c : AlgebraDiagram.Map j A B}
    {X Y Z : ModuleDiagram A} {X' Y' Z' : ModuleDiagram B}
    {f : ModuleDiagram.Map c X X'} {g : ModuleDiagram.Map c Y Y'}
    {P : SegalKernel X Y} {P' : SegalKernel X' Y'}

def PointwiseBijective (v : V) (t : MapOver f g P P') : Prop :=
  ∀ a b, Bijective (MapOver.mapVertexClass t (p := v) (u := a) (w := b))

private lemma iso_iff {I J : Type} {A : CategoryTheory.BigradedDG.Morita.IndexedCategory I}
    {B : CategoryTheory.BigradedDG.Morita.IndexedCategory J}
    {M N : CategoryTheory.BigradedDG.Morita.Bimodule A B} (f : DerivedHom M N) :
    IsIso f ↔ ∀ i j, Bijective (DerivedHom.mapGrassmannH f (i := i) (j := j)) :=
  ⟨fun _h => DerivedHom.mapGrassmannH_bij f,
    fun h => DerivedHom.isIso_of_fiberH f (fun i j => (GrassmannH.map_bij _).mp (h i j))⟩

private lemma via_eq {I J : Type} {s t : I → J}
    (e : ∀ i, s i = t i) : Bijective t ↔ Bijective s := by
  rw [funext e]

lemma pointwiseBijective_iff (v : V) (t : MapOver f g P P') :
    PointwiseBijective v t ↔ IsIso (evalOver t (.one v)) := by
  rw [iso_iff]
  exact forall_congr' fun a => forall_congr' fun b =>
    via_eq (fun p => grassmann_evalOver t (v := v) (a := a) (b := b) p)

variable {v : V} {Q : SegalKernel Y Z} {Q' : SegalKernel Y' Z'} {h : ModuleDiagram.Map c Z Z'}

private lemma triple {C : Type*} [Category* C] {X Y Z W : C}
    (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W)
    (a : IsIso f) (b : IsIso g) (c : IsIso h) :
    IsIso ((f ≫ g) ≫ h) := by infer_instance

lemma PointwiseBijective.join (hy : Y.Segal) (hy' : Y'.Segal)
    {s : MapOver f g P P'} {t : MapOver g h Q Q'}
    (m : PointwiseBijective v s) (n : PointwiseBijective v t)
    (d : DGCat.MoritaEquivalence (g.atVertex v)) :
    PointwiseBijective v (join hy hy' s t) := by
  rw [pointwiseBijective_iff] at m n ⊢
  refine (isIso_comp_left_iff (compComparison hy P Q (.one v)) _).mp ?_
  rw [evalOver_join]
  have r :
      IsIso (ho (MoritaObj.Restriction.cmp (componentFunctor f (.one v)) (componentFunctor g (.one v)) (componentFunctor h (.one v))
        (bimoduleAt P' ((VertexString.one v).relabel j)) (bimoduleAt Q' ((VertexString.one v).relabel j)))) :=
    (MoritaObj.cmp_weakEq _ _ d _ _).isIso
  refine triple _ _ _ ?_ r ?_
  · exact (MoritaObj.bicategory.mapIso (i := (X.atVertex v)) (j := (Y.atVertex v))
        (k := (Z.atVertex v))
      (asIso (evalOver s (.one v))) (asIso (evalOver t (.one v)))).isIso_hom
  · infer_instance

def Generates (X : DGCat) {I : Type} (x : I → X.Obj) :=
  ∀ a, (CategoryTheory.BigradedDG.Morita.IndexedCategory.ofCategory X).bundled.BuiltFrom
    (Set.range x) a

private lemma sp_iff {S T : DGCat} {I J : Type}
    {x : I → S.Obj} {y : J → T.Obj}
    (h : Generates S x) (k : Generates T y)
    {M N : CategoryTheory.BigradedDG.Morita.Bimodule
        (CategoryTheory.BigradedDG.Morita.IndexedCategory.ofCategory S)
        (CategoryTheory.BigradedDG.Morita.IndexedCategory.ofCategory T)} (d : DerivedHom M N) :
    IsIso d ↔ ∀ i j, Bijective (DerivedHom.mapGrassmannH d (i := x i) (j := y j)) := by
  rw [iso_iff]
  refine ⟨fun e i j => e _ _, fun e i j => ?_⟩
  have w (a b) : Bijective (DerivedHom.mapGrassmannH d (i := a) (j := b)) ↔
      Bijective (d.zigzag.cohomMap (i := a) (j := b)) := by
    rw [show ⇑(d.zigzag.cohomMap (i := a) (j := b)) = ⇑d.fiberH from funext d.zigzag_h]
    exact GrassmannH.map_bij _
  refine (w i j).mpr ((h i).testLeft d.zigzag j ?_)
  rintro _ ⟨u, rfl⟩
  refine (k j).testRight d.zigzag _ ?_
  rintro _ ⟨v, rfl⟩
  exact (w ..).mp (e u v)

variable {I J : Type} {x : I → (X.atVertex v).Obj} {y : J → (Y.atVertex v).Obj}

lemma pointwiseBijective_generates (t : MapOver f g P P')
    (h : Generates (X.atVertex v) x) (k : Generates (Y.atVertex v) y) :
    PointwiseBijective v t ↔ ∀ i j, Bijective (MapOver.mapVertexClass t (p := v) (u := x i)
        (w := y j)) := by
  rw [pointwiseBijective_iff]
  refine (sp_iff h k _).trans ?_
  exact forall_congr' fun i => forall_congr' fun j =>
    (via_eq (fun p => grassmann_evalOver t (v := v) (a := x i) (b := y j) p)).symm

lemma frame_generates {Q : SegalKernel X Y} (t : P ⟶ Q)
    (h : Generates (X.atVertex v) x) (k : Generates (Y.atVertex v) y) :
    IsIso (mapBimodule t (.one v)) ↔
      ∀ i j, Bijective (SegalKernel.mapVertexClass t (p := v) (u := x i) (w := y j)) := by
  refine (sp_iff h k _).trans ?_
  exact forall_congr' fun i => forall_congr' fun j =>
    (via_eq (fun p => grassmann_mapBimodule t (v := v) (a := x i) (b := y j) p)).symm

def PreservesPoint (v : V) (f : ModuleDiagram.Map c X X') (g : ModuleDiagram.Map c Y Y')
    {a b a' b'} (p : VertexClass P v a b) (q : VertexClass P' (j v) a' b') :=
  (f.atVertex v).obj a = a' ∧ (g.atVertex v).obj b = b' ∧
    ∃ t : MapOver f g P P',
      PointwiseBijective v t ∧ HEq (MapOver.mapVertexClass t p) q

lemma PreservesPoint.gather (hy : Y.Segal) (hy' : Y'.Segal)
    {a b c a' b' c'}
    {p : VertexClass P v a b} {q : VertexClass Q v b c}
    {p' : VertexClass P' (j v) a' b'} {q' : VertexClass Q' (j v) b' c'}
    (s : PreservesPoint v f g p p')
    (t : PreservesPoint v g h q q')
    (d : DGCat.MoritaEquivalence (g.atVertex v)) :
    PreservesPoint v f h (pairVertexClasses hy p q) (pairVertexClasses hy' p' q') := by
  obtain ⟨rfl, rfl, m, r, k⟩ := s
  obtain ⟨_, rfl, n, w, l⟩ := t
  rw [← eq_of_heq k, ← eq_of_heq l]
  exact ⟨rfl, rfl, _, r.join hy hy' w d, heq_of_eq (mapVertexClass_join hy hy' m n p q)⟩

lemma PreservesPoint.seed
    (hx : X.Segal) (hx' : X'.Segal) (d : DGCat.QuasiFullyFaithful (f.atVertex v))
    {a a'} (e : (f.atVertex v).obj a = a') :
    PreservesPoint v f f (unitAtVertex hx v a) (unitAtVertex hx' (j v) a') := by
  subst a'
  refine ⟨rfl, rfl, SegalKernel.unitCell hx hx' f, fun a b => ?_, ?_⟩
  · refine (via_eq (fun p => (mapVertexClass_diagonalCell _ _ f p).symm)).mpr ?_
    exact (GrassmannH.arrow_bij _).mpr (d b a)
  · exact heq_of_eq ((mapVertexClass_diagonalCell _ _ f (ident ..)).trans (via_ident ..))

/-! ## Comparing a restricted identity to an identity -/

section

/-- Broad form of a pointed comparison. -/
private def MapsPoint (v : V) {K : AlgebraRep A} {L : AlgebraRep B}
    (l : AlgebraRep.Map c K L)
    (u : ModuleDiagram.Map c X X')
    {M : ModuleRep K X} {N : ModuleRep L X'}
    {a b} (p : M.HElement v a) (q : N.HElement (j v) b) : Prop :=
  (u.atVertex v).obj a = b ∧ ∃ t : ModuleRep.DerivedMap l u M N,
    (∀ a, Bijective (ModuleRep.DerivedMap.mapH t (p := v) (m := a))) ∧
      HEq (ModuleRep.DerivedMap.mapH t p) q

private lemma mapsPoint_move {K : AlgebraRep A} {L : AlgebraRep B}
    {l : AlgebraRep.Map c K L}
    {u : ModuleDiagram.Map c X X'}
    {M : ModuleRep K X} {N : ModuleRep L X'}
    {a b} {p : M.HElement v a} {q : N.HElement (j v) b}
    {c' : AlgebraDiagram.Map j A B} {l' : AlgebraRep.Map c' K L} {u' : ModuleDiagram.Map c' X X'}
    (s : MapsPoint v l u p q) (el : l.Agree l') (eu : u.Agree u') :
    MapsPoint v l' u' p q := by
  induction el, eu using AlgebraRep.Map.Agree.ind
  exact s

private lemma preservesPoint_of
    {a b a' b'} {p : VertexClass P v a b} {q : VertexClass P' (j v) a' b'}
    (s : MapsPoint v c.diagonal (f.tensor g.op) p q) :
    PreservesPoint v f g p q :=
  let ⟨e, t, b, k⟩ := s
  ⟨congrArg Prod.fst e, congrArg Prod.snd e, t, fun _ _ => b _, k⟩

private def IsIdentityPoint (D : DGCat) {x y} (p : GrassmannHomH D y x) :=
  x = y ∧ HEq p (ident D x)

private lemma map_identity_point {D E : DGCat} (u : D ⟶ E)
    {x y} {p : GrassmannHomH D y x} (h : IsIdentityPoint D p) :
    HEq (via u p) (ident E (u.obj x)) := by
  obtain ⟨rfl, e⟩ := h
  rw [eq_of_heq e, via_ident]

variable (r : ModuleDiagram.Hom X Z) (s : ModuleDiagram.Hom Y Z) (t : ModuleDiagram.Map c Z Z')

section

variable {K : AlgebraRep A} {L : AlgebraRep B} {l : AlgebraRep.Map c K L}
  (u : ModuleDiagram.Hom X Z)
  {M : ModuleRep K Z} {N : ModuleRep L Z'}
  (z : ModuleRep.Map l t M N)

private abbrev pullPt {a} (p : M.HElement v ((u.atVertex v).obj a)) :
    (M.res K.cartesian_refl u).HElement v a := p

private lemma res_dot {a} (p : M.HElement v ((u.atVertex v).obj a)) :
    ModuleRep.DerivedMap.mapH ((ModuleRep.resMap K.cartesian_refl u M).comp z).toDerived
      (pullPt u p) = z.toDerived.mapH p := by
  dsimp only [ModuleRep.DerivedMap.mapH, DerivedHom.mapModuleHOver, ModuleRep.DerivedMap.atVertex]
  rw [ModuleRep.Map.derivedMap_app, ModuleRep.Map.derivedMap_app, DerivedHom.mapModuleH_ho,
      DerivedHom.mapModuleH_ho]
  rfl

private lemma res_mapsPoint {a b}
    (p : M.HElement v ((u.atVertex v).obj a)) (q : N.HElement (j v) b)
    (e : (t.atVertex v).obj ((u.atVertex v).obj a) = b)
    (h : HEq (z.toDerived.mapH p) q)
    (d : ∀ a, Bijective (z.toDerived.mapH (p := v) (m := a))) :
    MapsPoint v (K.refl.comp l) (u.comp t) (pullPt u p) q :=
  ⟨e, _, fun a => (via_eq (fun p => (res_dot t u z (a := a) p).symm)).mpr (d _),
    (heq_of_eq (res_dot t u z p)).trans h⟩

end

variable (hz : Z.Segal) (hz' : Z'.Segal)
    (d : DGCat.QuasiFullyFaithful (t.atVertex v))

private abbrev restrictedPoint {a b} (p : VertexClass (identity hz) v ((r.atVertex v).obj a)
      ((s.atVertex v).obj b)) :
    VertexClass ((SegalKernel.restrict r s).obj (identity hz)) v a b :=
  pullPt (M := SegalRep.raw (identity hz)) (a := (a, b)) (r.both s) p

private lemma restrictedPoint_mapsPoint {a b}
    (p : VertexClass (identity hz) v ((r.atVertex v).obj a) ((s.atVertex v).obj b))
    (hp : IsIdentityPoint (Z.atVertex v) (x := (r.atVertex v).obj a) (y := (s.atVertex v).obj b) p)
    (d : DGCat.QuasiFullyFaithful (t.atVertex v)) :
    MapsPoint v (A.diagonal.refl.comp c.diagonal)
      ((r.both s).comp (t.tensor t.op))
      (restrictedPoint r s hz p) (unitAtVertex hz' (j v) ((t.atVertex v).obj
            ((r.atVertex v).obj a))) := by
  refine res_mapsPoint (M := SegalRep.raw (identity hz)) (N := SegalRep.raw (identity hz'))
    (a := (a, b)) (t.tensor t.op) (r.both s) t.diagonal p _ ?_ ?_ ?_
  · exact Prod.ext rfl (congrArg (t.atVertex v).obj hp.1.symm)
  · exact (heq_of_eq (mapVertexClass_diagonalCell (segal_diagonal hz)
          (segal_diagonal hz') t p)).trans (map_identity_point (t.atVertex v) hp)
  · rintro ⟨m, n⟩
    exact (via_eq (fun p => (mapVertexClass_diagonalCell (segal_diagonal hz)
            (segal_diagonal hz') t p).symm)).mpr
      ((GrassmannH.arrow_bij _).mpr (d n m))

open MonoidalCategory

variable {u : ModuleDiagram.Map c X Z'} {w : ModuleDiagram.Map c Y Z'}

private lemma restrictedPoint_preservesPoint {a b}
    (p : VertexClass (identity hz) v ((r.atVertex v).obj a) ((s.atVertex v).obj b))
    (hp : IsIdentityPoint (Z.atVertex v) (x := (r.atVertex v).obj a) (y := (s.atVertex v).obj b) p)
    (d : DGCat.QuasiFullyFaithful (t.atVertex v))
    (h : (r.comp t).Agree u)
    (k : (s.comp t).Agree w) :
    PreservesPoint v u w (restrictedPoint r s hz p)
      (unitAtVertex hz' (j v) ((t.atVertex v).obj ((r.atVertex v).obj a))) := by
  refine preservesPoint_of (mapsPoint_move (restrictedPoint_mapsPoint r s t hz hz' p hp d) ?_ ?_)
  · intro x
    exact Category.id_comp (c.diagonal.total.app x)
  intro x
  exact (r.tensor_comp t s.op t.op x).trans
    (congrArg₂ (fun a b => a ⊗ₘ DGCat.opp.map b) (h x) (k x))

end

/-- Graph star at a specified object. -/
def graphMark (hy : Y.Segal) (r : ModuleDiagram.Hom X Y)
    {a b} (e : (r.atVertex v).obj a = b) :
    VertexClass (segalGraph hy r) v a b :=
  e ▸ graphAtVertex hy r v a

def cographMark (hy : Y.Segal) (r : ModuleDiagram.Hom X Y)
    {a b} (e : (r.atVertex v).obj a = b) :
    VertexClass (segalCograph hy r) v b a :=
  e ▸ cographAtVertex hy r v a

private lemma identity_point (hy : Y.Segal) (v : V) (a) :
    IsIdentityPoint (Y.atVertex v) (x := a) (y := a) (unitAtVertex hy v a) :=
  ⟨rfl, HEq.rfl⟩

lemma preservesPoint_graphMark (hy : Y.Segal) (hz : Z'.Segal)
    (r : ModuleDiagram.Hom X Y)
    (t : ModuleDiagram.Map c Y Z') (u : ModuleDiagram.Map c X Z')
    (h : (r.comp t).Agree u)
    (d : DGCat.QuasiFullyFaithful (t.atVertex v))
    {a b c} (e : (r.atVertex v).obj a = b)
    (e' : (t.atVertex v).obj b = c) :
    PreservesPoint v u t (graphMark hy r e) (unitAtVertex hz (j v) c) := by
  subst b c
  exact restrictedPoint_preservesPoint r Y.refl t hy hz
    (a := a) (b := (r.atVertex v).obj a)
    (unitAtVertex hy v _) (identity_point ..) d h (fun x => Category.id_comp _)

lemma preservesPoint_cographMark (hy : Y.Segal) (hz : Z'.Segal)
    (r : ModuleDiagram.Hom X Y)
    (t : ModuleDiagram.Map c Y Z') (u : ModuleDiagram.Map c X Z')
    (h : (r.comp t).Agree u)
    (d : DGCat.QuasiFullyFaithful (t.atVertex v))
    {a b c} (e : (r.atVertex v).obj a = b)
    (e' : (t.atVertex v).obj b = c) :
    PreservesPoint v t u (cographMark hy r e) (unitAtVertex hz (j v) c) := by
  subst b c
  exact restrictedPoint_preservesPoint Y.refl r t hy hz
    (a := (r.atVertex v).obj a) (b := a)
    (unitAtVertex hy v _) (identity_point ..) d (fun x => Category.id_comp _) h

open OAI.CategoryTheory.BigradedDG.Morita.Pointed

abbrev markedFiber (X : ModuleDiagram A) (v : V) (a) :=
  atObject (CategoryTheory.BigradedDG.Morita.IndexedCategory.ofCategory (X.atVertex v)) a

def RepresentsImage {a b} (p : VertexClass P v a b)
    (m : KernelClass (markedFiber X v a) (markedFiber Y v b)) :=
  RepresentsClass (bimoduleAt P (.one v)) (SegalKernel.image p) m

lemma RepresentsImage.degree_zero {a b} {p : VertexClass P v a b} {m} (h : RepresentsImage p m) :
    IsPure 0 p := without_expected_type RepresentsClass.degree_zero h

lemma RepresentsImage.gather (hy : Y.Segal) {a b c}
    {p : VertexClass P v a b} {q : VertexClass Q v b c}
    {m n} (h : RepresentsImage p m) (k : RepresentsImage q n) :
    RepresentsImage (pairVertexClasses hy p q) (m ≫ᶜ n) :=
  RepresentsClass.via (RepresentsClass.comp h k) (asIso (compComparison hy P Q (.one v)))
    (grassmann_compComparison hy p q)

abbrev fiberMap (f : ModuleDiagram.Map c X X') {a a'}
    (e : (f.atVertex v).obj a = a') :=
  PointedFunctor.strict (markedFiber X v a) (markedFiber X' (j v) a') (f.atVertex v) e

lemma representsImage_graphMark (hy : Y.Segal) (r : ModuleDiagram.Hom X Y)
    {a b} (e : (r.atVertex v).obj a = b) :
    RepresentsImage (graphMark hy r e) (fiberMap r e).kernel := by
  subst b
  exact RepresentsClass.via_inv (WeakEq.iso (graphFiberIso hy r (.one v)).hom).isoHo
    (graphFiberIso_mark hy r a)
    (RepresentsClass.graph (CategoryTheory.BigradedDG.Morita.toQuasiFunctor (componentFunctor r (.one v))) a)

private lemma represents_cograph {X Y : DGCat} (f : X ⟶ Y) (a : X.Obj) :
    RepresentsClass ((CategoryTheory.BigradedDG.Morita.IndexedCategory.ofCategory Y).diagonal.resR
        (MoritaObj.Restriction.funOf f))
      (i := f.obj a) (j := a)
      (ident Y (f.obj a))
      ((CategoryTheory.BigradedDG.Morita.toQuasiFunctor (MoritaObj.Restriction.funOf f)).pointed
          a).rightAdjoint := by
  rw [PointedFunctor.rightAdjoint_strict]
  exact ⟨_, (CategoryTheory.BigradedDG.Morita.IndexedCategory.ofCategory Y).one_degree (f.obj a),
      rfl, rfl⟩

lemma representsImage_cographMark (hy : Y.Segal) (r : ModuleDiagram.Hom X Y)
    {a b} (e : (r.atVertex v).obj a = b) :
    RepresentsImage (cographMark hy r e) (fiberMap r e).rightAdjoint := by
  subst b
  exact RepresentsClass.via_inv (WeakEq.iso (cographFiberIso hy r (.one v)).hom).isoHo
    (cographFiberIso_mark hy r a)
    (represents_cograph (r.atVertex v) a)

/-- On the marked ribbon cell, mark transfer. -/
lemma comparison_point (hx : X.Segal) (hy : Y.Segal) (hz : Z.Segal)
    (r : ModuleDiagram.Hom X Y) (s : ModuleDiagram.Hom X Z)
    {a b c} (e : (r.atVertex v).obj a = b) (l : (s.atVertex v).obj a = c) :
    HEq (MapOver.mapVertexClass (graphCompositeCell hx hy hz r s) (unitAtVertex hx v a))
      (pairVertexClasses hx (cographMark hy r e) (graphMark hz s l)) := by
  subst b c
  exact heq_of_eq (mapVertexClass_graphCompositeCell hx hy hz r s v a)

end Western.Compression

end

end OAI.Geometry.ExoticSphere
