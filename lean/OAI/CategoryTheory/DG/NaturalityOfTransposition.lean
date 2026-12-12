import OAI.CategoryTheory.DG.TranspositionEquivalence

/-!
Compatible changes of module cocones induce the corresponding comparisons under transposition.
-/

/-! ## Translation -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open VertexString
open _root_.CategoryTheory hiding Arrow
open Category MonoidalCategory

open DGModule hiding assoc
open CellFamily

variable {V W : Type} {j : V → W}
  {B : AlgebraDiagram V DG.DGCat} {B' : AlgebraDiagram W DG.DGCat}
  {K : AlgebraRep B} {K' : AlgebraRep B'}
  {F : ModuleDiagram B} {F' : ModuleDiagram B'} {Z Z' : DG.DGCat}
  {z : Z ⟶ Z'}
  {e : V → ℤ} {e' : W → ℤ}

namespace ModuleCocone.Change

variable {C : ModuleCocone K F Z} {C' : ModuleCocone K' F' Z'}
  {b : AlgebraDiagram.Map j B B'}
  {c : AlgebraRep.Map b K K'} {f : ModuleDiagram.Map b F F'}
  (d : ModuleCocone.Change c f z C C') (g : ∀ p, e p = e' (j p))

def cellFamily :
    CellFamily (fun v => (derivedRestrict (f.atVertex v)).functor)
      (fun v => (C.shiftedRestriction e v).obj)
      (fun v => (C'.shiftedRestriction e' (j v)).obj) where
  Cell x y := x ⟶ (derivedRestrict z).functor.obj y
  pre k i := k ≫ i
  post i l := i ≫ derivedRestrict z l
  read i v := d.restrictionMap g i v

variable (h : C.LiftsToSegalRep) (h' : C'.LiftsToSegalRep)

private theorem reflects {A : Type*} [Category* A]
    {x y x' y' : A} (e : x ≅ x') (f : y ≅ y')
    {s : x ⟶ y} (t : x' ⟶ y') (ht : IsIso t)
    (w : s ≫ f.hom = e.hom ≫ t) :
    IsIso s :=
  have : IsIso (s ≫ f.hom) := by rw [w]; infer_instance
  IsIso.of_isIso_comp_right s f.hom

private theorem inverse {A : Type*} [Category* A]
    {x y x' y' : A} (e : x ≅ x') (f : y ≅ y')
    (s : x ⟶ y) (t : x' ⟶ y')
    (w : s ≫ f.hom = e.hom ≫ t) :
    t ≫ f.inv = e.inv ≫ s := by
  rw [← cancel_epi e.hom, ← _root_.CategoryTheory.Category.assoc, ← w, Iso.hom_inv_id_assoc,
    _root_.CategoryTheory.Category.assoc, Iso.hom_inv_id, comp_id]

theorem vertexIso_twistedLift (y : Ho (DGModule Z')) :
    ((d.twistedLiftNaturalMap g h h').cell y).VertexIso := by
  intro v
  exact Change.reflects ((h.twistedLiftShow e v).app _)
    ((derivedRestrict (f.atVertex v)).functor.mapIso ((h'.twistedLiftShow e' (j v)).app y))
    _ (d.restrictionMap_iso g (𝟙 (Ho.of (restrict z y.obj))) v)
    (d.twistedLiftNaturalMap_square g h h' y.obj v)

def twistedMap {x : Ho (DGModule Z)} {y : Ho (DGModule Z')}
    (i : x ⟶ (derivedRestrict z).functor.obj y) :
    SegalRep.DerivedMap (c.twist g) f ((h.twistedLift e).obj x) ((h'.twistedLift e').obj y) :=
  ((d.twistedLiftNaturalMap g h h').cell y).before ((h.twistedLift e).map i).hom

theorem twistedMap_square {x : Ho (DGModule Z)} {y : Ho (DGModule Z')}
    (i : x ⟶ (derivedRestrict z).functor.obj y) (v : V) :
    (d.twistedMap g h h' i).atVertex v ≫
      derivedRestrict (f.atVertex v) ((h'.twistedLiftShow e' (j v)).hom.app y) =
    (h.twistedLiftShow e v).hom.app x ≫ d.restrictionMap g i v := by
  have l : d.restrictionMap g i v = (C.shiftedRestriction e v).map i ≫
      d.restrictionMap g (𝟙 (Ho.of (restrict z y.obj))) v :=
    (congrArg (fun t => d.restrictionMap g t v) (comp_id i).symm).trans (d.restrictionMap_pre g i _ v)
  have sq := d.twistedLiftNaturalMap_square g h h' y.obj v
  unfold twistedMap
  erw [SegalRep.derivedMap_atVertex_before, _root_.CategoryTheory.Category.assoc, sq, l,
      ← _root_.CategoryTheory.Category.assoc, ← _root_.CategoryTheory.Category.assoc]
  exact congrArg (· ≫ _) ((h.twistedLiftShow e v).hom.naturality i)

theorem twistedMap_pre {x x' : Ho (DGModule Z)} {y : Ho (DGModule Z')}
    (k : x ⟶ x') (i : x' ⟶ (derivedRestrict z).functor.obj y) :
    d.twistedMap g h h' (k ≫ i) = (d.twistedMap g h h' i).before ((h.twistedLift e).map k).hom := by
  unfold twistedMap
  rw [Functor.map_comp, ← ModuleRep.DerivedMap.before_comp]
  rfl

theorem twistedMap_post {x : Ho (DGModule Z)} {y y' : Ho (DGModule Z')}
    (i : x ⟶ (derivedRestrict z).functor.obj y) (k : y ⟶ y') :
    d.twistedMap g h h' (i ≫ derivedRestrict z k) = (d.twistedMap g h h' i).after
      ((h'.twistedLift e').map k).hom := by
  unfold twistedMap
  rw [Functor.map_comp, ModuleRep.DerivedMap.exchange, SegalRep.NaturalMap.natural,
    ← ModuleRep.DerivedMap.before_comp]
  rfl

theorem bijective_twistedMap (H : SegalRep.HasFreeModules (K.twist e) F)
    (r : C.IsDerivedEquivalence) (x : Ho (DGModule Z)) (y : Ho (DGModule Z')) :
    Function.Bijective
      (fun i : x ⟶ (derivedRestrict z).functor.obj y => d.twistedMap g h h' i) := by
  have : (h.twistedLift e).IsEquivalence := (r.twistedLift_equivalence e).equivalence
  exact (SegalRep.DerivedMap.represents (d.vertexIso_twistedLift g h h' y) H _).comp
    ⟨(h.twistedLift e).map_injective, (h.twistedLift e).map_surjective⟩

theorem swap (H : SegalRep.HasFreeModules (K.twist e) F) (r : C.IsDerivedEquivalence) :
    Equivalent (SegalRep.cellFamily (c.twist g) f (h.twistedLift e) (h'.twistedLift e'))
      (d.cellFamily g)
      (fun v => (h.twistedLiftShow e v).app)
      (fun v => (h'.twistedLiftShow e' (j v)).app) := by
  suffices s : Equivalent (d.cellFamily g)
      (SegalRep.cellFamily (c.twist g) f (h.twistedLift e) (h'.twistedLift e'))
      (fun v x => ((h.twistedLiftShow e v).app x).symm)
      (fun v y => ((h'.twistedLiftShow e' (j v)).app y).symm) from s.symm
  exact ⟨{
    cells := Equiv.ofBijective _ (d.bijective_twistedMap g h h' H r _ _)
    pre _ _ := d.twistedMap_pre g h h' _ _
    post _ _ := d.twistedMap_post g h h' _ _
    square {x y} i v :=
      inverse ((h.twistedLiftShow e v).app x)
        ((derivedRestrict (f.atVertex v)).functor.mapIso ((h'.twistedLiftShow e' (j v)).app y))
        _ _ (d.twistedMap_square g h h' i v)
  }⟩

end ModuleCocone.Change

namespace Transposition

variable {A : AlgebraDiagram V DG.DGCat} {A' : AlgebraDiagram W DG.DGCat}
  {X Y : ModuleDiagram A} {X' Y' : ModuleDiagram A'}
  {a : AlgebraDiagram.Map j A A'}
  {x : ModuleDiagram.Map a X X'} {y : ModuleDiagram.Map a Y Y'}
  {S : Transposition K F Z e X Y} {S' : Transposition K' F' Z' e' X' Y'}

namespace Change

variable (d : Change z x y S S')

theorem factorization_swap (h : S.Hypotheses)
    {theta : Ho (DGModule Z) ⥤ SegalKernel Y X}
    {theta' : Ho (DGModule Z') ⥤ SegalKernel Y' X'}
    (r : S.Factorization theta) (r' : S'.Factorization theta') :
    Equivalent (SegalRep.baseChangeFamily a.diagonal d.split theta theta')
      (d.cocone.cellFamily d.preservesShift)
      (fun v => (r.evalIso v).app)
      (fun v => (r'.evalIso (j v)).app) := by
  have hs := h.repSegal.twist e
  have g := d.cocone.swap d.preservesShift r.valid r'.valid
    (SegalRep.hasFreeModules hs h.moduleSegal) h.equivalence
  obtain ⟨c, w, u⟩ := d.matched
  have l := SegalRep.swap_liftsZigzag hs h.moduleSegal u d.moduleMap r.liftsZigzag r'.liftsZigzag
  have m := SegalRep.swap_baseChangeFamily S.diagonalComparison.restrictionMap_quasi h.split
    (SegalRep.hasFreeModules (hs.along S.diagonalComparison.path) h.moduleSegal) r.finish r'.finish w.symm d.split
  exact m.trans (l.symm.trans g)

theorem swap (t : S.EquivalenceData) (t' : S'.EquivalenceData) :
    Equivalent (SegalRep.baseChangeFamily a.diagonal d.split t.theta t'.theta)
      (d.cocone.cellFamily d.preservesShift)
      (fun v => (t.evalIso v).app)
      (fun v => (t'.evalIso (j v)).app) := by
  obtain ⟨r, e⟩ := t.realizes
  obtain ⟨r', e'⟩ := t'.realizes
  rw [e, e']
  exact d.factorization_swap t.hypotheses r r'

theorem nonempty_changeEquiv (t : S.EquivalenceData) (t' : S'.EquivalenceData) :
    Nonempty (ChangeEquiv d t t') := by
  obtain ⟨b⟩ := (d.swap t t').symm
  exact ⟨{
    cells {D E} := b.cells (x := .of D) (y := .of E)
    pre {D D' E} k i := b.pre (z := .of E) k i
    post {D E E'} i k := b.post (x := .of D) i k
    beta {D E} i v := b.square_rev (x := .of D) (y := .of E) i v
  }⟩

end Change
end Transposition

instance instHasTransposition : HasTransposition where
  equivalence := Transposition.Hypotheses.nonempty_equivalenceData
  changeEquiv := Transposition.Change.nonempty_changeEquiv

end

end OAI.CategoryTheory.DG
