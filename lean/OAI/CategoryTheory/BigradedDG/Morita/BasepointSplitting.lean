import OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClasses
import OAI.CategoryTheory.BigradedDG.Morita.KernelRefinement
import OAI.CategoryTheory.BigradedDG.OrthogonalBlocks
import OAI.CategoryTheory.DG.MarkedComparison

/-!
Evaluation of a pointed kernel on endomorphisms of the basepoint. The orthogonal decomposition of
the counit gives a splitting in the perfect hull.
-/

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex BigradedDG Function

namespace Pointed
variable {X Y Z : PointedCategory}

section Named
open DG _root_.CategoryTheory

abbrev PointedCategory.marked (X : PointedCategory) := X.A.indexed

abbrev PointedCategory.dgc (X : PointedCategory) := X.category.dgCategory

namespace PointedFunctor

def marked (X Y : PointedCategory) (f : X.marked ⟶ Y.marked) (h : f.obj X.basepoint = Y.basepoint) :
    PointedFunctor X Y :=
  of X Y f.rep h

lemma marked_congr {f g : X.marked ⟶ Y.marked}
    {h : f.obj X.basepoint = Y.basepoint} {k : g.obj X.basepoint = Y.basepoint} (e : f = g) :
    marked X Y f h = marked X Y g k := by
  cases e; rfl

lemma marked_arrow {a : X → Y} (F : QuasiFunctor X.A Y.A a) (h : a X.basepoint = Y.basepoint) :
    marked X Y F.markedMap h = of X Y F h :=
  of_eq (MarkedDG.marked_eq.mp (MarkedDG.rep_marked F.markedMap)).some _

lemma marked_id (X : PointedCategory) :
    marked X X (𝟙 _) rfl = unit X :=
  marked_arrow X.A.identity rfl

lemma marked_comp (f : X.marked ⟶ Y.marked) (g : Y.marked ⟶ Z.marked)
    (h : f.obj X.basepoint = Y.basepoint) (k : g.obj Y.basepoint = Z.basepoint) :
    marked X Z (f ≫ g) ((congrArg g.obj h).trans k) =
      marked X Y f h ≫ᵥ marked Y Z g k :=
  (marked_congr (show f ≫ g = (f.rep.compose g.rep).markedMap by
      rw [MarkedDG.marked_comp, MarkedDG.rep_marked, MarkedDG.rep_marked])).trans
    ((marked_arrow _ _).trans (of_then f.rep g.rep h k))

lemma represents_marked (f : X.marked ⟶ Y.marked) (h : f.obj X.basepoint = Y.basepoint) (x : X) :
    (marked X Y f h).Represents x (f.obj x) :=
  represents_of f.rep h x

lemma fullyFaithful_marked (f : X.marked ⟶ Y.marked) (h : f.obj X.basepoint = Y.basepoint) :
    (marked X Y f h).FullyFaithful ↔ MarkedDG.QuasiFullyFaithful f := by
  induction f using MarkedDG.induction with | named a F =>
  rw [marked_arrow, fullyFaithful_of]
  rfl

section cast

variable {I J : Type} {A : IndexedCategory I} {B : IndexedCategory J}

def castR {P : Morita.Bimodule A B} {i j k} (e : j = k) (t : P.cohomology i j) : P.cohomology i k :=
  e ▸ t

abbrev pointedGraph (X Y : PointedCategory) {a} (F : QuasiFunctor X.A Y.A a)
    (h : a X.basepoint = Y.basepoint) :
    PointedBimodule X.A Y.A X.basepoint Y.basepoint :=
  ⟨F.bimodule, castR h (F.mark X.basepoint), by induction h using inductionOnBasepoint; exact F.degree_mark _⟩

lemma kernel_of {a : X → Y} (F : QuasiFunctor X.A Y.A a) (h : a X.basepoint = Y.basepoint) :
    (of X Y F h).kernel = (pointedGraph X Y F h).kernelClass := by
  induction h using inductionOnBasepoint
  rfl

private lemma castR_via
    {P Q : Morita.Bimodule A B} (d : DerivedEquivalence P Q) {i j j' k} {t : P.cohomology i j}
      {s : Q.cohomology i j'}
    {p : CohomologyIso B j j'} (ep : ArrowUnit.ofIso p = 1)
    (w : d.cohomMap t = s ◁ p.val) (h : j = k) (h' : j' = k) :
    d.cohomMap (castR h t) = castR h' s := by
  subst j j'
  have e : p = CohomologyIso.refl _ _ :=
    ArrowUnit.ofIso_inj (ep.trans (ArrowUnit.ofIso_refl _).symm)
  subst p
  exact w.trans (rightAction_one s)

end cast

lemma marked_via {f g : X.marked ⟶ Y.marked} {t : X → ArrowUnit Y.A}
    {h : f.obj X.basepoint = Y.basepoint} {k : g.obj X.basepoint = Y.basepoint}
    (p : MarkedDG.Comparison f g t) (m : t X.basepoint = 1) :
    marked X Y f h = marked X Y g k := by
  obtain ⟨q, e, ⟨r⟩⟩ := p
  apply ext
  rw [marked, marked, kernel_of, kernel_of]
  exact KernelClass.eq_of ⟨r.eqv, castR_via _ ((e X.basepoint).trans m) (r.app X.basepoint) h k⟩

def strict (X Y : PointedCategory) (f : X.dgc ⟶ Y.dgc) (h : f.obj X.basepoint = Y.basepoint) :
    PointedFunctor X Y :=
  of X Y (toQuasiFunctor f) h

lemma marked_strict (f : X.dgc ⟶ Y.dgc) (h : f.obj X.basepoint = Y.basepoint) :
    marked X Y (MarkedDG.strict f) h = strict X Y f h :=
  marked_arrow ..

lemma represents_strict (f : X.dgc ⟶ Y.dgc) (h : f.obj X.basepoint = Y.basepoint) (x : X) :
    (strict X Y f h).Represents x (f.obj x) :=
  represents_of ..

lemma strict_congr {f g : X.dgc ⟶ Y.dgc}
    {h : f.obj X.basepoint = Y.basepoint} {k : g.obj X.basepoint = Y.basepoint} (e : f = g) :
    strict X Y f h = strict X Y g k := by
  cases e; rfl

lemma strict_id (X : PointedCategory) :
    strict X X (𝟙 _) rfl = unit X := rfl

lemma strict_comp (f : X.dgc ⟶ Y.dgc) (g : Y.dgc ⟶ Z.dgc)
    (h : f.obj X.basepoint = Y.basepoint) (k : g.obj Y.basepoint = Z.basepoint) :
    strict X Z (f ≫ g) ((congrArg g.obj h).trans k) =
      strict X Y f h ≫ᵥ strict Y Z g k := by
  rw [← marked_strict, ← marked_strict, ← marked_strict]
  exact (marked_congr (MarkedDG.strict_comp f g)).trans
    (marked_comp (MarkedDG.strict f) (MarkedDG.strict g) h k)

end PointedFunctor

def PointedCategory.basepointFunctor (X : PointedCategory) : PointedFunctor atObjectUnit X :=
  (X.A.unit X.basepoint).pointed ()

lemma PointedFunctor.eq_basepointFunctor (v : PointedFunctor atObjectUnit X) :
    v = X.basepointFunctor := by
  induction v using PointedFunctor.ind with | ofPointedQuasiFunctor T a F =>
  exact pointedFunctor_eq (MarkedDG.marked_eq.mp (MarkedDG.unit_marked F).symm).some ()

lemma PointedFunctor.basepointFunctor_compose (v : PointedFunctor X Y) :
    X.basepointFunctor ≫ᵥ v = Y.basepointFunctor :=
  eq_basepointFunctor _

abbrev PointedCategory.basepointEvaluation (X : PointedCategory) : KernelClass X atObjectUnit :=
  X.basepointFunctor.rightAdjoint

lemma PointedFunctor.rightAdjoint_basepointEvaluation (v : PointedFunctor X Y) :
    v.rightAdjoint ≫ᶜ X.basepointEvaluation = Y.basepointEvaluation := by
  rw [PointedCategory.basepointEvaluation, ← rightAdjoint_compose, basepointFunctor_compose]

end Named

variable {I J K : Type} {A : IndexedCategory I} {B : IndexedCategory J} {C : IndexedCategory K}

namespace PointedFunctor
open DG

lemma kernel_restrict (f : DGFunctor A B) (i : I) {k} (P : PointedBimodule B C (f.obj i) k) :
    ((toQuasiFunctor f).pointed i).kernel ≫ᶜ P.kernelClass =
      (PointedBimodule.mk (P.bimodule.resL f) P.point P.point_degree :
          PointedBimodule A C i k).kernelClass := by
  rw [kernel_pointedFunctor, ← KernelClass.comp_eq]
  symm
  exact KernelClass.eq_of ⟨P.bimodule.asRestriction f, P.bimodule.asRestriction_h f
      (i := i) P.point⟩

lemma rightAdjoint_strict (f : DGFunctor A B) (i : I) :
    ((toQuasiFunctor f).pointed i).rightAdjoint =
      (PointedBimodule.mk (B.diagonal.resR f) (B.diagonalUnit (f.obj i)) (B.one_degree _) :
        PointedBimodule B A (f.obj i) i).kernelClass := by
  rw [rightAdjoint_pointedFunctor (MarkedDG.strictRight f)]
  exact KernelClass.eq_of ⟨.refl _, (Zigzag.refl_cohomMap _).trans
      (MarkedDG.strictRight_generator f i)⟩

lemma rightAdjoint_restrict (f : DGFunctor A B) (i : I) {k} (P : PointedBimodule C B k (f.obj i)) :
    P.kernelClass ≫ᶜ ((toQuasiFunctor f).pointed i).rightAdjoint =
      (PointedBimodule.mk (P.bimodule.resR f) P.point P.point_degree :
          PointedBimodule C A k i).kernelClass := by
  let r := MarkedDG.strictRight f
  let d := (MarkedDG.restrictionCounit P.bimodule f).barMap.toZigzag
  have h {k i} (x : P.bimodule.cohomology k (f.obj i)) : d.cohomMap (x ⋈ r.generator i) = x :=
    (BimoduleMap.toZigzag_h _ _).trans (MarkedDG.restrictionCounit_generator _ _ x)
  have b (k i) : Bijective (d.cohomMap (i := k) (j := i)) := by
    apply (Bijective.of_comp_iff _ (r.enter_bij P.bimodule k i)).mp
    rw [Function.comp_def, funext h]
    exact bijective_id
  rw [rightAdjoint_pointedFunctor r]
  exact (KernelClass.comp_mk P.point_degree (r.generator_gr i)).symm.trans
    (KernelClass.eq_of_DerivedHom_raw (P.point_degree.barPairing_zero (r.generator_gr i)) _ d b (h P.point))

end PointedFunctor

lemma PointedCategory.basepointEvaluation_eq (X : PointedCategory) :
    X.basepointEvaluation =
      (PointedBimodule.mk (X.A.diagonal.resR (X.A.scalar X.basepoint))
          (X.A.diagonalUnit X.basepoint) (X.A.one_degree X.basepoint) :
        PointedBimodule X.A scalarAlgebra X.basepoint ()).kernelClass :=
  PointedFunctor.rightAdjoint_strict (X.A.scalar X.basepoint) ()

end Pointed

namespace AlgebraMorphismClass
open Pointed

variable {A B C : Morita.DGAlgebra}

def asPointedFunctor (f : AlgebraMorphismClass A B) : PointedFunctor (alg A) (alg B) :=
  f.representative.pointed ()

lemma asPointedFunctor_ofMorphism (F : AlgebraMorphism A B) :
    F.algebraClass.asPointedFunctor = F.pointed () :=
  PointedFunctor.pointedFunctor_eq (ofMorphism_eq.mp F.algebraClass.ofMorphism_representative).some
    ()

lemma asPointedFunctor_bijective : Bijective (asPointedFunctor (A := A) (B := B)) := by
  constructor
  · intro f g e
    obtain ⟨p⟩ := KernelClass.eq_iff.mp (show
      (f.representative.pointedAt ()).kernelClass = (g.representative.pointedAt ()).kernelClass from congrArg PointedFunctor.kernel e)
    exact f.ofMorphism_representative.symm.trans
      ((ofMorphism_eq.mpr ⟨p.map, fun | () => p.map_point⟩).trans g.ofMorphism_representative)
  · intro v
    obtain ⟨F,h⟩ := v.present _root_.id rfl (fun | () => v.represents_basepoint)
    exact ⟨F.algebraClass, (asPointedFunctor_ofMorphism F).trans h⟩

lemma asPointedFunctor_id (A : Morita.DGAlgebra) :
    (id A).asPointedFunctor = PointedFunctor.unit (alg A) := asPointedFunctor_ofMorphism _

lemma asPointedFunctor_comp (f : AlgebraMorphismClass A B) (g : AlgebraMorphismClass B C) :
    (f ≫ₜ g).asPointedFunctor = f.asPointedFunctor ≫ᵥ g.asPointedFunctor := by
  induction f using ind with | ofAlgebraClass F =>
  induction g using ind with | ofAlgebraClass G =>
  rw [← ofMorphism_comp, asPointedFunctor_ofMorphism, asPointedFunctor_ofMorphism,
      asPointedFunctor_ofMorphism]
  exact PointedFunctor.then_pointedFunctor F G ()

end AlgebraMorphismClass

namespace Pointed
open scoped AlgebraMorphismClass

variable {I J K : Type} {A : IndexedCategory I} {B : IndexedCategory J} {f : I → J}

lemma fullyFaithful_incl (B : IndexedCategory J) (f : I → J) :
    (B.inclusion f).FullyFaithful := by
  intro i j
  rw [funext (B.inclusion_apply f)]
  exact bijective_id

namespace PointedCategory

abbrev basepointEnd (X : PointedCategory) := X.A.endAlgebra X.basepoint

def basepointInclusion (X : PointedCategory) : PointedFunctor (alg X.basepointEnd) X :=
  (X.A.inclusion (fun _ : Unit => X.basepoint)).pointed ()

lemma fullyFaithful_basepointInclusion (X : PointedCategory) : X.basepointInclusion.FullyFaithful :=
  (PointedFunctor.fullyFaithful_pointedFunctor ..).mpr (fullyFaithful_incl _ _)

end PointedCategory

namespace PointedFunctor

variable {X Y Z : PointedCategory}

private lemma square (F : QuasiFunctor A B f) (i) :
    (F.endAt i).algebraClass.asPointedFunctor ≫ᵥ (atObject B (f i)).basepointInclusion =
      (atObject A i).basepointInclusion ≫ᵥ F.pointed i := by
  rw [AlgebraMorphismClass.asPointedFunctor_ofMorphism]
  exact pointedFunctor_eq (F.partPath (fun _ : Unit => i)) ()

private lemma exists_onBasepointEnd (v : PointedFunctor X Y) :
    ∃ t : AlgebraMorphismClass X.basepointEnd Y.basepointEnd,
      t.asPointedFunctor ≫ᵥ Y.basepointInclusion = X.basepointInclusion ≫ᵥ v := by
  induction v using PointedFunctor.ind with | ofPointedQuasiFunctor T a F =>
  exact ⟨_, PointedFunctor.square F X.basepoint⟩

def onBasepointEnd (v : PointedFunctor X Y) : AlgebraMorphismClass X.basepointEnd Y.basepointEnd :=
  v.exists_onBasepointEnd.choose

lemma onBasepointEnd_basepointInclusion (v : PointedFunctor X Y) :
    v.onBasepointEnd.asPointedFunctor ≫ᵥ Y.basepointInclusion = X.basepointInclusion ≫ᵥ v :=
  v.exists_onBasepointEnd.choose_spec

lemma onBasepointEnd_eq {v : PointedFunctor X Y}
    {t : AlgebraMorphismClass X.basepointEnd Y.basepointEnd}
    (e : t.asPointedFunctor ≫ᵥ Y.basepointInclusion = X.basepointInclusion ≫ᵥ v) :
    v.onBasepointEnd = t :=
  AlgebraMorphismClass.asPointedFunctor_bijective.injective
    (Y.fullyFaithful_basepointInclusion.cancel (v.onBasepointEnd_basepointInclusion.trans e.symm))

lemma onBasepointEnd_pointedFunctor (F : QuasiFunctor A B f) (i) :
    (F.pointed i).onBasepointEnd = (F.endAt i).algebraClass :=
  onBasepointEnd_eq (PointedFunctor.square F i)

lemma onBasepointEnd_of {a : X → Y} (F : QuasiFunctor X.A Y.A a) (h : a X.basepoint = Y.basepoint) :
    (of X Y F h).onBasepointEnd =
      (F.sub (fun _ : Unit => X.basepoint) (fun _ => Y.basepoint) id
          (fun _ => h)).algebraClass := by
  induction h using inductionOnBasepoint
  exact onBasepointEnd_pointedFunctor ..

lemma onBasepointEnd_compose (v : PointedFunctor X Y) (w : PointedFunctor Y Z) :
    (v ≫ᵥ w).onBasepointEnd = v.onBasepointEnd ≫ₜ w.onBasepointEnd := by
  apply onBasepointEnd_eq
  rw [AlgebraMorphismClass.asPointedFunctor_comp, PointedFunctor.assoc,
      onBasepointEnd_basepointInclusion, ← PointedFunctor.assoc, onBasepointEnd_basepointInclusion,
      PointedFunctor.assoc]

lemma onBasepointEnd_unit (X : PointedCategory) :
    (unit X).onBasepointEnd = AlgebraMorphismClass.id X.basepointEnd := by
  apply onBasepointEnd_eq
  rw [AlgebraMorphismClass.asPointedFunctor_id, unit_compose, compose_unit]

lemma onBasepointEnd_asPointedFunctor {A B : Morita.DGAlgebra} (t : AlgebraMorphismClass A B) :
    t.asPointedFunctor.onBasepointEnd = t := by
  apply onBasepointEnd_eq
  exact (compose_unit t.asPointedFunctor).trans (unit_compose t.asPointedFunctor).symm

lemma onBasepointEnd_basepointInclusion_val (X : PointedCategory) :
    X.basepointInclusion.onBasepointEnd = AlgebraMorphismClass.id X.basepointEnd := by
  apply onBasepointEnd_eq
  exact congrArg (· ≫ᵥ X.basepointInclusion) (AlgebraMorphismClass.asPointedFunctor_id
      X.basepointEnd)

lemma onBasepointEnd_basepointInclusion_from_alg {A : Morita.DGAlgebra}
    (v : PointedFunctor (alg A) Y) :
    v.onBasepointEnd.asPointedFunctor ≫ᵥ Y.basepointInclusion = v := by
  exact v.onBasepointEnd_basepointInclusion.trans (unit_compose v)

lemma onBasepointEnd_injective_from_alg {A : Morita.DGAlgebra} :
    Injective (onBasepointEnd (X := alg A) (Y := Y)) := by
  intro v w e
  rw [← v.onBasepointEnd_basepointInclusion_from_alg,
      ← w.onBasepointEnd_basepointInclusion_from_alg, e]

end PointedFunctor

end Pointed

end

end OAI.CategoryTheory.BigradedDG.Morita

/-! ## Orthogonal block projection as a unit at kernel level -/

namespace OAI.CategoryTheory.BigradedDG.Morita.Pointed

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex BigradedDG Function
open BundledCategory.GeneratesWithOrthogonal

variable {X Y : PointedCategory}

namespace BasepointSplittings

variable {I : Type} {A : IndexedCategory I}

lemma detect (b : X.category.GeneratesWithOrthogonal X.basepoint) {P Q : Morita.Bimodule A X.A}
    (g : BimoduleMap P Q)
    (ge : ∀ i, Bijective (g.mapCohomology (i := i) (j := X.basepoint)))
    (gv : ∀ i v, Orthogonal X.basepoint v → Bijective (g.mapCohomology (i := i) (j := v))) :
    g.QuasiIso := by
  refine g.quasiIso_of_bij fun i v => (g.cone_acyclic _ _).mp ?_
  exact b (g.cone.resL (A.scalar i))
    ((g.cone_acyclic _ _).mpr (ge i))
    (fun w h => (g.cone_acyclic _ _).mpr (gv i w h)) v

variable (X)

def counitOrthogonal (P : Morita.Bimodule A X.A) :=
  P.returnMap (X.A.inclusionFunctor (orthogonalInclusion X.basepoint))

lemma counitOrthogonal_inc (P : Morita.Bimodule A X.A) (i) :
    Bijective ((counitOrthogonal X P).coneInclusion.mapCohomology (i := i) (j := X.basepoint)) :=
  Cone.bij_inc ((counitOrthogonal X P).app i X.basepoint)
    (Bimodule.comp_zero_col _ (X.A.inclusion (orthogonalInclusion X.basepoint)).bimodule i
        X.basepoint (fun j => j.property.2))

lemma counitOrthogonal_orth (P : Morita.Bimodule A X.A) (i v) (h : Orthogonal X.basepoint v) :
    Subsingleton ((counitOrthogonal X P).cone.cohomology i v) := by
  exact ((counitOrthogonal X P).cone_acyclic i v).mpr <|
    (quasi_iff_total _).mp (P.returnMap_quasi _ (fullyFaithful_incl X.A (orthogonalInclusion X.basepoint)) i ⟨v, h⟩)

lemma marked (b : X.category.GeneratesWithOrthogonal X.basepoint)
    {P Q : Morita.Bimodule A X.A} (g : BimoduleMap P Q) {i} {t : P.cohomology i X.basepoint}
      {s : Q.cohomology i X.basepoint}
    (ht : Homogeneous 0 t) (hs : Homogeneous 0 s) (mark : g.mapCohomology t = s)
    (ge : ∀ i, Bijective (g.mapCohomology (i := i) (j := X.basepoint)))
    (gv : ∀ i v, Orthogonal X.basepoint v → Subsingleton (P.cohomology i v)) :
    (PointedBimodule.mk Q s hs).kernelClass ≪ᶜ (PointedBimodule.mk P t ht).kernelClass := by
  have h : ((counitOrthogonal X Q).coneInclusion.comp g).QuasiIso := by
    refine BasepointSplittings.detect b _ (fun i => ?_) ?_
    · rw [funext ((counitOrthogonal X Q).coneInclusion.comp_h g (i := i) (j := X.basepoint))]
      exact (counitOrthogonal_inc X Q i).comp (ge i)
    · intro i v o
      exact ⟨fun _ _ _ => (gv i v o).allEq .., fun _ =>
        ⟨0, (counitOrthogonal_orth X Q i v o).allEq ..⟩⟩
  refine KernelClass.refines_of_DerivedHom_raw _ _
    ((counitOrthogonal X Q).coneInclusion.toZigzag.trans (.backward _ h)) ?_
  rw [Zigzag.trans_cohomMap, BimoduleMap.toZigzag_h, Zigzag.backward_cohomMap, ←mark,
      ←BimoduleMap.comp_h, CohomologyMap.inv_apply]

abbrev basepoint (_ : Unit) : X := X.basepoint

lemma liftUnit_mm_bij (i : X) :
    Bijective ((X.A.diagonal.returnMap (X.A.inclusionFunctor (basepoint X))).mapCohomology (i := i)
        (j := X.basepoint)) :=
  (quasi_iff_total _).mp (X.A.diagonal.returnMap_quasi _ (fullyFaithful_incl X.A (basepoint X)) i
      ())

lemma liftUnit (b : X.category.GeneratesWithOrthogonal X.basepoint) :
    KernelClass.unit X ≪ᶜ X.basepointInclusion.rightAdjoint ≫ᶜ X.basepointInclusion.kernel := by
  have e := PointedFunctor.rightAdjoint_strict (X.A.inclusionFunctor (basepoint X)) ()
  change X.basepointInclusion.rightAdjoint = _ at e
  rw [e, PointedCategory.basepointInclusion, PointedFunctor.kernel_pointedFunctor,
      ← KernelClass.comp_eq]
  let Q := X.A.diagonal.resR (X.A.inclusionFunctor (basepoint X))
  let F := X.A.inclusion (basepoint X)
  let t : Q.cohomology X.basepoint () := X.A.diagonalUnit X.basepoint
  have g := X.A.one_degree X.basepoint
  have h : Homogeneous 0 t := g
  exact marked X b (X.A.diagonal.returnMap (X.A.inclusionFunctor (basepoint X)))
    (h.barPairing_zero (F.degree_mark ())) (show Homogeneous 0 (X.A.diagonalUnit X.basepoint) from g)
    (X.A.diagonal.returnMap_barPairing (X.A.inclusionFunctor (basepoint X)) (j := ()) t)
    (liftUnit_mm_bij X)
    (fun i v o => Bimodule.comp_zero_col Q F.bimodule i v (fun _ => o.1))

end BasepointSplittings

namespace PointedCategory

def BasepointSplitting (X : PointedCategory) : Prop :=
  KernelClass.unit X ≪ᶜ X.basepointInclusion.rightAdjoint ≫ᶜ X.basepointInclusion.kernel

lemma basepointSplitting (b : X.category.GeneratesWithOrthogonal X.basepoint) :
    X.BasepointSplitting :=
  BasepointSplittings.liftUnit X b

lemma BasepointSplitting.liftUnit {A : Morita.DGAlgebra} (b : X.BasepointSplitting)
    {v : PointedFunctor (alg A) X} (h : v.FullyFaithful) :
    KernelClass.unit X ≪ᶜ v.rightAdjoint ≫ᶜ v.kernel := by
  let w := v.onBasepointEnd.asPointedFunctor
  have e : w ≫ᵥ X.basepointInclusion = v := v.onBasepointEnd_basepointInclusion_from_alg
  have ff : w.FullyFaithful := X.fullyFaithful_basepointInclusion.compose_iff.mp (by rw [e]; exact h)
  have hw : w.rightAdjoint ≫ᶜ w.kernel = KernelClass.unit _ := by
    rw [← KernelClass.unit_compose (w.rightAdjoint ≫ᶜ _)]
    apply ff.rightAdjoint_kernel
    rintro ⟨⟩
    exact ⟨_, _, w.represents_basepoint, PointedFunctor.represents_unit _ _⟩
  rw [← e, PointedFunctor.rightAdjoint_compose, PointedFunctor.kernel_compose, KernelClass.assoc,
    ← KernelClass.assoc w.rightAdjoint, hw, KernelClass.unit_compose]
  exact b

lemma BasepointSplitting.pull (b : Y.BasepointSplitting) {v : PointedFunctor X Y}
    (h : v.FullyFaithful) :
    X.BasepointSplitting := by
  have hb := b.liftUnit (X.fullyFaithful_basepointInclusion.compose h)
  replace hb := (hb.prepend v.kernel).append v.rightAdjoint
  rw [KernelClass.compose_unit, h.kernel_rightAdjoint, PointedFunctor.rightAdjoint_compose,
      PointedFunctor.kernel_compose] at hb

  simp only [KernelClass.assoc, h.kernel_rightAdjoint, KernelClass.compose_unit] at hb
  rw [← KernelClass.assoc, h.kernel_rightAdjoint, KernelClass.unit_compose] at hb
  exact hb

lemma basepointSplitting_of_hull (h : PerfectHull X.A) (b : h.category.GeneratesWithOrthogonal
      (h.includeObj X.basepoint)) :
    X.BasepointSplitting :=
  (basepointSplitting (X := ⟨h.category, h.includeObj X.basepoint⟩) b).pull
    ((PointedFunctor.fullyFaithful_pointedFunctor h.inclusion X.basepoint).mpr h.fullyFaithful)

end PointedCategory

end

end OAI.CategoryTheory.BigradedDG.Morita.Pointed
