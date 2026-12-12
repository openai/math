import OAI.CategoryTheory.DG.EnhancedCoherence
import OAI.Geometry.Skein.SignedDisk.Motion.BoundaryPaths

/-!
The functors at the ends of a boundary path respect stacking with a stationary tangle.
-/

namespace OAI.Geometry.Skein.SignedDisk.Motion

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 60000

open Function Set Filter
open scoped Classical _root_.Topology ContDiff
open Projection
open Lee.Diagram (OrientedBoundary Word)

open MovieMap SignedDisk OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG ResolutionCube
  OAI.CategoryTheory.BigradedDG.Morita.CohomologyIso

variable {A B C D E F L R : OrientedBoundary}
variable {J K : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]
  [NormedAddCommGroup K] [NormedSpace ℝ K]

open OAI.CategoryTheory.BigradedDG.Morita.StrictTensor

variable {a b c d : WebSector.BoundaryDegree} {t : WebSector.Base}

section

section

variable {S T U : Morita.BundledCategory} (F : S.tensorProduct T ⥤₀ U) {x x' : S} {y y' : T}

open OAI.CategoryTheory.TwistedComplex

lemma map_fixL (x : S) (g : T.homComplex y y') :
    CategoryTheory.TwistedComplex.map (tensorLeft x ≫₀ F) g = CategoryTheory.TwistedComplex.map F
      (unit S x ⊗₀ g) :=
  congrArg (CategoryTheory.TwistedComplex.map F) (map_tensorLeft x g)

lemma map_fixR (y : T) (f : S.homComplex x x') :
    CategoryTheory.TwistedComplex.map (tensorRight y ≫₀ F) f = CategoryTheory.TwistedComplex.map F
      (f ⊗₀ unit T y) :=
  congrArg (CategoryTheory.TwistedComplex.map F) (map_tensorRight y f)

lemma h_fixL (x : S) (g : T.cohomology y y') :
    (tensorLeft x ≫₀ F).mapCohomology g = F.mapCohomology₂ (S.one x) g := by
  rw [cohomology_comp, cohomology_tensorLeft]
  rfl

lemma h_fixR (y : T) (f : S.cohomology x x') :
    (tensorRight y ≫₀ F).mapCohomology f = F.mapCohomology₂ f (T.one y) := by
  rw [cohomology_comp, cohomology_tensorRight]
  rfl

end

def whiskerFn {a b : BoundaryPath} (s : BoundaryConnectors a) (t : BoundaryConnectors b)
    (i : Bool) :
    EndpointCategory i a b ⥤₀ EndpointCategory false a b :=
  (tensorRight (t.inward i) ≫₀ stackFunctor _) ≫₀ (tensorLeft (s.outward i) ≫₀ stackFunctor _)

lemma h_whiskerFn {a b : BoundaryPath} (s : BoundaryConnectors a) (t : BoundaryConnectors b)
    (i : Bool)
    {x y : EndpointCategory i a b} (f : HomologyMap x y) :
    (whiskerFn s t i).mapCohomology f = whiskerMap s t i f := by
  unfold whiskerFn
  rw [cohomology_comp, h_fixL, h_fixR]
  rfl

namespace MovingBoundary

variable {p q r : Boundary} {s : Ends A} (b : MovingBoundary s p) (c : MovingBoundary s q)

abbrev westFn : SectorAt p q ⥤₀ EndpointCategory false b.boundaryPath c.boundaryPath :=
  tensorRight (unitComplex _ _) ≫₀ sideFunctor b.lo c.lo _

abbrev eastFn : SectorAt p q ⥤₀ EndpointCategory true b.boundaryPath c.boundaryPath :=
  tensorLeft (unitComplex _ _) ≫₀ sideFunctor b.hi c.hi _

def endpointsFn (i : Bool) : SectorAt p q ⥤₀ EndpointCategory i b.boundaryPath c.boundaryPath where
  obj x := b.endpoints c x i
  map := by
    cases i
    · exact (b.westFn c).map
    · exact (b.eastFn c).map
  map_comp := by
    cases i
    · exact fun f g => (b.westFn c).map_comp f g
    · exact fun f g => (b.eastFn c).map_comp f g
  map_unit := by
    cases i
    · exact (b.westFn c).map_unit
    · exact (b.eastFn c).map_unit

def whiskeredFn (i : Bool) : SectorAt p q ⥤₀ EndpointCategory false b.boundaryPath c.boundaryPath :=
  b.endpointsFn c i ≫₀ whiskerFn b.connectors c.connectors i

lemma h_endpointsFn {x y : SectorAt p q} (i : Bool) (f : HomologyMap x y) :
    (b.endpointsFn c i).mapCohomology f = b.endpointMaps c f i := by
  cases i
  · exact h_fixR (sideFunctor b.lo c.lo _) (unitComplex _ _) f
  · exact h_fixL (sideFunctor b.hi c.hi _) (unitComplex _ _) f

lemma h_whiskeredFn {x y : SectorAt p q} (i : Bool) (f : HomologyMap x y) :
    (b.whiskeredFn c i).mapCohomology f = b.whiskeredMap c i f := by
  unfold whiskeredFn
  rw [cohomology_comp, h_whiskerFn, h_endpointsFn]
  rfl

lemma i_whiskeredFn {x y : SectorAt p q} (i : Bool) (f : HomologyIso x y) :
    f.mapFunctor (b.whiskeredFn c i) = b.whiskeredIso c i f := by
  apply val_inj.mp
  rw [mapFunctor_val, h_whiskeredFn]
  cases i <;> rfl

end MovingBoundary

end

section

open OAI.CategoryTheory.TwistedComplex

/-- Chain arrows in Hall. -/
abbrev ChainMap (x y : WebComplexes t a b) := (WebComplexes t a b).homComplex x y

abbrev still (x : WebComplexes t a b) : ChainMap x x := unit _ x

abbrev stackMaps {x x' : WebComplexes t a b} {y y' : WebComplexes t b c}
    (f : ChainMap x x') (g : ChainMap y y') : ChainMap (stack x y) (stack x' y') :=
  CategoryTheory.TwistedComplex.map (stackFunctor t) (f ⊗₀ g)

abbrev stackLifts {x x' : WebComplexes t a b} {y y' : WebComplexes t b c}
    {u : HomologyIso x x'} {v : HomologyIso y y'} (α : IsoRepresentative u)
      (β : IsoRepresentative v) :
    IsoRepresentative (stackIsos u v) :=
  IsoRepresentative.map₂ (stackFunctor t) α β

variable {m n : WebSector.BoundaryDegree}

abbrev sideMaps (l : m = a+c) (r : n = b+d)
    {x x' : WebComplexes t a b} {y y' : WebComplexes t c d}
    (f : ChainMap x x') (g : ChainMap y y') : ChainMap (juxtapose l r x y) (juxtapose l r x' y') :=
  CategoryTheory.TwistedComplex.map (sideFunctor l r t) (f ⊗₀ g)

abbrev sideLifts (l : m = a+c) (r : n = b+d)
    {x x' : WebComplexes t a b} {y y' : WebComplexes t c d}
    {u : HomologyIso x x'} {v : HomologyIso y y'} (α : IsoRepresentative u)
      (β : IsoRepresentative v) :
    IsoRepresentative (sideIsos l r u v) :=
  IsoRepresentative.map₂ (sideFunctor l r t) α β

lemma stackMaps_still (x : WebComplexes t a b) (y : WebComplexes t b c) :
    Motion.stackMaps (still x) (still y) = still (stack x y) :=
  map_unit (stackFunctor t) (x, y)

lemma assocChainIso {x x' : WebComplexes t a b} {y y' : WebComplexes t b c}
    {z z' : WebComplexes t c d}
    (f : ChainMap x x') (g : ChainMap y y') (h : ChainMap z z') :
    IsoRepresentative.Square (.ofStrictIso (stackAssoc x y z)) (.ofStrictIso (stackAssoc x' y' z'))
      (Motion.stackMaps (Motion.stackMaps f g) h) (Motion.stackMaps f (Motion.stackMaps g h)) :=
  stackAssoc_nat ..

lemma leftUnitChainIso {x x' : WebComplexes t a b} (f : ChainMap x x') :
    IsoRepresentative.Square (.ofStrictIso (stackLeftUnitor x)) (.ofStrictIso (stackLeftUnitor x'))
      (Motion.stackMaps (still (unitComplex _ _)) f) f :=
  stackLeftUnitor_nat ..

lemma rightUnitChainIso {x x' : WebComplexes t a b} (f : ChainMap x x') :
    IsoRepresentative.Square (.ofStrictIso (stackRightUnitor x))
      (.ofStrictIso (stackRightUnitor x')) (Motion.stackMaps f (still (unitComplex _ _))) f :=
  stackRightUnitor_nat ..

lemma interchangeChainIso {g h i j k : WebSector.BoundaryDegree}
    (l : i = a+d) (m : k = b+g) (r : j = c+h)
    {x x' : WebComplexes t a b} {y y' : WebComplexes t b c}
    {z z' : WebComplexes t d g} {v v' : WebComplexes t g h}
    (A : ChainMap x x') (B : ChainMap y y') (C : ChainMap z z') (D : ChainMap v v')
    {p q} (hb : Homogeneous p B) (hc : Homogeneous q C) (hs : koszulSign p q = 1) :
    IsoRepresentative.Square (.ofStrictIso (ResolutionCube.interchange l m r x y z v))
      (.ofStrictIso (ResolutionCube.interchange l m r x' y' z' v'))
      (Motion.sideMaps l r (Motion.stackMaps A B) (Motion.stackMaps C D))
      (Motion.stackMaps (Motion.sideMaps l m A C) (Motion.sideMaps m r B D)) := by
  have h := interchange_nat l m r A B C D hb hc
  rw [hs, one_smul] at h
  exact h

end

section

open OAI.CategoryTheory.TwistedComplex

variable {a' b' c' : BoundaryPath}
  (s : BoundaryConnectors a') (t' : BoundaryConnectors b') (u : BoundaryConnectors c') (i : Bool)

def whiskerChainMap {x x' : EndpointCategory i a' b'} (f : ChainMap x x') :
    ChainMap (whisker s t' i x) (whisker s t' i x') :=
  Motion.stackMaps (still (s.outward i)) (Motion.stackMaps f (still (t'.inward i)))

lemma map_whiskerFn {x x' : EndpointCategory i a' b'} (f : ChainMap x x') :
    CategoryTheory.TwistedComplex.map (whiskerFn s t' i) f = whiskerChainMap s t' i f := by
  unfold whiskerFn
  rw [map_comp, Motion.map_fixL, Motion.map_fixR]
  rfl

def whiskerLift {x x' : EndpointCategory i a' b'} {p : HomologyIso x x'} (α : IsoRepresentative p) :
    IsoRepresentative (whiskerIso s t' i p) :=
  stackLifts .refl (stackLifts α .refl)

lemma whisker_square {x x' y y' : EndpointCategory i a' b'} {p : HomologyIso x y}
    {q : HomologyIso x' y'}
    {α : IsoRepresentative p} {β : IsoRepresentative q} {f : ChainMap x x'} {g : ChainMap y y'}
    (h : IsoRepresentative.Square α β f g) :
    IsoRepresentative.Square (whiskerLift s t' i α) (whiskerLift s t' i β)
      (whiskerChainMap s t' i f) (whiskerChainMap s t' i g) := by
  have r := h.map₂ (stackFunctor _) (IsoRepresentative.Square.refl (still (t'.inward i)))
  exact (IsoRepresentative.Square.refl (still (s.outward i))).map₂ (stackFunctor _) r

def cancellationLift (z : EndpointCategory i b' c'.home) :
    IsoRepresentative (cancelConnector t' i z) :=
  (IsoRepresentative.ofInv (stackAssoc (t'.inward i) (t'.outward i) z)).trans
    ((stackLifts (.ofIso (t'.cancellation i)) (.refl (x := z))).trans
        (.ofStrictIso (stackLeftUnitor z)))

lemma cancellation_square {z z' : EndpointCategory i b' c'.home} (f : ChainMap z z') :
    IsoRepresentative.Square (cancellationLift t' i z) (cancellationLift t' i z')
      (Motion.stackMaps (still (t'.inward i)) (Motion.stackMaps (still (t'.outward i)) f)) f := by
  have h := (assocChainIso (still (t'.inward i)) (still (t'.outward i)) f).inv
  rw [stackMaps_still] at h
  have k :=
    (IsoRepresentative.Square.fixed (.ofIso (t'.cancellation i))).map₂ (stackFunctor _)
      (IsoRepresentative.Square.refl f)
  exact h.trans (k.trans (leftUnitChainIso f))

def connectorLift (x : EndpointCategory i a' b') (y : EndpointCategory i b' c') :
    IsoRepresentative (associateConnector t' u i x y) :=
  (IsoRepresentative.ofStrictIso (stackAssoc x (t'.inward i) (whisker t' u i y))).trans
    ((stackLifts (.refl (x := x)) (cancellationLift (c' := c') t' i (stack y (u.inward i)))).trans
      (.ofInv (stackAssoc x y (u.inward i))))

def compositionLift (x : EndpointCategory i a' b') (y : EndpointCategory i b' c') :
    IsoRepresentative (composeWhiskers s t' u i x y) :=
  (IsoRepresentative.ofStrictIso (stackAssoc (s.outward i) (stack x (t'.inward i))
        (whisker t' u i y))).trans
    (stackLifts (.refl (x := s.outward i)) (connectorLift t' u i x y))

variable {x x' : EndpointCategory i a' b'} {y y' : EndpointCategory i b' c'}

lemma connector_square (f : ChainMap x x') (g : ChainMap y y') :
    IsoRepresentative.Square (connectorLift t' u i x y) (connectorLift t' u i x' y')
      (Motion.stackMaps (Motion.stackMaps f (still (t'.inward i))) (whiskerChainMap t' u i g))
      (Motion.stackMaps (Motion.stackMaps f g) (still (u.inward i))) := by
  have h := assocChainIso f (still (t'.inward i)) (whiskerChainMap t' u i g)
  have k := cancellation_square (c' := c') t' i (Motion.stackMaps g (still (u.inward i)))
  exact h.trans (((IsoRepresentative.Square.refl f).map₂ (stackFunctor _) k).trans
    (assocChainIso f g (still (u.inward i))).inv)

lemma composition_square (f : ChainMap x x') (g : ChainMap y y') :
    IsoRepresentative.Square (compositionLift s t' u i x y) (compositionLift s t' u i x' y')
      (Motion.stackMaps (whiskerChainMap s t' i f) (whiskerChainMap t' u i g))
      (whiskerChainMap s u i (Motion.stackMaps f g)) := by
  have h :=
    assocChainIso (still (s.outward i)) (Motion.stackMaps f (still (t'.inward i)))
      (whiskerChainMap t' u i g)
  have k := connector_square t' u i f g
  exact h.trans ((IsoRepresentative.Square.refl (still (s.outward i))).map₂ (stackFunctor _) k)

def removeInitialLift (z : EndpointCategory false a' b') :
    IsoRepresentative (removeInitialConnectors s t' z) :=
  (stackLifts (.ofIso s.foreBase)
    ((stackLifts (.refl (x := z)) (.ofIso t'.aftBase)).trans (.ofStrictIso (stackRightUnitor z)))).trans
    (.ofStrictIso (stackLeftUnitor z))

lemma enhances_removeInitialConnectors :
    CategoryTheory.DG.HasEnhancedIso (whiskerFn s t' false) (idFunctor _)
      (removeInitialConnectors s t') := by
  refine .of_representatives (removeInitialLift s t') ?_
  intro z z' f
  rw [map_whiskerFn]
  have h :=
    (IsoRepresentative.Square.refl f).map₂ (stackFunctor _) (IsoRepresentative.Square.fixed
        (.ofIso t'.aftBase))
  have k :=
    (IsoRepresentative.Square.fixed (.ofIso s.foreBase)).map₂ (stackFunctor _)
      (h.trans (rightUnitChainIso f))
  exact k.trans (leftUnitChainIso f)

lemma enhances_removeConnectors (p : Ends A) (q : Ends B) :
    CategoryTheory.DG.HasEnhancedIso
      (whiskerFn (.quiet p) (.quiet q) i)
      (idFunctor (WebComplexes .formal (boundaryDegree A) (boundaryDegree B)))
      (removeConnectors p q i) := by
  refine .of_representatives (fun z => (IsoRepresentative.ofStrictIso
        (stackLeftUnitor (stack z (unitComplex _ _)))).trans (.ofStrictIso (stackRightUnitor z))) ?_
  intro z z' f
  rw [map_whiskerFn]
  exact (leftUnitChainIso (Motion.stackMaps f (still (unitComplex _ _)))).trans
    (rightUnitChainIso f)

end

open OAI.CategoryTheory.TwistedComplex
namespace MovingBoundary

variable {p q r : Boundary} {s : Ends A}
  (b' : MovingBoundary s p) (c' : MovingBoundary s q) (d' : MovingBoundary s r) (i : Bool)

lemma removeInitialConnectors_via :
    CategoryTheory.DG.HasEnhancedIso (b'.whiskeredFn c' false) (b'.endpointsFn c' false)
      (fun x => removeInitialConnectors b'.connectors c'.connectors (b'.endpoints c' x false)) :=
  (enhances_removeInitialConnectors b'.connectors c'.connectors).pre (b'.endpointsFn c' false)

lemma removeEmptyConnectors_via (u : Ends A) :
    CategoryTheory.DG.HasEnhancedIso ((zero u).whiskeredFn (zero u) i)
      ((zero u).endpointsFn (zero u) i)
      (fun x => removeEmptyConnectors u x i) :=
  (enhances_removeConnectors i u u).pre ((zero u).endpointsFn (zero u) i)

def sEndpointsStackIso (x : SectorAt p q) (y : SectorAt q r) :
    IsoRepresentative (b'.endpointsStackIso c' d' x y i) := by
  let z := unitComplex .formal (boundaryDegree A)
  cases i
  · exact (IsoRepresentative.ofInv (ResolutionCube.interchange b'.lo c'.lo d'.lo x y z z)).trans
      (sideLifts b'.lo d'.lo (.refl (x := stack x y)) (.ofStrictIso (stackLeftUnitor z)))
  · exact (IsoRepresentative.ofInv (ResolutionCube.interchange b'.hi c'.hi d'.hi z z x y)).trans
      (sideLifts b'.hi d'.hi (.ofStrictIso (stackLeftUnitor z)) (.refl (x := stack x y)))

def endpointChainMap {x x' : SectorAt p q} (f : ChainMap x x') :
    ChainMap (b'.endpoints c' x i) (b'.endpoints c' x' i) := by
  cases i
  · exact Motion.sideMaps b'.lo c'.lo f (still (unitComplex _ _))
  · exact Motion.sideMaps b'.hi c'.hi (still (unitComplex _ _)) f

def whiskeredChainMap {x x' : SectorAt p q} (f : ChainMap x x') :
    ChainMap (b'.whiskered c' i x) (b'.whiskered c' i x') :=
  whiskerChainMap _ _ i (b'.endpointChainMap c' i f)

lemma map_endpointsFn {x x' : SectorAt p q} (f : ChainMap x x') :
    CategoryTheory.TwistedComplex.map (b'.endpointsFn c' i) f = b'.endpointChainMap c' i f := by
  cases i
  · exact Motion.map_fixR (sideFunctor b'.lo c'.lo _) (unitComplex _ _) f
  · exact Motion.map_fixL (sideFunctor b'.hi c'.hi _) (unitComplex _ _) f

lemma map_whiskeredFn {x x' : SectorAt p q} (f : ChainMap x x') :
    CategoryTheory.TwistedComplex.map (b'.whiskeredFn c' i) f = b'.whiskeredChainMap c' i f := by
  unfold whiskeredFn
  rw [map_comp, map_endpointsFn, map_whiskerFn]
  rfl

lemma sqEndpointsStackIso {x x' : SectorAt p q} {y y' : SectorAt q r}
    (f : ChainMap x x') (g : ChainMap y y') {j k} (hf : Homogeneous j f) (hg : Homogeneous k g) :
    IsoRepresentative.Square (b'.sEndpointsStackIso c' d' i x y)
      (b'.sEndpointsStackIso c' d' i x' y')
      (Motion.stackMaps (b'.endpointChainMap c' i f) (c'.endpointChainMap d' i g))
        (b'.endpointChainMap d' i (Motion.stackMaps f g)) := by
  let z := unitComplex .formal (boundaryDegree A)
  have h := IsoRepresentative.Square.refl (Motion.stackMaps f g)
  have u := leftUnitChainIso (still z)
  cases i
  · have g := (interchangeChainIso b'.lo c'.lo d'.lo f g (still z) (still z)
      hg (homogeneous_unit ..) (koszulSign_zero k)).inv
    exact g.trans (h.map₂ (sideFunctor b'.lo d'.lo _) u)
  · have g := (interchangeChainIso b'.hi c'.hi d'.hi (still z) (still z) f g
      (homogeneous_unit ..) hf (zero_koszulSign j)).inv
    exact g.trans (u.map₂ (sideFunctor b'.hi d'.hi _) h)

def sWhiskeredStackIso (x : SectorAt p q) (y : SectorAt q r) :
    IsoRepresentative (b'.whiskeredStackIso c' d' i x y) :=
  (compositionLift b'.connectors c'.connectors d'.connectors i (b'.endpoints c' x i)
      (c'.endpoints d' y i)).trans
    (whiskerLift b'.connectors d'.connectors i (b'.sEndpointsStackIso c' d' i x y))

lemma sqWhiskeredStackIso {x x' : SectorAt p q} {y y' : SectorAt q r}
    (f : ChainMap x x') (g : ChainMap y y') {j k} (hf : Homogeneous j f) (hg : Homogeneous k g) :
    IsoRepresentative.Square (b'.sWhiskeredStackIso c' d' i x y)
      (b'.sWhiskeredStackIso c' d' i x' y')
      (Motion.stackMaps (b'.whiskeredChainMap c' i f) (c'.whiskeredChainMap d' i g))
        (b'.whiskeredChainMap d' i (Motion.stackMaps f g)) :=
  (composition_square b'.connectors c'.connectors d'.connectors i (b'.endpointChainMap c' i f)
      (c'.endpointChainMap d' i g)).trans
    (whisker_square b'.connectors d'.connectors i (b'.sqEndpointsStackIso c' d' i f g hf hg))

lemma whiskeredStackIso_via :
    CategoryTheory.DG.HasEnhancedIso
      (tensorFunctor (b'.whiskeredFn c' i) (c'.whiskeredFn d' i) ≫₀ stackFunctor _)
      (stackFunctor _ ≫₀ b'.whiskeredFn d' i)
      (fun x => b'.whiskeredStackIso c' d' i x.1 x.2) := by
  refine .test (.box (.graded _) (.graded _))
    (fun x => b'.sWhiskeredStackIso c' d' i x.1 x.2) ?_
  rintro ⟨x, y⟩ ⟨x', y'⟩ _ ⟨f, g, ⟨_, hf⟩, ⟨_, hg⟩, rfl⟩
  rw [map_comp, map_comp, map_tensorFunctor, map_whiskeredFn, map_whiskeredFn, map_whiskeredFn]
  exact b'.sqWhiskeredStackIso c' d' i f g hf hg

end MovingBoundary

end

end OAI.Geometry.Skein.SignedDisk.Motion
