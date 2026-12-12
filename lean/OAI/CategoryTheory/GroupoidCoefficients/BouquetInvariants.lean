import OAI.CategoryTheory.GroupoidCoefficients.InvariantFunctions
import OAI.CategoryTheory.GroupoidCoefficients.SurfaceLoops

/-!
Comparison of the marked object over a surface bouquet with invariant classes in the coordinate
algebra.
-/

/-! Cylinder of a presentation. Maps through it encode natural transformations. -/

namespace OAI.CategoryTheory.GroupoidCoefficients

noncomputable section

set_option genInjectivity false

open scoped Classical
open Function

open _root_.CategoryTheory Category

namespace GroupoidCylinder

variable (X : PresentedGroupoid)

private abbrev family : Bool × X.V → X.V := Prod.snd

private def includeAt (n : Bool) : X.V ⥤ InducedGroupoid (family X) where
  obj x := (n, x)
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

private theorem freelyPresentable : FreelyPresentable (InducedGroupoid (family X)) := by
  have : (includeAt X false).IsEquivalence :=
    ⟨⟨fun h => h⟩, ⟨fun f => ⟨f, rfl⟩⟩,
      ⟨fun x => ⟨family X x, ⟨asIso (show (includeAt X false).obj (family X x) ⟶ x
        from (𝟙 (family X x)))⟩⟩⟩⟩
  exact FreelyPresentable.ofInj ⟨_, X.free⟩ (includeAt X false)
    (fun _ _ h => congrArg (family X) h)

def cylinder : PresentedGroupoid := (freelyPresentable X).presentedGroupoid

def source : X.V ⥤ (cylinder X).V := includeAt X false

def target : X.V ⥤ (cylinder X).V := includeAt X true

def projection : (cylinder X).V ⥤ X.V := toAmbient (family X)

instance : (projection X).IsEquivalence :=
  MeetsComponents.equivalence (i := family X) (fun x => ⟨(false, x), ⟨𝟙 x⟩⟩)

theorem source_projection : source X ⋙ projection X = 𝟭 _ := rfl

theorem target_projection : target X ⋙ projection X = 𝟭 _ := rfl

variable {X} {Y : Type} [Groupoid.{0} Y]
  {F G : X.V ⥤ Y} (η : F ⟶ G)

private def liftObj (_ : F ⟶ G) : (cylinder X).V → Y
  | (false,x) => F.obj x
  | (true,x) => G.obj x

private def liftComponent : ∀ x, F.obj ((projection X).obj x) ⟶ liftObj η x
  | (false,x) => 𝟙 (F.obj x)
  | (true,x) => η.app x

def lift : (cylinder X).V ⥤ Y where
  obj := liftObj η
  map {x y} f := inv (liftComponent η x) ≫ F.map ((projection X).map f) ≫ liftComponent η y
  map_id _ := by simp
  map_comp _ _ := by simp

theorem source_lift : source X ⋙ lift η = F := by
  refine _root_.CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro x y f
  change inv (𝟙 _) ≫ F.map f ≫ 𝟙 _ = 𝟙 _ ≫ F.map f ≫ 𝟙 _
  simp

theorem target_lift : target X ⋙ lift η = G := by
  refine _root_.CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro x y f
  change inv (η.app x) ≫ F.map f ≫ η.app y = 𝟙 _ ≫ G.map f ≫ 𝟙 _
  simp

/-- A covariant action taking equivalences to isomorphisms identifies homotopic maps. -/
theorem equal {C : Type*} [Category* C] (P : PresentedGroupoid → C)
    (send : ∀ {X Y : PresentedGroupoid}, (X.V ⥤ Y.V) → (P X ⟶ P Y))
    (comp : ∀ {X Y Z : PresentedGroupoid} (F : X.V ⥤ Y.V) (G : Y.V ⥤ Z.V),
      send (F ⋙ G) = send F ≫ send G)
    (drop_iso : ∀ X, IsIso (send (projection X)))
    {X Y : PresentedGroupoid} {F G : X.V ⥤ Y.V} (η : F ⟶ G) :
    send F = send G := by
  have pp : send (source X) = send (target X) := by
    let := drop_iso X
    apply (cancel_mono (send (projection X))).mp
    rw [← comp, ← comp, source_projection, target_projection]
  calc
    send F = send (source X ⋙ lift η) := congrArg send (source_lift η).symm
    _ = send (target X ⋙ lift η) := by rw [comp,comp,pp]
    _ = send G := congrArg send (target_lift η)

end GroupoidCylinder

end

end OAI.CategoryTheory.GroupoidCoefficients

namespace OAI.CategoryTheory.GroupoidCoefficients

noncomputable section

set_option genInjectivity false

open scoped Classical
open Function

open _root_.CategoryTheory OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Graded
  OAI.RepresentationTheory.Algebraic DG OAI.Geometry.Skein.EnhancedSewing
  OAI.Geometry.ExoticSphere.JetCharts

namespace GroupoidSystem

variable {P N : Type} [Group P] [Group N] {S : DilationGroup P} {R : DilationGroup N}
  {h : PhaseMode}

def FullyFaithfulOnEquivalences (D : GroupoidSystem S) (B : GroupSplitting h S R) : Prop :=
  ∀ ⦃X Y : PresentedGroupoid⦄ (F : X.V ⥤ Y.V) [F.IsEquivalence], DGCat.QuasiFullyFaithful
    (D.mapCategory B F)

end GroupoidSystem

namespace FunctionAlgebra

variable {P N : Type} [Group P] [Group N] {S : DilationGroup P} {R : DilationGroup N}
  {h : PhaseMode}
  {B : GroupSplitting h S R} (σ : (functionSystem S).FullyFaithfulOnEquivalences B)
    {X Y : PresentedGroupoid}

include σ

theorem weakEquiv (F : X.V ⥤ Y.V) [F.IsEquivalence] : WeakEq (send B F) :=
  (functionSystem S).mapCategoryVacuumEnd_weakEquiv B F (σ F)

theorem equal {F G : X.V ⥤ Y.V} (η : F ⟶ G) :
    ho (send B F) = ho (send B G) :=
  GroupoidCylinder.equal (fun X => Ho.of (functionAlgebra B X)) (fun F => ho (send B F))
    (by intros; rw [send_comp, ho_comp])
    (fun X => (weakEquiv σ (GroupoidCylinder.projection X)).isIso) η

end FunctionAlgebra

open PresentedGroupoid

variable {s t : Surface} {X Y : PresentedGroupoid}

abbrev surfaceBouquet (s : Surface) := bouquet (Edges s)

namespace BouquetVacuum

abbrev split (s : Surface) := jetGroupSplitting.productGroup (surfaceBouquet s).V

abbrev bouquetSpace (s : Surface) := (surfaceBouquet s).holonomySpace GL2Jet.dilationGroup

/-- Change of gauge from the power to the single group. -/
def single (s : Surface) : (split s).Map GL2Jet.split :=
  GroupMap.fromJet.map.comp (SemidirectProduct.Map.eval _ ())

def toProduct (s : Surface) : GL2Jet.split.Map (split s) :=
  .pi (fun _ => GroupMap.toJet.map)

def restrict (s : Surface) : (bouquetSpace s).Map (gaugeAction s) (single s).p :=
  ⟨fun x => x, IsRegular.id, fun _ _ => rfl, fun _ _ => rfl⟩

def extend (s : Surface) : (gaugeAction s).Map (bouquetSpace s) (toProduct s).p :=
  toBouquetHolonomy GL2Jet.dilationGroup _

/-- Changing gauge gives an isomorphism. -/
def classicalIso (s : Surface) :
    surfaceAlgebras.algebra s ≅ ceAlgebra (split s) (bouquetSpace s) where
  hom := ceAlgebraHom (single s) (restrict s)
  inv := ceAlgebraHom (toProduct s) (extend s)
  hom_inv_id :=
    (ceAlgebraHom_comp ..).symm.trans
      ((ceAlgebraHom_congr (fun _ => rfl) (fun _ => rfl)).trans (ceAlgebraHom_id ..))
  inv_hom_id :=
    (ceAlgebraHom_comp ..).symm.trans
      ((ceAlgebraHom_congr (fun _ => rfl) (fun _ => rfl)).trans (ceAlgebraHom_id ..))

def mapClassical (w : Edges s → LoopGroup (Edges t)) :
    surfaceAlgebras.algebra s ⟶ surfaceAlgebras.algebra t :=
  ceAlgebraHom (.id GL2Jet.split) (wordMap GL2Jet.dilationGroup w)

theorem mapClassical_leg (l : Legs t) :
    mapClassical (boundaryWord t l) = surfaceAlgebras.legHom t l :=
  congrArg (ceAlgebraHom (.id GL2Jet.split)) (wordMap_boundaryWord ..)

theorem mapClassical_rev : mapClassical inverseAnnulusLoop = surfaceAlgebras.revHom :=
  congrArg (ceAlgebraHom (.id GL2Jet.split)) wordMap_inverseAnnulusLoop

theorem mapClassical_generatorLoop (s) : mapClassical (s := s) generatorLoop = 𝟙 _ :=
  (congrArg (ceAlgebraHom (.id GL2Jet.split)) (wordMap_generatorLoop ..)).trans
    (ceAlgebraHom_id ..)

variable {G₁ N₁ P₁ G₂ N₂ P₂ G₃ N₃ P₃ G₄ N₄ P₄ : Type}
  [Group G₁] [Group N₁] [Group P₁]
  {S₁ : DilationGroup P₁} {R₁ : DilationGroup N₁} {O₁ : CoordinateRing G₁}
  {B₁ : SemidirectProduct S₁ R₁ O₁} {X₁ : ParameterSpace S₁}
  [Group G₂] [Group N₂] [Group P₂]
  {S₂ : DilationGroup P₂} {R₂ : DilationGroup N₂} {O₂ : CoordinateRing G₂}
  {B₂ : SemidirectProduct S₂ R₂ O₂} {X₂ : ParameterSpace S₂}
  [Group G₃] [Group N₃] [Group P₃]
  {S₃ : DilationGroup P₃} {R₃ : DilationGroup N₃} {O₃ : CoordinateRing G₃}
  {B₃ : SemidirectProduct S₃ R₃ O₃} {X₃ : ParameterSpace S₃}
  [Group G₄] [Group N₄] [Group P₄]
  {S₄ : DilationGroup P₄} {R₄ : DilationGroup N₄} {O₄ : CoordinateRing G₄}
  {B₄ : SemidirectProduct S₄ R₄ O₄} {X₄ : ParameterSpace S₄}

private theorem commute
    (a : B₂.Map B₁) (m : X₂.Map X₁ a.p)
    (b : B₃.Map B₂) (n : X₃.Map X₂ b.p)
    (c : B₄.Map B₁) (r : X₄.Map X₁ c.p)
    (d : B₃.Map B₄) (s : X₃.Map X₄ d.p)
    (p : ∀ g, a.p (b.p g) = c.p (d.p g)) (h : ∀ x, m (n x) = r (s x)) :
    ceAlgebraHom a m ≫ ceAlgebraHom b n = ceAlgebraHom c r ≫ ceAlgebraHom d s := by
  rw [← ceAlgebraHom_comp, ← ceAlgebraHom_comp]
  exact ceAlgebraHom_congr p h

theorem classicalIso_mapClassical (w : Edges s → LoopGroup (Edges t)) :
    (classicalIso s).hom ≫ ceAlgebraHom ((GroupMap.id jetGroupSplitting).mapProduct
        (substitution w).obj)
      (pullback GL2Jet.dilationGroup (substitution w)) =
    mapClassical w ≫ (classicalIso t).hom :=
  commute (single _) (restrict s) ((GroupMap.id jetGroupSplitting).mapProduct (substitution w).obj)
    (pullback GL2Jet.dilationGroup (substitution w)) (.id GL2Jet.split)
      (wordMap GL2Jet.dilationGroup w) (single _) (restrict t)
    (fun _ => rfl) (fun x => (wordMap_row GL2Jet.dilationGroup w x).symm)

abbrev annulus := surfaceBouquet .annulus

theorem classicalIso_scaling (z : ℂˣ) :
    (classicalIso .annulus).hom ≫ ceAlgebraHom ((GroupMap.scaling jetGroupSplitting z).mapProduct
        (𝟭 annulus.V).obj)
      (scaledPullback GL2Jet.dilationGroup (𝟭 annulus.V) z) =
    surfaceAlgebras.scalingHom z ≫ (classicalIso .annulus).hom :=
  commute (single _) (restrict _) ((GroupMap.scaling jetGroupSplitting z).mapProduct _)
    (scaledPullback GL2Jet.dilationGroup (𝟭 annulus.V) z) (.dilate GL2Jet.split z)
      ((gaugeAction _).scaling z)
    (single _) (restrict _) (fun _ => rfl)
    (fun x => funext (fun i => congrArg (GL2Jet.dilationGroup.dilate z)
          (annulus.pathProduct_edge x i)))

def surfaceBouquetIso (s : Surface) :
    surfaceAlgebras.algebra s ≅ functionAlgebra jetGroupSplitting (surfaceBouquet s) :=
  classicalIso s ≪≫ FunctionAlgebra.invariantIso jetGroupSplitting (surfaceBouquet s)

theorem surfaceBouquet_mapClassical (w : Edges s → LoopGroup (Edges t)) :
    (surfaceBouquetIso s).hom ≫ FunctionAlgebra.send jetGroupSplitting (substitution w) =
      mapClassical w ≫ (surfaceBouquetIso t).hom := by
  rw [surfaceBouquetIso, surfaceBouquetIso, Iso.trans_hom, Iso.trans_hom, Category.assoc,
    FunctionAlgebra.invariantIso_send, ← Category.assoc, classicalIso_mapClassical, Category.assoc]

theorem surfaceBouquet_scaling (z : ℂˣ) :
    (surfaceBouquetIso .annulus).hom ≫ FunctionAlgebra.mapScaled jetGroupSplitting (𝟭 annulus.V) z =
      surfaceAlgebras.scalingHom z ≫ (surfaceBouquetIso .annulus).hom := by
  rw [surfaceBouquetIso, Iso.trans_hom, Category.assoc, FunctionAlgebra.invariantIso_mapScaled,
    ← Category.assoc, classicalIso_scaling, Category.assoc]

def d (u : LoopBasis s X.V) : surfaceAlgebras.algebra s ⟶ functionAlgebra jetGroupSplitting X :=
  (surfaceBouquetIso s).hom ≫ FunctionAlgebra.send jetGroupSplitting u.basisFunctor

theorem d_scaling (u : LoopBasis .annulus X.V) (z : ℂˣ) :
    d u ≫ FunctionAlgebra.mapScaled jetGroupSplitting (𝟭 X.V) z = surfaceAlgebras.scalingHom z ≫
      d u := by
  rw [d, Category.assoc, FunctionAlgebra.send_mapScaled,
    show u.basisFunctor ⋙ 𝟭 X.V = 𝟭 annulus.V ⋙ u.basisFunctor from rfl,
      ← FunctionAlgebra.mapScaled_send,
    ← Category.assoc, surfaceBouquet_scaling, Category.assoc]

abbrev FullyFaithful :=
  (functionSystem GL2Jet.dilationGroup).FullyFaithfulOnEquivalences jetGroupSplitting

variable (σ : FullyFaithful)
include σ

theorem d_weakEquiv (u : LoopBasis s X.V) : WeakEq (d u) :=
  (WeakEq.iso (surfaceBouquetIso s).hom).comp (FunctionAlgebra.weakEquiv σ u.basisFunctor)

variable {F : X.V ⥤ Y.V}

theorem d_mapClassical {u : LoopBasis s X.V} {v : LoopBasis t Y.V} {w}
    (h : u.IntertwinesLoops v w F) :
    ho (d u) ≫ ho (FunctionAlgebra.send jetGroupSplitting F) = ho (mapClassical w) ≫ ho (d v) := by
  obtain ⟨η⟩ := h.toBase
  rw [d, d, ho_comp, Category.assoc, ← ho_comp, ← FunctionAlgebra.send_comp,
    FunctionAlgebra.equal σ η, FunctionAlgebra.send_comp, ho_comp, ← Category.assoc,
    ← ho_comp, surfaceBouquet_mapClassical, ho_comp, Category.assoc, ho_comp]

theorem d_leg {u : LoopBasis .annulus X.V} {v : LoopBasis t Y.V} {i : Legs t}
    (h : u.IntertwinesLoops v (boundaryWord t i) F) :
    ho (d u) ≫ ho (FunctionAlgebra.send jetGroupSplitting F) =
      ho (surfaceAlgebras.legHom t i) ≫ ho (d v) := by
  rw [d_mapClassical σ h, mapClassical_leg]

theorem d_rev {u : LoopBasis .annulus X.V} {v : LoopBasis .annulus Y.V}
    (h : u.IntertwinesLoops v inverseAnnulusLoop F) :
    ho (d u) ≫ ho (FunctionAlgebra.send jetGroupSplitting F) =
      ho surfaceAlgebras.revHom ≫ ho (d v) := by
  rw [d_mapClassical σ h, mapClassical_rev]

theorem d_generatorLoop {u : LoopBasis s X.V} {v : LoopBasis s Y.V}
    (h : u.IntertwinesLoops v generatorLoop F) :
    ho (d u) ≫ ho (FunctionAlgebra.send jetGroupSplitting F) = ho (d v) := by
  rw [d_mapClassical σ h, mapClassical_generatorLoop, ho_id, Category.id_comp]

theorem mapScaled_generatorLoop {u : LoopBasis .annulus X.V} {v : LoopBasis .annulus Y.V}
    (h : u.IntertwinesLoops v generatorLoop F) (z : ℂˣ) :
    ho (d u) ≫ ho (FunctionAlgebra.mapScaled jetGroupSplitting F z) =
      ho (surfaceAlgebras.scalingHom z) ≫ ho (d v) := by
  have e := FunctionAlgebra.send_mapScaled jetGroupSplitting F (𝟭 Y.V) z
  rw [Functor.comp_id] at e
  rw [← e, ho_comp, ← Category.assoc, d_generatorLoop σ h, ← ho_comp, d_scaling, ho_comp]

end BouquetVacuum

end

end OAI.CategoryTheory.GroupoidCoefficients

namespace OAI.CategoryTheory.GroupoidCoefficients

noncomputable section

set_option genInjectivity false

open scoped Classical
open Function

open _root_.CategoryTheory OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Graded
  OAI.RepresentationTheory.Algebraic DG OAI.Geometry.Skein.EnhancedSewing
  OAI.Geometry.ExoticSphere.JetCharts

namespace FunctionAlgebra

variable {P N : Type} [Group P] [Group N] {S : DilationGroup P} {R : DilationGroup N}
  {h : PhaseMode}
  (B : GroupSplitting h S R) {X Y : PresentedGroupoid}

def includeInvariant (X : PresentedGroupoid) :
    invariantAlgebra (X.holonomySpace S) →ₐ[ℂ] BigradedDG.Morita.AlgebraCohomology
      (functionAlgebra B X) :=
  (toArrow (invariantIso B X).hom).ring.comp (invariantClass _ _)

theorem includeInvariant_gr {v : invariantAlgebra (X.holonomySpace S)} {i}
    (hv : v.val ∈ (X.holonomySpace S).levelsOfFunctions.component i) :
    BigradedDG.Morita.Homogeneous i (includeInvariant B X v).val :=
  BigradedDG.Morita.JetEvaluation.map_degree (toArrow (invariantIso B X).hom) (invariantClass _ _ v)
    (invariantClass_gr (x := v) hv)

theorem frame_gr (h : PhaseMode) (v : invariantAlgebra (X.holonomySpace (frame h))) :
    BigradedDG.Morita.Homogeneous 0 (includeInvariant (frameGroupSplitting h) X v).val := by
  apply includeInvariant_gr
  have e : loopDegree (0 : ℤ) = 0 := rfl
  rw [← e]
  refine (ParameterSpace.mem_loop_coordinateRing _ _ _).mpr ?_
  intro z x; rw [zpow_zero, one_mul]; rfl

open BigradedDG

theorem ring_class {A D : Morita.DGAlgebra} (f : A ⟶ D) (x : Morita.AlgebraCohomology A) :
    ((toArrow f).ring x).val = mapH (Morita.DGAlgebra.asChain.map f) x.val :=
  Morita.toQuasiFunctor_cohomology (A := A) (B := D) f () () _

theorem ring_comp {A D E : Morita.DGAlgebra} (f : A ⟶ D) (g : D ⟶ E)
    (x : Morita.AlgebraCohomology A) :
    (toArrow (f ≫ g)).ring x = (toArrow g).ring ((toArrow f).ring x) := by
  change ((toArrow (f ≫ g)).ring x).val = ((toArrow g).ring ((toArrow f).ring x)).val
  rw [ring_class, ring_class, ring_class]
  exact congrArg (fun l => l.map x.val)
    (mapH_comp (Morita.DGAlgebra.asChain.map g) (Morita.DGAlgebra.asChain.map f))

/-- A horizontal note has the expected single matrix entry. -/
theorem classOf_includeInvariant (v : invariantAlgebra (X.holonomySpace S)) :
    ∃ (a : (functionAlgebra B X).complex) (ha : (functionAlgebra B X).complex.d a = 0),
      (includeInvariant B X v).val = (functionAlgebra B X).complex.cl a ha ∧
      ((functionSystem S).ceAlgebra B X).evalUnit a =
        ((functionSystem S).algebra X).formTensor (B.productGroup X.V) 1 v.val := by
  let f := Morita.DGAlgebra.asChain.map (invariantIso B X).hom
  let a := invariantMap (B.productGroup X.V) _ v
  refine ⟨f.map a, ?_, ?_, ?_⟩
  · exact (f.comm a).symm.trans ((congrArg f.map (invariantMap_cycle v)).trans (map_zero _))
  · exact (ring_class (invariantIso B X).hom (invariantClass _ _ v)).trans
      (mapH_cl f (invariantMap_cycle v))
  · exact ((functionSystem S).ceAlgebra B X).evalUnit_invariantIso a

theorem includeInvariant_eq (v : invariantAlgebra (X.holonomySpace S)) :
    includeInvariant B X v =
      (toArrow (invariantIso B X).hom).ring (invariantClass _ _ v) := rfl

private theorem low {P' N' G G' : Type}
    [Group P'] [Group N'] [Group G] [Group G']
    {S' : DilationGroup P'} {R' : DilationGroup N'}
    {O : CoordinateRing G} {O' : CoordinateRing G'}
    {C : SemidirectProduct S R O} {C' : SemidirectProduct S' R' O'} {X : ParameterSpace S}
      {Y : ParameterSpace S'}
    (c : C.Map C') (f : X.Map Y c.p) (v : invariantAlgebra Y) :
    (toArrow (ceAlgebraHom c f)).ring (invariantClass _ _ v) =
      invariantClass _ _ (invariantAlgebraMap f v) :=
  cePullback_invariantClass c f v

theorem includeInvariant_send (F : X.V ⥤ Y.V) (v : invariantAlgebra (X.holonomySpace S)) :
    (toArrow (send B F)).ring (includeInvariant B X v) =
      includeInvariant B Y (invariantAlgebraMap (PresentedGroupoid.pullback S F) v) := by
  rw [includeInvariant_eq B (X := X) v, ← ring_comp, invariantIso_send, ring_comp]
  exact congrArg (toArrow (invariantIso B Y).hom).ring (low ((GroupMap.id B).mapProduct F.obj)
      (PresentedGroupoid.pullback S F) v)

theorem includeInvariant_extendGroup (v : invariantAlgebra (X.holonomySpace (frame h))) :
    (toArrow (extendGroup B X)).ring (includeInvariant (frameGroupSplitting h) X v) =
      includeInvariant B X (invariantAlgebraMap (X.changeGroup (GroupMap.base B).arrow) v) := by
  rw [includeInvariant_eq (frameGroupSplitting h) (X := X) v, ← ring_comp, invariantIso_extendGroup,
      ring_comp]
  exact congrArg (toArrow (invariantIso B X).hom).ring (low ((GroupMap.base B).mapProduct id)
      (X.changeGroup (GroupMap.base B).arrow) v)

end FunctionAlgebra

namespace BouquetVacuum
open PresentedGroupoid FunctionAlgebra

variable {X : PresentedGroupoid} {s : Surface}

def pullInvariant (u : LoopBasis s X.V) (v : invariantAlgebra (gaugeAction s)) :
    invariantAlgebra (X.holonomySpace GL2Jet.dilationGroup) :=
  invariantAlgebraMap (pullback GL2Jet.dilationGroup u.basisFunctor)
    (invariantAlgebraMap (restrict s) v)

def coordinateClass (s : Surface) :
    invariantAlgebra (gaugeAction s) →ₐ[ℂ] BigradedDG.Morita.AlgebraCohomology
      (surfaceAlgebras.algebra s) :=
  invariantClass GL2Jet.split (gaugeAction s)

theorem surfaceBouquet_coordinateClass (v : invariantAlgebra (gaugeAction s)) :
    (toArrow (surfaceBouquetIso s).hom).ring (coordinateClass s v) =
      includeInvariant jetGroupSplitting (surfaceBouquet s) (invariantAlgebraMap
          (restrict s) v) := by
  have h : (toArrow (classicalIso s).hom).ring (coordinateClass s v) =
      invariantClass _ _ (invariantAlgebraMap (restrict s) v) :=
    FunctionAlgebra.low (single s) (restrict s) v
  rw [surfaceBouquetIso, Iso.trans_hom, ring_comp, h, includeInvariant_eq]
  try rfl

theorem d_coordinateClass (u : LoopBasis s X.V) (v : invariantAlgebra (gaugeAction s)) :
    (toArrow (d u)).ring (coordinateClass s v) = includeInvariant jetGroupSplitting X
      (pullInvariant u v) := by
  rw [d, ring_comp, surfaceBouquet_coordinateClass]
  exact includeInvariant_send jetGroupSplitting u.basisFunctor (invariantAlgebraMap (restrict s) v)

abbrev EvaluatesTo (v : invariantAlgebra (gaugeAction s)) (r : (Edges s → GL2.G) → ℂ) :=
  ∀ x, (gaugeAction s).eval x v.val = r (jetGroupSplitting.base ∘ x)

/-- The horizontal note restricted to the frame. -/
def restrictInvariant (u : LoopBasis s X.V) (v : invariantAlgebra (gaugeAction s)) :
    invariantAlgebra (X.holonomySpace (frame .lifted)) :=
  invariantAlgebraMap (X.changeGroup (GroupMap.into jetGroupSplitting).arrow) (pullInvariant u v)

theorem eval_pullInvariant (u : LoopBasis s X.V) (v : invariantAlgebra (gaugeAction s)) (x) :
    (X.holonomySpace GL2Jet.dilationGroup).eval x (pullInvariant u v).val =
      (gaugeAction s).eval (fun i => X.pathProduct x (u.e i)) v.val := by
  have e : pullback GL2Jet.dilationGroup u.basisFunctor x = (fun i => X.pathProduct x (u.e i)) :=
    funext fun i => congrArg (X.pathProduct x) (u.basisFunctor_edge i)
  rw [← e]
  rfl

theorem EvaluatesTo.eval_restrictInvariant {v : invariantAlgebra (gaugeAction s)} {r}
    (h : EvaluatesTo v r)
    (u : LoopBasis s X.V) (x) :
    (X.holonomySpace (frame .lifted)).eval x (restrictInvariant u v).val =
      r (fun i => X.pathProduct x (u.e i)) := by
  change (X.holonomySpace GL2Jet.dilationGroup).eval (jetGroupSplitting.con ∘ x)
    (pullInvariant u v).val = _
  erw [eval_pullInvariant, h]
  exact congrArg r (funext fun i => (congrArg jetGroupSplitting.base
    (X.pathProduct_map jetGroupSplitting.con x (u.e i))).trans (jetGroupSplitting.base_con _))

theorem EvaluatesTo.image_invariant {v : invariantAlgebra (gaugeAction s)} {r} (h : EvaluatesTo v r)
    (u : LoopBasis s X.V) :
    (toArrow (FunctionAlgebra.extendGroup jetGroupSplitting X)).ring
        (includeInvariant (frameGroupSplitting .lifted) X (restrictInvariant u v)) =
      (toArrow (d u)).ring (coordinateClass s v) := by
  rw [includeInvariant_extendGroup, d_coordinateClass]
  exact congrArg (includeInvariant jetGroupSplitting X)
    (Subtype.ext ((X.holonomySpace GL2Jet.dilationGroup).eval_ext (fun x =>
    (h.eval_restrictInvariant u (jetGroupSplitting.base ∘ x)).trans
      (Eq.trans (congrArg r (funext fun i => X.pathProduct_map jetGroupSplitting.base x (u.e i)))
      ((eval_pullInvariant u v x).trans (h _)).symm))))

def Represented (u : LoopBasis s X.V) (x : BigradedDG.Morita.AlgebraCohomology
      (surfaceAlgebras.algebra s))
    (r : (Edges s → GL2.G) → ℂ) : Prop :=
  ∃ v : invariantAlgebra (X.holonomySpace (frame .lifted)),
    (∀ y, (X.holonomySpace (frame .lifted)).eval y v.val = r (fun i => X.pathProduct y (u.e i))) ∧
    (toArrow (FunctionAlgebra.extendGroup jetGroupSplitting X)).ring
      (includeInvariant (frameGroupSplitting .lifted) X v) =
      (toArrow (d u)).ring x

theorem EvaluatesTo.represented {v : invariantAlgebra (gaugeAction s)} {r} (h : EvaluatesTo v r)
    (u : LoopBasis s X.V) :
    Represented u (coordinateClass s v) r :=
  ⟨_, h.eval_restrictInvariant u, h.image_invariant u⟩

theorem represented_t (u : LoopBasis .annulus X.V) :
    Represented u (surfaceAlgebras.legSeries .annulus 0).constantTerm
      (fun g => traceProduct (g 0)) := by
  have e :
      (surfaceAlgebras.legSeries .annulus 0).constantTerm = coordinateClass .annulus
        (parameterInvariant .annulus 0 0) :=
    surfaceAlgebras_projection .annulus 0 0
  rw [e]
  refine EvaluatesTo.represented ?_ u
  intro x
  rw [parameterInvariant_val]
  exact mark_const .annulus 0 x

theorem represented_b (u : LoopBasis .pants X.V) :
    Represented u surfaceAlgebras.mixedTrace (fun g => mixedTrace (g 0) (g 1)) :=
  EvaluatesTo.represented (v := mixedTraceInvariant .pants) (r := fun g => mixedTrace (g 0) (g 1))
    (fun x => b_const .pants x) u

end BouquetVacuum

end

end OAI.CategoryTheory.GroupoidCoefficients
