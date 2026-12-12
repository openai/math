import OAI.Geometry.Skein.SignedDisk.Sectors
import OAI.Geometry.Skein.TangleCategory

/-!
Comparison on closed tangles extends to open tangles through closure isomorphisms compatible with
stacking and juxtaposition.
-/

open scoped OAI.CategoryTheory.BigradedDG.Morita

namespace OAI.Geometry.Skein.SignedDisk

noncomputable section

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open TangleCategory Skein

def yc (x : Manifold.Collars.DiskPoint) : ℝ := x.val 0

def vertical : Skein.Euclidean 2 := EuclideanSpace.single 1 (1 : ℝ)

structure Ordered (p : Configuration Manifold.Collars.planeDisk) where
  n : ℕ
  atIndex : Fin n → Manifold.Collars.DiskPoint
  hits : ∀ x, x ∈ p.sites ↔ x ∈ Set.range atIndex
  inc : StrictMono (yc ∘ atIndex)
  positiveFraming (x) (h : x ∈ p.sites) :
    let v := p.atSite x h vertical
    0 < v 0 ∧ v 1 = 0

structure OrderedConfig where
  config : Configuration Manifold.Collars.planeDisk
  ord : Ordered config

def OrderedConfig.nil : OrderedConfig where
  config := emptyConfig _
  ord := ⟨0, Fin.elim0, fun x => ⟨fun h => (Finset.notMem_empty x h).elim,
    by rintro ⟨i,_⟩; exact Fin.elim0 i⟩,
    fun {a} => Fin.elim0 a, fun x h => (Finset.notMem_empty x h).elim⟩

def OrderedConfig.sign (p : OrderedConfig) : Fin p.ord.n → Bool :=
  positiveAt p.config ∘ p.ord.atIndex

def OrderedConfig.boundaryList (p : OrderedConfig) : BoundaryList :=
  List.ofFn fun i => SignedPoint.single (p.sign i)

abbrev BoundarySite (p q : OrderedConfig) := spanSite Manifold.Collars.planeDisk p.config q.config

abbrev DiskTangle (p q : OrderedConfig) := (BoundarySite p q).obj

abbrev ClosedTangle := DiskTangle .nil .nil

def emptyTangle : ClosedTangle := TangleCategory.emptyTangle Manifold.Collars.planeDisk

def IsAffineDisk (s : Manifold.Collars.OrientedEmbedding Manifold.Collars.planeDisk
      Manifold.Collars.planeDisk) :
    Prop :=
  ∃ c : Skein.Euclidean 2, ∃ r : ℝ, 0 < r ∧ ∀ x : Manifold.Collars.DiskPoint,
    (s.f x : Manifold.Collars.DiskPoint).val = c + r • x.val

structure OrderedPair extends SplitPlace Manifold.Collars.planeDisk Manifold.Collars.planeDisk Manifold.Collars.planeDisk where
  lo : IsAffineDisk l
  hi : IsAffineDisk r
  order (x y) : yc (l.f x) < yc (r.f y)

structure Juxtaposition (T : TangleOperations) where
  orderedConfig (e : OrderedPair) (p q : OrderedConfig) : Ordered (T.union e.toSplitPlace p.config q.config)
  merge (e : OrderedPair) (p q : OrderedConfig) :
    (OrderedConfig.mk _ (orderedConfig e p q)).boundaryList = p.boundaryList ++ q.boundaryList

variable {T : TangleOperations}

def Juxtaposition.cat (J : Juxtaposition T) (e : OrderedPair) (p q : OrderedConfig) :
    OrderedConfig :=
  ⟨_, J.orderedConfig e p q⟩

inductive Composition (J : Juxtaposition T) :
    OrderedConfig → OrderedConfig → OrderedConfig → OrderedConfig → OrderedConfig → OrderedConfig →
      Type
| stack (p q r) : Composition J p q q r p r
| beside (e : OrderedPair) (p q r s) :
  Composition J p q r s (J.cat e p r) (J.cat e q s)

abbrev Sector.field (F : Sector) (p q : OrderedConfig) := F.cell p.boundaryList q.boundaryList

namespace Composition

variable {J : Juxtaposition T} {p q r s i j : OrderedConfig}

def actual :
    Composition J p q r s i j → BinaryPlacement (BoundarySite p q) (BoundarySite r s)
      (BoundarySite i j)
| .stack _ _ _ => T.stack ..
| .beside e p q r s => T.beside e.toSplitPlace p.config q.config r.config s.config

def act (m : Composition J p q r s i j) : DiskTangle p q → DiskTangle r s → DiskTangle i j :=
  m.actual.obj

def functor (F : Sector) : Composition J p q r s i j →
    (F.field p q).tensorProduct (F.field r s) ⥤₀ F.field i j
| .stack _ _ _ => F.stack ..
| .beside e p q r s => by
  unfold Sector.field Juxtaposition.cat
  rw [J.merge e p r, J.merge e q s]
  exact F.beside ..

end Composition

end

end OAI.Geometry.Skein.SignedDisk

namespace OAI.Geometry.Skein.SignedDisk

noncomputable section

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open TangleCategory Skein

structure TangleAction (K : BallOperations) (T : TangleOperations) (F : Sector) where
  juxtaposition : Juxtaposition T
  obj {p q} : DiskTangle p q → F.field p q
  gen (p q) : (F.field p q).Generates obj
  eval {p q} {a b : DiskTangle p q} :
    UnlabelledFilm K a b → (F.field p q).cohomology (obj a) (obj b)
  loc {p q} {a b : DiskTangle p q} (f : UnlabelledFilm K a b) :
    Morita.Homogeneous (degree f.val) (eval f)
  unit (p) : (F.field p p).Iso (F.through p.boundaryList)
    (obj (p := p) (q := p) (T.unit p.config))
  chainIso {p q r s i j} (m : Composition juxtaposition p q r s i j) (a b) :
    (F.field i j).Iso ((m.functor F).obj (obj a, obj b)) (obj (m.act a b))

namespace TangleAction

variable {K : BallOperations} {T : TangleOperations} {F : Sector}
variable (V : TangleAction K T F) {p q r s i j : OrderedConfig}

abbrev h (a b : DiskTangle p q) := (F.field p q).cohomology (V.obj a) (V.obj b)

abbrev one (a : DiskTangle p q) : V.h a a := (F.field p q).one _

def act (m : Composition V.juxtaposition p q r s i j)
    {a a' : DiskTangle p q} {b b' : DiskTangle r s}
    (x : V.h a a') (y : V.h b b') :
    V.h (m.act a b) (m.act a' b') :=
  (V.chainIso m a' b').val ⋄
    Morita.BundledCategory.StrictFunctor.mapCohomology₂ (m.functor F) x y ⋄
    (V.chainIso m a b).inv

end TangleAction

end

end OAI.Geometry.Skein.SignedDisk

namespace OAI.Geometry.Skein.SignedDisk

noncomputable section

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open TangleCategory Skein

variable {K : BallOperations} {F : Sector}

/-- Ordinary disk marking. -/
structure TangleComparison (c : FilmComposition K) (z : Placements K)
    (V : TangleAction K z.toTangleOperations F) where
  equiv {p q} {a b : DiskTangle p q} : TangleCategory.Hom K a b ≃ₗ[ℂ] V.h a b
  graded {p q} {a b : DiskTangle p q} (g) (x : TangleCategory.Hom K a b) :
    Homogeneous g x ↔ Morita.Homogeneous g (equiv x)
  one {p q} (a : DiskTangle p q) : equiv (c.id a) = V.one a
  clear {p q} {a b : DiskTangle p q} (w : UnlabelledFilm K a b) :
    equiv (mkClass w.val) = V.eval w
  comp {p q} {a b d : DiskTangle p q} (y : TangleCategory.Hom K b d) (x : TangleCategory.Hom K a b) :
    equiv (c.comp y x) = equiv y ⋄ equiv x
  act {p q r s i j} (m : Composition V.juxtaposition p q r s i j)
      {a b : DiskTangle p q} {d e : DiskTangle r s} (x : TangleCategory.Hom K a b) (y : TangleCategory.Hom K d e) :
    equiv (z.two m.actual x y) = V.act m (equiv x) (equiv y)

end

end OAI.Geometry.Skein.SignedDisk

namespace OAI.Geometry.Skein.SignedDisk

noncomputable section

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open TangleCategory Skein

variable {K : BallOperations} {F : Sector}

structure ComparisonRelation (c : FilmComposition K) (z : Placements K)
    (V : TangleAction K z.toTangleOperations F) where
  Rel {p q} {a b : DiskTangle p q} : TangleCategory.Hom K a b → V.h a b → Prop
  unit {p q} (a : DiskTangle p q) : Rel (c.id a) (V.one a)
  clear {p q} {a b : DiskTangle p q} (w : UnlabelledFilm K a b) :
    Rel (mkClass w.val) (V.eval w)
  comp {p q} {a b d : DiskTangle p q} {x : TangleCategory.Hom K a b} {x'}
    {y : TangleCategory.Hom K b d} {y'} : Rel y y' → Rel x x' →
    Rel (c.comp y x) (y' ⋄ x')
  act {p q r s i j} (m : Composition V.juxtaposition p q r s i j)
    {a b : DiskTangle p q} {x : TangleCategory.Hom K a b} {x'}
    {d e : DiskTangle r s} {y : TangleCategory.Hom K d e} {y'} :
    Rel x x' → Rel y y' →
    Rel (z.two m.actual x y) (V.act m x' y')

structure ClosureIso (c : FilmComposition K) (z : Placements K)
    (V : TangleAction K z.toTangleOperations F)
    {p q} (a b : DiskTangle p q) where
  y : ClosedTangle
  skeinEquiv : TangleCategory.Hom K a b ≃ₗ[ℂ] TangleCategory.Hom K SignedDisk.emptyTangle y
  modelEquiv : V.h a b ≃ₗ[ℂ] V.h SignedDisk.emptyTangle y
  δ : Degree
  skeinDegree (g) (x) : Homogeneous g x ↔ Homogeneous (g+δ) (skeinEquiv x)
  modelDegree (g) (x) : Morita.Homogeneous g x ↔ Morita.Homogeneous (g+δ) (modelEquiv x)
  reflects (R : ComparisonRelation c z V) (x t) :
    R.Rel x t ↔ R.Rel (skeinEquiv x) (modelEquiv t)

abbrev HasClosures (c : FilmComposition K) (z : Placements K)
    (V : TangleAction K z.toTangleOperations F) :=
  ∀ {p q} (a b : DiskTangle p q), ClosureIso c z V a b

end

end OAI.Geometry.Skein.SignedDisk

namespace OAI.Geometry.Skein.SignedDisk

noncomputable section

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open TangleCategory Skein

variable {K : BallOperations} {F : Sector}

/-- States intertwine clear action and x-stack. -/
structure ClosedComparison (c : FilmComposition K) (z : Placements K)
    (V : TangleAction K z.toTangleOperations F) where
  equiv (a : ClosedTangle) : TangleCategory.Hom K SignedDisk.emptyTangle a ≃ₗ[ℂ] V.h SignedDisk.emptyTangle a
  graded (a) (g) (x) : Homogeneous g x ↔ Morita.Homogeneous g (equiv a x)
  unit : equiv _ (c.id SignedDisk.emptyTangle) = V.one _
  postcomp {a b : ClosedTangle} (w : UnlabelledFilm K a b) (x) :
    equiv _ (c.comp (mkClass w.val) x) = V.eval w ⋄ equiv _ x

  stack :
    let m : Composition V.juxtaposition .nil .nil .nil .nil .nil .nil := .stack ..
    ∃ w : UnlabelledFilm K SignedDisk.emptyTangle (m.act SignedDisk.emptyTangle SignedDisk.emptyTangle),
      w.val.val.w = 0 ∧ ∀ (a b : ClosedTangle) x y,
        equiv _ (c.comp (z.two m.actual x y) (mkClass w.val)) =
          V.act m (equiv a x) (equiv b y) ⋄ V.eval w

end

end OAI.Geometry.Skein.SignedDisk

namespace OAI.Geometry.Skein.SignedDisk

noncomputable section

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open TangleCategory Skein

variable {K : BallOperations} {F : Sector}
variable (c : FilmComposition K) (z : Placements K) (V : TangleAction K z.toTangleOperations F)
variable {p q r s i j : OrderedConfig}

structure Closure (z : Placements K) (V : TangleAction K z.toTangleOperations F)
    (p q : OrderedConfig) where
  obj : DiskTangle p q → ClosedTangle
  mapSkein {a b : DiskTangle p q} : TangleCategory.Hom K a b → TangleCategory.Hom K (obj a) (obj b)
  mapModel {a b : DiskTangle p q} : V.h a b → V.h (obj a) (obj b)

def Closure.base : Closure z V .nil .nil where
  obj := id
  mapSkein := id
  mapModel := id

variable {z V}

def Closure.left (L : Closure z V i j) (m : Composition V.juxtaposition p q r s i j)
    (d : DiskTangle r s) : Closure z V p q where
  obj a := L.obj (m.act a d)
  mapSkein x := L.mapSkein (z.two m.actual x (c.id d))
  mapModel x := L.mapModel (V.act m x (V.one d))

def Closure.right (L : Closure z V i j) (m : Composition V.juxtaposition p q r s i j)
    (d : DiskTangle p q) : Closure z V r s where
  obj a := L.obj (m.act d a)
  mapSkein x := L.mapSkein (z.two m.actual (c.id d) x)
  mapModel x := L.mapModel (V.act m (V.one d) x)

inductive GeneratedClosure : {p q : OrderedConfig} → Closure z V p q → Prop
| base : GeneratedClosure (Closure.base z V)
| left {p q r s i j : OrderedConfig} {L : Closure z V i j} (o : GeneratedClosure L)
    (m : Composition V.juxtaposition p q r s i j) (d : DiskTangle r s) :
    GeneratedClosure (L.left c m d)
| right {p q r s i j : OrderedConfig} {L : Closure z V i j} (o : GeneratedClosure L)
    (m : Composition V.juxtaposition p q r s i j) (d : DiskTangle p q) :
    GeneratedClosure (L.right c m d)

structure Closure.Functorial (L : Closure z V p q) : Prop where
  unit (a) : L.mapSkein (c.id a) = c.id _
  unit' (a) : L.mapModel (V.one a) = V.one _
  comp {a b d : DiskTangle p q} (y : TangleCategory.Hom K b d) (x : TangleCategory.Hom K a b) :
    L.mapSkein (c.comp y x) = c.comp (L.mapSkein y) (L.mapSkein x)
  comp' {a b d : DiskTangle p q} (y : V.h b d) (x : V.h a b) :
    L.mapModel (y ⋄ x) = L.mapModel y ⋄ L.mapModel x
  clear {a b : DiskTangle p q} (w : UnlabelledFilm K a b) :
    ∃ v : UnlabelledFilm K (L.obj a) (L.obj b),
      L.mapSkein (mkClass w.val) = mkClass v.val ∧ L.mapModel (V.eval w) = V.eval v

/-- Extraction identity, including act on arbitrary closed states. -/
def Closure.FactorsOnClosed (L : Closure z V .nil .nil) : Prop :=
  let m : Composition V.juxtaposition .nil .nil .nil .nil .nil .nil := .stack ..
  ∀ a : ClosedTangle, ∀ w : UnlabelledFilm K SignedDisk.emptyTangle
    (m.act SignedDisk.emptyTangle SignedDisk.emptyTangle), w.val.val.w = 0 →
    ∃ b : ClosedTangle, ∃ v : UnlabelledFilm K (L.obj SignedDisk.emptyTangle) b,
      ∃ u : UnlabelledFilm K (m.act a b) (L.obj a),
      (∀ x : TangleCategory.Hom K SignedDisk.emptyTangle a, ∀ y :
          TangleCategory.Hom K SignedDisk.emptyTangle (L.obj SignedDisk.emptyTangle),
        c.comp (L.mapSkein x) y =
          c.comp (mkClass u.val)
            (c.comp (z.two m.actual x (c.comp (mkClass v.val) y)) (mkClass w.val))) ∧
      (∀ x : V.h SignedDisk.emptyTangle a, ∀ y : V.h SignedDisk.emptyTangle
          (L.obj SignedDisk.emptyTangle),
        L.mapModel x ⋄ y =
          V.eval u ⋄ (V.act m x (V.eval v ⋄ y) ⋄ V.eval w))

def Factors (m : Composition V.juxtaposition p q r s i j) : Prop :=
  (∀ {a a' : DiskTangle p q} {b b' : DiskTangle r s} (x : TangleCategory.Hom K a a')
      (y : TangleCategory.Hom K b b'),
     z.two m.actual x y =
       c.comp (z.two m.actual x (c.id b')) (z.two m.actual (c.id a) y)) ∧
  (∀ {a a' : DiskTangle p q} {b b' : DiskTangle r s} (x : V.h a a') (y : V.h b b'),
     V.act m x y =
       V.act m x (V.one b') ⋄ V.act m (V.one a) y)

variable (z V)

structure ClosureLaws : Prop where
  good {p q : OrderedConfig} {L : Closure z V p q} : GeneratedClosure c L → L.Functorial c
  factors {p q r s i j : OrderedConfig} (m : Composition V.juxtaposition p q r s i j) :
    Factors (V := V) (z := z) c m
  loose {L : Closure z V .nil .nil} : GeneratedClosure c L → L.FactorsOnClosed c

end

end OAI.Geometry.Skein.SignedDisk

namespace OAI.Geometry.Skein.SignedDisk

noncomputable section

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open TangleCategory Skein

variable {K : BallOperations} {F : Sector}
variable (c : FilmComposition K) (z : Placements K) (V : TangleAction K z.toTangleOperations F)
variable {p q r s i j : OrderedConfig}

variable {c z V}
variable (J : ClosedComparison c z V) (E : ClosureLaws c z V)

namespace ExtendComparison

variable {a b : DiskTangle p q}

def Test (x : TangleCategory.Hom K a b) (x' : V.h a b) : Prop :=
  ∀ (L : Closure z V p q), GeneratedClosure c L →
    ∀ s, J.equiv _ (c.comp (L.mapSkein x) s) = L.mapModel x' ⋄ J.equiv _ s

include E

lemma testComp {d : DiskTangle p q} {y : TangleCategory.Hom K b d} {y'}
    {x : TangleCategory.Hom K a b} {x'} (hy : Test J y y') (hx : Test J x x') :
    Test J (c.comp y x) (y' ⋄ x') := by
  intro L g s
  rw [(E.good g).comp, c.assoc, hy L g, hx L g, (E.good g).comp', Morita.cohomComp_assoc]

lemma testAct (m : Composition V.juxtaposition p q r s i j)
    {x : TangleCategory.Hom K a b} {x'} {d e : DiskTangle r s} {y : TangleCategory.Hom K d e} {y'}
    (hx : Test J x x') (hy : Test J y y') :
    Test J (z.two m.actual x y) (V.act m x' y') := by
  rw [(E.factors m).1 x y, (E.factors m).2 x' y']
  apply testComp J E
  · intro L g
    exact hx _ (.left g m e)
  · intro L g
    exact hy _ (.right g m a)

def tests (J : ClosedComparison c z V) (E : ClosureLaws c z V) : ComparisonRelation c z V where
  Rel := Test J
  unit _ L g s := by
    rw [(E.good g).unit, c.left, (E.good g).unit']
    exact (Morita.id_cohomComp _).symm
  clear w L g s := by
    obtain ⟨v, f, h⟩ := (E.good g).clear w
    rw [f, h, J.postcomp v]
  comp := testComp J E
  act m := testAct J E m

lemma testState {d : ClosedTangle} (x : TangleCategory.Hom K SignedDisk.emptyTangle d) :
    Test J x (J.equiv _ x) := by
  intro L g y
  obtain ⟨w, k, S⟩ := J.stack
  obtain ⟨e, v, u, h, h'⟩ := E.loose g d w k
  erw [h, h', J.postcomp u]
  erw [S d e, J.postcomp v]

lemma state_iff {d : ClosedTangle} (x : TangleCategory.Hom K SignedDisk.emptyTangle d) (x') :
    (tests J E).Rel x x' ↔ J.equiv _ x = x' := by
  constructor
  · intro t
    have h : J.equiv _ (c.comp x (c.id _)) = x' ⋄ J.equiv _ (c.id SignedDisk.emptyTangle) :=
      t _ .base (c.id _)
    rw [c.right, J.unit] at h
    exact h.trans (Morita.cohomComp_id _)
  · rintro rfl
    exact testState J E x

variable (W : HasClosures c z V)

def equiv : TangleCategory.Hom K a b ≃ₗ[ℂ] V.h a b :=
  let R := W a b
  R.skeinEquiv.trans ((J.equiv _).trans R.modelEquiv.symm)

omit E in
lemma loc (g) (x : TangleCategory.Hom K a b) :
    Homogeneous g x ↔ Morita.Homogeneous g (equiv J W x) := by
  let R := W a b
  rw [R.skeinDegree, R.modelDegree, J.graded]
  change _ ↔ Morita.Homogeneous (g+R.δ) (R.modelEquiv (R.modelEquiv.symm
        (J.equiv _ (R.skeinEquiv x))))
  rw [R.modelEquiv.apply_symm_apply]

lemma graph {x : TangleCategory.Hom K a b} {x'} :
    (tests J E).Rel x x' ↔ equiv J W x = x' := by
  let R := W a b
  rw [R.reflects, state_iff, ← R.modelEquiv.symm_apply_eq]
  rfl

end ExtendComparison

open ExtendComparison

def extendComparison (J : ClosedComparison c z V) (W : HasClosures c z V) (E : ClosureLaws c z V) :
    TangleComparison c z V where
  equiv := equiv J W
  graded := loc J W
  one a := (graph J E W).mp ((tests J E).unit a)
  clear w := (graph J E W).mp ((tests J E).clear w)
  comp _ _ := (graph J E W).mp
    ((tests J E).comp ((graph J E W).mpr rfl) ((graph J E W).mpr rfl))
  act m _ _ _ _ _ _ := (graph J E W).mp
    ((tests J E).act m ((graph J E W).mpr rfl) ((graph J E W).mpr rfl))

end

end OAI.Geometry.Skein.SignedDisk
