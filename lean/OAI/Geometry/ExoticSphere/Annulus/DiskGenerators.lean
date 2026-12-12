import OAI.Geometry.ExoticSphere.Annulus.BaseChangeSquare
import OAI.Geometry.ExoticSphere.Annulus.PlacementFunctor
import OAI.Geometry.ExoticSphere.Annulus.PlanarProjection
import OAI.Geometry.Skein.Cylinder.BasicOperations
import OAI.Geometry.Skein.SignedDisk.WebSector.Generators

/-!
Realize planar matchings by disk generators and use their action to test the comparison of morphism
complexes.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Annulus.ParallelCores.PlanarLines

open Skein.SignedDisk Decomposition Skein.EnhancedSewing Skein.TangleCategory Skein.SpatialAlgebra
  Skein.PhasedTangle Skein.Cylinder
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.MarkedDG _root_.CategoryTheory MonoidalCategory
open Skein.SignedDisk.Generators Skein.SignedDisk.WebSector PageCuts Function

variable {F : GlobalDiagram .bare} (s : IsLocal F)

abbrev stackMatching {Y : Manifold.Collars.OrientedManifold 2} (p q r : Configuration Y) :=
  ordinaryBinary (cylinderOperations.stack p q r)

def stackObject {Y : Manifold.Collars.OrientedManifold 2} (p q r : Configuration Y) :
    EdgeCategory F p q ⊗ EdgeCategory F q r ⟶ EdgeCategory F p r :=
  s.pair (stackMatching p q r)

abbrev ChannelOf (F : GlobalDiagram .bare) (p q : OrderedConfig) := EdgeCategory F p.config q.config

def toBasedTangle {p q : OrderedConfig} (x : BoundaryTangle p.config q.config) :
    DiskTangle p q := x.tangle

def toBoundaryTangle {p q : OrderedConfig} (u : DiskTangle p q) :
    BoundaryTangle p.config q.config :=
  unphasedDecoratedTangle _ u

structure DiskCalibration where
  placementLaws : PlacementLaws s
  pool : GeneratorData
  webModel (p q : OrderedConfig) : PlanarLines.WebModel (ChannelOf F p q) (boundaryGauge p) (boundaryGauge q)
  pack (p q r) : CompatibleWithStack (webModel p q) (webModel q r) (webModel p r)
    (stackObject s p.config q.config r.config)
  line {p q : OrderedConfig} (u : DiskTangle p q) (g : PlanarProjection u.w) (x : PlanarCords p q) :
    RepresentsColorings (cord u) x → (webModel p q).models (toBoundaryTangle u) x

variable {s} {L : EndpointPairings} {p q : OrderedConfig}

lemma toBoundaryTangle_toBasedTangle (x : BoundaryTangle p.config q.config) :
    toBoundaryTangle (toBasedTangle (p := p) (q := q) x) = x :=
  DecoratedTangle.unphased_ext rfl

namespace DiskCalibration
variable (Q : DiskCalibration s)

lemma label (x : BoundaryTangle p.config q.config) (g : PlanarProjection x.tangle.w)
    (w : PlanarCords p q)
    (h : RepresentsColorings (cord (toBasedTangle (p := p) (q := q) x)) w) :
    (Q.webModel p q).models x w := by
  rw [← toBoundaryTangle_toBasedTangle (p := p) (q := q) x]
  exact Q.line _ g w h

lemma identityBand {x : BoundaryTangle p.config p.config} (h : x.tangle.w = productFrame p.config)
    (l : PlanarFeet p.orderedDiagram) :
    (Q.webModel p p).models x (through _) :=
  Q.label x (productFrame_planarProjection (toBasedTangle x) h l) _ (productFrame_settles _ h)

lemma readings {S : Set L.All} {z east} {w e : List L.All} {m}
    (spec : PlanarLines.BoundaryOrder S z east p q w e)
    (x : BoundaryTangle p.config q.config) (g : PlanarProjection x.tangle.w)
      (t : MatchesNearEnds x.tangle.w S z east m) :
    ∃ b, (Q.webModel p q).models x b ∧ RealizesMatching m w e b := by
  let u : DiskTangle p q := toBasedTangle x
  obtain ⟨b, sett, -⟩ := (Q.pool.planar _ ((planarProjection_iff u).mp g).1).1
  exact ⟨b, Q.label x g b sett, (spec.realizesMatching_iff u b sett m).mpr t⟩

end DiskCalibration
end Annulus.ParallelCores.PlanarLines

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Annulus.ParallelCores.PlanarLines

open Skein.SignedDisk Decomposition Skein.EnhancedSewing Skein.TangleCategory Skein.SpatialAlgebra
  Skein.PhasedTangle Skein.Cylinder
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.MarkedDG _root_.CategoryTheory
  Skein.SignedDisk.Generators Skein.SignedDisk.WebSector PageCuts Set

lemma thin_generates (a b : BoundaryDegree) :
    (WebCategory a b).model.Generates (fun x : Matching a b => webObj x.web) :=
  matching_generates a b .special

variable {F : GlobalDiagram .bare} {s : IsLocal F}
variable {M : PortSurface} {L : EndpointPairings} {p : EndpointRows L M} {a : SinglePortEmbedding M}
  {d : ChartCover M}

abbrev portion (F : GlobalDiagram .bare) (p : EndpointRows L M) (d : ChartCover M) (i) :=
  EdgeCategory F (d.pick (p.endpoints false) i) (d.pick (p.endpoints true) i)

abbrev localTangle (p : EndpointRows L M) (d : ChartCover M) (i) :=
  BoundaryTangle (d.pick (p.endpoints false) i) (d.pick (p.endpoints true) i)

structure RepresentsLine (D : LocalOrders p d) (i) (x : localTangle p d i) : Prop where
  web : Nonempty (D i).line
  draw : Balanced p → PlanarProjection x.tangle.w ∧ ZeroLevel x.tangle.w ∧
    SamplesNearEnds x.tangle.w (block p i) (d.pin p i) id

abbrev representingTangle (D : LocalOrders p d) (i) (x : {x // RepresentsLine D i x}) := x.val

namespace DiskCalibration
variable (Q : DiskCalibration s) (ok : p.Compatible) (chk : Checkered (ordinate p a))
  (hold : d.CoversFeet p)
include Q chk

lemma localTangles_generate (D : LocalOrders p d) (i) :
    (portion F p d i).model.Generates (representingTangle D i) := by
  let K := Q.webModel ((D i).key false) ((D i).key true)
  by_cases ok' : Nonempty (D i).line → Balanced p
  · refine fullyFaithful_generates K.fullyFaithful ?_ (thin_generates _ _)
    intro x
    have n : Nonempty (D i).line := ⟨x.web⟩
    obtain ⟨u, price, g, l, t⟩ := localOrder_draw D chk (ok' n) Q.pool i x.web x.circleFree
    exact ⟨⟨toBoundaryTangle u, n, fun _ => ⟨g, l, t⟩⟩, Q.line u g x.web price⟩
  · obtain ⟨n, f⟩ := Classical.not_imp.mp ok'
    rw [CategoryTheory.BigradedDG.Morita.BundledCategory.generates_iff]
    intro x
    exact .of ⟨⟨x, n, fun h => (f h).elim⟩, rfl⟩

def assembledTangles (s : IsLocal F) (hold : d.CoversFeet p) (D : LocalOrders p d)
    (x : ∀ i, {x // RepresentsLine D i x}) : TangleFor p :=
  (d.load p s hold).obj (fun i => representingTangle D i (x i))

lemma assembledTangles_generate (D : LocalOrders p d) :
    (diagramCategory F p).model.Generates (assembledTangles s hold D) :=
  (d.load p s hold).generates (d.dkEquivalence_load p s hold Q.placementLaws).morita.generates
    (Q.localTangles_generate chk D)

def placeTangle (F : GlobalDiagram .bare) (p : EndpointRows L M) (a : SinglePortEmbedding M) :
    diagramCategory F p ⟶ EdgeCategory F (placedConfig p a false) (placedConfig p a true) :=
  placementFunctor a.plateMap rfl rfl F

omit Q chk in
lemma embark_transportsFrame (F : GlobalDiagram .bare) (p : EndpointRows L M)
    (a : SinglePortEmbedding M) (x : TangleFor p) :
    TransportsFrame x.tangle.w a.plateMap ((placeTangle F p a).obj x).tangle.w :=
  placementFunctor_transportsFrame a.plateMap rfl rfl F x

omit chk
lemma embark_fullyFaithful (p : EndpointRows L M) (a : SinglePortEmbedding M) :
    QuasiFullyFaithful (placeTangle F p a) :=
  Q.placementLaws.placementFunctor_fullyFaithful M _ _ _

abbrev OrderedMatchings (K : GlobalOrder p a) :=
  PlanarLines.PlanarMatching p (K.list false) (K.list true)

include ok
lemma localTangles (K : GlobalOrder p a)
    (D : LocalOrders p d) (x : ∀ i, {x // RepresentsLine D i x}) :
    let y := ((placeTangle F p a).obj (assembledTangles s hold D x)).tangle.w
    PlanarProjection y ∧ ∃ m : OrderedMatchings K, MatchesNearEnds y univ
      (placedPoint p a) id m.val := by
  have b := localOrders_balanced D (fun i => (x i).prop.web)
  have g i := (x i).prop.draw b
  exact land_planarMatching K Q.pool ok hold (fun i => (x i).val.tangle.w)
    (fun i => (g i).1) (fun i => (g i).2.1) (fun i => (g i).2.2)
    (d.assemblesFrame p s hold (fun i => (x i).val))
    (toBasedTangle ((placeTangle F p a).obj (assembledTangles s hold D x)))
    (embark_transportsFrame F p a (assembledTangles s hold D x))

omit ok

lemma tags_like {z : L.All → Manifold.Collars.planeDisk.X} {i j : OrderedConfig} {w e : List L.All}
    (scope : PlanarLines.BoundaryOrder univ z id i j w e) (roll : CompleteOrder w e)
    (x y : BoundaryTangle i.config j.config) (m)
    (g : PlanarProjection x.tangle.w) (k : PlanarProjection y.tangle.w)
    (t : MatchesNearEnds x.tangle.w univ z id m) (b : MatchesNearEnds y.tangle.w univ z id m) :
    IsoObjects (ChannelOf F i j) x y := by
  obtain ⟨_, cx, rx⟩ := Q.readings scope x g t
  obtain ⟨_, cy, ry⟩ := Q.readings scope y k b
  obtain ⟨v⟩ := rx.exists_webIso ry roll.nodup roll.all
  exact (Q.webModel i j).iso_of_webIso cx cy v

include ok
include chk
lemma badges_generate {w e}
    (l : OrderedList univ (ordinate p a) false w) (r : OrderedList univ (ordinate p a) true e)
    (f : PlanarLines.PlanarMatching p w e → TangleFor p)
    (h : ∀ m, RealizesPairing p (f m).tangle.w m.val) :
    (diagramCategory F p).model.Generates f := by
  let K := orderOfEmbedding ok a
  obtain rfl := l.unique (K.orderedList false)
  obtain rfl := r.unique (K.orderedList true)
  obtain ⟨t, u⟩ := ChartCover.seeded_coversFeet p a ok
  let D := localOrders ok u
  refine CategoryTheory.BigradedDG.Morita.BundledCategory.generates_iff.mpr
    fun y => ((Q.assembledTangles_generate chk u D).builtFrom y).bind ?_
  rintro _ ⟨x, rfl⟩
  obtain ⟨g, m, tag⟩ := Q.localTangles ok u K D x
  obtain ⟨j, w⟩ := h m a _ (embark_transportsFrame F p a (f m))
  exact CategoryTheory.BigradedDG.Morita.BundledCategory.BuiltFrom.isomorphic (.of ⟨m, rfl⟩)
    (reflect_like (Q.embark_fullyFaithful p a) (Q.tags_like K.boundaryOrder (l.completeOrder r) _ _ _ j g w tag))

lemma planarMatching_exists {w e}
    (l : OrderedList univ (ordinate p a) false w) (r : OrderedList univ (ordinate p a) true e)
    (m : PlanarLines.PlanarMatching p w e) :
    ∃ x : TangleFor p, RealizesPairing p x.tangle.w m.val := by
  obtain ⟨t, u⟩ := ChartCover.seeded_coversFeet p a ok
  let d := ChartCover.seeded a t
  choose x g l k using localOrder_planarMatching (localOrders ok u) chk Q.pool l r m
  have dep := d.assemblesFrame p s u (fun i => toBoundaryTangle (x i))
  exact ⟨_, dep.realizesPairing p ok u g l k⟩

end DiskCalibration
end Annulus.ParallelCores.PlanarLines

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
namespace Annulus.ParallelCores.PlanarLines

open Skein.SignedDisk Decomposition Skein.EnhancedSewing Skein.TangleCategory Skein.SpatialAlgebra
  Skein.PhasedTangle Skein.Cylinder
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.MarkedDG _root_.CategoryTheory PageCuts

variable {F : GlobalDiagram .bare} {s : IsLocal F}
variable {L : EndpointPairings} {C C' : SeparatingDiagram L}

def outRow (d ν μ : Bool) := cond d ν μ

def inRow (d ν μ : Bool) := cond d μ ν

/-- Basic data. -/
structure StackingCategories where
  A : Bool → Bool → MarkedDG
  side : Bool → Bool → MarkedDG
  v (d ν) : (side d ν).Obj
  serve (d ν μ) : A ν μ ⟶ side d (outRow d ν μ)
  Z : MarkedDG
  boundaryObject : Bool → Z.Obj

variable {P P' : StackingCategories}

structure StackingMap (P P' : StackingCategories) where
  act (ν μ) : P.A ν μ ⟶ P'.A ν μ
  onSide (d ν) : P.side d ν ⟶ P'.side d ν
  stackHom : P.Z ⟶ P'.Z

/-- Need naturality at diagonals. -/
def StackingMap.Bent (R : StackingMap P P') : Prop :=
  ∀ d ν, NaturallyIso (R.act ν ν ≫ P'.serve d ν ν)
    (P.serve d ν ν ≫ R.onSide d (outRow d ν ν))

def StackingCategories.actionSquare (P : StackingCategories) : ActionSquare where
  A := P.A false true
  X := P.side true false
  Y := P.side false true
  Z := P.Z
  s := P.serve true false true
  t := P.serve false false true
  x := P.v true false
  y := P.v false true
  start := P.boundaryObject false
  stop := P.boundaryObject true

def StackingMap.squareMap (R : StackingMap P P') : SquareMap P.actionSquare P'.actionSquare :=
  ⟨R.act false true, R.onSide true false, R.onSide false true, R.stackHom⟩

structure TangleRealization (F : GlobalDiagram .bare) (C : SeparatingDiagram L)
    (P : StackingCategories) where
  read (ν μ) : P.A ν μ ⟶ EdgeCategory F (C.endpoints.endpoints ν) (C.endpoints.endpoints μ)
  fullyFaithful (ν μ) : QuasiFullyFaithful (read ν μ)
  surj (ν μ) : Function.Surjective (read ν μ).obj

abbrev OneSidedCategory (F : GlobalDiagram .bare) (d : Bool)
    (p : Configuration Manifold.Collars.planeDisk) :=
  EdgeCategory F (cond d p (emptyConfig Manifold.Collars.planeDisk))
    (cond d (emptyConfig Manifold.Collars.planeDisk) p)

def TangleRealization.placeReadout (D : TangleRealization F C P)
    (a : SinglePortEmbedding C.cutSurface) (ν μ) :
    P.A ν μ ⟶ EdgeCategory F (placedConfig C.endpoints a ν) (placedConfig C.endpoints a μ) :=
  D.read ν μ ≫ placementFunctor a.plateMap rfl rfl F

/-- Stack with fixed vertex. -/
def actionFunctor (s : IsLocal F) (b : Bool → Configuration Manifold.Collars.planeDisk)
    (d ν μ : Bool) :
    (OneSidedCategory F d (b (inRow d ν μ))).Obj →
      (EdgeCategory F (b ν) (b μ) ⟶ OneSidedCategory F d (b (outRow d ν μ))) :=
  match d with
  | false => fun x => factorR x _ ≫ stackObject s _ _ _
  | true => fun x => factorL _ x ≫ stackObject s _ _ _

structure SideCalibration (s : IsLocal F) (D : TangleRealization F C P) (d : Bool) where
  mergedPort : SinglePortEmbedding C.cutSurface
  merge (ν) : P.side d ν ⟶ OneSidedCategory F d (placedConfig C.endpoints mergedPort ν)
  fullyFaithful (ν) : QuasiFullyFaithful (merge ν)
  tag (ν) : let w := ((merge ν).obj (P.v d ν)).tangle.w
            PlanarProjection w ∧ MatchesNearEnds w {x | x.1 = ν} (placedPoint C.endpoints mergedPort) (fun _ => !d)
              (baseChangeMapPair L d)
  square (ν μ) : NaturallyIso
    (P.serve d ν μ ≫ merge (outRow d ν μ))
    (D.placeReadout mergedPort ν μ ≫ actionFunctor s (placedConfig C.endpoints mergedPort) d ν μ
      ((merge _).obj (P.v _ _)))

structure ReadoutCompatibility (D : TangleRealization F C P) (D' : TangleRealization F C' P')
    (R : StackingMap P P') (c : DiagramEmbedding C C') : Prop where
  row_eq (ν) : pushConfig c.port.inc (C.endpoints.endpoints ν) = C'.endpoints.endpoints ν
  square (ν μ) : R.act ν μ ≫ D'.read ν μ =
    D.read ν μ ≫ placementFunctor c.port.inc (row_eq ν) (row_eq μ) F

def RepresentsMatching (D : TangleRealization F C P) (x : (P.A false true).Obj)
    (m : Pairing L.All) :
    Prop :=
  RealizesPairing C.endpoints ((D.read false true).obj x).tangle.w m

def RealizesThrough (D : TangleRealization F C P) (ν : Bool) (x : (P.A ν ν).Obj) : Prop :=
  ((D.read ν ν).obj x).tangle.w = productFrame (C.endpoints.endpoints ν)

lemma TangleRealization.realizesThrough (D : TangleRealization F C P) (ν : Bool) :
    ∃ x, RealizesThrough D ν x := by
  obtain ⟨x, h⟩ := D.surj ν ν (identityBand (C.endpoints.endpoints ν)).act
  exact ⟨x, by unfold RealizesThrough; rw [h, identityBand_productFrame]⟩

namespace ReadoutCompatibility

variable {D : TangleRealization F C P} {D' : TangleRealization F C' P'} {R : StackingMap P P'}
    {c : DiagramEmbedding C C'} (k : ReadoutCompatibility D D' R c)
include k

lemma fullyFaithful (w : PlacementLaws s) (ν μ) : QuasiFullyFaithful (R.act ν μ) := by
  apply (D'.fullyFaithful ν μ).of_comp
  rw [k.square]
  exact (D.fullyFaithful ν μ).comp (w.placementFunctor_to C.cutSurface C'.cutSurface _
    (C'.sectorMerge false).mergedPort.plateMap _ _)

lemma transportsFrame (ν μ x) :
    TransportsFrame ((D.read ν μ).obj x).tangle.w c.port.inc
      ((D'.read ν μ).obj ((R.act ν μ).obj x)).tangle.w := by
  change TransportsFrame _ _ (((R.act ν μ ≫ D'.read ν μ).obj x).tangle.w)
  rw [k.square]
  exact placementFunctor_transportsFrame _ (k.row_eq ν) (k.row_eq μ) F _

lemma representsMatching (hc : c.Compatible) {x m} (h : RepresentsMatching D x m) :
    RepresentsMatching D' ((R.act false true).obj x) m :=
  RealizesPairing.stepUp hc h (k.transportsFrame ..)

lemma realizesThrough {ν x} (h : RealizesThrough D ν x) :
    RealizesThrough D' ν ((R.act ν ν).obj x) := by
  have f := k.transportsFrame ν ν x
  rw [h] at f
  exact f.productFrame_send.trans (congrArg productFrame (k.row_eq ν))

end ReadoutCompatibility

namespace TangleRealization
variable (D : TangleRealization F C P) (a : SinglePortEmbedding C.cutSurface)

lemma transportsFrame (ν μ x) :
    TransportsFrame ((D.read ν μ).obj x).tangle.w a.plateMap
      ((D.placeReadout a ν μ).obj x).tangle.w :=
  placementFunctor_transportsFrame _ rfl rfl F _

lemma deliver_fullyFaithful (w : PlacementLaws s) (ν μ) :
    QuasiFullyFaithful (D.placeReadout a ν μ) :=
  (D.fullyFaithful ν μ).comp (w.placementFunctor_fullyFaithful C.cutSurface _ _ _)

variable {a} (K : GlobalOrder C.endpoints a) (Q : DiskCalibration s)

def localWebModel (ν μ) : WebModel (P.A ν μ) (boundaryGauge (K.key ν)) (boundaryGauge (K.key μ)) :=
  (Q.webModel ..).pre (D.deliver_fullyFaithful a Q.placementLaws ν μ)

lemma exists_matching_web {x m} (h : RepresentsMatching D x m) :
    ∃ w, (D.localWebModel K Q false true).models x w ∧
      RealizesMatching m (K.list false) (K.list true) w :=
  let ⟨g, t⟩ := h a _ (D.transportsFrame a _ _ _)
  Q.readings K.boundaryOrder _ g t

lemma productFrame_mark {ν x} (h : RealizesThrough D ν x) :
    (D.localWebModel K Q ν ν).models x (WebSector.through _) := by
  have f := D.transportsFrame a ν ν x
  rw [h] at f
  exact Q.identityBand f.productFrame_send (K.level ν)

variable {I : Type}

def familyCalibration {m : I → Pairing L.All} {x}
    (h : ∀ i, RepresentsMatching D (x i) (m i)) :
    WebCalibration x m (Nat.card (L.Leg false)) (Nat.card (L.Leg true)) :=
  { p := _
    q := _
    p_n := (K.length _).symm.trans (K.orderedList _).length_full
    q_n := (K.length _).symm.trans (K.orderedList _).length_full
    w := K.list false
    e := K.list true
    completeOrder := (K.orderedList _).completeOrder (K.orderedList _)
    web := fun i => (D.exists_matching_web K Q (h i)).choose
    realizesMatching := fun i => (D.exists_matching_web K Q (h i)).choose_spec.2
    K := D.localWebModel K Q false true
    mark := fun i => (D.exists_matching_web K Q (h i)).choose_spec.1 }

variable (ok : C.endpoints.Compatible) (chk : Checkered (ordinate C.endpoints a))
  {w e} (l : OrderedList Set.univ (ordinate C.endpoints a) false w)
  (r : OrderedList Set.univ (ordinate C.endpoints a) true e)
include Q ok chk l r

lemma exists_representing_tangle (m : PlanarLines.PlanarMatching C.endpoints w e) :
    ∃ x, RepresentsMatching D x m.val :=
  let ⟨y, h⟩ := Q.planarMatching_exists ok chk l r m
  let ⟨x, hx⟩ := D.surj false true y
  ⟨x, by unfold RepresentsMatching; rw [hx]; exact h⟩

lemma generates (x : PlanarLines.PlanarMatching C.endpoints w e → (P.A false true).Obj)
    (h : ∀ m, RepresentsMatching D (x m) m.val) :
    (P.A false true).model.Generates x :=
  fullyFaithful_generates (D.fullyFaithful _ _)
    (fun i => ⟨i, ⟨CategoryTheory.BigradedDG.Morita.CohomologyIso.refl ..⟩⟩)
    (Q.badges_generate ok chk l r _ h)

end TangleRealization
end Annulus.ParallelCores.PlanarLines

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Annulus.ParallelCores.PlanarLines

open Skein.SignedDisk Decomposition Skein.SpatialAlgebra Skein.Cylinder PageCuts
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.MarkedDG _root_.CategoryTheory

variable {F : GlobalDiagram .bare} {s : IsLocal F} {L : EndpointPairings} {C : SeparatingDiagram L}
variable {P P' : StackingCategories} {D : TangleRealization F C P}

namespace SideCalibration

variable {I : Type}

section

variable (T : SideCalibration s D false) (K : GlobalOrder C.endpoints T.mergedPort)
  (Q : DiskCalibration s)

def west (ν) : WebModel (P.side false ν) (boundaryGauge .nil) (boundaryGauge (K.key ν)) :=
  (Q.webModel ..).pre (T.fullyFaithful ν)

lemma west_realizesMatching (ν) :
    ∃ w, (T.west K Q ν).models (P.v false ν) w ∧
      RealizesMatching (baseChangeMapPair L false) [] (K.list ν) w := by
  obtain ⟨g, t⟩ := T.tag ν
  have h : {x ∈ (Set.univ : Set L.All) | x.1 = ν} = {x | x.1 = ν} :=
    Set.ext fun _ => ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩
  rw [← h] at t
  exact Q.readings (K.west ν) _ g t

lemma west_intertwines {ν w} (h : (T.west K Q ν).models (P.v false ν) w) (μ) :
    Intertwines (D.localWebModel K Q ν μ) (T.west K Q μ)
      (P.serve false ν μ) (stackLeft w (boundaryGauge (K.key μ))) := by
  change (Q.webModel .nil (K.key ν)).models ((T.merge ν).obj (P.v false ν)) w at h
  exact ((Q.pack .nil (K.key ν) (K.key μ)).stackLeft h).pre
    (D.deliver_fullyFaithful T.mergedPort Q.placementLaws ν μ) (T.fullyFaithful μ) (T.square ν μ)

include K Q
lemma west_sweeps {ν x} (h : RealizesThrough D ν x) :
    IsoObjects _ ((P.serve false ν ν).obj x) (P.v false ν) ∧
    SurjectiveOnEnd (P.serve false ν ν) x := by
  obtain ⟨w, k, r⟩ := T.west_realizesMatching K Q ν
  exact stackLeft_surjectiveOnEnd (T.west_intertwines K Q k _) r.thin r.lengths.1.symm
    (D.productFrame_mark K Q h) k

lemma leftCalibration {m : I → Pairing L.All} {x}
    (h : ∀ i, RepresentsMatching D (x i) (m i)) :
    Nonempty (LeftCalibration P.actionSquare.t P.actionSquare.y x (baseChangeMapPair L false) m
      (Nat.card (L.Leg false)) (Nat.card (L.Leg true))) := by
  obtain ⟨u, g, j⟩ := T.west_realizesMatching K Q false
  obtain ⟨v, k, l⟩ := T.west_realizesMatching K Q true
  exact ⟨⟨D.familyCalibration K Q h, _, u, v, j, l, T.west K Q true, k,
        T.west_intertwines K Q g true⟩⟩

end

section

variable (T : SideCalibration s D true) (K : GlobalOrder C.endpoints T.mergedPort)
  (Q : DiskCalibration s)

def east (ν) : WebModel (P.side true ν) (boundaryGauge (K.key ν)) (boundaryGauge .nil) :=
  (Q.webModel ..).pre (T.fullyFaithful ν)

lemma east_realizesMatching (ν) :
    ∃ w, (T.east K Q ν).models (P.v true ν) w ∧
      RealizesMatching (baseChangeMapPair L true) (K.list ν) [] w := by
  obtain ⟨g, t⟩ := T.tag ν
  have h : {x ∈ (Set.univ : Set L.All) | x.1 = ν} = {x | x.1 = ν} :=
    Set.ext fun _ => ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩
  rw [← h] at t
  exact Q.readings (K.east ν) _ g t

lemma east_intertwines {ν w} (h : (T.east K Q ν).models (P.v true ν) w) (μ) :
    Intertwines (D.localWebModel K Q μ ν) (T.east K Q μ)
      (P.serve true μ ν) (stackRight (boundaryGauge (K.key μ)) w) := by
  change (Q.webModel (K.key ν) .nil).models ((T.merge ν).obj (P.v true ν)) w at h
  exact ((Q.pack (K.key μ) (K.key ν) .nil).stackRight h).pre
    (D.deliver_fullyFaithful T.mergedPort Q.placementLaws μ ν) (T.fullyFaithful μ) (T.square μ ν)

include K Q
lemma east_sweeps {ν x} (h : RealizesThrough D ν x) :
    IsoObjects _ ((P.serve true ν ν).obj x) (P.v true ν) ∧
    SurjectiveOnEnd (P.serve true ν ν) x := by
  obtain ⟨w, k, r⟩ := T.east_realizesMatching K Q ν
  exact stackRight_surjectiveOnEnd (T.east_intertwines K Q k _) r.thin r.lengths.2.symm
    (D.productFrame_mark K Q h) k

lemma rightCalibration {m : I → Pairing L.All} {x}
    (h : ∀ i, RepresentsMatching D (x i) (m i)) :
    Nonempty (RightCalibration P.actionSquare.s P.actionSquare.x x (baseChangeMapPair L true) m
      (Nat.card (L.Leg false)) (Nat.card (L.Leg true))) := by
  obtain ⟨u, g, j⟩ := T.east_realizesMatching K Q false
  obtain ⟨v, k, l⟩ := T.east_realizesMatching K Q true
  exact ⟨⟨D.familyCalibration K Q h, _, u, v, j, l, T.east K Q false, g,
        T.east_intertwines K Q k false⟩⟩

end

variable (T : ∀ d, SideCalibration s D d) (ok : C.endpoints.Compatible) (Q : DiskCalibration s)
include T ok Q

lemma sweep (d ν) {x} (h : RealizesThrough D ν x) :
    IsoObjects _ ((P.serve d ν ν).obj x) (P.v d (outRow d ν ν)) ∧
    SurjectiveOnEnd (P.serve d ν ν) x := by
  cases d
  · exact (T false).west_sweeps (orderOfEmbedding ok _) Q h
  · exact (T true).east_sweeps (orderOfEmbedding ok _) Q h

lemma calibratedGenerators {a : SinglePortEmbedding C.cutSurface}
    (chk : Checkered (ordinate C.endpoints a))
    {w e} (l : OrderedList Set.univ (ordinate C.endpoints a) false w)
    (r : OrderedList Set.univ (ordinate C.endpoints a) true e)
    (x : PlanarLines.PlanarMatching C.endpoints w e → (P.A false true).Obj)
    (h : ∀ i, RepresentsMatching D (x i) i.val) :
    CalibratedGenerators P.actionSquare x (baseChangeMapPair L) Subtype.val
      (Nat.card (L.Leg false)) (Nat.card (L.Leg true)) :=
  ⟨(T false).leftCalibration (orderOfEmbedding ok _) Q h,
   (T true).rightCalibration (orderOfEmbedding ok _) Q h,
   D.generates Q ok chk l r x h⟩

end SideCalibration

variable {R : StackingMap P P'}

lemma ReadoutCompatibility.surjectiveOnEnd {C' : SeparatingDiagram L} {c : DiagramEmbedding C C'}
    {D' : TangleRealization F C' P'}
    (k : ReadoutCompatibility D D' R c) (b : R.Bent) (Q : DiskCalibration s)
    (ok : C.endpoints.Compatible) (ok' : C'.endpoints.Compatible)
    (T : ∀ d, SideCalibration s D d) (T' : ∀ d, SideCalibration s D' d)
    (d μ) :
    SurjectiveOnEnd (R.onSide d μ) (P.v d μ) := by
  obtain ⟨ν, rfl⟩ : ∃ ν, μ = outRow d ν ν := ⟨μ, by cases d <;> rfl⟩
  obtain ⟨x, h⟩ := D.realizesThrough ν
  have a : SurjectiveOnEnd (R.act ν ν) x := (k.fullyFaithful Q.placementLaws ..).2
  have z := SideCalibration.sweep T' ok' Q d ν (k.realizesThrough h)
  exact ((b d ν).surjectiveOnEnd (a.post z.2)).last.move (SideCalibration.sweep T ok Q d ν h).1

lemma StackingMap.barComparison (M : TwoSidedComparison)
    {D : TangleRealization F M.source P} {D' : TangleRealization F M.target P'}
    (k : ReadoutCompatibility D D' R M.embed) (b : R.Bent)
    (cert : PreservesCalibration R.squareMap)
    (Q : DiskCalibration s)
    (T : ∀ d, SideCalibration s D d) (T' : ∀ d, SideCalibration s D' d) :
    BarComparison (R.stackHom.map (i := P.boundaryObject false) (j := P.boundaryObject true)) := by
  let a := (M.target.sectorMerge false).mergedPort
  let K := orderOfEmbedding M.tgt.endpointRows a
  have chk := checkered M.target.endpoints a M.alternate
  have y := Cross.ordinate M.ok a
  have chk' : Checkered (ordinate M.source.endpoints (M.embed.port.seq a)) := by rwa [y]
  have l ν :
      OrderedList Set.univ (ordinate M.source.endpoints (M.embed.port.seq a)) ν (K.list ν) := by
    rw [y]; exact K.orderedList ν
  choose x hx using D.exists_representing_tangle Q M.src.endpointRows chk' (l false) (l true)
  obtain ⟨x', j, hx'⟩ := extend_labels (stepInj M)
    (fun i v => RepresentsMatching D' v i.val)
    (fun i => (R.act false true).obj (x i))
    (D'.exists_representing_tangle Q M.tgt.endpointRows chk (K.orderedList false) (K.orderedList true))
    (fun i => k.representsMatching M.ok (hx i))
  have spools := k.surjectiveOnEnd b Q M.src.endpointRows M.tgt.endpointRows T T'
  exact cert (k.fullyFaithful Q.placementLaws false true) (spools false true) (spools true false)
    (pairingFamily M (K.list false) (K.list true)) j (stepInj M) (safe_iff M)
    (SideCalibration.calibratedGenerators T M.src.endpointRows Q chk' (l false) (l true) x hx)
    (SideCalibration.calibratedGenerators T' M.tgt.endpointRows Q chk (K.orderedList false) (K.orderedList true) x' hx')

end Annulus.ParallelCores.PlanarLines

end

end OAI.Geometry.ExoticSphere
