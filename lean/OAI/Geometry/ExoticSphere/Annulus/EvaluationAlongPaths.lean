import OAI.Geometry.ExoticSphere.Annulus.FramedConfigurations
import OAI.Geometry.ExoticSphere.Annulus.SweptTangles
import OAI.Geometry.ExoticSphere.Annulus.WebCalculus
import OAI.Geometry.ExoticSphere.Holonomy.DiskIsotopies
import OAI.Geometry.Skein.EnhancedSewing.Comparison
import OAI.Geometry.Skein.SignedDisk.TangleCategory.ElementaryCrossings

/-!
Compute the evaluation of elementary crossings and turns and assemble compatible evaluations along
paths of ordered framed points.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Annulus.ParallelCores
open Skein.TangleCategory Skein.SignedDisk Skein.SignedDisk.WebSector
  Skein.SignedDisk.ResolutionCube Skein.SignedDisk.MovieMap Skein.SignedDisk.TangleCategory Skein
open OAI.Algebra.BigradedComplex
open Skein.Lee.Diagram (OrientedBoundary Step Word)

variable {p q : OrderedConfig} {K : BallOperations} {T : TangleOperations}
variable {V : TangleAction K T webSector}

namespace AdditiveInvariant

variable {U : Type} [AddCommGroup U] [Module ℂ U]

theorem shiftedCone {S : CategoryTheory.BigradedDG.Morita.BundledCategory} {f : S → U}
    (h : AdditiveInvariant f)
    {z x p} (t : S.ShiftedCone z x p) :
    f z = sign ℂ (p false) • f (x false) + sign ℂ (p true) • f (x true) := by
  obtain ⟨_, c, _, ⟨i⟩, _, ⟨o⟩⟩ := t
  rw [← h.iso i, h.open' o, h.shift (c false), h.shift (c true)]

variable (G : FramingComparison V)
variable {f : webSector.field p q → U} (h : AdditiveInvariant f)
variable {a : DiskTangle p q} {s : Step p.orderedDiagram.boundary q.orderedDiagram.boundary}
  {e b : Bool}
variable {w : Web (MovieMap.boundaryDegree p.orderedDiagram.boundary)
    (MovieMap.boundaryDegree q.orderedDiagram.boundary)}

include G h

theorem flat {x : Word p.orderedDiagram.boundary q.orderedDiagram.boundary} {k : ℕ}
    (n : ReadsWord (tangleEquiv a).toTangle x) (l : ResolutionCube.width x = 0)
    (hw : HasSmoothingType k .straight w.diagram) :
    f (V.obj a) = f (webObject _ w) := by
  rw [h.shift (G.flat n l hw)]
  simp [sign]

omit G h in
private lemma weight (z : ℤ) (p i : Bool) :
    sign ℂ ((0, z) + SmoothingPair.raw p i) = if i = p then 1 else -1 := by
  cases p <;> cases i <;> norm_num [sign, SmoothingPair.raw, SmoothingPair.num]

variable (u : SmoothingPair (MovieMap.boundaryDegree p.orderedDiagram.boundary)
    (MovieMap.boundaryDegree q.orderedDiagram.boundary) (offset s))

theorem seifert (n : ReadsWord (tangleEquiv a).toTangle (.cons s (.nil _))) (hs : kind s = .inr e) :
    f (V.obj a) = f (u.complex e (matchBit s)) - f (u.complex e (!(matchBit s))) := by
  rw [h.shiftedCone (G.crossingCone n hs u), AdditiveInvariant.weight, AdditiveInvariant.weight]
  cases matchBit s
  · simp [sub_eq_add_neg]
  · rw [add_comm]; simp [sub_eq_add_neg]

theorem step (n : ReadsWord (tangleEquiv a).toTangle (.cons s (.nil _))) (hs : kind s = .inr e) :
    f (V.obj a) =
      if (ResolutionCube.direction p.orderedDiagram.boundary)[offset s]? =
        (ResolutionCube.direction p.orderedDiagram.boundary)[offset s + 1]? then
        f (webObject _ u.throughWeb) - f (webObject _ u.turnWeb)
      else f (webObject _ u.turnWeb) - f (webObject _ u.throughWeb) := by
  rw [h.seifert G u n hs, match_of_kind hs]
  split <;> cases e <;> exact rfl

end AdditiveInvariant
end Annulus.ParallelCores

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
namespace Annulus.ParallelCores.FramedConfigurations

open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Skein Skein.TangleCategory Decomposition Skein.SignedDisk MeridianTrace Skein.FramedFamily
  Skein.EnhancedSewing AnnularWords Holonomy
open Skein.PhasedTangle
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG unitInterval Skein.CylinderMovie

open Skein.SignedDisk.WebSector Skein.SignedDisk.ResolutionCube Skein.SignedDisk.TangleCategory
open Skein.Lee.Diagram (OrientedBoundary Word)

variable {S : PhasedCategories} {K : BallOperations} {T : TangleOperations}
  {r : EnhancedSewing.FilmEvaluation K S}
  {V : TangleAction K T webSector} {m : WireTransport S .bare}
  (G : FramingComparison V) (R : AnnularWebCalculus V r) (C : R.webCalculus.WebRepresentation)

lemma binaryCompatibility : BinaryCompatibility V.juxtaposition C.toRepresentation := by
  intro e a b c d f g
  exact ⟨_, join_eq S V.juxtaposition e a b c d f g,
    fun i j k l => C.side _ _ _ _ _ _ _ _ _ (join_graded S _ e a b c d)
      (R.side e a b c d) f g j i l k⟩

section
variable {A B : Skein.Lee.Diagram.OrientedBoundary} {w : Lee.Diagram.Word A B}

private lemma width (h : Projection.Braid.Realizes w []) : ResolutionCube.width w = 0 := by
  cases h; rfl

private lemma single {k e} (h : Projection.Braid.Realizes w [(k, e)]) :
    ∃ s, w = .cons s (.nil _) ∧ kind s = .inr e ∧ offset s = k := by
  generalize eq : [(k, e)] = l at h
  cases h with
  | nil => cases eq
  | cross _ _ _ _ _ n =>
    cases eq
    cases n
    exact ⟨_, rfl, rfl, rfl⟩

end

section
variable {p q : OrderedConfig} (a : DiskTangle p q)
include G C

private lemma pathRule_flat {x} (n : MovieMap.ReadsWord (tangleEquiv a).toTangle x)
    (k : Projection.Braid.Realizes x []) (e : words p = words q)
    (i j : (words p).cols) :
    C.map (sheetValue r a) (Word.castCol e i) j = if i = j then 1 else 0 := by
  have l := FramedConfigurations.width k
  obtain ⟨u, hu⟩ := FramingComparison.flat_web 0 l
  have t : sheetValue r a = R.webCalculus.webClass p q u :=
    (R.sheet a).symm.trans (((R.add p q).flat G n l hu).trans (R.evalWeb p q u).symm)
  rw [t]
  exact C.adapter p q e u ⟨hu.thin, hu.fits⟩ j i

omit G C in
private lemma sign (i : Fin (words p).n) :
    (ResolutionCube.direction p.orderedDiagram.boundary)[i.val]? = some ((words p).sign i) := by
  rw [ResolutionCube.direction, List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact i.isLt), List.getElem_ofFn]
  rfl

private lemma pathRule_step {x} (n : MovieMap.ReadsWord (tangleEquiv a).toTangle x)
    (k l : Fin (words p).n) (adj : k.val + 1 = l.val)
    {e} (kn : Projection.Braid.Realizes x [(k.val, e)])
    (d : Fin (words p).n ≃ Fin (words q).n)
    (st : ∀ m, (d m).val = (Equiv.swap k l m).val)
    (sg : ∀ m, (words q).sign (d m) = (words p).sign m)
    (i j) :
    C.map (sheetValue r a) i j = if i ∘ d = j then 1 else 0 := by
  obtain ⟨s, rfl, hs, off⟩ := single kn
  obtain ⟨u⟩ := smoothingPair_exists hs
  refine Eq.trans ?_ (C.swap p q k l adj d st sg u.throughWeb u.turnWeb
    ⟨u.straight.thin, u.straight.fits⟩ (off ▸ ⟨u.bent.thin, u.bent.fits⟩) j i)
  apply congrArg (fun f => C.map f i j)
  refine (R.sheet a).symm.trans (((R.add p q).step G u n hs).trans ?_)
  simp only [off, FramedConfigurations.sign, adj, Option.some.injEq, R.evalWeb]

end

open FramedPath
variable {w : SignedWords} {a b : FramedConfigurations.FramedPoints w} {A : SortedChart a}
  {B : SortedChart b}
  [HasMovieOperations] {P : GradedEvaluation r} (H : TransportsEvaluation m P)

omit [HasMovieOperations] in
private lemma equal_order_words (e : A.e = B.e) :
    words A.key = words B.key := by
  unfold words
  rw [A.sign, B.sign, e]
  rfl

include G H

lemma pathRule_fixed (e : A.e = B.e) (p : FramedPath a b) (h : p.Linear) :
    (sortedComparisonRule C.toRepresentation w).good A B (p.transport m) := by
  obtain ⟨x, n, k⟩ := crossingList_way (b := A.key) (d := B.key) (a := p.sweptTangle)
    (h.empty e) (p.outline_range A)
  intro i j
  rw [p.transport_roll H]
  have l :=
    pathRule_flat (p := A.key) (q := B.key) G R C p.sweptTangle n k (equal_order_words e) (i ∘ A.e)
      (j ∘ A.e)
  have t : Word.castCol (equal_order_words e) (i ∘ A.e) = i ∘ B.e := by
    funext u; rw [castCol_at, e]; rfl
  have u : i ∘ A.e = j ∘ A.e ↔ i = j := A.e.surjective.injective_comp_right.eq_iff
  simp only [t, u] at l
  exact l

lemma pathRule_cross {k l} (s : AdjacentSwap A B k l) (p : FramedPath a b) (h : p.Linear) :
    (sortedComparisonRule C.toRepresentation w).good A B (p.transport m) := by
  obtain ⟨e, E⟩ := h.single s
  obtain ⟨x, n, t⟩ := crossingList_way (b := A.key) (d := B.key)
    (a := p.sweptTangle) E (p.outline_range A)
  intro i j
  rw [p.transport_roll H]
  have exchange (u) : B.e (Equiv.swap k l u) = A.e u := by
    rw [s.exchange, Equiv.trans_apply, Equiv.swap_apply_self]
  have sg (u) : B.key.sign (Equiv.swap k l u) = A.key.sign u := by
    rw [A.sign, B.sign, comp_apply, comp_apply, exchange]
  have w : (i ∘ B.e) ∘ Equiv.swap k l = i ∘ A.e :=
    funext fun u => congrArg i (exchange u)
  have v : i ∘ A.e = j ∘ A.e ↔ i = j := A.e.surjective.injective_comp_right.eq_iff
  have u := pathRule_step (p := A.key) (q := B.key) G R C p.sweptTangle n k l s.adj.symm
    (e := e) t (Equiv.swap k l) (fun _ => rfl) sg (i ∘ B.e) (j ∘ A.e)
  erw [w] at u
  simpa only [v] using u

lemma orderedReadout (l : FunctorialTransport m) : OrderedReadout m C.toRepresentation := by
  refine ⟨l, ?_⟩
  rintro w a b A B p h (e | ⟨_,_,s⟩)
  · exact pathRule_fixed G R C H e p h
  · exact pathRule_cross G R C H s p h

end Annulus.ParallelCores.FramedConfigurations
end

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
namespace Annulus.ParallelCores.FramedConfigurations

open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Skein Skein.TangleCategory Decomposition Skein.SignedDisk MeridianTrace Skein.FramedFamily
  Skein.EnhancedSewing AnnularWords Holonomy
open Skein.PhasedTangle
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG unitInterval Skein.CylinderMovie

namespace Exchange

section Chime

variable {h : PhaseMode} {M N K L : Manifold.Collars.CollaredPiece 2}
  {b : Background h M} {c : Background h N} {d : Background h K}
  {b' : Background h L} {A : CylinderAlgebra h}

private lemma congr_mul_heq {J : Type} (D : Morita.IndexedCategory J)
    {x y z u v w : J} {a : D.cohomHom y z} {f : D.cohomHom x y}
    {r : D.cohomHom v w} {s : D.cohomHom u v} (hx : x = u) (hy : y = v)
    (hz : z = w) (ha : HEq a r) (hf : HEq f s) :
    HEq (a ⋄ f) (r ⋄ s) := by
  subst u v w
  cases ha; cases hf; rfl

private lemma seed {F G : Unary b c} {x : DecoratedTangle b}
    (fp : (F.placements ()).f = (G.placements ()).f)
    (e : applyUnary F x = applyUnary G x) :
    F = G :=
  Insertion.insertionSample_ext (funext fun _ => Manifold.Collars.OrientedEmbedding.ext_fun fp)
    (fun _ => x) e

variable {p q : PhasedSite h} (F : Insertion (paired p p) (site p))
  (G : Insertion (paired q q) (site q))
  (u : Unary (site p) (site q))
  (l : (u.placements ()).f ∘ (F.placements false).f = (G.placements false).f ∘ (u.placements ()).f)
  (r : (u.placements ()).f ∘ (F.placements true).f = (G.placements true).f ∘ (u.placements ()).f)
  (x : DecoratedTangle (site p))
  (vac : applyUnary u (applyBinary F x x) = applyBinary G (applyUnary u x) (applyUnary u x))

include l r vac

private lemma left (y : DecoratedTangle (site p)) :
    nest u (slotL F y) = nest (slotL G (applyUnary u y)) u := by
  have h : nest u (slotR F x) = nest (slotR G (applyUnary u x)) u :=
    seed (x := x) r vac
  exact seed (x := x) l (congrArg (fun t => applyUnary t y) h)

private lemma obj (i j : DecoratedTangle (site p)) :
    applyUnary u (applyBinary F i j) = applyBinary G (applyUnary u i) (applyUnary u j) :=
  congrArg (fun t => applyUnary t i) (left F G u l r x vac j)

private lemma right (y : DecoratedTangle (site p)) :
    nest u (slotR F y) = nest (slotR G (applyUnary u y)) u :=
  seed (x := x) r (obj F G u l r x vac y x)

omit l r vac in
private lemma congr_send {F G : Unary b c} (e : F = G)
    {i j} (a : A.Hom i j) : HEq (A.send F a) (A.send G a) := by rw [e]

omit l r vac in
private lemma send_congr {F : Unary b b} {u v : Unary b c}
    {G : Unary c c}
    (e : nest u F = nest G v) {i j} (a : A.Hom i j) :
    HEq (A.send u (A.send F a)) (A.send G (A.send v a)) := by
  rw [← A.nested, ← A.nested]
  exact congr_send e a

private lemma square (i j k m : DecoratedTangle (site p)) (a : A.Hom i j) (s : A.Hom k m) :
    HEq (A.send u (A.send₂ F a s))
      (A.send₂ G (A.send u a) (A.send u s)) := by
  rw [A.send₂_eq, A.send₂_eq]
  refine HEq.trans (heq_of_eq (A.mul (x := applyBinary F i k) (y := applyBinary F i m)
    (z := applyBinary F j m) u (A.send (slotL F m) a) (A.send (slotR F i) s))) ?_
  have e := obj F G u l r x vac
  exact congr_mul_heq (A.cat (site q)) (e i k) (e i m) (e j m)
    (send_congr (left F G u l r x vac m) a)
    (send_congr (right F G u l r x vac i) s)

end Chime

variable {S : PhasedCategories} {h : PhaseMode} {A : CylinderAlgebra h} (H : PhasedComparison S A)
  {F G : ProductChart}
local notation "act′" => decoratedTangle

section
variable {J : Type}

structure ArrowInFiber (D : Morita.IndexedCategory J) where
  i : J
  j : J
  hom : D.cohomHom i j

lemma arrowInFiber_iff {D : Morita.IndexedCategory J} {i j k m} {a : D.cohomHom i j}
    {b : D.cohomHom k m} :
    ArrowInFiber.mk i j a = ArrowInFiber.mk k m b ↔ i = k ∧ j = m ∧ HEq a b := by
  constructor
  · intro e; cases e; exact ⟨rfl, rfl, HEq.rfl⟩
  rintro ⟨rfl, rfl, e⟩
  exact congrArg _ (eq_of_heq e)

end

variable {p q : PhasedSite h}

private def read (x : ArrowInFiber (S.C p)) : ArrowInFiber (A.cat (site p)) :=
  ⟨_, _, H.toLocal x.hom⟩

private lemma injective :
    Injective (read H (p := p)) := by
  rintro ⟨i, j, v⟩ ⟨k, m, w⟩ e
  obtain ⟨a, b, c⟩ := arrowInFiber_iff.mp e
  obtain rfl : i = k := congrArg (basedTangle p) a
  obtain rfl : j = m := congrArg (basedTangle p) b
  exact congrArg _ ((H.bij i j).injective (eq_of_heq c))

private def send (c : Unary (site p) (site q))
    (x : ArrowInFiber (A.cat (site p))) : ArrowInFiber (A.cat (site q)) :=
  ⟨_, _, A.send c x.hom⟩

private def transportHom (c : UnaryOp p q) (x : ArrowInFiber (S.C p)) : ArrowInFiber (S.C q) :=
  ⟨_, _, (S.one c).mapCohomology x.hom⟩

private lemma read_transportHom (c : UnaryOp p q) (x : ArrowInFiber (S.C p)) :
    read H (transportHom c x) = send (phasedUnary c) (read H x) :=
  congrArg (ArrowInFiber.mk (act′ (c.obj x.i)) (act′ (c.obj x.j))) (H.send c x.hom)

private def send₂ (a : Insertion (paired p p) (site p))
    (x y : ArrowInFiber (A.cat (site p))) : ArrowInFiber (A.cat (site p)) :=
  ⟨_, _, A.send₂ a x.hom y.hom⟩

private def transportHom₂ (a : BinaryOp p p p) (x y : ArrowInFiber (S.C p)) :
    ArrowInFiber (S.C p) :=
  ⟨_, _, (S.binaryOp a).mapCohomology₂ x.hom y.hom⟩

private lemma read_transportHom₂ (a : BinaryOp p p p) (x y : ArrowInFiber (S.C p)) :
    read H (transportHom₂ a x y) = send₂ (phasedBinary a) (read H x) (read H y) :=
  congrArg (ArrowInFiber.mk (act′ (a.obj x.i y.i)) (act′ (a.obj x.j y.j)))
    (H.send₂ a x.hom y.hom)

private lemma square' (f : Insertion (paired p p) (site p))
    (g : Insertion (paired q q) (site q))
    (u : Unary (site p) (site q))
    (l : (u.placements ()).f ∘ (f.placements false).f = (g.placements false).f ∘
        (u.placements ()).f)
    (r : (u.placements ()).f ∘ (f.placements true).f = (g.placements true).f ∘ (u.placements ()).f)
    (x : DecoratedTangle (site p))
    (vac : applyUnary u (applyBinary f x x) = applyBinary g (applyUnary u x) (applyUnary u x))
    (y z : ArrowInFiber (A.cat (site p))) :
    send u (send₂ f y z) = send₂ g (send u y) (send u z) :=
  let o := obj f g u l r x vac
  arrowInFiber_iff.mpr ⟨o y.i z.i, o y.j z.j,
    square f g u l r x vac _ _ _ _ y.hom z.hom⟩

include H

lemma binary (f : SplitDirectEmbedding F F F) (g : SplitDirectEmbedding G G G)
    (u : Manifold.Collars.OrientedEmbedding F.cylinder.inside G.cylinder.inside)
    (ll : u.f ∘ f.l.toCylinderPlacement.f = g.l.toCylinderPlacement.f ∘ u.f)
    (rr : u.f ∘ f.r.toCylinderPlacement.f = g.r.toCylinderPlacement.f ∘ u.f) :
    let a := f.two S h; let b := g.two S h; let c := S.emptyBoundaryOps.one h F.cylinder G.cylinder u
    (∀ x y, c.obj (a.obj x y) = b.obj (c.obj x) (c.obj y)) ∧
    ∀ i j k m : F.SurfaceCategory S h,
      ∀ (v : (F.SurfaceCategory S h).cohomology i j) (w : (F.SurfaceCategory S h).cohomology k m),
      HEq ((S.one c).mapCohomology ((S.binaryOp a).mapCohomology₂ v w))
        ((S.binaryOp b).mapCohomology₂ ((S.one c).mapCohomology v)
            ((S.one c).mapCohomology w)) := by
  intro a b c
  have eu : c.embedding = u := (S.emptyBoundaryOps.unary_supported ..).1
  have ef := S.emptyBoundaryOps.binary_supported h _ _ _ f.toCylinderPlacement
  have eg := S.emptyBoundaryOps.binary_supported h _ _ _ g.toCylinderPlacement

  have l : c.embedding.f ∘ a.leftEmbedding.f = b.leftEmbedding.f ∘ c.embedding.f := by erw [eu,ef.1,eg.1]; exact ll
  have r : c.embedding.f ∘ a.rightEmbedding.f = b.rightEmbedding.f ∘ c.embedding.f := by erw [eu,ef.2.1,eg.2.1]; exact rr
  have vac :
      act′ (c.obj (a.obj EnhancedSewing.emptyTangle EnhancedSewing.emptyTangle)) =
        act′ (b.obj (c.obj EnhancedSewing.emptyTangle) (c.obj EnhancedSewing.emptyTangle)) := by
    erw [S.emptyBoundaryOps.binary_empty, S.emptyBoundaryOps.unary_empty,
        S.emptyBoundaryOps.binary_empty]
  have o (x y) : c.obj (a.obj x y) = b.obj (c.obj x) (c.obj y) :=
    congrArg (basedTangle _) (obj (phasedBinary a) (phasedBinary b) (phasedUnary c) l r (act′ EnhancedSewing.emptyTangle) vac (act′ x) (act′ y))
  refine ⟨o, ?_⟩
  intro i j k m v w
  have e (x y : ArrowInFiber (F.SurfaceCategory S h).underlying) :
      transportHom c (transportHom₂ a x y) = transportHom₂ b (transportHom c x) (transportHom c y) := by
    apply injective H
    rw [read_transportHom, read_transportHom₂, read_transportHom₂, read_transportHom,
        read_transportHom]
    exact square' (phasedBinary a) (phasedBinary b) (phasedUnary c) l r
      (act′ EnhancedSewing.emptyTangle) vac (read H x) (read H y)
  exact (arrowInFiber_iff.mp (e ⟨i, j, v⟩ ⟨k, m, w⟩)).2.2

omit H in
private lemma send_self {A : CylinderAlgebra h} (x : ArrowInFiber (A.cat (site p))) :
    send (selfOp (site p)) x = x :=
  congrArg (ArrowInFiber.mk x.i x.j) (A.self x.hom)

private lemma refl_id (x : ArrowInFiber (S.C (nil h F.cylinder))) :
    transportHom ((DirectEmbedding.refl F).unaryOperation S h) x = x := by
  apply injective H
  rw [read_transportHom, seed (F := phasedUnary ((DirectEmbedding.refl F).unaryOperation S h))
    (G := selfOp _) (x := act′ EnhancedSewing.emptyTangle) ?_ ?_, send_self]
  · change ((DirectEmbedding.refl F).unaryOperation S h).embedding.f = id
    erw [(S.emptyBoundaryOps.unary_supported ..).1]
    funext y
    obtain ⟨z, rfl⟩ := F.surjective y
    rw [DirectEmbedding.toCylinderPlacement, into_frame]; rfl
  exact congrArg act′ (S.emptyBoundaryOps.unary_empty ..)

lemma refl (i j : F.SurfaceCategory S h) (v : (F.SurfaceCategory S h).cohomology i j) :
    let a := (DirectEmbedding.refl F).unaryOperation S h
    a.obj i = i ∧ a.obj j = j ∧ HEq ((S.one a).mapCohomology v) v :=
  arrowInFiber_iff.mp (refl_id H ⟨i, j, v⟩)

omit H in
private lemma send_comp (u : Unary (site p) (site q))
    (v : Unary (site q) (site p))
    (x : ArrowInFiber (A.cat (site p))) :
    send v (send u x) = send (nest v u) x :=
  congrArg (ArrowInFiber.mk (applyUnary v (applyUnary u x.i)) (applyUnary v (applyUnary u x.j)))
    (A.nested u v x.hom).symm

private lemma undo
    (F G : ProductChart)
    (u : Manifold.Collars.OrientedEmbedding F.cylinder.inside G.cylinder.inside)
    (v : Manifold.Collars.OrientedEmbedding G.cylinder.inside F.cylinder.inside)
    (inv : LeftInverse v.f u.f) :
    let a := S.emptyBoundaryOps.one h F.cylinder G.cylinder u
    let b := S.emptyBoundaryOps.one h G.cylinder F.cylinder v
    LeftInverse (transportHom (S := S) b) (transportHom a) := by
  intro a b
  have e : nest (phasedUnary b) (phasedUnary a) = selfOp _ := by
    apply seed (x := act′ EnhancedSewing.emptyTangle)
    · change b.embedding.f ∘ a.embedding.f = id
      erw [(S.emptyBoundaryOps.unary_supported ..).1, (S.emptyBoundaryOps.unary_supported ..).1]
      exact funext inv
    change act′ (b.obj (a.obj EnhancedSewing.emptyTangle)) = act′ EnhancedSewing.emptyTangle
    erw [S.emptyBoundaryOps.unary_empty, S.emptyBoundaryOps.unary_empty]
  intro x
  apply injective H
  rw [read_transportHom, read_transportHom, send_comp, e, send_self]

lemma cancel
    (F G : ProductChart)
    (u : Manifold.Collars.OrientedEmbedding F.cylinder.inside G.cylinder.inside)
    (v : Manifold.Collars.OrientedEmbedding G.cylinder.inside F.cylinder.inside)
    (inv : LeftInverse v.f u.f)
    (i j : F.SurfaceCategory S h) (x : (F.SurfaceCategory S h).cohomology i j) :
    let a := S.emptyBoundaryOps.one h F.cylinder G.cylinder u
    let b := S.emptyBoundaryOps.one h G.cylinder F.cylinder v
    b.obj (a.obj i) = i ∧ b.obj (a.obj j) = j ∧
      HEq ((S.one b).mapCohomology ((S.one a).mapCohomology x)) x :=
  arrowInFiber_iff.mp (undo H F G u v inv ⟨i, j, x⟩)

omit H in
private lemma ff_of_transportHom (c : UnaryOp p q) (d : UnaryOp q p)
    (l : LeftInverse (transportHom (S := S) d) (transportHom c))
    (r : LeftInverse (transportHom (S := S) c) (transportHom d)) :
    (S.one c).FullyFaithful := by
  have mono : Injective c.obj := LeftInverse.injective
    (g := d.obj) (fun i => (arrowInFiber_iff.mp (l ⟨i, i, 0⟩)).1)
  intro i j
  constructor
  · intro a b e
    exact eq_of_heq (arrowInFiber_iff.mp (l.injective (show transportHom c ⟨i, j, a⟩ =
            transportHom c ⟨i, j, b⟩ from
      congrArg (ArrowInFiber.mk _ _) e))).2.2
  intro w
  obtain ⟨⟨k, m, a⟩, e⟩ := r.surjective ⟨_, _, w⟩
  obtain ⟨x, y, h⟩ := arrowInFiber_iff.mp e
  cases mono x; cases mono y
  exact ⟨_, eq_of_heq h⟩

lemma ff (u : DirectEmbedding F G) (v : DirectEmbedding G F)
    (l : LeftInverse v.toCylinderPlacement.f u.toCylinderPlacement.f)
    (r : LeftInverse u.toCylinderPlacement.f v.toCylinderPlacement.f) :
    (S.one (u.unaryOperation S h)).FullyFaithful :=
  ff_of_transportHom _ (v.unaryOperation S h)
    (undo H F G u.toCylinderPlacement v.toCylinderPlacement l) (undo H G F v.toCylinderPlacement u.toCylinderPlacement r)

end Exchange

section

variable {F G : ProductChart} {S : PhasedCategories} {h : PhaseMode} {m : WireTransport S h}
  (L : FunctorialTransport m) (P : RespectsMotion G m)

private lemma equal_matrix
    {w v : Word h}
    {p : I → Fin w.n → G.surface.X} {q : I → Fin v.n → G.surface.X}
    {x y : I → EnhancedSewing.PhasedTangle (nil h G.cylinder)}
    (X : ∀ t, RealizesWord G w (p t) (x t)) (Y : ∀ t, RealizesWord G v (q t) (y t))
    (cp : Continuous p) (cq : Continuous q)
    (s : SmoothMotion x) (t : SmoothMotion y)
    {f : (G.SurfaceCategory S h).cohomology (x 0) (y 0)}
    {g : (G.SurfaceCategory S h).cohomology (x 1) (y 1)}
    (e : (m y t).val ⋄ f = g ⋄ (m x s).val) :
    P.matrix (X 0) (Y 0) f = P.matrix (X 1) (Y 1) g := by
  have a := congrArg (P.matrix (X 0) (Y 1)) e
  rwa [P.zoom_mul _ (Y 0), P.zoom_mul _ (X 1),
    P.motion Y cq, P.motion X cp, Matrix.one_mul, Matrix.mul_one] at a

section

variable (P : RespectsMotion Holonomy.disk m)

include L

lemma transport_one (e k : DirectEmbedding Holonomy.disk Holonomy.disk)
    (x y : FramedWord h Holonomy.disk) (f) :
    P.matrix (x.realizesWord.shift e S) (y.realizesWord.shift e S)
      ((S.one (e.unaryOperation S h)).mapCohomology f) =
    P.matrix (x.realizesWord.shift k S) (y.realizesWord.shift k S)
      ((S.one (k.unaryOperation S h)).mapCohomology f) := by
  obtain ⟨p, rfl, rfl, hp⟩ := directEmbedding_smoothFamilyOn e k
  change SmoothFamilyOn (vec ℝ) p at hp
  have Q := (hp.op S h).plot
  let u := fun t => (p t).unaryOperation S h
  have walk (z : FramedWord h Holonomy.disk) : SmoothMotion (fun t => (u t).obj z.boundaryLabel) :=
    Q.insert_plot (fun _ _ => decoratedTangle z.boundaryLabel) (fun _ => DecoratedTanglePlot.const _)
  exact equal_matrix P (fun t => x.realizesWord.shift (p t) S) (fun t => y.realizesWord.shift
      (p t) S)
    (continuous_pi fun _ => hp.path _) (continuous_pi fun _ => hp.path _)
    (walk x) (walk y) (L.one_nat u Q _ _ _ _ _)

lemma transport_two (e k : SplitDirectEmbedding Holonomy.disk Holonomy.disk Holonomy.disk)
    (x y x' y' : FramedWord h Holonomy.disk) (f g) :
    P.matrix (x.realizesWord.join x'.realizesWord e S) (y.realizesWord.join y'.realizesWord e S)
      ((S.binaryOp (e.two S h)).mapCohomology₂ f g) =
    P.matrix (x.realizesWord.join x'.realizesWord k S) (y.realizesWord.join y'.realizesWord k S)
      ((S.binaryOp (k.two S h)).mapCohomology₂ f g) := by
  obtain ⟨p, rfl, rfl, l, r⟩ := splitDirectEmbedding_smoothFamilyOn e k
  change SmoothFamilyOn (vec ℝ) _ at l r
  have Q := (SmoothFamilyOn.op₂ S h (p := p) l r).plot
  let u := fun t => (p t).two S h
  have walk (z z' : FramedWord h Holonomy.disk) :
      SmoothMotion (fun t => (u t).obj z.boundaryLabel z'.boundaryLabel) :=
    Q.insert_plot
      (fun _ => both (decoratedTangle z.boundaryLabel) (decoratedTangle z'.boundaryLabel))
      (fun _ => DecoratedTanglePlot.const _)
  exact equal_matrix P (fun t => x.realizesWord.join x'.realizesWord (p t) S)
    (fun t => y.realizesWord.join y'.realizesWord (p t) S)
    (append_continuous (continuous_pi fun _ => l.path _) (continuous_pi fun _ => r.path _))
    (append_continuous (continuous_pi fun _ => l.path _) (continuous_pi fun _ => r.path _))
    (walk x x') (walk y y') (L.two_nat u Q _ _ _ _ _ _ _ _)

end

lemma matrix_heq
    {w v : Word h}
    {x y z t : EnhancedSewing.PhasedTangle (nil h G.cylinder)} {p q r s}
    (X : RealizesWord G w p x) (Y : RealizesWord G v q y)
    (Z : RealizesWord G w r z) (T : RealizesWord G v s t)
    {f : (G.SurfaceCategory S h).cohomology x y} {g : (G.SurfaceCategory S h).cohomology z t}
    (i : x = z) (j : y = t)
    (a : p = r) (b : q = s) (e : HEq f g) :
    P.matrix X Y f = P.matrix Z T g := by
  subst z t r s; cases e; rfl

variable (P : RespectsMotion Holonomy.disk m) {A : CylinderAlgebra h}
  (H : PhasedComparison S A)
include H L

lemma invariant (e : DirectEmbedding Holonomy.disk Holonomy.disk) (x y : FramedWord h Holonomy.disk)
    (f) :
    P.matrix (x.realizesWord.shift e S) (y.realizesWord.shift e S)
      ((S.one (e.unaryOperation S h)).mapCohomology f) =
    P.matrix x.realizesWord y.realizesWord f := by
  rw [transport_one L P e (.refl _)]
  obtain ⟨i, j, g⟩ := Exchange.refl H x.boundaryLabel y.boundaryLabel f
  exact matrix_heq P _ _ _ _ i j rfl rfl g

end

def toPlate : DirectEmbedding Holonomy.disk unitDisk := .straight _ _ toRoundDisk

def fromPlate : DirectEmbedding unitDisk disk := .straight _ _ ofRoundDisk

lemma toPlate_fromPlate :
    LeftInverse toPlate.toCylinderPlacement.f fromPlate.toCylinderPlacement.f := by
  intro x
  obtain ⟨z, rfl⟩ := unitDisk.surjective x
  rw [DirectEmbedding.toCylinderPlacement, DirectEmbedding.toCylinderPlacement, into_frame, into_frame]
  exact congrArg unitDisk.chart.f (Prod.ext rfl (toRoundDisk_ofRoundDisk z.2))

lemma fromPlate_toPlate :
    LeftInverse fromPlate.toCylinderPlacement.f toPlate.toCylinderPlacement.f := by
  intro x
  obtain ⟨z, rfl⟩ := Holonomy.disk.surjective x
  rw [DirectEmbedding.toCylinderPlacement, DirectEmbedding.toCylinderPlacement, into_frame, into_frame]
  exact congrArg Holonomy.disk.chart.f (Prod.ext rfl (ofRoundDisk_toRoundDisk z.2))

def conjugatePlacement (e : OrderedPair) :
    SplitDirectEmbedding Holonomy.disk Holonomy.disk Holonomy.disk where
  l := (toPlate.comp (standardPair e).l).comp fromPlate
  r := (toPlate.comp (standardPair e).r).comp fromPlate
  disjointImages := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x, rfl⟩ ⟨y, E⟩
    have eq : (standardPair e).l.base (toPlate.base x) = (standardPair e).r.base (toPlate.base y) :=
      ofRoundDisk.inj E.symm
    exact Set.disjoint_left.mp (standardPair e).disjointImages (mem_range_self _) ⟨_, eq.symm⟩

private lemma transfer_toCylinderPlacement (u : DirectEmbedding unitDisk unitDisk) :
    toPlate.toCylinderPlacement.f ∘ ((toPlate.comp u).comp fromPlate).toCylinderPlacement.f =
      u.toCylinderPlacement.f ∘ toPlate.toCylinderPlacement.f := by
  simp only [DirectEmbedding.toCylinderPlacement, DirectEmbedding.comp, into_compose]
  exact funext (fun _ => toPlate_fromPlate _)

private lemma footprints (e : OrderedPair) {n k : ℕ}
    (p : Fin n → Holonomy.disk.surface.X) (q : Fin k → Holonomy.disk.surface.X) :
    toPlate.base ∘ Fin.append ((conjugatePlacement e).l.base ∘ p) ((conjugatePlacement e).r.base ∘
        q) =
      Fin.append ((standardPair e).l.base ∘ (toPlate.base ∘ p))
        ((standardPair e).r.base ∘ (toPlate.base ∘ q)) := by
  funext i
  induction i using Fin.addCases <;>
    simp only [Function.comp_apply, Fin.append_left, Fin.append_right] <;>
    exact toRoundDisk_ofRoundDisk _

variable {S : PhasedCategories} {A : CylinderAlgebra .bare} (H : PhasedComparison S A)
  {m : WireTransport S .bare} {r : KeyReadout S}

abbrev transferFunctor (S : PhasedCategories) :
    Holonomy.disk.SurfaceCategory S .bare ⥤ₕ PlateCategory S :=
  ⟨_, S.one (toPlate.unaryOperation S .bare)⟩

include H in
lemma receiver_ff : (transferFunctor S).underlying.FullyFaithful :=
  Exchange.ff H toPlate fromPlate fromPlate_toPlate toPlate_fromPlate

def transferReadout (d : OrderedReadout m r) : StrandRepresentation Holonomy.disk S .bare :=
  ⟨Representation.ofOp _ (transferFunctor S) (fun _ _ => receiver_ff H _ _)
    (d.matrixReadout.reindex (fun x : FramedWord .bare Holonomy.disk => (x.realizesWord.shift toPlate S).framedWord))⟩

lemma show_matrix (d : OrderedReadout m r)
    {w v : SignedWords} {p q x y} (P : RealizesWord Holonomy.disk w p x)
      (Q : RealizesWord Holonomy.disk v q y) (f) :
    (transferReadout H d).matrix P Q f =
    d.compatibleReadout.matrix (P.shift toPlate S) (Q.shift toPlate S)
      ((S.one (toPlate.unaryOperation S .bare)).mapCohomology f) :=
  rfl

def standardFamily (d : OrderedReadout m r) : RespectsMotion Holonomy.disk m where
  toStrandRepresentation := transferReadout H d
  motion := by
    intro w x p P cp hx
    let u := toPlate.unaryOperation S .bare
    have walk : SmoothMotion (u.obj ∘ x) :=
      (InsertionFamily.const (phasedUnary u)).plot.insert_plot (fun t _ => decoratedTangle (x t)) (fun _ => hx)
    rw [show_matrix, d.flat.one u _ _ walk]
    exact d.compatibleReadout.motion (fun t => (P t).shift toPlate S)
      (continuous_pi fun i => toPlate.cont.comp (continuous_pi_iff.mp cp i)) walk
  permutation P Q e pq i j := by
    rw [show_matrix, Morita.QuasiFunctor.mapCohomology_one]
    exact d.compatibleReadout.permutation _ _ e (by rw [Function.comp_assoc, pq]) i j

lemma standardFamily_matrix (d : OrderedReadout m r)
    {w v : SignedWords} {p q x y} (P : RealizesWord Holonomy.disk w p x)
      (Q : RealizesWord Holonomy.disk v q y) (f) :
    (standardFamily H d).matrix P Q f =
    d.compatibleReadout.matrix (P.shift toPlate S) (Q.shift toPlate S)
      ((S.one (toPlate.unaryOperation S .bare)).mapCohomology f) :=
  show_matrix H ..

lemma transfer_evaluation (e : OrderedPair) (p : SplitDirectEmbedding Holonomy.disk Holonomy.disk
      Holonomy.disk)
    (d : OrderedReadout m r)
    (a b c t : FramedWord .bare Holonomy.disk) (f g) :
    (standardFamily H d).matrix (a.realizesWord.join c.realizesWord p S)
      (b.realizesWord.join t.realizesWord p S)
      ((S.binaryOp (p.two S .bare)).mapCohomology₂ f g) =
    d.compatibleReadout.matrix
      ((a.realizesWord.shift toPlate S).join (c.realizesWord.shift toPlate S) (standardPair e) S)
      ((b.realizesWord.shift toPlate S).join (t.realizesWord.shift toPlate S) (standardPair e) S)
      ((S.binaryOp ((standardPair e).two S .bare)).mapCohomology₂
        ((S.one (toPlate.unaryOperation S .bare)).mapCohomology f) ((S.one (toPlate.unaryOperation S .bare)).mapCohomology g)) := by
  rw [transport_two d.flat (standardFamily H d) p (conjugatePlacement e), standardFamily_matrix]
  obtain ⟨o, eff⟩ := Exchange.binary H (conjugatePlacement e) (standardPair e) toPlate.toCylinderPlacement
    (transfer_toCylinderPlacement _) (transfer_toCylinderPlacement _)
  exact matrix_heq d.compatibleReadout _ _ _ _ (o ..) (o ..) (footprints ..) (footprints ..)
    (eff _ _ _ _ f g)

theorem tensorCompatible_standardFamily (e : OrderedPair) (d : OrderedReadout m r)
    {T : TangleOperations} {J : Juxtaposition T} (side : BinaryCompatibility J r) :
    (standardFamily H d).toStrandRepresentation.TensorCompatible where
  unary u x y f _ _ := invariant d.flat (standardFamily H d) H u x y f
  binary p a b c t f g _ _ i j k l := by
    rw [transfer_evaluation H e, standardFamily_matrix, standardFamily_matrix]
    exact d.standardPair_display side e _ _ _ _ _ _ i j k l

variable (l : FunctorialTransport m)
  (d : PhaseErasure S) (ff : (d.forgetPhase (nil .lifted Holonomy.disk.cylinder)).FullyFaithful)

private def transferAll (d : PhaseErasure S) :
    (h : PhaseMode) → Holonomy.disk.SurfaceCategory S h ⥤ₕ PlateCategory S
  | .bare => transferFunctor S
  | .lifted => ⟨_,(d.forgetPhase _).compose (transferFunctor S).underlying⟩

private lemma receives {h} {w : Word h} {p x} (P : RealizesWord Holonomy.disk w p x) :
    RealizesWord unitDisk w.erase (toPlate.base ∘ p) ((transferAll d h).obj x) := by
  cases h
  · exact P.shift toPlate S
  · have Q : RealizesWord Holonomy.disk w.erase p x.forget := by
      obtain ⟨c, i, e⟩ := P; exact ⟨c, ⟨i.inj, i.hit, i.sign⟩, e⟩
    exact Q.shift toPlate S

private lemma ffThen {J K L : Type} {A : Morita.IndexedCategory J} {B : Morita.IndexedCategory K}
    {C : Morita.IndexedCategory L}
    {f g} {F : Morita.QuasiFunctor A B f} {G : Morita.QuasiFunctor B C g}
    (p : F.FullyFaithful) (q : G.FullyFaithful) : (F.compose G).FullyFaithful := by
  intro i j
  rw [funext (F.compose_h G)]
  exact (q _ _).comp (p _ _)

include H ff in
private lemma transferAll_ff (h) : (transferAll d h).underlying.FullyFaithful := by
  cases h
  · exact receiver_ff H
  · exact ffThen ff (receiver_ff H)

variable {b : CylinderOps} (D : ∀ h, AnnularModelAt S b models h)
  {u : ∀ h, WireTransport S h} (B : ∀ h, DiskModelReader (u h) (D h))

include H l ff B in
private lemma nonempty_plateComparison : Nonempty (PlateComparison ⟨models, D⟩) := by
  let t := fun h w => (existsSortedComparison l (receives d ((B h).realizesWord w))).some
  exact ⟨⟨_, fun h w => (t h w).sortedChart.words_eq (t h w).sorted,
    transferAll d, transferAll_ff H d ff, fun h w => (t h w).iso⟩⟩

def plateComparison : PlateComparison ⟨models, D⟩ :=
  (nonempty_plateComparison H l d ff D B).some

end Annulus.ParallelCores.FramedConfigurations
end

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
namespace Annulus.ParallelCores.FramedConfigurations

open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Skein Skein.TangleCategory Decomposition Skein.SignedDisk MeridianTrace Skein.FramedFamily
  Skein.EnhancedSewing AnnularWords Holonomy
open Skein.PhasedTangle
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG unitInterval Skein.CylinderMovie

open Skein.SignedDisk.TangleCategory

variable [HasMovieOperations] {S : PhasedCategories} {A : CylinderAlgebra .bare}

/-- The bare disk reading. -/
def orderedReadout_of_paths (H : PhasedComparison S A) {m : WireTransport S .bare}
    (l : FunctorialTransport m)
    {K : BallOperations} {T : TangleOperations} {V : TangleAction K T webSector}
    (G : FramingComparison V)
    {r : EnhancedSewing.FilmEvaluation K S} (R : AnnularWebCalculus V r)
      (C : R.webCalculus.WebRepresentation)
    {P : GradedEvaluation r} (evaluationTransportLaw : TransportsEvaluation m P) :
    {z : RespectsMotion Holonomy.disk m // z.toStrandRepresentation.TensorCompatible} :=
  ⟨_, tensorCompatible_standardFamily H (axisEquiv MovieMap.OrderedPlacements.mid)
    (orderedReadout G R C evaluationTransportLaw l) (binaryCompatibility R C)⟩

end Annulus.ParallelCores.FramedConfigurations

end

end OAI.Geometry.ExoticSphere
