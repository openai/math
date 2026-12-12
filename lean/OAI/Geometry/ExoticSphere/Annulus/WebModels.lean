import OAI.CategoryTheory.DG.ArrowMonoid
import OAI.Geometry.ExoticSphere.Annulus.BarDegreeBounds
import OAI.Geometry.ExoticSphere.Annulus.BoundaryMatchings

/-!
Compare actions on cohomology with stacking maps in a web category and transfer the endpoint degree
bounds.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Annulus.ParallelCores.PlanarLines
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG
  OAI.CategoryTheory.DG.MarkedDG
open _root_.CategoryTheory
open Function (Bijective)

variable {X Y Z : MarkedDG}

def feed (f : X ⟶ Y) {x y} (p : Morita.CohomologyIso X.dg x y) :
    Morita.CohomologyIso Y.dg (f.obj x) (f.obj y) where
  val := f.map p.val
  inv := f.map p.inv
  degree := f.map.graded p.degree
  inv_degree := f.map.graded p.inv_degree
  inverse_laws := by constructor <;> rw [← f.map_mul] <;>
    first | rw [p.val_inv,f.map_one] | rw [p.inv_val,f.map_one]

lemma feed_square (f : X ⟶ Y) {i j k l} {p : Morita.CohomologyIso X.dg i j}
    {q : Morita.CohomologyIso X.dg k l}
    {a b} (s : Morita.CohomologyIso.Square p q a b) :
    Morita.CohomologyIso.Square (feed f p) (feed f q) (f.map a) (f.map b) := by
  change f.map q.val ⋄ _ = _ ⋄ f.map p.val
  rw [← f.map_mul, ← f.map_mul, s.eqn]

abbrev IsoObjects (X : MarkedDG) (x y : X.Obj) := X.dg.bundled.Isomorphic x y

lemma isoObjects (f : X ⟶ Y) {x y} (e : IsoObjects X x y) : IsoObjects Y (f.obj x) (f.obj y) :=
  ⟨feed f e.some⟩

structure HomologyIso (f g : X ⟶ Y) where
  components (i) : Morita.CohomologyIso Y.dg (f.obj i) (g.obj i)
  natural {i j} (a : X.dg.cohomHom i j) :
    Morita.CohomologyIso.Square (components i) (components j) (f.map a) (g.map a)

def NaturallyIso (f g : X ⟶ Y) : Prop := Nonempty (HomologyIso f g)

namespace NaturallyIso
variable {f g h : X ⟶ Y}

lemma refl (f : X ⟶ Y) : NaturallyIso f f :=
  ⟨⟨fun _ => .refl .., fun _ => .refl _⟩⟩

lemma symm : NaturallyIso f g → NaturallyIso g f
  | ⟨p⟩ => ⟨⟨fun i => (p.components i).symm, fun _ => (p.natural _).symm⟩⟩

lemma trans : NaturallyIso f g → NaturallyIso g h → NaturallyIso f h
  | ⟨p⟩, ⟨q⟩ => ⟨⟨fun i => (p.components i).trans (q.components i),
      fun _ => (p.natural _).trans (q.natural _)⟩⟩

lemma pre (e : NaturallyIso f g) (k : Z ⟶ X) : NaturallyIso (k ≫ f) (k ≫ g) := by
  obtain ⟨p⟩ := e
  refine ⟨⟨fun i => p.components (k.obj i), ?_⟩⟩
  intro i j a
  rw [comp_map, comp_map]
  exact p.natural (k.map a)

lemma post (e : NaturallyIso f g) (k : Y ⟶ Z) : NaturallyIso (f ≫ k) (g ≫ k) := by
  obtain ⟨p⟩ := e
  refine ⟨⟨fun i => feed k (p.components i), ?_⟩⟩
  intro i j a
  rw [comp_map, comp_map]
  exact feed_square k (p.natural a)

lemma via {p} (e : Comparison f g p) : NaturallyIso f g := by
  induction f using MarkedDG.induction with | named _ F =>
  induction g using MarkedDG.induction with | named _ G =>
  obtain ⟨r, _, ⟨k⟩⟩ := comparison_marked.mp e
  exact ⟨⟨r, fun a => (k.nat a).symm⟩⟩

lemma obj_iso (e : NaturallyIso f g) (x) : IsoObjects Y (f.obj x) (g.obj x) :=
  ⟨e.some.components x⟩

lemma bij (e : NaturallyIso f g) (x y)
    (h : Bijective (f.map (i := x) (j := y))) : Bijective (g.map (i := x) (j := y)) := by
  obtain ⟨p⟩ := e
  have k := (p.components x).transportHom_bijective (p.components y)
  exact (funext fun a => (p.natural a).transportHom :
    _ ∘ _ = _) ▸ k.comp h

lemma fullyFaithful (e : NaturallyIso f g) (h : QuasiFullyFaithful f) : QuasiFullyFaithful g :=
  fun x y => e.bij x y (h x y)

end NaturallyIso

lemma reflect_like {f : X ⟶ Y} (hf : QuasiFullyFaithful f) {x y}
    (h : IsoObjects Y (f.obj x) (f.obj y)) : IsoObjects X x y := by
  obtain ⟨_, ⟨p, _⟩, _⟩ := hf.arrowUnit_surj (ArrowUnit.representsIso_ofIso h.some)
  exact ⟨p⟩

def SurjectiveOnEnd (f : X ⟶ Y) (x : X.Obj) :=
  Function.Surjective (f.map (i := x) (j := x))

lemma SurjectiveOnEnd.post {f : X ⟶ Y} {g : Y ⟶ Z} {x} (h : SurjectiveOnEnd f x)
    (k : SurjectiveOnEnd g (f.obj x)) : SurjectiveOnEnd (f ≫ g) x := by
  intro z
  obtain ⟨y, rfl⟩ := k z
  obtain ⟨a, rfl⟩ := h y
  exact ⟨_, comp_map ..⟩

lemma SurjectiveOnEnd.last {f : X ⟶ Y} {g : Y ⟶ Z} {x} (h : SurjectiveOnEnd (f ≫ g) x) :
    SurjectiveOnEnd g (f.obj x) := by
  intro z
  obtain ⟨a, rfl⟩ := h z
  exact ⟨_, (comp_map ..).symm⟩

lemma SurjectiveOnEnd.move {f : X ⟶ Y} {x x'} (h : SurjectiveOnEnd f x)
    (p : IsoObjects X x x') : SurjectiveOnEnd f x' := by
  obtain ⟨i⟩ := p
  intro z
  obtain ⟨y, rfl⟩ := ((feed f i).transportHom_bijective (feed f i)).2 z
  obtain ⟨a, rfl⟩ := h y
  exact ⟨_, (feed_square f (i.transportHom_square i a)).transportHom.symm⟩

lemma NaturallyIso.surjectiveOnEnd {f g : X ⟶ Y} (e : NaturallyIso f g) {x}
    (h : SurjectiveOnEnd f x) :
    SurjectiveOnEnd g x := by
  obtain ⟨p⟩ := e
  intro z
  obtain ⟨y, rfl⟩ := ((p.components x).transportHom_bijective (p.components x)).2 z
  obtain ⟨a, rfl⟩ := h y
  exact ⟨_, (p.natural a).transportHom.symm⟩

end Annulus.ParallelCores.PlanarLines

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Annulus.ParallelCores.PlanarLines
open Function OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  OAI.CategoryTheory.TwistedComplex
open Skein.SignedDisk.WebSector Skein.SignedDisk.WebSector.MinDegree

variable {a b : BoundaryDegree}

abbrev WebArrow (x y : Web a b) := MinDegree.Arrow .special x y

structure GradedWebIso (X : Cochain) (x y : Web a b) where
  map : X →ₗ[ℂ] WebArrow x y
  loc : ∀ {d u}, Homogeneous d u → Homogeneous d (map u)
  bij : Bijective map

namespace GradedWebIso
variable {X : Cochain} {x y : Web a b} (R : GradedWebIso X x y) {p q : ℤ} {u : X}
include R

lemma nz (h : u ≠ 0) : R.map u ≠ 0 := fun e =>
  h (R.bij.injective (e.trans (map_zero R.map).symm))

lemma discreteChain : DiscreteChain X :=
  fun g n => (degreeBound (R.loc g) (R.nz n)).1

lemma bounds (h : NonzeroInDegree X p u) :
    leastWebDegree x y ≤ p ∧ leastWebDegree x y % 2 = p % 2 :=
      (degreeBound (R.loc h.1) (R.nz h.2)).2

lemma lowerBound (h : q ≤ leastWebDegree x y) : LowerBound X q :=
  fun k => h.trans (R.bounds k).1

lemma leastWebDegree_eq (h : NonzeroInDegree X p u) (low : p ≤ leastWebDegree x y + 1) :
    leastWebDegree x y = p := by
  have := R.bounds h
  omega

lemma isMinimal (h : NonzeroInDegree X p u) (low : p ≤ leastWebDegree x y + 1) :
    IsMinimal (R.map u) := by
  cases R.leastWebDegree_eq h low
  exact ⟨R.loc h.1, R.nz h.2⟩

lemma dimensionAtMostOne (low : p ≤ leastWebDegree x y + 1) : DimensionAtMostOne X p := by
  intro u v h g
  cases R.leastWebDegree_eq h low
  obtain ⟨c, k⟩ := MinDegree.scale (R.isMinimal h low) (R.loc g)
  exact ⟨c, R.bij.injective (k.trans (map_smul ..).symm)⟩

end GradedWebIso

variable {F : Type}

structure WebBounds (M : BarData) (D : PairingFamily F M.Obj) where
  source : BoundaryDegree
  target : BoundaryDegree
  w : List F
  e : List F
  completeOrder : CompleteOrder w e
  web : M.Obj → Web source target
  realizesMatching (i) : RealizesMatching (D.wires i) w e (web i)
  webComparison (i j) : GradedWebIso (M.D.homComplex i j) (web i) (web j)
  comp (i j k) (u v) :
    (webComparison i k).map ((M.D.comp i j k).e u v) =
      ((webComparison j k).map u) ⊚₀ ((webComparison i j).map v)

structure LeftBounds (M : BarData) (D : PairingFamily F M.Obj) extends WebBounds M D where
  z : BoundaryDegree
  x : Web z source
  y : Web z target
  left : RealizesMatching (D.tau false) [] w x
  right : RealizesMatching (D.tau false) [] e y
  coeff (i) : GradedWebIso (M.R.C i) (x.stack (web i)) y
  action (i j) (u v) :
    (coeff i).map ((M.R.act i j).e u v) =
      ((coeff j).map u) ⊚₀ ((stack z source target).onHom (MinDegree.unit .special x ⊗₀ (webComparison i j).map v))

structure RightBounds (M : BarData) (D : PairingFamily F M.Obj) extends WebBounds M D where
  z : BoundaryDegree
  x : Web source z
  y : Web target z
  left : RealizesMatching (D.tau true) w [] x
  right : RealizesMatching (D.tau true) e [] y
  coeff (i) : GradedWebIso (M.L.C i) x ((web i).stack y)
  action (i j) (u v) :
    (coeff j).map ((M.L.act i j).e u v) =
      ((stack source target z).onHom ((webComparison i j).map u ⊗₀ MinDegree.unit .special y)) ⊚₀ ((coeff i).map v)

variable [Fintype F] {M : BarData} {D : PairingFamily F M.Obj}

lemma CompleteOrder.length {w e : List F} (h : CompleteOrder w e) :
    w.length + e.length = Fintype.card F := by
  classical
  have s : (w++e).toFinset = Finset.univ := by ext; simp [h.all, ← List.mem_append]
  rw [← List.length_append, ← List.toFinset_card_of_nodup h.nodup, s, Finset.card_univ]

namespace WebBounds
variable (R : WebBounds M D)

lemma sum (i : M.Obj) : R.source.size + R.target.size = Fintype.card F := by
  rw [←(R.realizesMatching i).lengths.1, ←(R.realizesMatching i).lengths.2]
  exact R.completeOrder.length

lemma comparison (i j) :
    2 * leastWebDegree (R.web i) (R.web j) =
      Fintype.card F - 2 * (Fintype.card (Loops (D.wires i) (D.wires j)) : ℤ) := by
  rw [leastWebDegree_eq, (R.realizesMatching i).letter (R.realizesMatching j) R.completeOrder,
      Nat.card_eq_fintype_card,
      ← R.sum i, Nat.cast_add]

lemma pos (i j) : 0 ≤ leastWebDegree (R.web i) (R.web j) := by
  have s := R.comparison i j
  have t := Loops.bound (a := D.wires i) (b := D.wires j)
  omega

include R

lemma diag {i j} (h : HasDegree (M.D.homComplex i j) 0) : i = j := by
  obtain ⟨u, hu⟩ := h
  apply D.inj
  apply Loops.agree
  have s := R.comparison i j
  have t := (R.webComparison i j).bounds hu
  omega

lemma flip (i j) (h : HasDegree (M.D.homComplex i j) 1) : D.Flip j i := by
  obtain ⟨u, hu⟩ := h
  apply PairingFamily.Flip.symm
  apply D.flip
  have s := R.comparison i j
  have t := (R.webComparison i j).bounds hu
  omega

lemma near (i j) : 1 ≤ leastWebDegree (R.web i) (R.web j) + 1 := by
  have := R.pos i j
  omega

lemma comp_nonzero (i j k) : ProductNonzero (M.D.comp i j k) 1 1 := by
  intro u v hu hv e
  have nz := MinDegree.compose ((R.webComparison i j).isMinimal hv (R.near i j))
    ((R.webComparison j k).isMinimal hu (R.near j k)) (R.realizesMatching j).thin (fun _ => by
      have s := (R.webComparison i j).bounds hv
      have t := (R.webComparison j k).bounds hu
      have g := R.pos i k
      omega)
  rw [←R.comp, e, map_zero] at nz
  exact nz rfl

end WebBounds

def degreeFloor (n m : ℕ) : ℤ := ((m : ℤ) - n + 3) / 4

lemma degreeFloor_add (n m) : 0 ≤ degreeFloor n m + degreeFloor m n := by unfold degreeFloor; omega

private lemma lowerBound_degreeFloor (i) (s) {n m} (len : n+m = Fintype.card F) (p : ℤ)
    (cost : 2 * p = m - 2 * (Fintype.card (Loops (D.wires i) (D.tau s)) : ℤ)) :
    degreeFloor n m ≤ p := by
  have := D.bound s i
  unfold degreeFloor; omega

private lemma digon_degreeFloor (i) (s) {n m} (len : n+m = Fintype.card F) (p : ℤ)
    (cost : 2 * p = m - 2 * (Fintype.card (Loops (D.wires i) (D.tau s)) : ℤ))
    (low : p ≤ degreeFloor n m) (zero : degreeFloor n m + degreeFloor m n = 0) :
    D.Digon s i := by
  apply D.digon
  unfold degreeFloor at *
  omega

namespace LeftBounds
variable (R : LeftBounds M D)

abbrev lowerBound := degreeFloor R.source.size R.target.size

lemma comparison_vertex (i) :
    2 * leastWebDegree (R.x.stack (R.web i)) R.y =
      R.target.size - 2 * (Fintype.card (Loops (D.wires i) (D.tau false)) : ℤ) := by
  have h : R.z.size = 0 := R.left.lengths.1.symm
  rw [leastWebDegree_eq, (R.realizesMatching i).west R.left R.right R.completeOrder,
      Nat.card_eq_fintype_card, h]
  simp

lemma le_leastWebDegree (i) : R.lowerBound ≤ leastWebDegree (R.x.stack (R.web i)) R.y :=
  lowerBound_degreeFloor i false (R.sum i) _ (R.comparison_vertex i)

lemma digon (i) (h : HasDegree (M.R.C i) R.lowerBound) (zero : R.lowerBound +
      degreeFloor R.target.size R.source.size = 0) :
    D.Digon false i := by
  obtain ⟨u, k⟩ := h
  exact digon_degreeFloor i false (R.sum i) _ (R.comparison_vertex i)
    ((R.coeff i).bounds k).1 zero

lemma hold (i j) : ProductNonzero (M.R.act i j) R.lowerBound 1 := by
  intro u v hu hv e
  have nz := MinDegree.leftBoundary ((R.webComparison i j).isMinimal hv (R.near i j))
    ((R.coeff j).isMinimal hu (le_add_of_le_of_nonneg (R.le_leastWebDegree j) (by decide)))
    (R.realizesMatching j).thin (fun _ => by
      have s := (R.webComparison i j).bounds hv
      have t := (R.coeff j).bounds hu
      have g := R.le_leastWebDegree i
      omega)
  rw [← R.action, e, map_zero] at nz
  exact nz rfl

end LeftBounds

namespace RightBounds
variable (R : RightBounds M D)

abbrev lowerBound := degreeFloor R.target.size R.source.size

lemma comparison_vertex (i) :
    2 * leastWebDegree R.x ((R.web i).stack R.y) =
      R.source.size - 2 * (Fintype.card (Loops (D.wires i) (D.tau true)) : ℤ) := by
  have h : R.z.size = 0 := R.left.lengths.2.symm
  rw [leastWebDegree_eq, (R.realizesMatching i).east R.left R.right R.completeOrder,
      Nat.card_eq_fintype_card, h]
  simp

lemma le_leastWebDegree (i) : R.lowerBound ≤ leastWebDegree R.x ((R.web i).stack R.y) :=
  lowerBound_degreeFloor i true ((Nat.add_comm ..).trans (R.sum i)) _ (R.comparison_vertex i)

lemma digon (i) (h : HasDegree (M.L.C i) R.lowerBound) (zero : R.lowerBound +
      degreeFloor R.source.size R.target.size = 0) :
    D.Digon true i := by
  obtain ⟨u, k⟩ := h
  exact digon_degreeFloor i true ((Nat.add_comm ..).trans (R.sum i)) _ (R.comparison_vertex i)
    ((R.coeff i).bounds k).1 zero

lemma hold (i j) : ProductNonzero (M.L.act i j) 1 R.lowerBound := by
  intro u v hu hv e
  have nz := MinDegree.rightBoundary ((R.webComparison i j).isMinimal hu (R.near i j))
    ((R.coeff i).isMinimal hv (le_add_of_le_of_nonneg (R.le_leastWebDegree i) (by decide)))
    (R.realizesMatching i).thin (fun _ => by
      have s := (R.webComparison i j).bounds hu
      have t := (R.coeff i).bounds hv
      have g := R.le_leastWebDegree j
      omega)
  rw [← R.action, e, map_zero] at nz
  exact nz rfl

end RightBounds

structure BarUnit (M : BarData) where
  id (i) : M.D.homComplex i i
  graded (i) : id i ∈ (M.D.homComplex i i).G (degree 0)
  after {i j} (x) : (M.D.comp i j j).e (id j) x = x
  rightAction_unit {i} (x) : (M.L.act i i).e (id i) x = x
  before {i j} (x) : (M.D.comp i i j).e x (id i) = x
  ends {i} (x) : (M.R.act i i).e x (id i) = x

def bounds_barBounds (W : LeftBounds M D) (E : RightBounds M D)
    (p : W.source.size = E.source.size) (q : W.target.size = E.target.size) (U : BarUnit M) :
    BarBounds M D.Safe where
  cyl i j := (W.webComparison i j).discreteChain
  rhs i := (W.coeff i).discreteChain
  lhs i := (E.coeff i).discreteChain
  id := U.id
  graded := U.graded
  after := U.after
  acts := U.rightAction_unit
  before := U.before
  ends := U.ends
  r := W.lowerBound
  l := E.lowerBound
  sum_nonneg := by
    unfold LeftBounds.lowerBound RightBounds.lowerBound; rw [p, q]; exact degreeFloor_add ..
  lowerBoundC i j := (W.webComparison i j).lowerBound (W.pos i j)
  lowerBoundR i := (W.coeff i).lowerBound (W.le_leastWebDegree i)
  lowerBoundL i := (E.coeff i).lowerBound (E.le_leastWebDegree i)
  diag := W.diag
  scalar i := (W.webComparison i i).dimensionAtMostOne (le_add_of_le_of_nonneg (W.pos i i) (by decide))
  thinC i j := (W.webComparison i j).dimensionAtMostOne (W.near i j)
  thinR i := (W.coeff i).dimensionAtMostOne (le_add_of_le_of_nonneg (W.le_leastWebDegree i) (by decide))
  thinL i := (E.coeff i).dimensionAtMostOne (le_add_of_le_of_nonneg (E.le_leastWebDegree i) (by decide))
  holdC := W.comp_nonzero
  holdR := W.hold
  holdL := E.hold
  pairingRigidity zero n S step left right := by
    refine D.pairingRigidity n S (fun w hw j => W.flip _ _ (step w hw j))
      (fun w hw => W.digon _ (left w hw) ?_)
      (fun w hw => E.digon _ (right w hw) ?_)
    · rw [p, q]; exact zero
    · rw [←p, ←q, add_comm]; exact zero

end Annulus.ParallelCores.PlanarLines

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Annulus.ParallelCores.PlanarLines

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG
  OAI.CategoryTheory.DG.MarkedDG OAI.CategoryTheory.TwistedComplex
open Skein.SignedDisk.WebSector Skein.SignedDisk.ResolutionCube
open _root_.CategoryTheory
open Function (Bijective Surjective Injective)

variable {a b c : BoundaryDegree}

abbrev WebCategory (a b : BoundaryDegree) := (WebComplexes .special a b).underlying.indexed

abbrev webObj (x : Web a b) : (PlanarLines.WebCategory a b).Obj := webObject .special x

variable {x y z : Web a b}

private abbrev webHomMap {x y : Web a b} :
    WebArrow x y →ₗ[ℂ] (PlanarLines.WebCategory a b).dg.homComplex (webObj x) (webObj y) :=
  inclusionMap (S := Skein.SignedDisk.ResolutionCube.WebCategory .special a b)

private lemma webHomMap_bij : Bijective (webHomMap (x := x) (y := y)) :=
  inclusionMap_bij

def webHom : WebArrow x y ≃ₗ[ℂ] (PlanarLines.WebCategory a b).dg.cohomHom (webObj x) (webObj y) :=
  homologyEquiv

private lemma webHom_cohomology (u : WebArrow x y) : Represents (webHomMap u) (webHom u) := ⟨_, rfl⟩

lemma webHom_loc (u : WebArrow x y) {d} : Morita.Homogeneous d (webHom u) ↔ Homogeneous d u := by
  rw [← homogeneous_inclusionMap_iff (S := Skein.SignedDisk.ResolutionCube.WebCategory .special a
        b)]
  constructor
  · intro g
    obtain ⟨w, h, t⟩ := rep_homogeneous g
    obtain ⟨r, rfl⟩ := webHomMap_bij.2 w
    cases webHom.injective ((webHom_cohomology r).unique t)
    exact h
  · exact fun g => Cochain.cl_G _ _ g

lemma webHom_mul (v : WebArrow y z) (u : WebArrow x y) :
    webHom (v ⊚₀ u) = webHom v ⋄ webHom u  := homologyEquiv_mul ..

abbrev webIdentity (x : Web a b) := MinDegree.unit .special x

lemma webHom_unit (x : Web a b) :
    webHom (webIdentity x) = (PlanarLines.WebCategory a b).dg.one (webObj x)  := homologyEquiv_e ..

def stackHom {x y : Web a b} {u v : Web b c} (m : WebArrow x y) (n : WebArrow u v) :
    WebArrow (x.stack u) (y.stack v) :=
  (Skein.SignedDisk.WebSector.stack a b c).onHom (m ⊗₀ n)

def stackIso (x : Web a b) (u : Web b c) :
    Morita.CohomologyIso (PlanarLines.WebCategory a c).dg (webObj (x.stack u))
      (Skein.SignedDisk.ResolutionCube.stack (webObj x) (webObj u)) :=
  (componentIso₂ (stackBase .special) x u).iso

lemma stackIso_square {u v : Web b c} (m : WebArrow x y) (n : WebArrow u v) :
    Morita.CohomologyIso.Square (stackIso x u) (stackIso y v) (webHom (stackHom m n))
      ((stackFunctor .special).mapCohomology₂ (webHom m) (webHom n)) := by
  apply ((Represents.val (componentIso₂ (stackBase .special) y v)).mul (webHom_cohomology _)).unique
  have h :
      (componentIso₂ (stackBase .special) y v).val ⊚₀ webHomMap (stackHom m n) =
        map (stackFunctor .special) (webHomMap m ⊗₀ webHomMap n) ⊚₀ (componentIso₂ (stackBase .special) x u).val :=
    componentIso₂_map (stackBase .special) m n
  rw [h]
  exact ((webHom_cohomology m).binary (stackFunctor .special) (webHom_cohomology n)).mul
    (Represents.val _)

structure WebModel (X : MarkedDG) (a b : BoundaryDegree) where
  comparison : X ⟶ PlanarLines.WebCategory a b
  fullyFaithful : QuasiFullyFaithful comparison

namespace WebModel

variable {X : MarkedDG} (K : PlanarLines.WebModel X a b)
variable {i j k : X.Obj}

abbrev RepresentsWeb (i : X.Obj) (x : Web a b) :=
  Morita.CohomologyIso (PlanarLines.WebCategory a b).dg (K.comparison.obj i) (webObj x)

def models (i : X.Obj) (x : Web a b) := Nonempty (K.RepresentsWeb i x)

def gradedWebIso (p : K.RepresentsWeb i x) (q : K.RepresentsWeb j y) :
    GradedWebIso (X.dg.homComplex i j).coh x y where
  map := webHom.symm.toLinearMap.comp ((p.transportHom q).comp K.comparison.map).toLinearMap
  loc {d u} h := by
    change Homogeneous d (webHom.symm (p.transportHom q (K.comparison.map u)))
    rw [←webHom_loc, webHom.apply_symm_apply]
    exact (p.transportHom q).graded (K.comparison.map.graded h)
  bij := by
    change Bijective ((webHom (x := x) (y := y)).symm ∘ p.transportHom q ∘ K.comparison.map)
    exact webHom.symm.bijective.comp ((p.transportHom_bijective q).comp (K.fullyFaithful i j))

lemma hom_eq_iff_square (p : K.RepresentsWeb i x) (q : K.RepresentsWeb j y) (u : X.dg.cohomHom i j)
    (m : WebArrow x y) :
    (K.gradedWebIso p q).map u = m ↔ Morita.CohomologyIso.Square p q (K.comparison.map u)
      (webHom m) := by
  change webHom.symm (p.transportHom q (K.comparison.map u)) = m ↔ _
  rw [webHom.symm_apply_eq, p.transportHom_eq]

lemma calibrated (p : K.RepresentsWeb i x) (q : K.RepresentsWeb j y) (u : X.dg.cohomHom i j) :
    Morita.CohomologyIso.Square p q (K.comparison.map u) (webHom ((K.gradedWebIso p q).map u)) :=
  (K.hom_eq_iff_square ..).mp rfl

lemma inducedHom_mul (p : K.RepresentsWeb i x) (q : K.RepresentsWeb j y) (r : K.RepresentsWeb k z)
    (u : X.dg.cohomHom j k) (v : X.dg.cohomHom i j) :
    (K.gradedWebIso p r).map (u ⋄ v) =
      ((K.gradedWebIso q r).map u) ⊚₀ ((K.gradedWebIso p q).map v) := by
  rw [K.hom_eq_iff_square, K.comparison.map_mul, webHom_mul]
  exact (K.calibrated ..).mul (K.calibrated ..)

lemma iso_of_webIso (hx : K.models i x) (hy : K.models j y) (p : WebIso x y) :
    IsoObjects X i j :=
  reflect_like K.fullyFaithful ⟨(hx.some.trans (label .special p).iso).trans hy.some.symm⟩

end WebModel

structure DimensionAndSupport (X : MarkedDG) (x y : X.Obj) (n : ℕ) : Prop where
  finite : Module.Finite ℂ (X.dg.cohomHom x y)
  size : Module.finrank ℂ (X.dg.cohomHom x y) = 2 ^ n
  detect (u : X.dg.cohomHom x y) :
    u ≠ 0 → ∃ v, u ⋄ v ≠ 0 ∧ v ⋄ u ≠ 0

namespace WebModel
variable {X : MarkedDG} (K : PlanarLines.WebModel X a b) {i j : X.Obj}

lemma dimensionAndSupport (hx : K.models i x) (hy : K.models j y) :
    DimensionAndSupport X i j (RealizesMatching.count x y) := by
  obtain ⟨p⟩ := hx
  obtain ⟨q⟩ := hy
  let e : X.dg.cohomHom i j ≃ₗ[ℂ] WebArrow x y :=
    LinearEquiv.ofBijective (K.gradedWebIso p q).map (K.gradedWebIso p q).bij
  constructor
  · have : Module.Finite ℂ (WebArrow x y) := TracePairing.small (S := webModel a b) x y
    exact Module.Finite.equiv e.symm
  · exact (LinearEquiv.finrank_eq e).trans MinDegree.rank_eq
  · intro u hu
    obtain ⟨v, h, k⟩ := TracePairing.detect ((K.gradedWebIso p q).nz hu)
    obtain ⟨v, rfl⟩ := (K.gradedWebIso q p).bij.2 v
    erw [← K.inducedHom_mul] at h k
    exact ⟨v, fun t => h (by rw [t, map_zero]), fun t => k (by rw [t, map_zero])⟩

lemma dimensionAndSupport_end (hx : K.models i x) (thin : CircleFree x) :
    DimensionAndSupport X i i ((a.size + b.size)/2) := by
  have h := leastWebDegree_eq x x
  rw [MinDegree.self thin] at h
  rw [show (a.size + b.size)/2 = RealizesMatching.count x x by omega]
  exact K.dimensionAndSupport hx hx

end WebModel

namespace DimensionAndSupport
variable {X Y : MarkedDG} {f : X ⟶ Y} {i j : X.Obj} {n : ℕ}

lemma inj_iff (h : DimensionAndSupport X i j n) (k : DimensionAndSupport Y (f.obj i) (f.obj j) n) :
    Injective (f.map (i := i) (j := j)) ↔ Surjective (f.map (i := i) (j := j)) := by
  have ha := h.finite
  have hb := k.finite
  exact LinearMap.injective_iff_surjective_of_finrank_eq_finrank (h.size.trans k.size.symm)

lemma injects (h : DimensionAndSupport X i i n) (k : DimensionAndSupport Y (f.obj i) (f.obj i) n)
    (s : SurjectiveOnEnd f i) :
    Injective (f.map (i := i) (j := i)) := (h.inj_iff k).mpr s

lemma of_representation (h : DimensionAndSupport X i j n) (k : DimensionAndSupport Y (f.obj i)
      (f.obj j) n)
    (e : Injective (f.map (i := i) (j := i)) ∨ Injective (f.map (i := j) (j := j))) :
    Bijective (f.map (i := i) (j := j)) := by
  suffices a : Injective (f.map (i := i) (j := j)) from ⟨a, (h.inj_iff k).mp a⟩
  refine (injective_iff_map_eq_zero _).mpr (fun x hx => by_contra fun ne => ?_)
  obtain ⟨y, h₁, h₂⟩ := h.detect _ ne
  rcases e with e|e
  · exact h₂ (e (by rw [f.map_mul, hx, map_zero, map_zero]))
  exact h₁ (e (by rw [f.map_mul, hx, map_zero, map_zero]; rfl))

end DimensionAndSupport
end Annulus.ParallelCores.PlanarLines

end

end OAI.Geometry.ExoticSphere
