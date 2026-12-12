import Mathlib.Topology.Homotopy.Lifting
import OAI.Geometry.ExoticSphere.AnnularWords.AngularCoordinates
import OAI.Geometry.ExoticSphere.Holonomy.FiberEmbeddings

/-!
The evaluation of a framed configuration in a rank-two local system is compatible with embeddings
and disjoint union. Winding number parametrizes paths on the annulus.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

namespace Holonomy

open Manifold.Gluing Manifold.Cutting Manifold.Surface
open Set Function
open scoped _root_.Topology
set_option backward.isDefEq.respectTransparency false

open Skein.EnhancedSewing AnnularWords OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

structure LocalSystem (X : Type) [TopologicalSpace X] where
  transport {x y : X} : Path.Homotopic.Quotient x y → GL₂
  transport_id (x : X) : transport (.refl x) = 1
  transport_comp {x y z : X} (p : Path.Homotopic.Quotient x y)
    (q : Path.Homotopic.Quotient y z) : transport (p.trans q) = transport q * transport p

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def LocalSystem.gauge (ρ : LocalSystem X) (g : X → GL₂) : LocalSystem X where
  transport {x y} p := g y * ρ.transport p * (g x)⁻¹
  transport_id _ := by rw [ρ.transport_id]; group
  transport_comp _ _ := by rw [ρ.transport_comp]; group

def LocalSystem.pull (ρ : LocalSystem Y) (f : C(X, Y)) : LocalSystem X where
  transport p := ρ.transport (p.map f)
  transport_id x := ρ.transport_id (f x)
  transport_comp {x y z} p q := by
    have e : (p.trans q).map f = (p.map f).trans (q.map f) :=
      (FundamentalGroupoid.map f).map_comp (X := ⟨x⟩) (Y := ⟨y⟩) (Z := ⟨z⟩) p q
    rw [e, ρ.transport_comp]

/-- The zero-holonomy evaluation point. -/
def trivialLocalSystem (X : Type) [TopologicalSpace X] : LocalSystem X where
  transport _ := 1
  transport_id _ := rfl
  transport_comp _ _ := (one_mul _).symm

def regular (X : Type) [TopologicalSpace X] : Subalgebra ℂ (LocalSystem X → ℂ) :=
  Algebra.adjoin ℂ {f | ∃ (x y : X) (p : Path.Homotopic.Quotient x y)
    (i j : BasisIndex), f = fun ρ => (ρ.transport p).val i j}

def projectivelyEquivalent (ρ σ : LocalSystem X) : Prop :=
  ∀ {x y : X} (p : Path.Homotopic.Quotient x y),
    ∃ z : ℂ, (ρ.transport p).val = z • (σ.transport p).val

variable {S T : Manifold.Collars.OrientedManifold 2}

def alongFiberEmbedding (ρ : LocalSystem T.X) (f : FiberEmbedding S T) : LocalSystem S.X :=
  ρ.pull ⟨f.base, f.cont⟩

def diskFrame : Manifold.Collars.OrientedEmbedding (total Disk) models.annulus.cylinder.inside where
  f := (Equiv.prodAssoc Circle Band Band).symm
  preservesOrientation := by
    rw [Manifold.Collars.cylinder_orientation, models.annulus_dir]
    exact (Manifold.Orientation.positive_assoc Manifold.Orientation.circleOrientation
        Manifold.Orientation.bandOrientation Manifold.Orientation.bandOrientation).inverse
      (Equiv.prodAssoc Circle Band Band).left_inv
      (Equiv.prodAssoc Circle Band Band).surjective
  inj := Equiv.injective _

def torusFrame :
    Manifold.Collars.OrientedEmbedding (total Annulus) models.torus.cylinder.inside where
  f := (Equiv.prodAssoc Circle Circle Band).symm
  preservesOrientation := by
    rw [Manifold.Collars.cylinder_orientation, models.torus_dir]
    exact (Manifold.Orientation.positive_assoc Manifold.Orientation.circleOrientation
        Manifold.Orientation.circleOrientation Manifold.Orientation.bandOrientation).inverse
      (Equiv.prodAssoc Circle Circle Band).left_inv
      (Equiv.prodAssoc Circle Circle Band).surjective
  inj := Equiv.injective _

abbrev disk : ProductChart := ⟨Disk, models.annulus.cylinder, diskFrame,
  (Equiv.prodAssoc Circle Band Band).symm.surjective⟩

abbrev torus : ProductChart := ⟨Annulus, models.torus.cylinder, torusFrame,
  (Equiv.prodAssoc Circle Circle Band).symm.surjective⟩

lemma disk_decomposable : disk.Decomposable := ⟨diskHeightDecomposition⟩

structure DirectEmbedding (F G : ProductChart) extends FiberEmbedding F.surface G.surface where
  direct : flip = false

variable {F G H : ProductChart}

def DirectEmbedding.refl (F : ProductChart) : DirectEmbedding F F := ⟨.refl _, rfl⟩

def DirectEmbedding.straight (F G : ProductChart)
    (p : Manifold.Collars.OrientedEmbedding F.surface G.surface) :
    DirectEmbedding F G :=
  ⟨.straight p, rfl⟩

def DirectEmbedding.comp (p : DirectEmbedding F G) (q : DirectEmbedding G H) :
    DirectEmbedding F H where
  toFiberEmbedding := p.toFiberEmbedding.comp q.toFiberEmbedding
  direct := by
    change (p.flip ^^ q.flip) = false
    rw [p.direct, q.direct]; rfl

abbrev DirectEmbedding.toCylinderPlacement (p : DirectEmbedding F G) := into F G p.toFiberEmbedding

abbrev DirectEmbedding.pull (p : DirectEmbedding F G) (ρ : LocalSystem G.surface.X) :=
  alongFiberEmbedding ρ p.toFiberEmbedding

def strip : DirectEmbedding disk torus :=
  .straight _ _ {
    f := fun (y, w) => (Circle.exp y.val, w)
    preservesOrientation := (Manifold.Orientation.positive_band_val.comp
        Manifold.Orientation.positive_circ).prod (.identity Manifold.Orientation.bandOrientation)
    inj := (show Injective (fun y : Band => Circle.exp y.val) from
      fun _ _ h => Subtype.ext
        (Manifold.Orientation.injectiveOn_circleExp (Subtype.property _) (Subtype.property _) h)).prodMap injective_id }

lemma toCylinderPlacement_strip : strip.toCylinderPlacement = models.annulusInTorus.strip := by
  apply Manifold.Collars.OrientedEmbedding.ext_fun
  funext x
  obtain ⟨y, rfl⟩ := disk.surjective x
  rw [DirectEmbedding.toCylinderPlacement, into_frame]; rfl

variable {R : PhasedCategories} {b : CylinderOps} {h : PhaseMode}

abbrev DirectEmbedding.unaryOperation (p : DirectEmbedding F G) (R : PhasedCategories)
    (h : PhaseMode) :=
  R.emptyBoundaryOps.one h _ _ p.toCylinderPlacement

structure SplitDirectEmbedding (F G H : ProductChart) where
  l : DirectEmbedding F H
  r : DirectEmbedding G H
  disjointImages : Disjoint (range l.base) (range r.base)

def SplitDirectEmbedding.toCylinderPlacement (p : SplitDirectEmbedding F G H) :
    Skein.TangleCategory.SplitPlace F.cylinder.inside G.cylinder.inside H.cylinder.inside :=
  ⟨p.l.toCylinderPlacement, p.r.toCylinderPlacement, apart_into _ _ _ p.disjointImages⟩

abbrev SplitDirectEmbedding.two (p : SplitDirectEmbedding F G H) (R : PhasedCategories)
    (h : PhaseMode) :=
  R.emptyBoundaryOps.binaryOp h _ _ _ p.toCylinderPlacement

structure PlacedWord (h : PhaseMode) (F : ProductChart) where
  word : Word h
  directEmbedding : DirectEmbedding disk F

def PlacedWord.postcompose (x : PlacedWord h F) (p : DirectEmbedding F G) : PlacedWord h G :=
  ⟨x.word, x.directEmbedding.comp p⟩

/-- `Configuration` fields. -/
structure DiskLabel (h : PhaseMode) (F : ProductChart) where
  boundaryLabel : PhasedTangle (nil h F.cylinder)
  word : Word h
  centers : Fin word.n → F.surface.X
  nodes : List (PlacedWord h F)

namespace DiskLabel

def vac (h : PhaseMode) (F : ProductChart) : DiskLabel h F :=
  ⟨emptyTangle, .nil, Fin.elim0, []⟩

def ofWord (D : AnnularModelAt R b models h) (w : Word h) : DiskLabel h disk :=
  ⟨D.words.obj w, w, fun _ => (0, 0), if w.n = 0 then [] else [⟨w, .refl disk⟩]⟩

def pushforward (R : PhasedCategories) (p : DirectEmbedding F G) (x : DiskLabel h F) :
    DiskLabel h G where
  boundaryLabel := (p.unaryOperation R h).obj x.boundaryLabel
  word := x.word
  centers := p.base ∘ x.centers
  nodes := x.nodes.map (·.postcompose p)

def join (R : PhasedCategories) (p : SplitDirectEmbedding F G H) (x : DiskLabel h F)
    (y : DiskLabel h G) :
    DiskLabel h H where
  boundaryLabel := (p.two R h).obj x.boundaryLabel y.boundaryLabel
  word := x.word.append y.word
  centers := Fin.append (p.l.base ∘ x.centers) (p.r.base ∘ y.centers)
  nodes := x.nodes.map (·.postcompose p.l) ++ y.nodes.map (·.postcompose p.r)

end DiskLabel

inductive Generated (D : AnnularModelAt R b models h) :
    {F : ProductChart} → DiskLabel h F → Prop where
| vac (F : ProductChart) : Generated D (.vac h F)
| ofWord (w : Word h) : Generated D (.ofWord D w)
| pushforward {F G : ProductChart} (p : DirectEmbedding F G) {x : DiskLabel h F} :
    Generated D x → Generated D (.pushforward R p x)
| join {F G H : ProductChart} (p : SplitDirectEmbedding F G H) {x : DiskLabel h F} {y : DiskLabel h G} :
    Generated D x → Generated D y → Generated D (.join R p x y)

/-- A placed collection of word-labelled disks. -/
structure Configuration (D : AnnularModelAt R b models h)
    (F : ProductChart) extends DiskLabel h F where
  generated : Generated D toDiskLabel

variable {D : AnnularModelAt R b models h}

def tensorMatrix (w : Word h) (g : Fin w.n → GL₂) : RepHom w w :=
  Matrix.of fun i j => ∏ k, if w.sign k then (g k).val (i k) (j k) else (g k).inv (j k) (i k)

namespace Configuration

abbrev vac (D : AnnularModelAt R b models h) (F : ProductChart) : Configuration D F := ⟨_, .vac F⟩

abbrev ofWord (D : AnnularModelAt R b models h) (w : Word h) : Configuration D disk :=
  ⟨_, .ofWord w⟩

abbrev pushforward (p : DirectEmbedding F G) (x : Configuration D F) : Configuration D G :=
  ⟨_, .pushforward p x.generated⟩

abbrev join (p : SplitDirectEmbedding F G H) (x : Configuration D F) (y : Configuration D G) :
    Configuration D H :=
  ⟨_, .join p x.generated y.generated⟩

abbrev span (x y : Configuration D F) :=
  (R.emptyBoundaryCategory h F.cylinder).cohomHom x.boundaryLabel y.boundaryLabel

abbrev gauge (x : Configuration D F) (g : F.surface.X → GL₂) : RepHom x.word x.word :=
  tensorMatrix x.word (g ∘ x.centers)

end Configuration

structure Admissible (x y : Configuration D F) (f : LocalSystem F.surface.X →
      RepHom x.word y.word) :
    Prop where
  regular : ∀ i j, (fun ρ => f ρ i j) ∈ regular F.surface.X
  gauge_equivariant (ρ) (g) : f (ρ.gauge g) * x.gauge g = y.gauge g * f ρ
  projectively_invariant : h = .lifted → ∀ ρ σ, projectivelyEquivalent ρ σ → f ρ = f σ

/-- Holonomy `HolonomyReader`. -/
structure HolonomyReader (D : AnnularModelAt R b models h) where
  read {F : ProductChart} (ρ : LocalSystem F.surface.X) (x y : Configuration D F) :
    x.span y →ₗ[ℂ] RepHom x.word y.word
  map_id {F : ProductChart} (hf : F.Decomposable) (ρ) (x : Configuration D F) :
    read ρ x x ((R.emptyBoundaryCategory h _).one x.boundaryLabel) = 1
  map_comp {F : ProductChart} (hf : F.Decomposable) (ρ) (x y z : Configuration D F)
    (u : y.span z) (v : x.span y) :
      read ρ x z (u ⋄ v) = read ρ y z u * read ρ x y v
  degreeBound {F : ProductChart} (hf : F.Decomposable) (x y : Configuration D F) (u : x.span y) {d} :
    Morita.Homogeneous d u → u ≠ 0 → d.1 ≤ 0 ∧ 0 ≤ d.2 ∧ (d.2 = 0 → d.1 = 0)
  graded {F : ProductChart} (hf : F.Decomposable) (ρ) (x y : Configuration D F) (u : x.span y) {d} :
    d ≠ 0 → Morita.Homogeneous d u → read ρ x y u = 0
  faithful {F : ProductChart} (hf : F.Decomposable) (x y : Configuration D F) (u : x.span y) :
    Morita.Homogeneous 0 u → (∀ ρ, read ρ x y u = 0) → u = 0
  admissible {F : ProductChart} (hf : F.Decomposable) (x y : Configuration D F) (u : x.span y) :
    Admissible x y (fun ρ => read ρ x y u)
  full {F : ProductChart} (hf : F.Decomposable) (x y : Configuration D F) (f) :
    Admissible x y f → ∃ u, Morita.Homogeneous 0 u ∧ ∀ ρ, read ρ x y u = f ρ
  map_word (ρ) (w v : Word h) (u : D.words.hom R w v) :
    read ρ (.ofWord D w) (.ofWord D v) u = D.matrices.map u
  map_embedding {F G : ProductChart} (hf : F.Decomposable) (hg : G.Decomposable) (p : DirectEmbedding F G)
    (ρ) (x y : Configuration D F) (u : x.span y) :
    read ρ (.pushforward p x) (.pushforward p y) ((R.one (p.unaryOperation R h)).mapCohomology u)
      = read (p.pull ρ) x y u
  map_tensor {F G H : ProductChart} (hf : F.Decomposable) (hg : G.Decomposable) (hh : H.Decomposable) (p : SplitDirectEmbedding F G H)
    (ρ) (x y : Configuration D F) (x' y' : Configuration D G) (u : x.span y) (v : x'.span y') (i j k l) :
    read ρ (.join p x x') (.join p y y')
      ((R.binaryOp (p.two R h)).mapCohomology₂ u v) (Fin.append i k) (Fin.append j l)
      = read (p.l.pull ρ) x y u i j * read (p.r.pull ρ) x' y' v k l

end Holonomy

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Holonomy

open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein Skein.EnhancedSewing AnnularWords
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

def SplitDirectEmbedding.switch {F G H} (p : SplitDirectEmbedding F G H) :
    SplitDirectEmbedding G F H :=
  ⟨p.r, p.l, p.disjointImages.symm⟩

variable {R : PhasedCategories} {b : CylinderOps} {h : PhaseMode}
variable {D : AnnularModelAt R b models h}

def Configuration.cross {F} (x y : Configuration D F) (e : x.boundaryLabel = y.boundaryLabel) :
    x.span y :=
  show (R.emptyBoundaryCategory h F.cylinder).cohomHom x.boundaryLabel y.boundaryLabel from e ▸
    (R.emptyBoundaryCategory h F.cylinder).one x.boundaryLabel

/-- Ordinary flip comparison (only needed in disk). -/
def SymmetricOnDisks (A : HolonomyReader D) : Prop :=
  ∀ (p : SplitDirectEmbedding Holonomy.disk Holonomy.disk Holonomy.disk)
    (ρ : LocalSystem Holonomy.disk.surface.X) (x y : Configuration D Holonomy.disk)
    (e : (x.join p y).boundaryLabel = (y.join p.switch x).boundaryLabel) (i j k l),
    A.read ρ (x.join p y) (y.join p.switch x) (Configuration.cross _ _ e)
      (Fin.append k l) (Fin.append i j) =
        if i = l ∧ j = k then 1 else 0

end Holonomy

end

end OAI.Geometry.ExoticSphere

/-! Wind classification of homotopy classes on the tor annulus, with the **negative** meridian
evaluating to one. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Holonomy

open Manifold.Gluing Manifold.Cutting Manifold.Surface Set Function Filter _root_.Topology
open Skein.EnhancedSewing AnnularWords OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

set_option backward.isDefEq.respectTransparency false

local instance : ContractibleSpace Band := (convex_Ioo _ _).contractibleSpace
  ⟨_, (0 : Band).property⟩

open scoped unitInterval Real

variable {x y z : torus.surface.X}

def azimuth (x : torus.surface.X) := Complex.arg x.1

def angleAt (x : torus.surface.X) (n : ℤ) : ℝ := azimuth x - n * (2 * π)

lemma exp_azimuth (x : torus.surface.X) : Circle.exp (azimuth x) = x.1 := Circle.exp_arg _

lemma exp_angleAt (x : torus.surface.X) (n : ℤ) : Circle.exp (angleAt x n) = x.1 := by
  rw [angleAt, Circle.exp_sub, Circle.exp_int_mul_two_pi, exp_azimuth, div_one]

lemma angleAt_inj (x : torus.surface.X) : Injective (angleAt x) := by
  intro m n e
  exact_mod_cast (mul_right_cancel₀ (show 2 * π ≠ 0 by positivity))
    (sub_right_inj.mp e)

def liftedAngle (p : Path.Homotopic.Quotient x y) :=
  Circle.isCoveringMap_exp.monodromy (p.map ⟨Prod.fst, continuous_fst⟩)
    ⟨azimuth x, exp_azimuth x⟩

lemma tail_exists (p : Path.Homotopic.Quotient x y) :
    ∃ n, (liftedAngle p).val = angleAt y n := by
  have e : Circle.exp (liftedAngle p) = y.1 := (liftedAngle p).property
  obtain ⟨m, h⟩ := Circle.exp_eq_exp.mp (e.trans (exp_azimuth y).symm)
  exact ⟨-m, by simp [angleAt, h]⟩

def windingNumber (p : Path.Homotopic.Quotient x y) := (tail_exists p).choose

lemma tail_eq (p : Path.Homotopic.Quotient x y) :
    (liftedAngle p).val = angleAt y (windingNumber p) := (tail_exists p).choose_spec

lemma windingNumber_eq (p : Path x y) (n : ℤ) (r : I → ℝ) (hr : Continuous r)
    (cover : ∀ t, Circle.exp (r t) = (p t).1)
    (start : r 0 = azimuth x) (finish : r 1 = angleAt y n) :
    windingNumber ⟦p⟧ = n := by
  apply angleAt_inj y
  rw [← tail_eq, ← finish]
  let q := p.map continuous_fst
  have e : q 0 = Circle.exp (azimuth x) := q.source.trans (exp_azimuth x).symm
  exact congrFun ((Circle.isCoveringMap_exp.eq_liftPath_iff e).mpr
    ⟨hr, funext cover, start⟩).symm 1

lemma windingNumber_wireTransport (p : Path x y) {n} (e : windingNumber ⟦p⟧ = n) :
    ∃ r : Path (azimuth x) (angleAt y n), ∀ t, Circle.exp (r t) = (p t).1 := by
  subst n
  let q := p.map continuous_fst
  have k : q 0 = Circle.exp (azimuth x) := q.source.trans (exp_azimuth x).symm
  exact ⟨⟨_, Circle.isCoveringMap_exp.liftPath_zero q _ k, tail_eq ⟦p⟧⟩,
    congrFun (Circle.isCoveringMap_exp.liftPath_lifts q _ k)⟩

lemma windingNumber_refl (x : torus.surface.X) : windingNumber (.refl x) = 0 :=
  windingNumber_eq (.refl x) 0 (fun _ => azimuth x) continuous_const
    (fun _ => exp_azimuth x) rfl (by simp [angleAt])

lemma windingNumber_trans (p : Path.Homotopic.Quotient x y)
    (q : Path.Homotopic.Quotient y z) :
    windingNumber (p.trans q) = windingNumber p + windingNumber q := by
  induction p, q using Quotient.inductionOn₂ with
  | _ p q =>
    set m := windingNumber ⟦p⟧
    set n := windingNumber ⟦q⟧
    obtain ⟨r, hr⟩ := windingNumber_wireTransport p (show windingNumber ⟦p⟧ = m from rfl)
    obtain ⟨s, hs⟩ := windingNumber_wireTransport q (show windingNumber ⟦q⟧ = n from rfl)
    let s' : Path (angleAt y m) (angleAt z (m+n)) := {
      toFun := fun t => s t - m * (2 * π)
      continuous_toFun := s.continuous.sub continuous_const
      source' := by rw [s.source]; rfl
      target' := by rw [s.target]; unfold angleAt; push_cast; ring }
    refine windingNumber_eq (p.trans q) (m+n) (r.trans s') (r.trans s').continuous ?_
      (r.trans s').source (r.trans s').target
    intro t
    rw [Path.trans_apply, Path.trans_apply]
    split
    · exact hr _
    · dsimp [s']
      rw [Circle.exp_sub, Circle.exp_int_mul_two_pi, div_one, hs]

private def coveringMap : C(ℝ × Band, torus.surface.X) :=
  ⟨Prod.map Circle.exp id, Circle.exp.continuous.prodMap continuous_id⟩

private lemma exists_lift_angularPath (p : Path x y) {n} (e : windingNumber ⟦p⟧ = n) :
    ∃ r : Path (azimuth x, x.2) (angleAt y n, y.2), ∀ t, coveringMap (r t) = p t := by
  obtain ⟨r, h⟩ := windingNumber_wireTransport p e
  exact ⟨r.prod (p.map continuous_snd), fun t => Prod.ext (h t) rfl⟩

private lemma by_paths {X : Type} [TopologicalSpace X] {a b c d : X}
    {p q : Path a b} {r s : Path c d}
    (hp : ∀ t, r t = p t) (hq : ∀ t, s t = q t) (h : r.Homotopic s) :
    p.Homotopic q := by
  have : c = a := by simpa using hp 0
  have : d = b := by simpa using hp 1
  subst a b
  simpa only [Path.ext (funext hp), Path.ext (funext hq)] using h

lemma windingNumber_injective (x y : torus.surface.X) :
    Injective (windingNumber (x := x) (y := y)) := by
  intro p q
  induction p, q using Quotient.inductionOn₂ with
  | _ p q =>
    intro e
    obtain ⟨r, hr⟩ := exists_lift_angularPath p e
    obtain ⟨s, hs⟩ := exists_lift_angularPath q rfl
    exact Quotient.sound (by_paths (r := r.map coveringMap.continuous)
      (s := s.map coveringMap.continuous) hr hs
      ((SimplyConnectedSpace.paths_homotopic r s).map coveringMap))

lemma windingNumber_surjective (x y : torus.surface.X) :
    Surjective (windingNumber (x := x) (y := y)) := by
  intro n
  let p := PathConnectedSpace.somePath (azimuth x, x.2) (angleAt y n, y.2)
  let q : Path x y := (p.map coveringMap.continuous).cast
    (Prod.ext (exp_azimuth x).symm rfl)
    (Prod.ext (exp_angleAt y n).symm rfl)
  exact ⟨⟦q⟧, windingNumber_eq q n (Prod.fst ∘ p) p.continuous.fst (fun _ => rfl)
    (congrArg Prod.fst p.source) (congrArg Prod.fst p.target)⟩

def arcEquiv (x y : torus.surface.X) : Path.Homotopic.Quotient x y ≃ ℤ :=
  Equiv.ofBijective windingNumber ⟨windingNumber_injective x y, windingNumber_surjective x y⟩

def arc (x y : torus.surface.X) : ℤ → Path.Homotopic.Quotient x y := (arcEquiv x y).symm

lemma arc_windingNumber (p : Path.Homotopic.Quotient x y) : arc x y (windingNumber p) = p :=
  (arcEquiv x y).left_inv p

lemma windingNumber_arc (x y : torus.surface.X) (n) : windingNumber (arc x y n) = n :=
  (arcEquiv x y).right_inv n

lemma arc_refl (x : torus.surface.X) : arc x x 0 = .refl x := by
  rw [← windingNumber_refl x, arc_windingNumber]

lemma arc_trans (x y z : torus.surface.X) (m n) :
    (arc x y m).trans (arc y z n) = arc x z (m+n) := by
  apply windingNumber_injective
  rw [windingNumber_trans, windingNumber_arc, windingNumber_arc, windingNumber_arc]

lemma windingNumber_congr (p : Path x y) {x' y' : torus.surface.X} (q : Path x' y')
    (eq : ∀ t, (p t).1 = (q t).1) : windingNumber ⟦p⟧ = windingNumber ⟦q⟧ := by
  have ex : x.1 = x'.1 := by simpa using eq 0
  have ey : y.1 = y'.1 := by simpa using eq 1
  obtain ⟨r, h⟩ := windingNumber_wireTransport q rfl
  refine windingNumber_eq p _ r r.continuous (fun t => (h t).trans (eq t).symm) ?_ ?_
  · rw [r.source, azimuth, azimuth, ex]
  · rw [r.target, angleAt, angleAt, azimuth, azimuth, ey]

lemma windingNumber_vertical (p : Path.Homotopic.Quotient x y)
    (f : C(torus.surface.X, torus.surface.X)) (hf : ∀ z, (f z).1 = z.1) :
    windingNumber (p.map f) = windingNumber p := by
  induction p using Quotient.inductionOn with
  | _ p => exact windingNumber_congr (p.map f.continuous) p (fun _ => hf _)

lemma azimuth_strip (x : disk.surface.X) : azimuth (strip.base x) = x.1.val :=
  Circle.arg_exp
    (by linarith [x.1.prop.left, Real.two_le_pi])
    (by linarith [x.1.prop.right, Real.two_le_pi])

lemma windingNumber_strip {x y : disk.surface.X} (p : Path.Homotopic.Quotient x y) :
    windingNumber (p.map ⟨strip.base, strip.cont⟩) = 0 := by
  induction p using Quotient.inductionOn with
  | _ p =>
    refine windingNumber_eq (p.map strip.cont) 0 (fun t => (p t).1.val)
      (continuous_subtype_val.comp p.continuous.fst)
      (fun _ => rfl) ?_ ?_ <;> simp [angleAt, azimuth_strip]

end Holonomy

end

end OAI.Geometry.ExoticSphere
