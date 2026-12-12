import OAI.Geometry.ExoticSphere.Holonomy.ConfigurationSupport
import OAI.Geometry.Skein.PhasedTangle.Placements

/-!
Disk fusion and annular stacking identify the holonomy evaluations of paired configurations.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

namespace Holonomy

open Manifold.Gluing Manifold.Cutting Manifold.Surface Set Function Filter _root_.Topology
open Skein.EnhancedSewing AnnularWords OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

set_option backward.isDefEq.respectTransparency false

variable {R : PhasedCategories} {b : CylinderOps} {h : PhaseMode} {D : AnnularModelAt R b models h}
variable {F G H K : ProductChart}

open Skein.TangleCategory

lemma halves_mem {Y : Manifold.Collars.OrientedManifold 2} (b : CylinderOps) (h : PhaseMode)
    (z : Y.X × Band)
    (hz : z.2 ≠ 0) :
    z ∈ range (stackingOperation b Y h).leftEmbedding.f ∪
      range (stackingOperation b Y h).rightEmbedding.f := by
  obtain ⟨x, y⟩ := z
  have ey : y.val ≠ 0 := fun e => hz (Subtype.ext e)
  have rl : (stackingOperation b Y h).leftEmbedding.f = Prod.map id leftHalf := (b.stack_maps ..).1
  have rr : (stackingOperation b Y h).rightEmbedding.f = Prod.map id rightHalf :=
    (b.stack_maps ..).2
  rw [rl, rr]
  rcases lt_or_gt_of_ne ey with g|g
  · left
    exact ⟨(x, ⟨2*y.val+1, by
      constructor <;> linarith [y.prop.left]⟩), Prod.ext rfl (Subtype.ext
        (by change (2*y.val+1-1)/2 = y.val; ring))⟩
  · right
    exact ⟨(x, ⟨2*y.val-1, by
      constructor <;> linarith [y.prop.right]⟩), Prod.ext rfl (Subtype.ext
        (by change (2*y.val-1+1)/2 = y.val; ring))⟩

lemma pair_vacuum (b : CylinderOps) (Y : Manifold.Collars.OrientedManifold 2) (h : PhaseMode) :
    (stackingOperation b Y h).obj Skein.EnhancedSewing.emptyTangle
      Skein.EnhancedSewing.emptyTangle = Skein.EnhancedSewing.emptyTangle := by
  let f := stackingOperation b Y h
  let w := f.obj Skein.EnhancedSewing.emptyTangle Skein.EnhancedSewing.emptyTangle
  have side (z : Y.X × Band) (hz : z.2 ≠ 0) :
      w.tangle.w z = 0 ∧ w.phase z = 1 := by
    rcases halves_mem b h z hz with ⟨q,rfl⟩ | ⟨q,rfl⟩
    · exact ⟨(Skein.FramedFamily.LocalDiffeoAt.cancel (f.leftEmbedding.preservesOrientation.regular
              q) (b' := 0)).mp
        (congrFun (f.underlying.innerL ..) _),
        congrFun (f.overL Skein.EnhancedSewing.emptyTangle Skein.EnhancedSewing.emptyTangle) _⟩
    · exact ⟨(Skein.FramedFamily.LocalDiffeoAt.cancel (f.rightEmbedding.preservesOrientation.regular
              q) (b' := 0)).mp
        (congrFun (f.underlying.innerR ..) _),
        congrFun (f.overR Skein.EnhancedSewing.emptyTangle Skein.EnhancedSewing.emptyTangle) _⟩
  have thru : (b.straight (0 : SurfacePoints h Y)).tangle.w = 0 := by
    have e : (0 : SurfacePoints h Y).points.w = 0 := by
      funext x; simp [FramedPoints.w, FramedPoints.empty, show (0 : SurfacePoints h Y).points = FramedPoints.empty _ from rfl]
    rw [(b.through (0 : SurfacePoints h Y)).1, e]
    rfl
  have clear (x : Y.X) (y : Band) : w.tangle.w (x, y) = 0 := by
    by_cases e : y = 0
    · subst y
      exact (b.mid (0 : SurfacePoints h Y) 0 0 _ _ _).trans (congrFun thru _)
    · exact (side (x, y) e).1
  refine PhasedTangle.ext (funext fun z => clear z.1 z.2) ?_
  funext ⟨x, y⟩
  have ct : Continuous (fun y : Band => w.phase (x, y)) := by
    have : Continuous w.phase :=
      continuousOn_univ.mp fun z hz =>
        w.compatiblePhase.off z hz fun ne => ne (clear z.1 z.2)
    exact this.comp (continuous_const.prodMk continuous_id)
  have : (fun y : Band => w.phase (x, y)) = (fun _ => 1) :=
    Continuous.ext_on (dense_compl_singleton 0) ct continuous_const
      (fun y hy => (side (x, y) hy).2)
  exact congrFun this y

lemma pair_split (R : PhasedCategories) (b : CylinderOps) (Y : Manifold.Collars.OrientedManifold 2)
    (h : PhaseMode)
    (p : SplitPlace Y.cylinder.inside Y.cylinder.inside Y.cylinder.inside)
    (l : p.l.f = Prod.map id leftHalf) (r : p.r.f = Prod.map id rightHalf) :
    stackingOperation b Y h = R.emptyBoundaryOps.binaryOp h _ _ _ p := by
  refine Skein.PhasedTangle.two_span ?_ ?_ Skein.EnhancedSewing.emptyTangle
    Skein.EnhancedSewing.emptyTangle ?_
  · rw [(R.emptyBoundaryOps.binary_supported ..).1, l]
    exact (b.stack_maps ..).1
  · rw [(R.emptyBoundaryOps.binary_supported ..).2.1, r]
    exact (b.stack_maps ..).2
  · rw [pair_vacuum, R.emptyBoundaryOps.binary_empty]

lemma leftCompression_positive :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.bandOrientation
      Manifold.Orientation.bandOrientation leftHalf :=
  Manifold.Orientation.positive_band_val.of_comp_left Subtype.val_injective
    (Manifold.Orientation.positive_band_val.comp (Manifold.Orientation.positive_real
          (f := fun x => (x-1)/2) (by fun_prop)
      fun x => by
        rw [(((hasDerivAt_id' x).sub_const 1).div_const 2).deriv]
        norm_num))

lemma txR_pos :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.bandOrientation
      Manifold.Orientation.bandOrientation rightHalf :=
  Manifold.Orientation.positive_band_val.of_comp_left Subtype.val_injective
    (Manifold.Orientation.positive_band_val.comp (Manifold.Orientation.positive_real
          (f := fun x => (x+1)/2) (by fun_prop)
      fun x => by
        rw [(((hasDerivAt_id' x).add_const 1).div_const 2).deriv]
        norm_num))

lemma inj_txL : Injective leftHalf := by
  intro x y e
  have : (x.val-1)/2 = (y.val-1)/2 := congrArg Subtype.val e
  exact Subtype.ext (by linarith)

lemma inj_txR : Injective rightHalf := by
  intro x y e
  have : (x.val+1)/2 = (y.val+1)/2 := congrArg Subtype.val e
  exact Subtype.ext (by linarith)

lemma tx_distinct (x y) : leftHalf x ≠ rightHalf y := by
  intro e
  have : (x.val-1)/2 = (y.val+1)/2 := congrArg Subtype.val e
  linarith [x.prop.right, y.prop.left]

def diskPair : SplitDirectEmbedding disk disk disk where
  l := .straight _ _
    ⟨Prod.map id leftHalf, (Manifold.Orientation.PreservesOrientation.identity Manifold.Orientation.bandOrientation).prod leftCompression_positive,
      injective_id.prodMap inj_txL⟩
  r := .straight _ _
    ⟨Prod.map id rightHalf, (Manifold.Orientation.PreservesOrientation.identity Manifold.Orientation.bandOrientation).prod txR_pos,
      injective_id.prodMap inj_txR⟩
  disjointImages := by
    refine disjoint_left.mpr ?_
    rintro _ ⟨a, rfl⟩ ⟨b, e⟩
    exact tx_distinct a.2 b.2 (congrArg Prod.snd e.symm)

lemma pair_disk (R : PhasedCategories) (b : CylinderOps) (h : PhaseMode) :
    stackingOperation b models.annulus h = diskPair.two R h := by
  apply pair_split
  · funext x
    obtain ⟨x, rfl⟩ := disk.surjective x
    change (into disk disk diskPair.l.toFiberEmbedding).f _ = _
    rw [into_frame]
    rfl
  · funext x
    obtain ⟨x, rfl⟩ := disk.surjective x
    change (into disk disk diskPair.r.toFiberEmbedding).f _ = _
    rw [into_frame]
    rfl

def torusPair : SplitDirectEmbedding torus torus torus where
  l := .straight _ _
    ⟨Prod.map id leftHalf, (Manifold.Orientation.PreservesOrientation.identity Manifold.Orientation.circleOrientation).prod leftCompression_positive,
      injective_id.prodMap inj_txL⟩
  r := .straight _ _
    ⟨Prod.map id rightHalf, (Manifold.Orientation.PreservesOrientation.identity Manifold.Orientation.circleOrientation).prod txR_pos,
      injective_id.prodMap inj_txR⟩
  disjointImages := by
    refine disjoint_left.mpr ?_
    rintro _ ⟨a, rfl⟩ ⟨b, e⟩
    exact tx_distinct a.2 b.2 (congrArg Prod.snd e.symm)

lemma pair_torus (R : PhasedCategories) (b : CylinderOps) (h : PhaseMode) :
    stackingOperation b models.torus h = torusPair.two R h := by
  apply pair_split
  · funext x
    obtain ⟨x, rfl⟩ := torus.surjective x
    change (into torus torus torusPair.l.toFiberEmbedding).f _ = _
    rw [into_frame]
    rfl
  · funext x
    obtain ⟨x, rfl⟩ := torus.surjective x
    change (into torus torus torusPair.r.toFiberEmbedding).f _ = _
    rw [into_frame]
    rfl

def castHom {I : Type} {A : Morita.IndexedCategory I} {i j i' j' : I} (e : i = i') (f : j = j') :
    A.cohomHom i j → A.cohomHom i' j' := by cases e; cases f; exact id

def castHomIso {I : Type} {A : Morita.IndexedCategory I} {i j i' j' : I} (e : i = i') (f : j = j') :
    Morita.CohomologyIso A i j → Morita.CohomologyIso A i' j' := by cases e; cases f; exact id

def castMatrix {w v w' v' : Word h} (e : w = w') (f : v = v') :
    RepHom w v → RepHom w' v' := by cases e; cases f; exact id

def castWordMatrix {x y x' y' : Holonomy.Configuration D F} (e : x = x') (f : y = y') :
    RepHom x.word y.word → RepHom x'.word y'.word :=
  castMatrix (congrArg (fun x : Holonomy.Configuration D F => x.word) e)
    (congrArg (fun x : Holonomy.Configuration D F => x.word) f)

def rewriteSpan {x y x' y' : Holonomy.Configuration D F} (e : x = x') (f : y = y') :
    x.span y → x'.span y' :=
  castHom (congrArg (fun x : Holonomy.Configuration D F => x.boundaryLabel) e)
    (congrArg (fun x : Holonomy.Configuration D F => x.boundaryLabel) f)

lemma HolonomyReader.read_cast (A : HolonomyReader D) (ρ : LocalSystem F.surface.X)
    {x y x' y' : Holonomy.Configuration D F} (e : x = x') (f : y = y') (a : x.span y) :
    A.read ρ x' y' (rewriteSpan e f a) = castWordMatrix e f (A.read ρ x y a) := by
  cases e; cases f; rfl

abbrev Configuration.iso (x y : Holonomy.Configuration D F) :=
  Morita.CohomologyIso (R.emptyBoundaryCategory h _) x.boundaryLabel y.boundaryLabel

def rewriteIso {x y x' y' : Holonomy.Configuration D F} (e : x = x') (f : y = y') :
    x.iso y → x'.iso y' :=
  castHomIso (congrArg (fun x : Holonomy.Configuration D F => x.boundaryLabel) e)
    (congrArg (fun x : Holonomy.Configuration D F => x.boundaryLabel) f)

lemma HolonomyReader.read_iso_cast (A : HolonomyReader D) (ρ : LocalSystem F.surface.X)
    {x y x' y' : Holonomy.Configuration D F} (e : x = x') (f : y = y') (a : x.iso y) :
    A.read ρ x' y' (rewriteIso e f a).val = castWordMatrix e f (A.read ρ x y a.val) := by
  cases e; cases f; rfl

lemma HolonomyReader.both (A : HolonomyReader D) (hf : F.Decomposable) (hg : G.Decomposable)
    (hh : H.Decomposable)
    (p : SplitDirectEmbedding F G H) (ρ)
    (x y : Holonomy.Configuration D F) (x' y' : Holonomy.Configuration D G) (u : x.span y)
      (v : x'.span y')
    {op : BinaryOp (nil h F.cylinder) (nil h G.cylinder) (nil h H.cylinder)}
    (e : p.two R h = op) (i j k l) :
    let pack (x : Holonomy.Configuration D F) (x' : Holonomy.Configuration D G) :=
      (x.join p x').atWire (congrArg (fun op => op.obj x.boundaryLabel x'.boundaryLabel) e)
    A.read ρ (pack x x') (pack y y') (by exact (R.binaryOp op).mapCohomology₂ u v)
        (Fin.append i k) (Fin.append j l) =
      A.read (p.l.pull ρ) x y u i j * A.read (p.r.pull ρ) x' y' v k l := by
  subst op
  exact A.map_tensor hf hg hh p ρ x y x' y' u v i j k l

abbrev Configuration.stackD (x y : Holonomy.Configuration D disk) :=
  (x.join diskPair y).atWire
    (congrArg (fun op => op.obj x.boundaryLabel y.boundaryLabel) (pair_disk R b h).symm)

abbrev Configuration.stackT (x y : Holonomy.Configuration D torus) :=
  (x.join torusPair y).atWire
    (congrArg (fun op => op.obj x.boundaryLabel y.boundaryLabel) (pair_torus R b h).symm)

abbrev diskFuse (D : AnnularModelAt R b models h) (x y : Word h) :
    ((Configuration.ofWord D x).stackD (.ofWord D y)).iso (.ofWord D (x.append y)) :=
  D.tensorIso.app x y

def HolonomyReader.Matched (A : HolonomyReader D) : Prop :=
  ∀ x y : Word h,
    A.read (trivialLocalSystem _) ((Configuration.ofWord D x).stackD (.ofWord D y))
      (.ofWord D (x.append y))
      (diskFuse D x y).val = (1 : RepHom (x.append y) (x.append y))

lemma Configuration.stack_strip (x y : Holonomy.Configuration D disk) :
    (x.stackD y).pushforward strip =
      (x.pushforward strip).stackT (y.pushforward strip) := by
  simp only [stackD, stackT, Configuration.atWire_eq]
  have l : diskPair.l.comp strip = strip.comp torusPair.l := DirectEmbedding.ext rfl
  have r : diskPair.r.comp strip = strip.comp torusPair.r := DirectEmbedding.ext rfl
  apply Configuration.ext
  simp -proj [Configuration.nodes_shift, Configuration.nodes_join, Function.comp_def,
      PlacedWord.load_load, l, r]

def shifted (p : DirectEmbedding F G) {x y : Holonomy.Configuration D F} (f : x.iso y) :
    (x.pushforward p).iso (y.pushforward p) where
  val := by exact (R.one (p.unaryOperation R h)).mapCohomology f.val
  inv := by exact (R.one (p.unaryOperation R h)).mapCohomology f.inv
  degree := by exact (R.one (p.unaryOperation R h)).mapCohomology.graded f.degree
  inv_degree := by exact (R.one (p.unaryOperation R h)).mapCohomology.graded f.inv_degree
  inverse_laws := by
    constructor
    · refine ((R.one (p.unaryOperation R h)).mapCohomology_mul f.val f.inv).symm.trans ?_
      erw [f.inverse_laws.1, Morita.QuasiFunctor.mapCohomology_one]
      rfl
    · refine ((R.one (p.unaryOperation R h)).mapCohomology_mul f.inv f.val).symm.trans ?_
      erw [f.inverse_laws.2, Morita.QuasiFunctor.mapCohomology_one]
      rfl

open Configuration

lemma ribbon_stack (D : AnnularModelAt R b models h) (x y : Word h) :
    ((ofWord D x).stackD (ofWord D y)).pushforward strip =
      (torusConfig D x).stackT (torusConfig D y) := by
  rw [stack_strip, ribbon_eq, ribbon_eq]

def torusTensorIso (D : AnnularModelAt R b models h) :
    TensorIso R b (onTorus models.annulusInTorus R D.words) where
  app x y := rewriteIso (ribbon_stack D x y) (ribbon_eq D (x.append y)).symm
    (shifted strip (diskFuse D x y))

structure NormalizedHolonomy (ρ : LocalSystem torus.surface.X) : Prop where
  left : torusPair.l.pull ρ = ρ
  right : torusPair.r.pull ρ = ρ
  window : strip.pull ρ = trivialLocalSystem _

namespace HolonomyReader

variable {A : HolonomyReader D}

lemma Matched.fuse (hA : A.Matched) (hs : torus.Decomposable) {ρ} (axe : NormalizedHolonomy ρ)
    (x y : Word h) :
    A.read ρ ((torusConfig D x).stackT (torusConfig D y)) (torusConfig D (x.append y))
      ((torusTensorIso D).app x y).val = (1 : RepHom (x.append y) (x.append y)) := by
  refine (A.read_iso_cast ρ (ribbon_stack D x y) (ribbon_eq D (x.append y)).symm
    (shifted strip (diskFuse D x y))).trans ?_
  refine (A.map_embedding disk_decomposable hs strip ρ _ _ (diskFuse D x y).val).trans ?_
  rw [axe.window]
  exact hA _ _

lemma Matched.inv (hA : A.Matched) (hs : torus.Decomposable) {ρ} (axe : NormalizedHolonomy ρ)
    (x y : Word h) :
    A.read ρ (torusConfig D (x.append y)) ((torusConfig D x).stackT (torusConfig D y))
      ((torusTensorIso D).app x y).inv = (1 : RepHom (x.append y) (x.append y)) := by
  let t := (torusTensorIso D).app x y
  have e := A.map_comp hs ρ (torusConfig D (x.append y))
    ((torusConfig D x).stackT (torusConfig D y)) (torusConfig D (x.append y)) t.val t.inv
  erw [t.inverse_laws.1, A.map_id hs, hA.fuse hs axe x y] at e
  exact (Matrix.one_mul _).symm.trans e.symm

variable (A)

abbrev readTorus (ρ : LocalSystem torus.surface.X) (x y : Word h) :
    (onTorus models.annulusInTorus R D.words).hom R x y →ₗ[ℂ] RepHom x y :=
  A.read ρ (torusConfig D x) (torusConfig D y)

variable {A}

def chart (hA : A.Matched) (hs : torus.Decomposable) (ρ) (axe : NormalizedHolonomy ρ) :
    MatrixModel (torusTensorIso D) where
  map {x y} := A.readTorus ρ x y
  mul {x y z} v u := A.map_comp hs ρ (torusConfig D x) (torusConfig D y) (torusConfig D z) v u
  one x := A.map_id hs ρ (torusConfig D x)
  map_eq_zero_of_degree_ne {x y} u {_} hd hg := A.graded hs ρ (torusConfig D x) (torusConfig D y) u hd hg
  map_tensor {x x' y y'} f g i j k l := by
    let z := (torusConfig D x).stackT (torusConfig D y)
    let z' := (torusConfig D x').stackT (torusConfig D y')
    let a : z.span z' := by exact (R.binaryOp (stackingOperation b models.torus h)).mapCohomology₂ f g
    let w := torusConfig D (x.append y)
    let w' := torusConfig D (x'.append y')
    let F : z.iso w := (torusTensorIso D).app x y
    let F' : z'.iso w' := (torusTensorIso D).app x' y'
    change A.read ρ w w' (F'.val ⋄ a ⋄ F.inv) _ _ = _
    erw [A.map_comp hs ρ w z' w', A.map_comp hs ρ w z z', hA.fuse hs axe x' y', hA.inv hs axe x y]
    have s := A.both hs hs hs torusPair ρ (torusConfig D x) (torusConfig D x')
      (torusConfig D y) (torusConfig D y') f g (pair_torus R b h).symm i j k l
    rw [axe.left, axe.right] at s
    erw [Matrix.one_mul, Matrix.mul_one]
    exact s

end HolonomyReader

lemma sub_h {I J L : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J} {f : I → J}
    (p : Morita.QuasiFunctor A B f) (s : L → I) (t : L → J) (e : ∀ x, f (s x) = t x)
    (x y) (u : A.cohomHom (s x) (s y)) :
    (p.sub s t id e).mapCohomology (i := x) (i' := y) u =
      show (B.restrict t).cohomHom (id x) (id y) from castHom (A := B) (e x) (e y)
        (p.mapCohomology u) := by
  have : t = f ∘ s := (funext e).symm
  subst t
  rfl

private lemma knob (D : AnnularModelAt R b models h)
    (p : Manifold.Collars.OrientedEmbedding disk.cylinder.inside torus.cylinder.inside)
    (eq : strip.toCylinderPlacement = p) (e : ∀ x,
      (R.emptyBoundaryOps.one h _ _ p).obj (D.words.obj x) = (onTorus models.annulusInTorus R D.words).obj x)
    (x y : Word h) (u : D.words.hom R x y) :
    (((R.unaryPlacementAction h _ _ p).sub _ _ id e).mapCohomology (i := x) (i' := y) u :
      (onTorus models.annulusInTorus R D.words).hom R x y)
    = (rewriteSpan (ribbon_eq D x).symm (ribbon_eq D y).symm
      (by exact (R.unaryPlacementAction h _ _ strip.toCylinderPlacement).mapCohomology u) : (torusConfig D x).span (torusConfig D y)) := by
  cases eq
  exact sub_h (R.unaryPlacementAction h _ _ strip.toCylinderPlacement) _ _ e x y u

lemma ribbon_enter (D : AnnularModelAt R b models h) (x y : Word h) (u : D.words.hom R x y) :
    (models.annulusInTorus.enter R D.words).mapCohomology (i := x) (i' := y) u =
      (rewriteSpan (ribbon_eq D x).symm (ribbon_eq D y).symm
        (by exact (R.unaryPlacementAction h _ _ strip.toCylinderPlacement).mapCohomology u) :
        (torusConfig D x).span (torusConfig D y)) := by
  unfold AnnulusInTorus.enter
  apply knob D models.annulusInTorus.strip toCylinderPlacement_strip

lemma HolonomyReader.illuminates_constants (A : HolonomyReader D) (hs : torus.Decomposable)
    (ρ) (x y : Word h) (u : D.words.hom R x y) :
    A.readTorus ρ x y ((models.annulusInTorus.enter R D.words).mapCohomology (i := x) (i' := y) u) =
      D.matrices.map u := by
  rw [ribbon_enter D x y u]
  refine (A.read_cast ρ (ribbon_eq D x).symm (ribbon_eq D y).symm _).trans ?_
  exact (A.map_embedding disk_decomposable hs strip ρ (.ofWord D x) (.ofWord D y) u).trans
    (A.map_word (strip.pull ρ) x y u)

end Holonomy

end

end OAI.Geometry.ExoticSphere
