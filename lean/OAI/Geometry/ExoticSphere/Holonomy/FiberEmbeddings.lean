import OAI.CategoryTheory.GroupoidCoefficients.FreePresentations
import OAI.Geometry.Manifold.RadialOrientation

/-!
Embeddings of a surface times a circle are specified by a base embedding, a sign, and a
circle-valued shear. A height decomposition presents the base as two disks with several overlaps.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Holonomy

open Manifold.Gluing Manifold.Cutting Manifold.Surface
open Set Function
open scoped _root_.Topology
set_option backward.isDefEq.respectTransparency false

private abbrev diskModel := openBand.prod openBand

private abbrev annulusModel := smoothCircle.prod openBand

abbrev Disk : Manifold.Collars.OrientedManifold 2 where
  toOpenManifold := diskModel
  orientation := Manifold.Orientation.rightFirst Manifold.Orientation.bandOrientation Manifold.Orientation.bandOrientation
  hausdorff := inferInstanceAs (T2Space (Band × Band))
  secondCountable := inferInstanceAs (SecondCountableTopology (Band × Band))

abbrev Annulus : Manifold.Collars.OrientedManifold 2 where
  toOpenManifold := annulusModel
  orientation := Manifold.Orientation.rightFirst Manifold.Orientation.circleOrientation Manifold.Orientation.bandOrientation
  hausdorff := inferInstanceAs (T2Space (Circle × Band))
  secondCountable := inferInstanceAs (SecondCountableTopology (Circle × Band))

abbrev total (S : Manifold.Collars.OrientedManifold 2) : Manifold.Collars.OrientedManifold 3 where
  toOpenManifold := smoothCircle.prod S.toOpenManifold
  orientation := Manifold.Orientation.rightFirst Manifold.Orientation.circleOrientation S.orientation
  hausdorff := inferInstanceAs (T2Space (Circle × S.X))
  secondCountable := inferInstanceAs (SecondCountableTopology (Circle × S.X))

structure HeightDecomposition (S : Manifold.Collars.OrientedManifold 2) where
  height : S.X → ℝ
  continuous : Continuous height
  left : Manifold.Collars.OrientedEmbedding Disk S
  right : Manifold.Collars.OrientedEmbedding Disk S
  left_range : range left.f = {x | height x < 1}
  right_range : range right.f = {x | -1 < height x}
  n : ℕ
  pos : 0 < n
  middle : Fin n → Manifold.Collars.OrientedEmbedding Disk S
  disjoint : Pairwise fun i j => Disjoint (range (middle i).f) (range (middle j).f)
  middle_range : (⋃ i, range (middle i).f) = {x | -1 < height x ∧ height x < 1}
  level (i : Fin n) (y w : Band) : height ((middle i).f (y, w)) = w.val

structure ProductChart where
  surface : Manifold.Collars.OrientedManifold 2
  cylinder : Manifold.Collars.CollaredPiece 2
  chart : Manifold.Collars.OrientedEmbedding (total surface) cylinder.inside
  surjective : Surjective chart.f

def ProductChart.Decomposable (F : ProductChart) : Prop := Nonempty (HeightDecomposition F.surface)

variable {S T U : Manifold.Collars.OrientedManifold 2}

def signedCircle (flip : Bool) (x : Circle) : Circle :=
  if flip then x⁻¹ else x

lemma signedCircle_xor (f g : Bool) (x : Circle) :
    signedCircle g (signedCircle f x) = signedCircle (f ^^ g) x := by
  cases f <;> cases g <;> simp [signedCircle]

/-- A placement of surfaces. On fibers this translates, after optional reversal indicated by
`flip`. Always positive on total spaces. -/
structure FiberEmbedding (S T : Manifold.Collars.OrientedManifold 2) where
  flip : Bool := false
  base : S.X → T.X
  place : Manifold.Collars.OrientedEmbedding (total S) (total T)
  base_eq (x : Circle) (y : S.X) : (place.f (x, y)).2 = base y
  equivariant (x z : Circle) (y : S.X) :
    (place.f (x*z, y)).1 = signedCircle flip x * (place.f (z, y)).1

namespace FiberEmbedding

def refl (S : Manifold.Collars.OrientedManifold 2) : FiberEmbedding S S where
  base := id
  place := .refl _
  base_eq _ _ := rfl
  equivariant _ _ _ := rfl

def straight (p : Manifold.Collars.OrientedEmbedding S T) : FiberEmbedding S T where
  base := p.f
  place := ⟨Prod.map id p.f, (Manifold.Orientation.PreservesOrientation.identity Manifold.Orientation.circleOrientation).prod p.preservesOrientation,
    injective_id.prodMap p.inj⟩
  base_eq _ _ := rfl
  equivariant _ _ _ := rfl

lemma pair (p : FiberEmbedding S T) (x : Circle) (y : S.X) :
    p.place.f (x, y) = ((p.place.f (x, y)).1, p.base y) :=
  Prod.ext rfl (p.base_eq ..)

def comp (p : FiberEmbedding S T) (q : FiberEmbedding T U) : FiberEmbedding S U where
  flip := p.flip ^^ q.flip
  base := q.base ∘ p.base
  place := p.place.comp q.place
  base_eq x y := by
    change (q.place.f (p.place.f (x, y))).2 = q.base (p.base y)
    rw [p.pair, q.base_eq]
  equivariant x z y := by
    change (q.place.f (p.place.f (x*z, y))).1 =
      _ * (q.place.f (p.place.f (z, y))).1
    rw [p.pair (x*z), p.pair z, p.equivariant, q.equivariant, signedCircle_xor]

lemma ext {p q : FiberEmbedding S T} (h : p.flip = q.flip) (g : p.place.f = q.place.f) : p = q := by
  have b : p.base = q.base := funext fun y => by rw [← p.base_eq 1, g, q.base_eq]
  have e := Manifold.Collars.OrientedEmbedding.ext_fun g
  cases p; cases q; cases e; cases b; cases h; rfl

lemma refl_compose (p : FiberEmbedding S T) : (refl S).comp p = p :=
  ext (Bool.false_xor _) rfl

lemma compose_refl (p : FiberEmbedding S T) : p.comp (refl T) = p :=
  ext (Bool.xor_false _) rfl

lemma compose_assoc {V : Manifold.Collars.OrientedManifold 2} (p : FiberEmbedding S T)
    (q : FiberEmbedding T U) (r : FiberEmbedding U V) :
    (p.comp q).comp r = p.comp (q.comp r) :=
  ext (Bool.xor_assoc ..) rfl

lemma cont (p : FiberEmbedding S T) : Continuous p.base := by
  have e : p.base = fun y => (p.place.f (1, y)).2 := funext fun y => (p.base_eq ..).symm
  rw [e]
  exact (p.place.embedding.continuous.comp (continuous_const.prodMk continuous_id)).snd

lemma fiber (p : FiberEmbedding S T) (y : S.X) (z : Circle) :
    ∃ x, p.place.f (x, y) = (z, p.base y) := by
  refine ⟨signedCircle p.flip (z / (p.place.f (1, y)).1) * 1, Prod.ext ?_ (p.base_eq ..)⟩
  rw [p.equivariant, signedCircle_xor, Bool.xor_self]
  exact div_mul_cancel ..

lemma inj (p : FiberEmbedding S T) : Injective p.base := by
  intro x y h
  obtain ⟨a, ea⟩ := p.fiber x 1
  obtain ⟨b, eb⟩ := p.fiber y 1
  have : (a, x) = (b, y) := p.place.inj (by rw [ea, h, eb])
  exact congr_arg Prod.snd this

lemma im (p : FiberEmbedding S T) (x : Circle) (y : T.X) :
    (x, y) ∈ range p.place.f ↔ y ∈ range p.base := by
  constructor
  · rintro ⟨⟨x', y'⟩, e⟩
    exact ⟨y', by rw [← p.base_eq x', e]⟩
  · rintro ⟨a, rfl⟩
    obtain ⟨z, h⟩ := p.fiber a x
    exact ⟨(z, a), h⟩

end FiberEmbedding

def ProductChart.rev (F : ProductChart) :
    Manifold.Collars.OrientedEmbedding F.cylinder.inside (total F.surface) := by
  let e := Equiv.ofBijective F.chart.f ⟨F.chart.inj, F.surjective⟩
  exact ⟨e.symm, F.chart.preservesOrientation.inverse e.left_inv F.surjective, e.symm.injective⟩

lemma ProductChart.rev_frame (F : ProductChart) (x) : F.rev.f (F.chart.f x) = x :=
  let e := Equiv.ofBijective F.chart.f ⟨F.chart.inj, F.surjective⟩
  e.left_inv x

def into (F G : ProductChart) (p : FiberEmbedding F.surface G.surface) :
    Manifold.Collars.OrientedEmbedding F.cylinder.inside G.cylinder.inside :=
  F.rev.comp (p.place.comp G.chart)

lemma into_frame (F G : ProductChart) (p : FiberEmbedding F.surface G.surface) (x) :
    (into F G p).f (F.chart.f x) = G.chart.f (p.place.f x) :=
  congr_arg (G.chart.f ∘ p.place.f) (F.rev_frame x)

lemma into_compose (F G H : ProductChart) (p : FiberEmbedding F.surface G.surface)
    (q : FiberEmbedding G.surface H.surface) :
    into F H (p.comp q) = (into F G p).comp (into G H q) := by
  apply Manifold.Collars.OrientedEmbedding.ext_fun
  funext x
  obtain ⟨y, rfl⟩ := F.surjective x
  change _ = (into G H q).f ((into F G p).f _)
  rw [into_frame, into_frame, into_frame]
  rfl

lemma into_refl (F : ProductChart) : into F F (.refl _) = .refl _ := by
  apply Manifold.Collars.OrientedEmbedding.ext_fun
  funext x
  obtain ⟨y, rfl⟩ := F.surjective x
  rw [into_frame]
  rfl

lemma im_into (F G : ProductChart) (p : FiberEmbedding F.surface G.surface) (x y) :
    G.chart.f (x, y) ∈ range (into F G p).f ↔ y ∈ range p.base := by
  rw [← p.im x]
  constructor
  · rintro ⟨a, h⟩
    obtain ⟨z, rfl⟩ := F.surjective a
    exact ⟨z, G.chart.inj (by rw [← into_frame, h])⟩
  · rintro ⟨a, h⟩
    exact ⟨_, (into_frame F G p a).trans (congr_arg _ h)⟩

lemma apart_into (F G H : ProductChart) {p : FiberEmbedding F.surface H.surface}
    {q : FiberEmbedding G.surface H.surface}
    (e : Disjoint (range p.base) (range q.base)) :
    Disjoint (range (into F H p).f) (range (into G H q).f) := by
  rw [Set.disjoint_left]
  intro x h k
  obtain ⟨⟨a, b⟩, rfl⟩ := H.surjective x
  rw [im_into] at h k
  exact Set.disjoint_left.mp e h k

def diskHeightDecomposition : HeightDecomposition Disk where
  height p := p.2.val
  continuous := continuous_subtype_val.comp continuous_snd
  left := .refl _
  right := .refl _
  left_range := by ext p; exact iff_of_true ⟨p,rfl⟩ p.2.2.2
  right_range := by ext p; exact iff_of_true ⟨p,rfl⟩ p.2.2.1
  n := 1
  pos := by decide
  middle _ := .refl _
  disjoint _ _ ne := (ne (Subsingleton.elim ..)).elim
  middle_range := by ext p; exact iff_of_true (mem_iUnion.mpr ⟨0,p,rfl⟩) p.2.2
  level _ _ _ := rfl

lemma pathConnected_disk : PathConnectedSpace Disk.X := by
  let : PathConnectedSpace Band :=
    isPathConnected_iff_pathConnectedSpace.mp
      ((convex_Ioo (-1 : ℝ) 1).isPathConnected ⟨_, (0 : Band).property⟩)
  exact inferInstanceAs (PathConnectedSpace (Band × Band))

lemma HeightDecomposition.path (b : HeightDecomposition S) : PathConnectedSpace S.X := by
  have cover : range b.left.f ∪ range b.right.f = univ := by
    rw [b.left_range, b.right_range]
    ext x
    change (_ ∨ _) ↔ True
    exact iff_true_intro (if h : b.height x < 1 then .inl h else
      .inr (show -1 < b.height x by linarith))
  have meet : (range b.left.f ∩ range b.right.f).Nonempty := by
    rw [b.left_range, b.right_range]
    refine ⟨(b.middle ⟨0, b.pos⟩).f (0, 0), ?_⟩
    simp only [mem_inter_iff, mem_ofPred, b.level]
    exact ⟨(0 : Band).property.2, (0 : Band).property.1⟩
  rw [pathConnectedSpace_iff_univ, ← cover]
  let := pathConnected_disk
  exact (isPathConnected_range b.left.embedding.continuous).union
    (isPathConnected_range b.right.embedding.continuous) meet

lemma ProductChart.Decomposable.path {F : ProductChart} (h : F.Decomposable) :
    PathConnectedSpace F.surface.X :=
  h.some.path

end Holonomy

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Holonomy

open Manifold.Gluing Manifold.Cutting Manifold.Surface Set Function Filter _root_.Topology
  Skein.FramedFamily
set_option backward.isDefEq.respectTransparency false

variable {S T : Manifold.Collars.OrientedManifold 2}

def signedOrientation {n : ℕ} {A : OpenManifold n} (f : Bool) (o : Orientation.Field A) :=
  if f then o.neg else o

lemma signedOrientation_swap (f : Bool) {m n : ℕ} {A : OpenManifold m} {B : OpenManifold n}
    (u : Orientation.Field A) (v : Orientation.Field B) :
    Manifold.Orientation.rightFirst (signedOrientation f u) v = Manifold.Orientation.rightFirst u
      (signedOrientation f v) := by
  cases f
  · rfl
  · change Manifold.Orientation.rightFirst u.neg v = Manifold.Orientation.rightFirst u v.neg
    rw [Manifold.Orientation.rightFirst_neg_left, Manifold.Orientation.rightFirst_neg_right]

lemma signedRotation_positive (f : Bool) (c : Circle) :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.circleOrientation
      (signedOrientation f Manifold.Orientation.circleOrientation) (fun x => c *
        signedCircle f x) := by
  cases f
  · exact Manifold.Orientation.positive_rotation c
  · exact Manifold.Orientation.negative_reflect_circ.comp
      (Manifold.Orientation.positive_rotation c).neg

def fiberMap (f : Bool) {S : Manifold.Collars.OrientedManifold 2} (r : S.X → Circle)
    (x : (total S).X) :
    Circle :=
  r x.2 * signedCircle f x.1

namespace FiberEmbedding
variable (p : FiberEmbedding S T)

def phaseFactor (y : S.X) : Circle :=
  (p.place.f (1, y)).1

lemma smooth_phaseFactor (y) : SmoothAt S.toOpenManifold smoothCircle p.phaseFactor y := by
  have g : SmoothAt S.toOpenManifold (total S).toOpenManifold (fun y => (1, y)) y :=
    (smoothAt_const (B := smoothCircle) _).pair smoothAt_id
  exact ((LocalDiffeoAt.smoothAt (p.place.preservesOrientation.regular _)).comp g).fst

lemma phase (x : (total S).X) : (p.place.f x).1 = fiberMap p.flip p.phaseFactor x := by
  obtain ⟨x, y⟩ := x
  have k := p.equivariant x 1 y
  rw [mul_one, mul_comm] at k
  exact k

lemma orientation :
    Manifold.Orientation.PreservesOrientation (signedOrientation p.flip S.orientation) T.orientation
      p.base := by
  refine Manifold.Orientation.positive_of fun y => ?_
  let g : (total S).X → Circle := fun x => (p.place.f x).1
  let b : (total S).X → T.X := p.base ∘ Prod.snd
  have sg : SmoothAt (total S).toOpenManifold smoothCircle g (1, y) :=
    (LocalDiffeoAt.smoothAt (p.place.preservesOrientation.regular (1, y))).fst
  have sb : SmoothAt (total S).toOpenManifold T.toOpenManifold b (g (1, y), y) :=
    (LocalDiffeoAt.smoothAt (p.place.preservesOrientation.regular _)).snd.congr
      (.of_forall fun z => p.base_eq z.1 z.2)
  have fg :
      Manifold.Orientation.PreservesOrientation Manifold.Orientation.circleOrientation
        (signedOrientation p.flip Manifold.Orientation.circleOrientation) (fun z => g (z, y)) := by
    have e : (fun z => g (z, y)) = _ := funext fun z => p.phase (z, y)
    rw [e]
    exact signedRotation_positive _ (p.phaseFactor y)
  have peel :=
    Manifold.Orientation.positiveAt_skew_left sg (fg.pointwise _)
      ((Manifold.Orientation.PreservesOrientation.identity S.orientation).pointwise y)
  rw [signedOrientation_swap] at peel
  apply (Manifold.Orientation.positiveAt_over_iff (u := Manifold.Orientation.circleOrientation)
      sb).mp
  refine peel.of_comp_right ((p.place.preservesOrientation.pointwise (1, y)).germ ?_)
  exact .of_forall fun z => p.pair z.1 z.2

end FiberEmbedding

lemma signedCircle_smooth (f : Bool) (x : Circle) :
    SmoothAt smoothCircle smoothCircle (signedCircle f) x := by
  cases f
  · exact smoothAt_id
  · exact LocalDiffeoAt.smoothAt (Manifold.Orientation.negative_reflect_circ.regular x)

lemma circle_mul_smooth (x : Circle × Circle) :
    SmoothAt (smoothCircle.prod smoothCircle) smoothCircle (Function.uncurry (· * ·)) x :=
  by
    apply smoothAt_of_global
    exact contMDiff_mul smoothCircle.atlas.I _ (G := Circle)

lemma smooth_fiberMap (f : Bool) {r : S.X → Circle} (x : (total S).X)
    (h : SmoothAt S.toOpenManifold smoothCircle r x.2) :
    SmoothAt (total S).toOpenManifold smoothCircle (fiberMap f r) x :=
  (circle_mul_smooth _).comp ((h.comp smoothAt_snd).pair
      ((signedCircle_smooth _ _).comp smoothAt_fst))

/-- `FiberEmbedding` from base and shear. -/
def ofBasePhase (f : Bool) (b : S.X → T.X) (bp : Manifold.Orientation.PreservesOrientation
      (signedOrientation f S.orientation) T.orientation b) (bj : Injective b)
    (r : S.X → Circle) (hr : ∀ y, SmoothAt S.toOpenManifold smoothCircle r y) :
    FiberEmbedding S T where
  flip := f
  base := b
  place := {
    f := fun x => (fiberMap f r x, b x.2)
    preservesOrientation := by
      apply Manifold.Orientation.positive_of
      rintro ⟨x, y⟩
      have ff := (signedRotation_positive f (r y)).pointwise x
      -- Skewing fiber over identity.
      have z := Manifold.Orientation.positiveAt_skew_left (smooth_fiberMap f (x, y) (hr y)) ff
        ((Manifold.Orientation.PreservesOrientation.identity S.orientation).pointwise y)
      rw [signedOrientation_swap] at z
      exact z.comp (((Manifold.Orientation.PreservesOrientation.identity
              Manifold.Orientation.circleOrientation).prod bp).pointwise _)
    inj := by
      rintro ⟨x, y⟩ ⟨z, w⟩ e
      cases bj (a₁ := y) (a₂ := w) (congrArg Prod.snd e)
      have g : r y * signedCircle f x = _ := congrArg Prod.fst e
      have g : signedCircle f x = signedCircle f z := mul_left_cancel g
      cases f <;> simp_all only [signedCircle, Bool.false_eq_true, ↓reduceIte, inv_inj]
  }
  base_eq _ _ := rfl
  equivariant x z y := by
    change r y * signedCircle f (x*z) = signedCircle f x * (r y * signedCircle f z)
    have : signedCircle f (x*z) = signedCircle f x * signedCircle f z := by cases f <;> simp [signedCircle, mul_comm]
    rw [this, mul_left_comm]

end Holonomy

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Holonomy
open Manifold.Gluing Manifold.Cutting Manifold.Surface
open Set Function Filter _root_.Topology

open OAI.AlgebraicTopology.GroupoidVanKampen Path.Homotopic.Quotient
open scoped PathOrder

section
variable {X : Type} [TopologicalSpace X] {E D : Type}

def FreeLoops (x : X) (g : E → PathClass x x) : Prop :=
  ∀ (G : Type) [Group G] (label : E → G),
    ∃! f : PathClass x x → G, (∀ i, f (g i) = label i) ∧
      f (.refl _) = 1 ∧ (∀ a b, f (a ◇> b) = f a * f b)

variable {x : X} {g : E → PathClass x x}

lemma FreeLoops.reindex (h : FreeLoops x g) {k : D → PathClass x x}
    (e : D ≃ E) (eqn : ∀ i, k i = g (e i)) : FreeLoops x k := by
  intro G _ label
  obtain ⟨f, ⟨gen, v⟩, uniq⟩ := h G (label ∘ e.symm)
  refine ⟨f, ⟨fun i => by rw [eqn, gen, comp_apply, e.symm_apply_apply], v⟩, ?_⟩
  rintro f' ⟨g', v'⟩
  exact uniq _
    ⟨fun i => by simpa only [eqn, e.apply_symm_apply, comp_apply] using g' (e.symm i), v'⟩

lemma free_of_iso (f : FreeGroup E →* LoopGroup X x) (bij : Bijective f)
    (gen : ∀ i, LoopGroup.pathClass (f (FreeGroup.of i)) = g i) : FreeLoops x g := by
  let e := MulEquiv.ofBijective f bij
  intro G _ label
  let F := (FreeGroup.lift label).comp e.symm.toMonoidHom
  have eval (a) : F (LoopGroup.mk (LoopGroup.pathClass (f a))) = FreeGroup.lift label a :=
    congrArg (FreeGroup.lift label) (e.left_inv _)
  refine ⟨F ∘ LoopGroup.mk, ⟨fun i => ?_, F.map_one, fun a b => F.map_mul _ _⟩, ?_⟩
  · rw [comp_apply, ← gen, eval, FreeGroup.lift_apply_of]
  · rintro f' ⟨g', one, mul⟩
    let F' : LoopGroup X x →* G := ⟨⟨f' ∘ LoopGroup.pathClass, one⟩, fun _ _ => mul _ _⟩
    have h : F'.comp f = FreeGroup.lift label := by
      ext i
      rw [FreeGroup.lift_apply_of]
      exact (congrArg f' (gen i)).trans (g' i)
    funext p
    obtain ⟨a, w⟩ := bij.2 (LoopGroup.mk p)
    rw [show p = LoopGroup.pathClass (f a) by rw [w]; rfl, comp_apply, eval]
    exact DFunLike.congr_fun h a

end

lemma simplyConnected_disk : SimplyConnectedSpace Disk.X := by
  let : ContractibleSpace Band :=
    (convex_Ioo (-1 : ℝ) 1).contractibleSpace ⟨_, (0 : Band).prop⟩
  exact inferInstanceAs (SimplyConnectedSpace (Band × Band))

variable {S : Manifold.Collars.OrientedManifold 2} {x y z : S.X}

lemma simplyConnected_range (p : Manifold.Collars.OrientedEmbedding Disk S) :
    SimplyConnectedSpace (range p.f) :=
  letI := simplyConnected_disk
  p.embedding.isEmbedding.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace

def diskPath (p : Manifold.Collars.OrientedEmbedding Disk S) (hx : x ∈ range p.f)
    (hy : y ∈ range p.f) :
    PathClass x y :=
  letI := simplyConnected_range p
  (mk (PathConnectedSpace.somePath (⟨x, hx⟩ : range p.f) ⟨y, hy⟩)).map (inclusionMap _)

lemma diskPath_eq_map (p : Manifold.Collars.OrientedEmbedding Disk S) {a b : range p.f}
    (q : PathClass a b) :
    diskPath p a.prop b.prop = q.map (inclusionMap _) :=
  letI := simplyConnected_range p
  congrArg _ (Subsingleton.elim _ q)

lemma diskPath_eq_pathClass (p : Manifold.Collars.OrientedEmbedding Disk S) (hx : x ∈ range p.f)
    (hy : y ∈ range p.f)
    (q : Path x y) (in_p : ∀ t, q t ∈ range p.f) :
    diskPath p hx hy = mk q := by
  let r : Path (⟨x, hx⟩ : range p.f) ⟨y, hy⟩ :=
    ⟨⟨_, q.continuous.subtype_mk in_p⟩, Subtype.ext q.source, Subtype.ext q.target⟩
  exact diskPath_eq_map p (mk r)

lemma diskPath_mono {p q : Manifold.Collars.OrientedEmbedding Disk S} (le : range p.f ⊆ range q.f)
    (hx : x ∈ range p.f) (hy : y ∈ range p.f) :
    diskPath p hx hy = diskPath q (le hx) (le hy) := by
  let := simplyConnected_range p
  let r := PathConnectedSpace.somePath (⟨x, hx⟩ : range p.f) ⟨y, hy⟩
  exact (diskPath_eq_pathClass q _ _ (r.map continuous_subtype_val) fun t => le (r t).prop).symm

lemma diskPath_refl (p : Manifold.Collars.OrientedEmbedding Disk S) (hx : x ∈ range p.f) :
    diskPath p hx hx = refl x :=
  diskPath_eq_pathClass _ _ _ (Path.refl _) fun _ => hx

lemma diskPath_trans (p : Manifold.Collars.OrientedEmbedding Disk S) (hx : x ∈ range p.f)
    (hy : y ∈ range p.f)
    (hz : z ∈ range p.f) :
    diskPath p hx hy ◇> diskPath p hy hz = diskPath p hx hz := by
  conv => lhs; unfold diskPath
  rw [← pathClass_map_trans]
  exact (diskPath_eq_map ..).symm

lemma diskPath_symm (p : Manifold.Collars.OrientedEmbedding Disk S) (hx : x ∈ range p.f)
    (hy : y ∈ range p.f) :
    (diskPath p hx hy).symm = diskPath p hy hx := by
  conv => lhs; unfold diskPath
  rw [pathClass_map_symm]
  exact (diskPath_eq_map ..).symm

namespace HeightDecomposition

variable (b : HeightDecomposition S)

abbrev Seam := Fin b.n

abbrev L := range b.left.f

abbrev R := range b.right.f

abbrev M (i : b.Seam) := range (b.middle i).f

lemma both : b.L ∩ b.R = ⋃ i, b.M i := by
  unfold L R M
  rw [b.left_range, b.right_range, b.middle_range]
  ext
  exact and_comm

lemma mid (i) : b.M i ⊆ b.L ∩ b.R := b.both.symm ▸ subset_iUnion _ _

lemma ml (i) : b.M i ⊆ b.L := (b.mid i).trans inter_subset_left

lemma mr (i) : b.M i ⊆ b.R := (b.mid i).trans inter_subset_right

private lemma cover (x) : x ∈ b.L ∨ x ∈ b.R := by
  rw [L, R, b.left_range, b.right_range, mem_ofPred, mem_ofPred]
  grind

variable (pt : b.Seam → S.X) (ok : ∀ i, pt i ∈ b.M i)

include ok

private def web (o : b.Seam) : StarCover S.X Unit (fun _ => b.Seam) where
  hub := b.L
  limb _ := b.R
  cover x h := ⟨(), (b.cover x).resolve_left h⟩
  unique _ _ := rfl
  isOpen_hub := b.left.embedding.isOpen_range
  isOpen_limb _ := b.right.embedding.isOpen_range
  pathConnected_hub := letI := simplyConnected_range b.left; by infer_instance
  pathConnected_limb _ := letI := simplyConnected_range b.right; by infer_instance
  treeEdge _ := o
  basepoint _ i := ⟨pt i, b.mid i (ok i)⟩
  covers_intersection _ z := by
    obtain ⟨i, h⟩ := mem_iUnion.mp (show z.val ∈ ⋃ i, b.M i from b.both ▸ z.prop)
    let := simplyConnected_range (b.middle i)
    let q := PathConnectedSpace.somePath (⟨_, ok i⟩ : b.M i) ⟨_, h⟩
    exact ⟨i, ⟨q.map (inclusionOfSubset (b.mid i)).continuous⟩⟩
  basepoint_injective _ i j := by
    rintro ⟨q⟩
    let V := ⋃ k, ⋃ (_ : i ≠ k), b.M k
    let γ : unitInterval → S.X := Subtype.val ∘ q
    have h := isPreconnected_range (continuous_subtype_val.comp q.continuous)
    have sub : range γ ⊆ b.M i := by
      refine h.subset_left_of_subset_union (v := V)
        (b.middle i).embedding.isOpen_range
        (isOpen_iUnion fun k => isOpen_iUnion fun _ => (b.middle k).embedding.isOpen_range)
        (disjoint_iUnion_right.mpr fun _ => disjoint_iUnion_right.mpr fun ne => b.disjoint ne)
        ?_ ⟨_, ⟨0, congrArg Subtype.val q.source⟩, ok i⟩
      rintro _ ⟨t, rfl⟩
      obtain ⟨k, w⟩ := mem_iUnion.mp
        (show γ t ∈ ⋃ k, b.M k from b.both ▸ (q t).prop)
      by_cases e : i = k
      · exact Or.inl (e.symm ▸ w)
      · exact Or.inr (mem_iUnion₂.mpr ⟨k, e, w⟩)
    by_contra e
    exact disjoint_left.mp (b.disjoint e) (sub ⟨1, congrArg Subtype.val q.target⟩) (ok j)

def viaL (i j) : PathClass (pt i) (pt j) :=
  diskPath b.left (b.ml i (ok i)) (b.ml j (ok j))

def viaR (i j) : PathClass (pt i) (pt j) :=
  diskPath b.right (b.mr i (ok i)) (b.mr j (ok j))

def circuit (o i : b.Seam) : PathClass (pt o) (pt o) :=
  b.viaR pt ok o i ◇> b.viaL pt ok i o

abbrev Teeth (o : b.Seam) := {i : b.Seam // i ≠ o}

omit ok in
private lemma trivial_monodromy {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X]
    {G : Type} [Group G] {x : X} (f : LoopGroup X x →* G) : f = 1 :=
  MonoidHom.ext fun a => by
    rw [show a = 1 from LoopGroup.ext (Subsingleton.elim ..), map_one]
    rfl

theorem free (o : b.Seam) :
    FreeLoops (pt o) (fun i : b.Teeth o => b.circuit pt ok o i) := by
  let W := b.web pt ok o
  let base : W.hub := W.toHub (W.basepoint () o)
  let L : W.ConnectingPaths base := Classical.choice StarCover.ConnectingPaths.nonempty
  have hl : SimplyConnectedSpace W.hub := simplyConnected_range b.left
  have hr (i) : SimplyConnectedSpace (W.limb i) := simplyConnected_range b.right
  have d : FreeLoops (pt o) (fun j : W.NonTreeEdge => b.circuit pt ok o j.2.val) := by
    refine free_of_iso L.generatorsMap (L.generatorsMap_bijective (trivial_monodromy _)
        (fun i => trivial_monodromy _)) ?_
    rintro ⟨⟨⟩, i⟩
    refine (congrArg LoopGroup.pathClass (L.generatorsMap_of () i)).trans ?_
    unfold StarCover.ConnectingPaths.edgeLoop StarCover.ConnectingPaths.overlapLoop
    rw [pathClass_observe, trans_refl, StarCover.ConnectingPaths.viaLimb]
    have hu (j : b.Seam) :
        L.viaHub (W.toHub (W.basepoint () j)) = b.viaL pt ok o j :=
      (diskPath_eq_map b.left (L.hubPaths (W.toHub (W.basepoint () j)))).symm
    have hb : L.viaHub (W.toHub (W.treeBasepoint ())) = Path.Homotopic.Quotient.refl base.val :=
      (hu o).trans (diskPath_refl ..)
    rw [hb, refl_trans]
    unfold circuit
    exact congrArg₂ Path.Homotopic.Quotient.trans (diskPath_eq_map b.right
        (L.limbPaths () (W.toLimb (W.basepoint () i.val)))).symm
      ((congrArg Path.Homotopic.Quotient.symm (hu i.val)).trans (diskPath_symm ..))
  let e : b.Teeth o ≃ W.NonTreeEdge :=
    ⟨fun i => ⟨(), i⟩, fun j => j.2, fun _ => rfl, fun _ => rfl⟩
  exact d.reindex e fun _ => rfl

end HeightDecomposition

/-! ## Reference vertices in π and free colorings -/

open _root_.CategoryTheory OAI.CategoryTheory.GroupoidCoefficients _root_.CategoryTheory.Category

variable {X : Type} [TopologicalSpace X] {V E : Type}

/-- Pull back the fundamental groupoid to a set of vertices. -/
def Marks (_pt : V → X) := V

variable {pt : V → X}

instance : Groupoid (Marks pt) where
  Hom i j := PathClass (pt i) (pt j)
  id _ := .refl _
  comp := Path.Homotopic.Quotient.trans
  id_comp := refl_trans
  comp_id := trans_refl
  assoc := trans_assoc
  inv := Path.Homotopic.Quotient.symm
  inv_comp := symm_trans
  comp_inv := trans_symm

end Holonomy

end

end OAI.Geometry.ExoticSphere
