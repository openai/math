import OAI.Geometry.Skein.AmbientCollars
import OAI.Geometry.Skein.SeamGrammar.SingleSeam

/-!
Collars on a cut chamber distinguish points on the new seam faces from points of the original
boundary.
-/

namespace OAI.Geometry.Skein.EnhancedSewing.Seam.Split

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting
open Set Function Filter _root_.Topology
open TangleCategory EnhancedSewing _root_.OAI.Geometry.Skein.EnhancedSewing.PhasedTangle FramedFamily Collar SeamGrammar

variable {h : PhaseMode} {w : PhasedSite h} {Y : Manifold.Collars.OrientedManifold 2}

variable {σ : Seam w Y} (c : σ.Split)

abbrev cutPiece : Manifold.Collars.CollaredPiece 2 := ⟨_, c.body⟩

def face (w : PhasedSite h) : Bool → Y.X → (Seam.endsOf w Y).X
  | false => Sum.inl ∘ Sum.inr
  | true => Sum.inl ∘ Sum.inl

lemma face_here (w : PhasedSite h) (b) (x) :
    LocalDiffeoAt Y.toOpenManifold (Seam.endsOf w Y) (face w b) x := by
  cases b
  · exact (hereInl _ w.piece.bd _).comp (hereInr _ _ _)
  · exact (hereInl _ w.piece.bd _).comp (hereInl _ _ _)

lemma face_eq {b i} {x y : Y.X} (e : face w b x = face w i y) : b = i ∧ x = y := by
  cases b <;> cases i <;> cases e <;> exact ⟨rfl, rfl⟩

lemma face_ne (b) (x : Y.X) (y) : face w b x ≠ Sum.inr y := by
  cases b <;> intro h <;> cases h

def triple (w : PhasedSite h) (p q : SurfacePoints h Y) (r : PhasedPoints h w.piece.bd) :
    PhasedPoints h (Seam.endsOf w Y) :=
  sumLabels (sumLabels p q) r

lemma triple_face (p q : SurfacePoints h Y) (r : PhasedPoints h w.piece.bd) (b) (x) :
    labelField (triple w p q r) (face w b x) = send (face_here w b x)
      (labelField (cond b p q) x) := by
  cases b
  · change labelField (sumLabels (sumLabels p q) r) (Sum.inl (Sum.inr x)) = _
    rw [sumLabels_inl, sumLabels_inr]
    exact send_comp ..
  · change labelField (sumLabels (sumLabels p q) r) (Sum.inl (Sum.inl x)) = _
    rw [sumLabels_inl, sumLabels_inl]
    exact send_comp ..

def boundarySide (w : PhasedSite h) : (Seam.endsOf w Y).X → Bool :=
  Sum.elim (Sum.elim (fun _ => true) (fun _ => false)) (fun _ => true)

lemma boundarySide_continuous : Continuous (boundarySide (Y := Y) w) :=
  (continuous_const.sumElim continuous_const).sumElim continuous_const

lemma boundarySide_face (b) (x : Y.X) : boundarySide w (face w b x) = b := by
  cases b <;> rfl

def cutWindow : CollaredRegion :=
  boundaryCollar c.cutPiece (boundarySide w) boundarySide_continuous

lemma cutAnchor_face (b x i) :
    c.cutWindow.anchor (face w b x) i ↔ b = i := by
  change i = boundarySide w _ ↔ _
  rw [boundarySide_face]
  exact eq_comm

def seamCollar (b : Bool) : BoundaryOverlap c.cutWindow :=
  boundaryCollarBoundaryOverlap _ _ _ Y.toOpenManifold (face w b) (face_here w b) b
    (boundarySide_face b)

def cutCollar : BoundaryOverlap c.cutWindow :=
  boundaryCollarBoundaryOverlap _ _ _ w.piece.bd Sum.inr (hereInr _ _) true (fun _ => rfl)

def sidePoints (w : PhasedSite h) (p q : SurfacePoints h Y) (i : Bool) :
    PhasedPoints h (Seam.endsOf w Y) :=
  triple w (single true p i) (single false q i) (single true w.ends i)

lemma cases_face (x : (Seam.endsOf w Y).X) :
    (∃ b y, x = face w b y) ∨ (∃ y, x = Sum.inr y) := by
  rcases x with (x|x)|x
  · exact .inl ⟨true, x, rfl⟩
  · exact .inl ⟨false, x, rfl⟩
  · exact .inr ⟨x, rfl⟩

lemma cutWithCollars (p q : SurfacePoints h Y) :
    CompatibleEnds c.cutWindow (triple w p q w.ends) (sidePoints w p q) := by
  have hf (b) : (c.seamCollar b).Match (triple w p q w.ends) (sidePoints w p q) := by
    funext x
    apply PhasedTangle.gaugePull_mono
    change labelField (sidePoints w p q (!b)) (face w b x) = labelField (triple w p q w.ends)
      (face w b x)
    unfold sidePoints
    rw [triple_face, triple_face]
    cases b <;> rfl
  have hg : c.cutCollar.Match (triple w p q w.ends) (sidePoints w p q) := by
    funext x
    apply PhasedTangle.gaugePull_mono
    change labelField (sidePoints w p q false) (Sum.inr x) = labelField (triple w p q w.ends)
      (Sum.inr x)
    exact (sumLabels_inr ..).trans (sumLabels_inr ..).symm
  constructor
  · intro y i h
    rcases cases_face y with ⟨b,x,rfl⟩|⟨x,rfl⟩
    · obtain rfl := (c.cutAnchor_face b x i).mp h
      cases b <;> exact (triple_face ..).trans (send_zero ..)
    · rw [show i = true from h]
      exact (sumLabels_inr ..).trans (send_zero ..)
  · intro x
    rcases cases_face x with ⟨b,y,rfl⟩|⟨y,rfl⟩
    · exact ⟨_, hf b, y, rfl⟩
    · exact ⟨_, hg, y, rfl⟩
  · intro x i _
    rcases cases_face x with ⟨b,y,rfl⟩|⟨y,rfl⟩
    · exact ⟨_, hf b, y, rfl⟩
    · exact ⟨_, hg, y, rfl⟩

def cutKeys (p q : SurfacePoints h Y) : BoundaryData h c.cutWindow :=
  (c.cutWithCollars p q).boundaryData

def cutColor (p q : SurfacePoints h Y) : BoundaryColor h :=
  ⟨_, c.cutKeys p q⟩

lemma cutKeys_wide {n : ℕ} {A : OpenManifold n} {s : Set A.X} {p q : A.X → SurfacePoints h Y}
    (hp : PhasedTangle.BoundaryFamilyOn A s (fun x => PhasedTangle.boundaryOfBeads (p x))) (hq : PhasedTangle.BoundaryFamilyOn A s
        (fun x => PhasedTangle.boundaryOfBeads (q x))) :
    SmoothBoundaryData A s (fun x => c.cutKeys (p x) (q x)) := by
  have : T2Space w.piece.bd.X := w.piece.orientedBoundary.hausdorff
  have : T2Space ((Y.toOpenManifold.sum Y.toOpenManifold).sum w.piece.bd).X :=
    c.cutPiece.orientedBoundary.hausdorff
  have : T2Space (Y.toOpenManifold.sum Y.toOpenManifold).X := Y.cylinder.orientedBoundary.hausdorff
  apply CompatibleEnds.smoothBoundaryData (fun x => c.cutWithCollars (p x) (q x))
  · exact sumLabels_wide (sumLabels_wide hp hq) (.const (PhasedTangle.boundaryOfBeads w.ends))
  · exact fun i => sumLabels_wide
      (sumLabels_wide (single_wide true i hp) (single_wide false i hq))
      (.const (PhasedTangle.boundaryOfBeads (single true w.ends i)))

lemma face_slot (b x t) :
    c.cutWindow.slot (face w b x, t) = c.cutPiece.body.innerCollar (face w b x, deep b t) :=
  (c.seamCollar b).slot x t

lemma join_face_slot (b x t) :
    c.join.f (c.cutWindow.slot (face w b x, t)) = σ.narrowBand (x, (halfProfile b).bandMap t) := by
  rw [face_slot]
  cases b
  · refine (c.leave x _).trans ?_
    apply congrArg σ.band.f
    refine Prod.ext rfl ?_
    exact Subtype.ext (neg_neg _)
  · exact c.enter x _

lemma join_outer_slot (x t) :
    c.join.f (c.cutWindow.slot (Sum.inr x, t)) = σ.ambient.region.slot (Sum.inr x, t) :=
  c.outside x _

end

end OAI.Geometry.Skein.EnhancedSewing.Seam.Split

namespace OAI.Geometry.Skein

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting
open Set Function Filter _root_.Topology
open TangleCategory EnhancedSewing PhasedTangle FramedFamily Collar SeamGrammar

variable {h : PhaseMode} {w : PhasedSite h} {Y : Manifold.Collars.OrientedManifold 2}

namespace EnhancedSewing.Seam
variable (σ : Seam w Y)

lemma narrowBand_zero (x) : σ.narrowBand (x, 0) = σ.band.f (x, 0) := by
  apply congrArg σ.band.f
  refine Prod.ext rfl (Subtype.ext ?_)
  exact mul_zero _

lemma split_zero (x) : σ.band.f (x, 0) ∈ range σ.ambient.region.slot :=
  ⟨(.inl x, 0), σ.narrowBand_zero x⟩

abbrev ambientPort : Port Y.toOpenManifold σ.ambient.region :=
  ⟨Sum.inl, Sum.inl_injective, hereInl _ _⟩

abbrev ambientOuter : Port w.piece.bd σ.ambient.region :=
  ⟨Sum.inr, Sum.inr_injective, hereInr _ _⟩

namespace Split
variable {σ} (c : σ.Split)

abbrev cutPort (b : Bool) : Port Y.toOpenManifold c.cutWindow :=
  ⟨face w b, fun _ _ h => (face_eq h).2, face_here w b⟩

abbrev cutOuter : Port w.piece.bd c.cutWindow :=
  ⟨Sum.inr, Sum.inr_injective, hereInr _ _⟩

private lemma hemi_pair (u : Band) (h : u ≠ 0) : ∃ b, u ∈ range (halfProfile b).bandMap := by
  have u' := u.prop
  rcases lt_trichotomy u.val 0 with h | e | h
  · use false
    rw [CollarProfile.range_bandMap]
    simp only [mem_ofPred, mem_Ioo, halfProfile_apply, endpoint]
    constructor <;> linarith [u'.1]
  · exact (h (Subtype.ext e)).elim
  · use true
    rw [CollarProfile.range_bandMap]
    simp only [mem_ofPred, mem_Ioo, halfProfile_apply, endpoint]
    constructor <;> linarith [u'.2]

lemma join_core (x : c.cutPiece.inside.X) :
    c.join.f x ∈ σ.ambient.region.core ↔ x ∈ c.cutWindow.core := by
  refine not_congr ?_
  constructor
  · rintro ⟨⟨y|y,u⟩,e⟩
    · have h : u ≠ 0 := by
        rintro rfl
        have : c.join.f x ∈ range c.join.f := mem_range_self _
        rw [c.complement] at this
        exact this ⟨y, (σ.narrowBand_zero y).symm.trans e⟩
      obtain ⟨b, v, rfl⟩ := hemi_pair u h
      exact ⟨(face w b y, v), c.join.inj ((c.join_face_slot b y v).trans e)⟩
    · exact ⟨(Sum.inr y, u), c.join.inj ((c.join_outer_slot y u).trans e)⟩
  · rintro ⟨⟨x, u⟩, rfl⟩
    rcases cases_face x with ⟨b,y,rfl⟩|⟨y,rfl⟩
    · exact ⟨(.inl y, (halfProfile b).bandMap u), (c.join_face_slot b y u).symm⟩
    · exact ⟨(.inr y, u), (c.join_outer_slot y u).symm⟩

def coreMap : c.cutWindow.core → σ.ambient.region.core :=
  fun x => ⟨c.join.f x.val, (c.join_core x.val).mpr x.2⟩

lemma coreMap_injective : Injective c.coreMap :=
  fun _ _ e => Subtype.ext (c.join.inj (congrArg Subtype.val e))

lemma coreMap_surjective : Surjective c.coreMap := by
  rintro ⟨y, hy⟩
  have : y ∈ range c.join.f := by
    rw [c.complement]
    rintro ⟨x, rfl⟩
    exact hy (σ.split_zero x)
  obtain ⟨x, rfl⟩ := this
  exact ⟨⟨x, (c.join_core x).mp hy⟩, rfl⟩

lemma cut_positive (b : Bool) :
    Manifold.Orientation.PreservesOrientation Y.cylinder.inside.orientation
      c.cutPiece.inside.orientation (c.cutPort b).slot := by
  apply c.join.preservesOrientation.of_comp_left c.join.inj
  rw [show c.join.f ∘ (c.cutPort b).slot = σ.narrowBand ∘ Prod.map id (halfProfile b).bandMap from
        funext fun _ => c.join_face_slot ..]
  have h :
      Manifold.Orientation.PreservesOrientation (Manifold.Orientation.withBand Y.orientation)
        (Manifold.Orientation.withBand Y.orientation) (Prod.map id (halfProfile b).bandMap) := by
    rw [Manifold.Orientation.withBand_eq]
    exact (Manifold.Orientation.PreservesOrientation.identity _).prod (halfProfile b).bandMap_pos
  exact h.comp σ.narrowBand_positive

end Split

end EnhancedSewing.Seam

open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.WordGrammar OAI.CategoryTheory.DG.Seam
open OAI.CategoryTheory.DG.Seam.Color (arrow bimodule join)
open SeamGrammar.SingleSeam

universe u
variable {s : CategoryTheory.DG.Seam.{u}}

namespace SeamGrammar.SingleSeam
variable {p q : s.Node}

lemma not_anchored : ¬ (anchorSystem s).Anchored (arrow p q) := by
  rintro ⟨e, b, h⟩
  cases e; cases b <;> cases h

lemma leftM : (anchorSystem s).Left (bimodule p q) := ⟨false, rfl⟩

lemma leftZ {k : s.Closed} : (anchorSystem s).Left (join k) := ⟨(), rfl⟩

lemma anchored_used {d : s.Color} (he : (anchorSystem s).Anchored d) :
    ∃ e : WordGrammar.Edge d, endAt e false = .left := by
  cases d
  · exact absurd he not_anchored
  · exact ⟨false, rfl⟩
  · exact ⟨(), rfl⟩

lemma shared {d d' : s.Color} (he : (anchorSystem s).Anchored d)
    (he' : (anchorSystem s).Anchored d') :
    (anchorSystem s).Shared d d' := by
  obtain ⟨e, h⟩ := anchored_used he
  obtain ⟨e', h'⟩ := anchored_used he'
  exact ⟨e, e', false, by unfold AnchorSystem.Anchor; rw [h]; rfl, h.trans h'.symm⟩

lemma cannot_ZM {k : s.Closed} : ¬ (anchorSystem s).LiftsEdges (join k) (bimodule p q) := by
  intro h; obtain ⟨b, h⟩ := h ()
  exact Bool.false_ne_true
    ((anchor_M.mp (h.anchor (b := false) rfl)).symm.trans
     (anchor_M.mp (h.anchor (b := true) rfl)))

end SeamGrammar.SingleSeam

namespace EnhancedSewing.Seam

variable (σ : EnhancedSewing.Seam w Y)
section
variable (a : Labeling h Y s)

def background : SeamGrammar.Background (C := s.Color) where
  Y := Y
  B := w.piece.bd
  CoreAddress := σ.ambient.region.core
  vertexField
    | .left => 0
    | .right => 0
    | .node p => labelField (a.label p)
  auxiliaryField i := labelField (single true w.ends i)
  anchorAux _ i := i = true

def closedModel (k : s.Closed) : ColorModel (anchorSystem s) (σ.background a) h (join k) where
  toBoundaryColor := σ.ambient
  port _ := σ.ambientPort
  aux _ := σ.ambientOuter
  positive _ := σ.narrowBand_positive
  cover
    | .inl y => .inl ⟨(),y,rfl⟩
    | .inr y => .inr ⟨leftZ,y,rfl⟩
  disj := by rintro ⟨⟩ ⟨⟩ h; exact (h rfl).elim
  disjAux _ _ := Set.disjoint_left.mpr (by rintro _ ⟨_, rfl⟩ ⟨_, e⟩; cases e)
  anchor := by rintro ⟨⟩ _ (_|_) <;> exact iff_of_true trivial rfl
  anchorAux _ _ _ := Iff.rfl
  field_port := by rintro ⟨⟩ y (_|_) <;> exact sumLabels_inl ..
  field_aux _ _ _ := sumLabels_inr ..
  coreAddress := id
  inj := injective_id

def cylinderModel (p q : s.Node) :
    ColorModel (anchorSystem s) (σ.background a) h (arrow p q) :=
  .labeling _ (a.label p) (a.label q) () (by rintro ⟨⟩; rfl) not_anchored (by rintro (_|_) <;> rfl)

end

namespace Split
variable {σ} (c : σ.Split) (a : Labeling h Y s)

def cutModel (p q : s.Node) :
    ColorModel (anchorSystem s) (σ.background a) h (bimodule p q) where
  toBoundaryColor := c.cutColor (a.label p) (a.label q)
  port := c.cutPort
  aux _ := c.cutOuter
  positive := c.cut_positive
  cover x := by
    rcases cases_face x with ⟨b,y,rfl⟩|⟨y,rfl⟩
    · exact .inl ⟨b, y, rfl⟩
    · exact .inr ⟨leftM, y, rfl⟩
  disj _ _ h := Set.disjoint_left.mpr (by
    rintro _ ⟨_, rfl⟩ ⟨_, e⟩; exact h (face_eq e.symm).1)
  disjAux _ _ := Set.disjoint_left.mpr (by
    rintro _ ⟨_, rfl⟩ ⟨_, e⟩; exact face_ne _ _ _ e.symm)
  anchor b x i := (c.cutAnchor_face b x i).trans anchor_M.symm
  anchorAux _ _ _ := Iff.rfl
  field_port b x i := by
    refine (triple_face (w := w) (single true (a.label p) i) (single false (a.label q) i)
      (single true w.ends i) b x).trans ?_
    cases b <;> cases i <;> rfl
  field_aux _ _ _ := sumLabels_inr ..
  coreAddress := c.coreMap
  inj := c.coreMap_injective

def gluingEmbedding (p q : s.Node) (k : s.Closed) :
    Bridge (c.cutModel a p q) (σ.closedModel a k) where
  place := c.join
  core x := ⟨c.coreMap x, rfl, rfl⟩
  aux _ _ z := c.join_outer_slot ..
  germ e f b _ h := by
    cases f
    obtain rfl := anchor_M.mp h
    rw [scale_M, scale_Z, div_one]
    refine Eventually.of_forall fun u v hv y => ?_
    obtain rfl : v = (halfProfile e).bandMap u := Subtype.ext (by
      rw [CollarProfile.bandMap_val, halfProfile_apply]; linarith)
    exact c.join_face_slot ..

def cutIdentity (p q p' q' : s.Node) :
    Bridge (c.cutModel a p q) (c.cutModel a p' q') where
  place := { f := id, preservesOrientation := Manifold.Orientation.PreservesOrientation.identity _, inj := injective_id }
  core x := ⟨x, rfl, rfl⟩
  aux _ _ _ := rfl
  germ e f b k h := by
    rw [scale_M, scale_M, div_self (by norm_num)]
    obtain rfl : f = e :=
      (anchor_M.mp (k.anchor h)).trans (anchor_M.mp h).symm
    refine Eventually.of_forall fun u v hv y => ?_
    obtain rfl : v = u := Subtype.ext (by linarith)
    rfl

def closedIdentity (σ : EnhancedSewing.Seam w Y) (a : Labeling h Y s) (k : s.Closed) :
    Bridge (σ.closedModel a k) (σ.closedModel a k) where
  place := { f := id, preservesOrientation := Manifold.Orientation.PreservesOrientation.identity _, inj := injective_id }
  core x := ⟨x, rfl, rfl⟩
  aux _ _ _ := rfl
  germ e f b _ _ := by
    cases e; cases f
    rw [scale_Z, div_one]
    refine Eventually.of_forall fun u v hv y => ?_
    obtain rfl : v = u := Subtype.ext (by linarith)
    rfl

def colorModel : (d : s.Color) → ColorModel (anchorSystem s) (σ.background a) h d
  | .arrow p q => σ.cylinderModel a p q
  | .bimodule p q => c.cutModel a p q
  | .join k => σ.closedModel a k

lemma admissible_of_core {d : s.Color} (x : (c.colorModel a d).region.core) :
    (anchorSystem s).Anchored d := by
  cases d
  · exact (no_core x).elim
  · exact ⟨false, false, rfl⟩
  · exact ⟨(), false, rfl⟩

def realization : Realization (anchorSystem s) h where
  toBackground := σ.background a
  colorModel := c.colorModel a
  share {_ _ x y} _ := shared (c.admissible_of_core a x) (c.admissible_of_core a y)
  hasBridge {d d'} h k := by
    cases d
    · exact absurd h not_anchored
    · cases d'
      · exact absurd (k.anchored h) not_anchored
      · exact ⟨c.cutIdentity ..⟩
      · exact ⟨c.gluingEmbedding ..⟩
    · cases d'
      · exact absurd (k.anchored h) not_anchored
      · exact absurd k cannot_ZM
      · exact ⟨closedIdentity ..⟩

abbrev color := (c.realization a).boundaryColor

abbrev values : Values (c.color a) (keyColors s) :=
  fun k => a.markedTerm (Generator.name k)

def rename : SubstitutionMap (c.color a) :=
  (c.realization a).rename (c.values a)

end Split
end EnhancedSewing.Seam

end

end OAI.Geometry.Skein

namespace OAI.Geometry.Skein.EnhancedSewing.Seam.Split

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting
open EnhancedSewing Collar SeamGrammar
open _root_.CategoryTheory OAI.CategoryTheory.DG
open Set Function

variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} {w : PhasedSite h}
  {σ : EnhancedSewing.Seam w Y} (c : σ.Split)

universe u
variable {s : CategoryTheory.DG.Seam.{u}}

abbrev slot (b : Bool) := (c.cutPort b).slot

def exterior : Set c.cutPiece.inside.X :=
  (⋃ b, range (c.slot b))ᶜ

lemma by_slot_or_exterior {P : c.cutPiece.inside.X → Prop}
    (slot : ∀ b y t, P (c.slot b (y, t)))
    (outer : ∀ x ∈ c.exterior, P x) (x) : P x := by
  by_cases hx : x ∈ c.exterior
  · exact outer x hx
  · obtain ⟨b, ⟨y, t⟩, rfl⟩ := mem_iUnion.mp (not_not.mp hx)
    exact slot ..

lemma exterior_cases {x} (hx : x ∈ c.exterior) :
    x ∈ c.cutWindow.core ∨ ∃ z, c.cutOuter.slot z = x := by
  rcases window_cases c.cutWindow x with h|⟨⟨y,t⟩,rfl⟩
  · exact .inl h
  rcases cases_face y with ⟨b,y,rfl⟩|⟨y,rfl⟩
  · exact (hx (mem_iUnion.mpr ⟨b, (y, t), rfl⟩)).elim
  exact .inr ⟨(y, t), rfl⟩

structure Reparametrizes (f : c.cutPiece.inside.X → c.cutPiece.inside.X)
    (r : Bool → CollarProfile) : Prop where
  outer : EqOn f id c.exterior
  slot (b y t) : f (c.slot b (y, t)) = c.slot b (y, (r b).bandMap t)

structure GluesProfiles (f : c.cutPiece.inside.X → w.piece.inside.X)
    (r : Bool → CollarProfile) : Prop where
  outer : EqOn f c.join.f c.exterior
  slot (b y t) : f (c.slot b (y, t)) = σ.narrowBand (y, (r b).bandMap t)

theorem gluesProfiles_join : c.GluesProfiles c.join.f halfProfile :=
  ⟨fun _ _ => rfl, c.join_face_slot⟩

variable {c} {r r' : Bool → CollarProfile}

theorem Reparametrizes.unique {f g} (hf : c.Reparametrizes f r) (hg : c.Reparametrizes g r) :
    f = g :=
  funext (c.by_slot_or_exterior
    (fun b y t => (hf.slot b y t).trans (hg.slot b y t).symm)
    (fun _ hx => (hf.outer hx).trans (hg.outer hx).symm))

theorem GluesProfiles.unique {f g} (hf : c.GluesProfiles f r) (hg : c.GluesProfiles g r) : f = g :=
  funext (c.by_slot_or_exterior
    (fun b y t => (hf.slot b y t).trans (hg.slot b y t).symm)
    (fun _ hx => (hf.outer hx).trans (hg.outer hx).symm))

theorem Reparametrizes.comp {f g} (hf : c.Reparametrizes f r) (hg : c.Reparametrizes g r') :
    c.Reparametrizes (f ∘ g) (r * r') :=
  ⟨fun _ hx => (congrArg f (hg.outer hx)).trans (hf.outer hx),
   fun _ _ _ => (congrArg f (hg.slot ..)).trans (hf.slot ..)⟩

theorem GluesProfiles.comp {f g} (hf : c.GluesProfiles f r) (hg : c.Reparametrizes g r') :
    c.GluesProfiles (f ∘ g) (r * r') :=
  ⟨fun _ hx => (congrArg f (hg.outer hx)).trans (hf.outer hx),
   fun _ _ _ => (congrArg f (hg.slot ..)).trans (hf.slot ..)⟩

theorem Reparametrizes.fixes {f} (hf : c.Reparametrizes f r) {b : Bool} (hb : r (!b) = 1) :
    EqOn f id (range (c.slot b))ᶜ := by
  intro x hx
  induction x using c.by_slot_or_exterior with
  | slot b' y t =>
      have : b' ≠ b := by rintro rfl; exact hx ⟨_,rfl⟩
      obtain rfl : b' = (!b) := by cases b <;> cases b' <;> first | rfl | exact absurd rfl this
      rw [hf.slot, hb]; rfl
  | outer _ h => exact hf.outer h

open OAI.CategoryTheory.DG.Seam OAI.CategoryTheory.DG.Seam.Color SeamGrammar.SingleSeam
variable (c) (a : Labeling h Y s) {p q p' q' : s.Node}

lemma reparametrizes_pass (r : EdgeLayout (anchorSystem s) (bimodule p q) (bimodule p' q')) :
    c.Reparametrizes ((c.realization a).embedding r).ambient.f r.profiles := by
  have h := (c.realization a).embedding_matches r
  constructor
  · intro x hx
    rcases c.exterior_cases hx with h' | ⟨z,rfl⟩
    · exact congrArg Subtype.val (c.coreMap_injective (h.core ⟨x, h'⟩).symm)
    · exact h.aux leftM z
  · intro b y t
    have : r.dest b = b :=
      anchor_M.mp ((r.keeps b).anchor (anchor_M.mpr rfl))
    exact (h.slot b y t).trans (by rw [this]; rfl)

lemma gluesProfiles_pass {k : s.Closed} (r : EdgeLayout (anchorSystem s) (bimodule p q) (.join k)) :
    c.GluesProfiles ((c.realization a).embedding r).ambient.f r.profiles := by
  have h := (c.realization a).embedding_matches r
  constructor
  · intro x hx
    rcases c.exterior_cases hx with h' | ⟨z,rfl⟩
    · exact congrArg Subtype.val (h.core ⟨x, h'⟩).symm
    · exact (h.aux leftM z).trans (c.join_outer_slot z.1 z.2).symm
  · exact h.slot

lemma place_cylinder (r : EdgeLayout (anchorSystem s) (arrow p q) (bimodule p' q')) :
    ((c.realization a).embedding r).ambient.f =
      c.slot (r.dest ()) ∘ Prod.map id (r.profiles ()).bandMap :=
  funext fun _ => ((c.realization a).embedding_matches r).slot () _ _

lemma embed_cylinder {k : s.Closed} (r : EdgeLayout (anchorSystem s) (arrow p q) (.join k)) :
    ((c.realization a).embedding r).ambient.f =
      σ.narrowBand ∘ Prod.map id (r.profiles ()).bandMap :=
  funext fun _ => ((c.realization a).embedding_matches r).slot () _ _

end

end OAI.Geometry.Skein.EnhancedSewing.Seam.Split
