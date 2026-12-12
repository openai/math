import OAI.Geometry.ExoticSphere.Decomposition.WesternPages
import OAI.Geometry.Manifold.Collars.CollarTrim
import OAI.Geometry.Manifold.Collars.PrismFaces

/-!
The seam and both western pages are trimmed along three common arms. Their boundary maps agree with
the prism equator maps on the arms.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Decomposition.Compression
open Decomposition
open Manifold.Gluing Manifold.Cutting Manifold.TangentOrientation
open Set Function Filter _root_.Topology
open Manifold.Surface Manifold.TorusGluing _root_.OAI.Geometry.ExoticSphere.Lattice
open Western

def quarter : Half := ⟨1/4, by constructor <;> norm_num⟩

lemma quarter_pos : 0 < quarter := by change (0 : ℝ) < 1/4; norm_num

abbrev freeEnds : OpenManifold 1 := DiskFamily.boundaryCircles (Fin 3)

def selectEnd (y : freeEnds.X) : middlePage.bd.X := (y.1.succ, y.2)

lemma selectEnd_loc : freeEnds.atlas.LocalDiffeo middlePage.bd.atlas selectEnd :=
  DiscreteProduct.local_of_fibers smoothCircle.atlas middlePage.bd.atlas
    fun i => DiscreteProduct.includeFiber_local smoothCircle.atlas i.succ

lemma selectEnd_range (y : middlePage.bd.X) : y ∈ range selectEnd ↔ y.1 ≠ fillingHole := by
  constructor
  · rintro ⟨⟨i, x⟩, rfl⟩; exact Fin.succ_ne_zero i
  rcases y with ⟨i, x⟩
  cases i using Fin.cases
  · intro h; exact (h rfl).elim
  · exact fun _ => ⟨(_, x), rfl⟩

def surfaceTrim : Manifold.Collars.CollarTrim freeEnds middlePage.toCollaredPiece where
  boundaryMap := selectEnd
  loc := selectEnd_loc
  inj := by
    intro x y h
    exact Prod.ext (Fin.succ_injective _ (Prod.mk.inj h).1) (Prod.mk.inj h).2
  depth := quarter
  depth_pos := quarter_pos
  profile := .full
  fit := by
    right
    change IsClosed (range selectEnd)
    rw [show range selectEnd = Prod.fst ⁻¹' {i | i ≠ fillingHole} from Set.ext selectEnd_range]
    exact (isClosed_discrete _).preimage continuous_fst

/-- F minus q collar depth ≤1/4. -/
abbrev trimmedSurface : Manifold.Collars.CollaredPiece 1 := surfaceTrim.chamber

lemma trimmedSurface_keep (x) : x ∈ surfaceTrim.retained ↔
    ∀ α : Circle, ∀ t ≤ quarter,
      x ≠ middlePage.body.collar.map ((fillingHole, α), t) := by
  constructor
  · exact fun h α t ht e =>
      ((selectEnd_range _).mp (h (fillingHole, α) t e ht)) rfl
  · intro h y t e ht
    apply (selectEnd_range _).mpr
    intro hy
    exact h y.2 t ht (by rw [← hy]; exact e)

lemma trimmedSurface_rise (y t) :
    (trimmedSurface.body.innerCollar (y, t)).val = middlePage.body.innerCollar (selectEnd y, t) :=
  surfaceTrim.rise_val y t

variable (R : CorridorWidth)

abbrev arms := R.interval.prod freeEnds

/-- Trim of paste seam N. Underlying chamber D. -/
def trimmedSeam : Manifold.Collars.CollaredPiece 2 where
  bd := arms R
  cell := {
    X := R.strip × trimmedSurface.X
    manifold := trimmedSurface.body.prodLeft R.interval
    orientation := Manifold.Orientation.leftFirst R.orientation trimmedSurface.cell.orientation
    proper := by
      intro d
      have cl := (trimmedSurface.cell.proper d).preimage
        (continuous_snd (X := R.strip))
      convert cl using 1
      ext x
      constructor
      · rintro ⟨⟨⟨v, y⟩, t⟩, h, rfl⟩; exact ⟨(y, t), h, rfl⟩
      · rintro ⟨⟨y, t⟩, h, e⟩; exact ⟨((x.1, y), t), h, Prod.ext rfl e⟩ }

lemma trimmedSeam_rise (v y t) :
    (trimmedSeam R).body.innerCollar ((v, y), t) = (v, trimmedSurface.body.innerCollar (y, t)) := by
  apply (trimmedSeam R).body.inner.open_emb.injective
  rw [(trimmedSeam R).body.map_innerCollar]
  exact Prod.ext rfl (trimmedSurface.body.map_innerCollar (y, t)).symm

open Seams

lemma negative_trimmedSurface (i : Fin 3) :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.circleOrientation.neg
      trimmedSurface.orientedBoundary.orientation (Prod.mk i) :=
  surfaceTrim.incl.boundaryEmbedding.preservesOrientation.of_comp_left
    surfaceTrim.incl.boundaryEmbedding.inj
    (Manifold.Orientation.Surface.negative_punch_leg _ (page_regular middle) i.succ)

lemma arms_sign :
    (trimmedSeam R).orientedBoundary.orientation = Manifold.Orientation.leftFirst R.orientation
      trimmedSurface.orientedBoundary.orientation.neg := by
  rw [Manifold.Orientation.leftFirst_neg_right]
  let : T2Space R.interval.X := inferInstanceAs (T2Space R.strip)
  let : SecondCountableTopology R.interval.X :=
    inferInstanceAs (SecondCountableTopology R.strip)
  exact Manifold.Orientation.Products.boundaryOrientation_leftFirst R.orientation
    trimmedSurface.cell.toRegionOver trimmedSurface.cell.orientation

lemma positive_arm (i : Fin 3) :
    Manifold.Orientation.PreservesOrientation (Manifold.Orientation.leftFirst R.orientation
        Manifold.Orientation.circleOrientation) (trimmedSeam R).orientedBoundary.orientation
      (Prod.map id (Prod.mk i)) := by
  rw [arms_sign]
  exact (Manifold.Orientation.PreservesOrientation.identity R.orientation).leftProd
    (negative_trimmedSurface i).negR

end Decomposition.Compression

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Decomposition.Compression
open Decomposition
open Manifold.Gluing Manifold.Cutting Manifold.TangentOrientation
open Set Function Filter _root_.Topology
open Manifold.Surface Manifold.TorusGluing _root_.OAI.Geometry.ExoticSphere.Lattice
open Western

lemma rho_zero : Manifold.Collars.Prism.Width.basic.rho 0 = 0 :=
  Manifold.Collars.Prism.Width.basic.rho_near 0
    (by linarith [Manifold.Collars.Prism.Width.basic.pos])

lemma rho_bound : Manifold.Collars.Prism.Width.basic.rho (2-1/4) < 1/16 := by
  apply (Manifold.Collars.Prism.Width.basic.rho.strict (show (2 : ℝ)-1/4 <
        2+Manifold.Collars.Prism.Width.basic.r*3/4 from by
    linarith [Manifold.Collars.Prism.Width.basic.pos])).trans
  rw [Manifold.Collars.Prism.Width.basic.rho_far _ le_rfl]
  change 2 + 1/16*3/4 - 2 < (1 : ℝ)/16
  norm_num

lemma rho_deep : 0 < Manifold.Collars.Prism.Width.basic.rho (2-1/4) :=
  rho_zero.ge.trans_lt (Manifold.Collars.Prism.Width.basic.rho.strict (by norm_num))

def depth : Half :=
  ⟨Manifold.Collars.Prism.Width.basic.rho (2-1/4), rho_deep.le, rho_bound.trans (by norm_num)⟩

lemma depth_pos : 0 < depth := rho_deep

lemma depth_quarter : depth < quarter :=
  rho_bound.trans (by norm_num : (1 : ℝ)/16 < 1/4)

def shortProfile : Manifold.Collars.CollarProfile :=
  (Manifold.Collars.CollarProfile.shortening depth depth_pos).choose

lemma shortProfile_depth : shortProfile.fn 1 = depth.val :=
  (Manifold.Collars.CollarProfile.shortening depth depth_pos).choose_spec

open Lattice.AttachingRegions Lattice.WestDecomposition

variable (R : CorridorWidth)

def armAngle (c : Bool) (i : Fin 3) (v : R.strip) :=
  holeAngle c v.val i.succ

lemma armAngle_orientation (c i) : Manifold.Orientation.PreservesOrientation R.orientation
    (cond c Manifold.Orientation.circleOrientation.neg Manifold.Orientation.circleOrientation)
      (armAngle R c i) := by
  cases c
  · fin_cases i
    · have h :
          Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation
            Manifold.Orientation.realOrientation (fun v => v/2) :=
        Manifold.Orientation.positive_real (by fun_prop) (by intro; norm_num [deriv_div_const])
      have g :
          Manifold.Orientation.PreservesOrientation Manifold.Orientation.circleOrientation
            Manifold.Orientation.circleOrientation Neg.neg := by
        convert Manifold.Orientation.positive_rotation (-1) using 1
        ext x
        simp
      exact ((R.val_pos.comp h).comp unitTurn_positive).comp g
    · exact R.angle_pos false
    · exact R.angle_pos false
  · exact R.angle_pos true

lemma armAngle_injective (c i) : Injective (armAngle R c i) := by
  intro v u e
  have h : baseAngle c v.val = baseAngle c u.val := by
    have pv := (holeAngle_iff c v.val _ _ 1 0).mpr ⟨i.succ, endLabel_unfilledIndex c i, rfl⟩
    have pu := (holeAngle_iff c u.val _ _ 1 0).mpr ⟨i.succ, endLabel_unfilledIndex c i, rfl⟩
    change holeAngle c v.val i.succ = holeAngle c u.val i.succ at e
    rw [← pv, ← pu, e]
  exact (R.angle_emb c).injective h

def armInBoundary (c : Bool) (z : (arms R).X) : (filledPage c).bd.X :=
  (z.2.1, (z.2.2, armAngle R c z.2.1 z.1))

lemma armInBoundary_injective (c) : Injective (armInBoundary R c) := by
  rintro ⟨v, i, x⟩ ⟨u, j, y⟩ e
  obtain ⟨rfl, d⟩ := Prod.mk.inj e
  obtain ⟨rfl, h⟩ := Prod.mk.inj d
  obtain rfl := armAngle_injective R c i h
  rfl

lemma armInBoundary_local (c) :
    (arms R).atlas.LocalDiffeo (filledPage c).bd.atlas (armInBoundary R c) := by
  rintro ⟨v, i, x⟩
  apply SmoothStructure.LocalDiffeoAt.cancel_right ((positive_arm R i).regular (v, x))
  exact SmoothStructure.LocalDiffeo.comp (Manifold.Orientation.positive_swap_head_tail R.orientation
      Manifold.Orientation.circleOrientation).regular
    (SmoothStructure.LocalDiffeo.comp (SmoothStructure.LocalDiffeo.prod smoothCircle.atlas.id_local (armAngle_orientation R c i).regular)
      (negative_cuff c i).regular) (v, x)

def sideTrim (c : Bool) :
    Manifold.Collars.CollarTrim (arms R) (orientedPage c).toCollaredPiece where
  boundaryMap := armInBoundary R c
  loc := armInBoundary_local R c
  inj := armInBoundary_injective R c
  depth := depth
  depth_pos := depth_pos
  profile := shortProfile
  fit := .inl shortProfile_depth.le

abbrev trimmedSide (c) := (sideTrim R c).chamber

abbrev includeSide (c) :
    Manifold.Collars.CollarEmbedding (trimmedSide R c) (orientedPage c).toCollaredPiece :=
  (sideTrim R c).incl

end Decomposition.Compression

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Decomposition.Compression
open Decomposition
open Manifold.Gluing Manifold.Cutting Manifold.TangentOrientation
open Set Function Filter _root_.Topology
open Manifold.Surface Manifold.TorusGluing _root_.OAI.Geometry.ExoticSphere.Lattice
open Western

variable {R : CorridorWidth} (d : OrientedTransport R)

def transport (c) (x : (trimmedSeam R).X) : (filledPage c).X :=
  d.face c (x.1, x.2.val)

def interiorTransport (c) (x : (trimmedSeam R).inside.X) :
    (filledPage c).toCollaredPiece.inside.X :=
  d.filledInteriorMap c (x.1, x.2.val)

lemma interiorTransport_read (c x) :
    (filledPage c).body.inner.f (interiorTransport d c x) = transport d c
      ((trimmedSeam R).interiorInclusion x) :=
  d.filledInteriorMap_read ..

lemma interiorTransport_pos (c) :
    Manifold.Orientation.PreservesOrientation (trimmedSeam R).inside.orientation
    (orientedPage c).toCollaredPiece.inside.orientation (interiorTransport d c) :=
  ((Manifold.Orientation.PreservesOrientation.identity R.orientation).leftProd
      surfaceTrim.incl.inside.preservesOrientation).comp (d.positive c)

lemma transport_cuff (c) (z t) :
    transport d c ((trimmedSeam R).collar z t) =
    (filledPage c).body.collar.map (armInBoundary R c z, t) :=
  d.face_cuff ..

lemma transport_inj (c) : Injective (transport d c) := by
  intro x y h
  obtain ⟨h, g⟩ := Prod.mk.inj ((d.face_emb c).injective h)
  exact Prod.ext h (Subtype.ext g)

lemma transport_foot (c x) : ∀ y t,
    transport d c x = (filledPage c).body.collar.map (y, t) → t ≤ quarter → y ∈
      range (armInBoundary R c) := by
  rintro ⟨j, y, u⟩ t h ht
  obtain ⟨i, g, rfl, e⟩ := (d.face_eq_cuff ..).mp h
  cases i using Fin.cases with
  | zero => exact False.elim (trimmedSurface_keep _ |>.mp x.2.prop y t ht e)
  | succ i =>
    rw [endLabel_unfilledIndex] at g
    have ci : Injective (unfilledIndex c) := by
      cases c
      · exact injective_id
      · exact Fin.succ_injective 3
    obtain rfl := ci g
    exact ⟨(x.1, i, y), rfl⟩

lemma transport_lip (c x) (u : Half) (hu : u ≤ quarter) :
    transport d c x ∈ (filledPage c).body.collar.truncation u ↔ x ∈
      (trimmedSeam R).body.collar.truncation u := by
  constructor
  · rintro ⟨⟨y, t⟩, ⟨-, ht⟩, e⟩
    obtain ⟨z, rfl⟩ := transport_foot d c x y t e.symm (le_trans ht hu)
    exact ⟨(z, t), ⟨trivial, ht⟩, transport_inj d c ((transport_cuff d c z t).trans e)⟩
  · rintro ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩
    exact ⟨(_, t), ⟨trivial, ht⟩, (transport_cuff d c z t).symm⟩

lemma transport_keep (c x) :
    transport d c x ∈ (sideTrim R c).retained :=
  fun y t h ht => transport_foot d c x y t h (le_trans ht depth_quarter.le)

def seamInSide (c) (x : (trimmedSeam R).X) : (trimmedSide R c).X :=
  ⟨transport d c x, transport_keep d c x⟩

def seamInteriorInSide (c) (x : (trimmedSeam R).inside.X) :
    (trimmedSide R c).inside.X :=
  ⟨interiorTransport d c x, show (filledPage c).body.inner.f (interiorTransport d c x) ∈
      (sideTrim R c).retained from
    (interiorTransport_read d c x).symm ▸ transport_keep d c _⟩

lemma enter_cuff (c x z t) :
    seamInSide d c x = (trimmedSide R c).collar z t ↔
      x = (trimmedSeam R).collar z (shortProfile.scale t) := by
  rw [← (transport_inj d c).eq_iff, transport_cuff]
  exact Subtype.val_injective.eq_iff.symm

def seamEmbedding (c) : Manifold.Collars.ProductEmbedding (trimmedSeam R) (trimmedSide R c) where
  point := seamInSide d c
  inside := seamInteriorInSide d c
  cuff := id
  inj := fun _ _ h => transport_inj d c (congrArg Subtype.val h)
  pos := (includeSide R c).inside.preservesOrientation.of_comp_left (includeSide R c).inside.inj (interiorTransport_pos d c)
  read x := Subtype.ext (interiorTransport_read d c x).symm
  loc := (arms R).atlas.id_local
  meets := by
    obtain ⟨b, h, -, r⟩ := shortProfile.depth quarter quarter_pos
    refine ⟨b, h, fun x y t ht => ?_⟩
    rw [enter_cuff, r t ht]
    simp

def seamInclusion (c) : Manifold.Collars.CollarEmbedding (trimmedSeam R) (trimmedSide R c) :=
  (seamEmbedding d c).level

end Decomposition.Compression

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Decomposition.Compression
open Decomposition
open Manifold.Gluing Manifold.Cutting Manifold.TangentOrientation
open Set Function Filter _root_.Topology
open Manifold.Surface Manifold.TorusGluing _root_.OAI.Geometry.ExoticSphere.Lattice
open Western

variable (a : PagePresentation)

abbrev leftTrim := trimmedSide a.width false

abbrev rightTrim := trimmedSide a.width true

abbrev includeLeft := includeSide a.width false

abbrev includeRight := includeSide a.width true

abbrev seamToLeft := seamInclusion a.orientedTransport false

abbrev seamToRight := seamInclusion a.orientedTransport true

def leftEquator : a.leftPrism.prism.Equator :=
  a.leftPrism.prism.equator Manifold.Collars.Prism.Width.basic.B

def rightEquator : a.rightPrism.prism.Equator :=
  a.rightPrism.prism.equator Manifold.Collars.Prism.Width.basic.C

structure TrimDiagram where
  includeSeam : Manifold.Collars.CollarEmbedding (trimmedSeam a.width) a.cut.seam.toCollaredPiece
  seam_compresses : includeSeam.inside.Compresses
  left_compresses : (includeLeft a).inside.Compresses
  right_compresses : (includeRight a).inside.Compresses
  leftExterior : Manifold.Collars.CollarEmbedding (leftTrim a).neg a.cut.leftExteriorPiece.toCollaredPiece
  rightExterior : Manifold.Collars.CollarEmbedding (rightTrim a) a.cut.rightExteriorPiece.toCollaredPiece
  left_arm : leftExterior.boundaryEmbedding.f = includeSeam.boundaryEmbedding.f
  right_arm : rightExterior.boundaryEmbedding.f = includeSeam.boundaryEmbedding.f
  left_seam : a.cut.leftSeamMap ∘ includeSeam.f = (leftEquator a).j ∘ (includeLeft a).f ∘ (seamToLeft a).f
  right_seam : a.cut.rightSeamMap ∘ includeSeam.f = (rightEquator a).i ∘ (includeRight a).f ∘ (seamToRight a).f
  left_equator : a.cut.leftExteriorMap ∘ leftExterior.f = (leftEquator a).i ∘ (includeLeft a).f
  right_equator : a.cut.rightExteriorMap ∘ rightExterior.f = (rightEquator a).j ∘ (includeRight a).f
  trimmedExterior : Manifold.Collars.OrientedManifold 3
  cut : Manifold.Collars.OrientedCut trimmedExterior (leftTrim a).neg.cell (rightTrim a).cell
  intoComplement : Manifold.Collars.OrientedEmbedding trimmedExterior Seams.westComplement.interior
  complement_compresses : intoComplement.Compresses
  left_factors : a.cut.edgeL ∘ leftExterior.f = Seams.westComplement.inclusion.f ∘ intoComplement.f ∘ cut.i
  right_factors : a.cut.edgeR ∘ rightExterior.f = Seams.westComplement.inclusion.f ∘ intoComplement.f ∘ cut.j

variable {a}

def TrimDiagram.toCompressedPages (t : TrimDiagram a) : CompressedPages a.toWestPages where
  D := trimmedSeam a.width
  P := (leftTrim a).cell
  Q := (rightTrim a).cell
  i := seamToLeft a
  j := seamToRight a
  i_boundary := rfl
  j_boundary := rfl
  seamEmbedding := t.includeSeam
  leftEmbedding := includeLeft a
  rightEmbedding := includeRight a
  n_compresses := t.seam_compresses
  p_compresses := t.left_compresses
  q_compresses := t.right_compresses
  leftExterior := t.leftExterior
  rightExterior := t.rightExterior
  b_boundary := t.left_arm
  c_boundary := t.right_arm
  leftEquator := leftEquator a
  rightEquator := rightEquator a
  leftSeam_eq := t.left_seam
  rightSeam_eq := t.right_seam
  leftExterior_eq := t.left_equator
  rightExterior_eq := t.right_equator
  compressedBoundary := t.trimmedExterior
  cut := t.cut
  inclusion := t.intoComplement
  compresses := t.complement_compresses
  inclusion_left := t.left_factors
  inclusion_right := t.right_factors

end Decomposition.Compression

end

end OAI.Geometry.ExoticSphere

/-! Inclusion from trims into W via wall. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Decomposition.Compression
open Decomposition
open Manifold.Gluing Manifold.Cutting Manifold.TangentOrientation
open Set Function Filter _root_.Topology
open Manifold.Surface Manifold.TorusGluing _root_.OAI.Geometry.ExoticSphere.Lattice
open Western

lemma leftEquator_fixed (a : PagePresentation) (x : (filledPage false).X)
    (h : x ∉ (filledPage false).body.collar.truncation quarter) :
    (leftEquator a).i x = a.leftPrism.prism.bottom x := by
  refine (a.leftPrism.prism.extendedFace_remote Manifold.Collars.Prism.Width.basic.B .bottom quarter
      ?_ x h).eq_of_nhds
  intro u hu
  apply Subtype.ext
  change Manifold.Collars.Prism.Width.basic.B.profile (-u.val) = -(1+u.val)
  change (1 : ℝ)/4 < u.val at hu
  rw [Manifold.Collars.Prism.Width.basic.B_left _ (by change _ ≤ -(1/16)*3/4; linarith)]
  ring

lemma rightEquator_fixed (a : PagePresentation) (x : (filledPage true).X)
    (h : x ∉ (filledPage true).body.collar.truncation quarter) :
    (rightEquator a).j x = a.rightPrism.prism.top x := by
  refine (a.rightPrism.prism.extendedFace_remote Manifold.Collars.Prism.Width.basic.C .top quarter
      ?_ x h).eq_of_nhds
  intro u hu
  apply Subtype.ext
  change Manifold.Collars.Prism.Width.basic.C.profile u.val = 1+u.val
  change (1 : ℝ)/4 < u.val at hu
  rw [Manifold.Collars.Prism.Width.basic.C_right _ (by change 1/16*3/4 ≤ _; linarith)]
  ring

namespace TrimDiagram
variable {a : PagePresentation} (t : TrimDiagram a)

def inTrimmedExterior : (c : Bool) → (trimmedSide a.width c).X → t.trimmedExterior.X
  | false => t.cut.i
  | true => t.cut.j

lemma agrees_off_collar (c) (x : (trimmedSide a.width c).X)
    (h : x.val ∉ (filledPage c).body.collar.truncation quarter) :
    Seams.westComplement.inclusion.f (t.intoComplement.f (t.inTrimmedExterior c x)) =
      pageInSeparator c x.val := by
  cases c
  · have inj : Injective a.cut.leftExteriorMap :=
      a.cut.cut.left.roundedEquiv.boundaryMap.injective.comp a.cut.cut.left.gluing.pushout.closed_right.injective
    have e : t.leftExterior.f x = a.faceB x.val :=
      inj ((congrFun t.left_equator x).trans ((leftEquator_fixed a _ h).trans (congrFun a.readB _).symm))
    exact (congrFun t.left_factors x).symm.trans
      ((congrArg a.cut.edgeL e).trans (congrFun a.pageInSeparatorB _))
  · have inj : Injective a.cut.rightExteriorMap :=
      a.cut.cut.right.roundedEquiv.boundaryMap.injective.comp a.cut.cut.right.gluing.pushout.closed_right.injective
    have e : t.rightExterior.f x = a.faceC x.val :=
      inj ((congrFun t.right_equator x).trans ((rightEquator_fixed a _ h).trans (congrFun a.readC _).symm))
    exact (congrFun t.right_factors x).symm.trans
      ((congrArg a.cut.edgeR e).trans (congrFun a.pageInSeparatorC _))

def inTrimmedExteriorInside : (c : Bool) → (trimmedSide a.width c).inside.X → t.trimmedExterior.X
  | false => t.cut.left.f
  | true => t.cut.right.f

lemma inTrimmedExterior_f (c x) :
    t.inTrimmedExteriorInside c x = t.inTrimmedExterior c
      ((trimmedSide a.width c).interiorInclusion x) := by
  cases c
  · exact congrFun t.cut.viaLeft x
  · exact congrFun t.cut.viaRight x

lemma agrees_on_interior (c) (x : (trimmedSide a.width c).inside.X)
    (h : (filledPage c).body.inner.f x.val ∉ (filledPage c).body.collar.truncation quarter) :
    t.intoComplement.f (t.inTrimmedExteriorInside c x) = (pageInComplement c).f x.val := by
  apply Seams.westComplement.inclusion.inj
  rw [t.inTrimmedExterior_f, pageInComplement_f]
  exact t.agrees_off_collar c _ h

lemma agrees_on_seam (c) (x : (trimmedSeam a.width).inside.X)
    (h : (trimmedSeam a.width).interiorInclusion x ∉ (trimmedSeam a.width).body.collar.truncation
        quarter) :
    t.intoComplement.f (t.inTrimmedExteriorInside c ((seamInclusion a.orientedTransport c).inside.f
          x)) =
      (pageInComplement c).f (interiorTransport a.orientedTransport c x) := by
  apply t.agrees_on_interior c _
  change (filledPage c).body.inner.f (interiorTransport a.orientedTransport c x) ∉ _
  rwa [interiorTransport_read, transport_lip _ _ _ _ le_rfl]

lemma intoComplement_leftP (x : t.toCompressedPages.D.inside.X)
    (h : t.toCompressedPages.D.interiorInclusion x ∉ t.toCompressedPages.D.body.collar.truncation
        quarter) :
    t.toCompressedPages.inclusion.f (t.toCompressedPages.cut.left.f
        (t.toCompressedPages.i.inside.f x)) =
      a.toWestPages.leftToWest.f (t.toCompressedPages.leftEmbedding.inside.f
          (t.toCompressedPages.i.inside.f x)) :=
  t.agrees_on_seam false x h

lemma intoComplement_rightQ (x : t.toCompressedPages.D.inside.X)
    (h : t.toCompressedPages.D.interiorInclusion x ∉ t.toCompressedPages.D.body.collar.truncation
        quarter) :
    t.toCompressedPages.inclusion.f (t.toCompressedPages.cut.right.f
        (t.toCompressedPages.j.inside.f x)) =
      a.toWestPages.rightToWest.f (t.toCompressedPages.rightEmbedding.inside.f
          (t.toCompressedPages.j.inside.f x)) :=
  t.agrees_on_seam true x h

end TrimDiagram
end Decomposition.Compression

end

end OAI.Geometry.ExoticSphere
