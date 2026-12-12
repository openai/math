import OAI.Geometry.ExoticSphere.Pages.PlanarPages
import OAI.Geometry.Manifold.Collars.SeparatingBicollars
import OAI.Geometry.Skein.SeamAction.BoundaryPieces

/-!
Annular ends of a page are embedded as oriented bands in tori.
-/

/-! Y = three copies of the annulus. -/

namespace OAI.Geometry.Manifold.Collars.InteriorCuts

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing Cutting _root_.Topology
open Set Function Filter

open TangentOrientation Surface ExoticSphere.Pages.PlanarCurves
open TopologicalSpace

variable {n : ℕ}

lemma slab_dir (A : OrientedManifold n) :
    (slab A).orientation = Orientation.rightFirst A.orientation Orientation.bandOrientation :=
      Orientation.withBand_eq _

def sweep {A B : OrientedManifold n} (j : OrientedEmbedding A B) :
    OrientedEmbedding (slab A) (slab B) where
  f := Prod.map j.f id
  inj := j.inj.prodMap injective_id
  preservesOrientation := by
    rw [slab_dir, slab_dir]
    exact j.preservesOrientation.prod (.identity Orientation.bandOrientation)

section
variable (ι : Type) [TopologicalSpace ι] [DiscreteTopology ι] [Countable ι]
  (A : OrientedManifold n)

def copies : OrientedManifold n where
  toOpenManifold := DiscreteProduct.manifold ι A.toOpenManifold
  orientation := Orientation.pullOrientation (DiscreteProduct.snd_local ι A.atlas) A.orientation
  hausdorff := inferInstanceAs (T2Space (ι × A.X))
  secondCountable := inferInstanceAs (SecondCountableTopology (ι × A.X))

lemma cast_proj :
    Orientation.PreservesOrientation (copies ι A).orientation A.orientation Prod.snd :=
  Orientation.positive_pullOrientation (DiscreteProduct.snd_local ι A.atlas) A.orientation

variable {ι}

def copyInclusion (i : ι) : OrientedEmbedding A (copies ι A) where
  f := Prod.mk i
  inj := (DiscreteProduct.isOpenEmbedding_includeFiber i).injective
  preservesOrientation := Orientation.positive_of fun x =>
    ((cast_proj ι A).pointwise _).of_comp_left_regular
      (DiscreteProduct.includeFiber_local A.atlas i x) ((Orientation.PreservesOrientation.identity A.orientation).pointwise _)

end

def annulus : OrientedManifold 2 where
  toOpenManifold := smoothCircle.prod openBand
  orientation := Orientation.rightFirst Orientation.circleOrientation Orientation.bandOrientation
  hausdorff := inferInstanceAs (T2Space (Circle × Band))
  secondCountable := inferInstanceAs (SecondCountableTopology (Circle × Band))

def threeAnnuli : OrientedManifold 2 := copies (Fin 3) annulus

def annulusInclusion (i : Fin 3) : OrientedEmbedding annulus threeAnnuli := copyInclusion annulus i

lemma positive_exchange :
    Orientation.PreservesOrientation (Orientation.rightFirst annulus.orientation
        Orientation.realOrientation)
      (Orientation.rightFirst (Orientation.rightFirst Orientation.circleOrientation
            Orientation.realOrientation) Orientation.bandOrientation)
      (fun x => ((((x.1.1 : Circle)⁻¹, x.2), x.1.2))) := by
  apply (Orientation.positive_assoc Orientation.circleOrientation Orientation.realOrientation
      Orientation.bandOrientation).of_comp_left
    (Equiv.prodAssoc ..).injective
  have s :
      Orientation.PreservesOrientation (Orientation.rightFirst Orientation.bandOrientation
          Orientation.realOrientation) (Orientation.rightFirst Orientation.realOrientation
          Orientation.bandOrientation).neg Prod.swap := by
    simpa using! Orientation.positive_swap Orientation.bandOrientation Orientation.realOrientation
  have h := Orientation.negative_reflect_circ.prod s
  rw [Orientation.rightFirst_neg_left, Orientation.rightFirst_neg_right,
      AtlasOrientation.neg_neg] at h
  exact (Orientation.positive_assoc Orientation.circleOrientation Orientation.bandOrientation
      Orientation.realOrientation).comp h

structure ThreeEnds (n : ℕ) where
  numEnds_le_three : n ≤ 3
  endIndex : Fin 3 → Option (Fin n)
  distinct : Injective endIndex

def ends (lo : 2 ≤ n) (hi : n ≤ 3) : ThreeEnds n where
  numEnds_le_three := hi
  endIndex i := if i.val = 0 then none else some ⟨i.val - 1, by omega⟩
  distinct := by
    intro i j h
    dsimp only at h
    split at h <;> split at h
    · omega
    · contradiction
    · contradiction
    · have e : i.val - 1 = j.val - 1 := congrArg Fin.val (Option.some.inj h)
      omega

def pantsEnds : ThreeEnds 2 := ends (by decide) (by decide)

def fourHoledEnds : ThreeEnds 3 := ends (by decide) (by decide)

namespace ThreeEnds

variable (T : ThreeEnds n)

def send (p : threeAnnuli.X × ℝ) : (slab (page n)).X :=
  (cuff (T.endIndex p.1.1) (((p.1.2.1 : Circle)⁻¹), p.2), p.1.2.2)

lemma send_pos {p} (h : p.2 ∈ Ioc (0 : ℝ) 8) :
    Orientation.PreservesOrientationAt (Orientation.rightFirst threeAnnuli.orientation
        Orientation.realOrientation) (slab (page n)).orientation T.send p := by
  rw [slab_dir]
  apply (((annulusInclusion p.1.1).preservesOrientation.prod
        (.identity Orientation.realOrientation)).pointwise (p.1.2, p.2)).of_comp_right
  exact (positive_exchange.pointwise _).comp
    ((positiveAt_cuff T.numEnds_le_three (T.endIndex p.1.1) h).prod ((Orientation.PreservesOrientation.identity Orientation.bandOrientation).pointwise _))

lemma send_injective {p q} (hp : p.2 ∈ Ioc (0 : ℝ) 8) (hq : q.2 ∈ Ioc (0 : ℝ) 8)
    (e : T.send p = T.send q) : p = q := by
  obtain ⟨l, x⟩ := cuff_inj T.numEnds_le_three hp hq (congrArg Prod.fst e)
  have z := congrArg Prod.snd e
  have d := congrArg Prod.snd x
  exact Prod.ext (Prod.ext (T.distinct l)
      (Prod.ext (inv_injective (congrArg Prod.fst x)) z))
    d

def minDepth (x : (page n).X) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i => depth (T.endIndex i) x.1

lemma minDepth_continuous : Continuous T.minDepth :=
  Continuous.finset_inf'_apply _ fun _ _ =>
    (depth_continuous _).comp continuous_subtype_val

lemma minDepth_le (x : (page n).X) (i) :
    T.minDepth x ≤ depth (T.endIndex i) x.1 :=
  Finset.inf'_le (fun j => depth (T.endIndex j) x.1) (Finset.mem_univ i)

lemma minDepth_eq (x : (page n).X) :
    ∃ i, T.minDepth x = depth (T.endIndex i) x.1 := by
  obtain ⟨i, _, h⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun j => depth (T.endIndex j) x.1)
  exact ⟨i, h⟩

lemma minDepth_pos (x : (page n).X) : 0 < T.minDepth x := by
  obtain ⟨i, h⟩ := T.minDepth_eq x
  rw [h]
  exact depth_pos x.2 _

lemma minDepth_shallow (x : (page n).X) {i}
    (h : depth (T.endIndex i) x.1 ≤ 8) : T.minDepth x = depth (T.endIndex i) x.1 := by
  obtain ⟨j, e⟩ := T.minDepth_eq x
  rw [e, depth_unique T.numEnds_le_three (e.ge.trans ((T.minDepth_le x i).trans h)) h]

lemma minDepth_cuff (i) {p : Circle × ℝ}
    (h : p.2 ∈ Ioc (0 : ℝ) 8) : T.minDepth (cuff (T.endIndex i) p) = p.2 := by
  have e := depth_cuff T.numEnds_le_three (T.endIndex i) h
  rw [T.minDepth_shallow _ (e.le.trans h.2), e]

lemma minDepth_send {p} (h : p.2 ∈ Ioc (0 : ℝ) 8) :
    T.minDepth (T.send p).1 = p.2 :=
  T.minDepth_cuff _ h

lemma found {x : (page n).X} (h : T.minDepth x ≤ 8) :
    ∃ i θ, cuff (T.endIndex i) (θ, T.minDepth x) = x := by
  obtain ⟨i, e⟩ := T.minDepth_eq x
  rw [e]
  exact ⟨i, exists_collar_coordinate T.numEnds_le_three _ _ (e.ge.trans h)⟩

lemma attain {x : (slab (page n)).X} (h : T.minDepth x.1 ≤ 8) :
    ∃ y, T.send (y, T.minDepth x.1) = x := by
  obtain ⟨i, θ, e⟩ := T.found h
  exact ⟨(i, θ⁻¹, x.2), by simp only [send, inv_inv, e, Prod.mk.eta]⟩

private lemma depth_mem_Ioc (t : OpenUnit) : t.val ∈ Ioc (0 : ℝ) 8 :=
  ⟨t.prop.1, t.prop.2.le.trans (by norm_num)⟩

private lemma up_pos :
    Orientation.PreservesOrientation (Orientation.withOpenInterval threeAnnuli.orientation)
      (slab (page n)).orientation
      (T.send ∘ Prod.map id Subtype.val) := by
  rw [Orientation.withOpenInterval_eq]
  exact Orientation.positive_of fun p =>
    (((Orientation.PreservesOrientation.identity threeAnnuli.orientation).prod Orientation.positive_pos_val).pointwise p).comp
      (T.send_pos (depth_mem_Ioc p.2))

/-- Panel (three annular cuffs) acting on page slab. -/
def endCollar : OpenCollar threeAnnuli.toOpenManifold (slab (page n)) where
  innerCollar := T.send ∘ Prod.map id Subtype.val
  regular := T.up_pos.regular
  inj := fun {p q} h =>
    (injective_id.prodMap Subtype.val_injective)
      (T.send_injective (depth_mem_Ioc p.2) (depth_mem_Ioc q.2) h)
  proper d := by
    have : (T.send ∘ Prod.map id Subtype.val) '' {q : threeAnnuli.X × OpenUnit | q.2.val ≤ d.val}
        = {x | T.minDepth x.1 ≤ d.val} := by
      ext x
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact (T.minDepth_send (depth_mem_Ioc p.2)).le.trans hp
      · intro (h : T.minDepth x.1 ≤ d.val)
        obtain ⟨y, e⟩ := T.attain (h.trans (d.prop.2.le.trans (by norm_num)))
        exact ⟨(y, ⟨_, T.minDepth_pos x.1, h.trans_lt d.prop.2⟩), h, e⟩
    rw [this]
    exact isClosed_le (T.minDepth_continuous.comp continuous_fst) continuous_const

lemma endCollar_positive :
    Orientation.PreservesOrientation (Orientation.withOpenInterval threeAnnuli.orientation)
      (slab (page n)).orientation T.endCollar.innerCollar :=
  T.up_pos

lemma endCollar_apply (i : Fin 3) (x : Circle) (y : Band) (t : OpenUnit) :
    T.endCollar.innerCollar ((i, x, y), t) = (cuff (T.endIndex i) (x⁻¹, t.val), y) := rfl

end ThreeEnds

end

end OAI.Geometry.Manifold.Collars.InteriorCuts

namespace OAI.Geometry.Manifold.Collars.InteriorCuts

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing Cutting _root_.Topology
open Set Function Filter

open TorusGluing TopologicalSpace ExoticSphere.Pages.PlanarCurves

def torus : OrientedManifold 2 where
  toOpenManifold := smoothTorus
  orientation := Orientation.rightFirst Orientation.circleOrientation Orientation.circleOrientation
  hausdorff := inferInstanceAs (T2Space (Circle × Circle))
  secondCountable := inferInstanceAs (SecondCountableTopology (Circle × Circle))

def twoTorusBands : OrientedManifold 3 := copies (Fin 2) (slab torus)

def torusBandInclusion (i : Fin 2) : OrientedEmbedding (slab torus) twoTorusBands :=
  copyInclusion _ i

structure AnnulusAttachment where
  twist : TorusMatrix
  neg : twist.det = -1
  embedding : OrientedEmbedding (slab annulus) (slab torus)
  angle_eq (x : Circle) (y w : Band) :
    (embedding.f ((x, y), w)).1 = twist.act (x, Circle.exp y.val) ∧
    (embedding.f ((x, y), w)).2.val = -w.val

def lowerHalf (w : Band) : Band :=
  ⟨(w.val-1)/2, by have h := w.prop; obtain ⟨_, _⟩ := h; constructor <;> linarith⟩

def upperHalf (w : Band) : Band :=
  ⟨(w.val+1)/2, by have h := w.prop; obtain ⟨_, _⟩ := h; constructor <;> linarith⟩

structure AnnulusAttachments where
  one : AnnulusAttachment
  two : AnnulusAttachment
  embedding : OrientedEmbedding (slab threeAnnuli) twoTorusBands
  front (xy w) : embedding.f ((0, xy), w) = (0, one.embedding.f (xy, w))
  mid (xy w) : embedding.f ((1, xy), w) = (1, two.embedding.f (xy, lowerHalf w))
  upper_apply (xy w) : embedding.f ((2, xy), w) = (1, two.embedding.f (xy, upperHalf w))

variable {n : ℕ}

def scaledDepth (w : Band) : OpenUnit :=
  ⟨(1-w.val)/4, by have h := w.prop; obtain ⟨_, _⟩ := h; constructor <;> linarith⟩

/-- Standard cuff placement on west side in inner half of negative collar. -/
def SeparatingCut.westBoundaryAttachment {F : OrientedManifold n} {M U V : OrientedManifold (n+1)}
    (s : SeparatingCut F M U V) : OrientedEmbedding (slab F) U where
  f := s.openCollarW.innerCollar ∘ Prod.map id scaledDepth
  inj := s.openCollarW.inj.comp <| injective_id.prodMap fun _ _ e => by
    have h := congrArg Subtype.val e
    dsimp [scaledDepth] at h
    exact Subtype.ext (by linarith)
  preservesOrientation := by
    have q :
        Orientation.PreservesOrientation Orientation.bandOrientation
          Orientation.openIntervalOrientation.neg scaledDepth :=
      Orientation.positive_pos_val.neg.of_comp_left Subtype.val_injective <|
        Orientation.positive_band_val.comp <| Orientation.negative_real (f := fun t => (1-t)/4)
          (by fun_prop) (by intro; simp; norm_num)
    have p := (Orientation.PreservesOrientation.identity F.orientation).prod q
    rw [Orientation.rightFirst_neg_right, ← slab_dir, ← Orientation.withOpenInterval_eq] at p
    exact p.comp s.positiveWest

abbrev SplitPageCylinder := SplitCylinder (page 2) threeAnnuli pantsEnds.endCollar

structure BoundaryAttachment {b : SplitPageCylinder} {M : OrientedManifold 3}
    (t : CylinderGluing b M) where
  torusEmbedding : OrientedEmbedding twoTorusBands t.W
  compresses : torusEmbedding.Compresses
  annulusAttachments : AnnulusAttachments
  isotopic : Isotopic t.separatingCut.westBoundaryAttachment (annulusAttachments.embedding.comp torusEmbedding)

namespace BoundaryAttachment
variable {b : SplitPageCylinder} {M : OrientedManifold 3} {t : CylinderGluing b M}

def ambientEmbedding (s : BoundaryAttachment t) : OrientedEmbedding twoTorusBands M :=
  (s.torusEmbedding.comp t.separatingCut.west).comp t.vm

end BoundaryAttachment

end

end OAI.Geometry.Manifold.Collars.InteriorCuts

namespace OAI.Geometry.Manifold.Collars.InteriorCuts

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing TangentOrientation Cutting

lemma outward_pos {Y : OrientedManifold 2} (c : OrientedBody Y.toOpenManifold)
    (pos : Orientation.PreservesOrientation (Orientation.withOpenInterval Y.orientation)
        c.orientation c.manifold.innerCollar) :
    Orientation.boundary c.toRegionOver c.orientation = Y.orientation.neg := by
  let v := Orientation.boundary c.toRegionOver c.orientation
  have e : (Orientation.withOpenInterval v).neg = Orientation.withOpenInterval Y.orientation :=
    (Orientation.positive_innerCollar _ _).uniq pos
  have k : Orientation.withOpenInterval v = Orientation.withOpenInterval Y.orientation.neg := by
    rw [Orientation.withOpenInterval_neg, ← e, AtlasOrientation.neg_neg]
  rw [Orientation.withOpenInterval_eq, Orientation.withOpenInterval_eq] at k
  have h :
      Orientation.PreservesOrientation (Orientation.rightFirst v
          Orientation.openIntervalOrientation) (Orientation.rightFirst Y.orientation.neg
          Orientation.openIntervalOrientation)
      (Prod.map id id) := by
    rw [k]; exact Orientation.PreservesOrientation.identity _
  refine (Orientation.positive_of fun x =>
      (h.pointwise (x, Skein.SeamAction.width)).of_prod_left ((Orientation.PreservesOrientation.identity _).pointwise _) (Y.atlas.id_local x)).uniq
    (Orientation.PreservesOrientation.identity _)

def ThreeEnds.eastPage {n : ℕ} (T : ThreeEnds n) : Skein.SeamAction.BoundaryPiece threeAnnuli :=
  .ofEast T.endCollar.cell (outward_pos _ (by rw [T.endCollar.innerCollar_cell]; exact T.endCollar_positive))

end

end OAI.Geometry.Manifold.Collars.InteriorCuts
