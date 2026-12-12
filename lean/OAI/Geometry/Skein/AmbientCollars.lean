import OAI.Geometry.Skein.Collar.BoundaryOverlap
import OAI.Geometry.Skein.Cylinder.BoundaryLabels
import OAI.Geometry.Skein.EnhancedSewing.Excision

/-!
A separating seam admits an ambient collar compatible with the labels on the two cut pieces.
-/

namespace OAI.Geometry.Skein

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting
open Set Function Filter _root_.Topology
open TangleCategory EnhancedSewing PhasedTangle FramedFamily Collar SeamGrammar

variable {h : PhaseMode} {w : PhasedSite h} {Y : Manifold.Collars.OrientedManifold 2}

namespace SeamGrammar

variable {k l m : ℕ} {A : OpenManifold k} {B : OpenManifold l} {C : OpenManifold m}

lemma here_descend {f : A.X → B.X} {x : A.X} (hf : LocalDiffeoAt A B f x)
    {g : B.X → C.X} (h : LocalDiffeoAt A C (g ∘ f) x) : LocalDiffeoAt B C g (f x) := by
  refine (LocalDiffeoAt.comp (g := g ∘ f) ?_ hf.localDiffeoAt_inv).congr ?_
  · exact hf.at_inv.symm ▸ h
  · exact hf.right.mono fun _ e => congrArg g e

lemma hereInl (U V : OpenManifold k) (x) : LocalDiffeoAt U (U.sum V) Sum.inl x :=
  U.atlas.localDiffeo_inl V.atlas x

lemma hereInr (U V : OpenManifold k) (x) : LocalDiffeoAt V (U.sum V) Sum.inr x :=
  U.atlas.localDiffeo_inr V.atlas x

variable {U V : OpenManifold 2}

abbrev sumLabels (p : PhasedPoints h U) (q : PhasedPoints h V) : PhasedPoints h (U.sum V) :=
  Cylinder.ends.toPointUnionOp.disjointUnion p q

lemma sumLabels_inl (p : PhasedPoints h U) (q : PhasedPoints h V) (x) :
    labelField (sumLabels p q) (Sum.inl x) = send (hereInl U V x) (labelField p x) := by
  have := U.atlas.I.t1Space U.X
  have := V.atlas.I.t1Space V.X
  have := (U.sum V).atlas.I.t1Space (U.sum V).X
  symm
  rw [send_eq]
  change gaugePull U Sum.inl 1 (boundaryOfBeads (Cylinder.ends.toPointUnionOp.disjointUnion p
        q)).field x = _
  rw [Cylinder.ends_disjointUnion, Cylinder.disjointUnion_inl]
  rfl

lemma sumLabels_inr (p : PhasedPoints h U) (q : PhasedPoints h V) (x) :
    labelField (sumLabels p q) (Sum.inr x) = send (hereInr U V x) (labelField q x) := by
  have := U.atlas.I.t1Space U.X
  have := V.atlas.I.t1Space V.X
  have := (U.sum V).atlas.I.t1Space (U.sum V).X
  symm
  rw [send_eq]
  change gaugePull V Sum.inr 1 (boundaryOfBeads (Cylinder.ends.toPointUnionOp.disjointUnion p
        q)).field x = _
  rw [Cylinder.ends_disjointUnion, Cylinder.disjointUnion_inr]
  rfl

lemma sumLabels_wide [T1Space U.X] [T1Space V.X] [T1Space (U.sum V).X] {s : Set A.X}
    {p : A.X → PhasedPoints h U} {q : A.X → PhasedPoints h V}
    (hp : BoundaryFamilyOn A s (fun x => boundaryOfBeads (p x))) (hq : BoundaryFamilyOn A s
        (fun x => boundaryOfBeads (q x))) :
    BoundaryFamilyOn A s (fun x => boundaryOfBeads (sumLabels (p x) (q x))) := by
  simp_rw [sumLabels, Cylinder.ends_disjointUnion]
  exact Cylinder.disjointUnion_family hp hq

def single (b : Bool) (p : PhasedPoints h U) (i : Bool) : PhasedPoints h U :=
  if i = b then 0 else p

lemma single_wide [T1Space U.X] {s : Set A.X}
    {p : A.X → PhasedPoints h U} (b i : Bool)
    (hp : BoundaryFamilyOn A s (fun x => boundaryOfBeads (p x))) :
    BoundaryFamilyOn A s (fun x => boundaryOfBeads (single b (p x) i)) := by
  unfold single
  split
  · exact .const _
  · exact hp

end SeamGrammar

namespace EnhancedSewing.Seam

variable (σ : Seam w Y)

def narrowBand : Y.X × Band → w.piece.inside.X :=
  σ.band.f ∘ Prod.map id contractProfile.bandMap

lemma narrowBand_positive :
    Manifold.Orientation.PreservesOrientation Y.cylinder.inside.orientation
      w.piece.inside.orientation σ.narrowBand := by
  have h :
      Manifold.Orientation.PreservesOrientation (Manifold.Orientation.withBand Y.orientation)
        (Manifold.Orientation.withBand Y.orientation) (Prod.map id contractProfile.bandMap) := by
    rw [Manifold.Orientation.withBand_eq]
    exact (Manifold.Orientation.PreservesOrientation.identity _).prod contractProfile.bandMap_pos
  exact h.comp σ.band.preservesOrientation

lemma narrowBand_inj : Injective σ.narrowBand :=
  σ.band.inj.comp (injective_id.prodMap contractProfile.bandMap_strict.injective)

lemma narrowBand_proper (d : Half) : IsClosed (σ.narrowBand '' {z | |z.2.val| ≤ d.val}) := by
  let e : Half := ⟨3/4*d.val, by constructor <;> linarith [d.prop.1, d.prop.2]⟩
  have he (t : Band) : |(contractProfile.bandMap t).val| ≤ e.val ↔ |t.val| ≤ d.val := by
    rw [CollarProfile.bandMap_val, contractProfile_apply, abs_mul,
        abs_of_pos (show (0 : ℝ) < 3/4 by norm_num)]
    exact mul_le_mul_iff_right₀ (by norm_num)
  convert σ.proper e using 1
  ext x
  constructor
  · rintro ⟨⟨y, t⟩, ht, rfl⟩; exact ⟨(y, contractProfile.bandMap t), (he t).mpr ht, rfl⟩
  · rintro ⟨⟨y, t⟩, ht, rfl⟩
    have : t ∈ range contractProfile.bandMap := by
      rw [CollarProfile.range_bandMap]
      simp only [mem_ofPred, contractProfile_apply, mul_neg_one, mul_one]
      exact abs_lt.mp <| lt_of_le_of_lt ht (show e.val < 3/4 by dsimp [e]; linarith [d.prop.2])
    obtain ⟨t, rfl⟩ := this
    exact ⟨(y, t), (he t).mp ht, rfl⟩

private abbrev outerWindow (w : PhasedSite h) :=
  boundaryCollar w.piece (fun _ => true) continuous_const

private def AmbientSlot : (Y.toOpenManifold.sum w.piece.bd).X × Band → w.piece.inside.X
  | (.inl y,t) => σ.narrowBand (y,t)
  | (.inr x,t) => (outerWindow w).slot (x,t)

private def AmbientAnchor : (Y.toOpenManifold.sum w.piece.bd).X → Bool → Prop
  | .inl _ => fun _ => True
  | .inr _ => (· = true)

lemma narrowBand_outer (y : Y.X × Band) (x : w.piece.bd.X × Band) :
    σ.narrowBand y ≠ w.piece.body.innerCollar (x.1, deep true x.2) :=
  fun e => Set.disjoint_left.mp σ.away ⟨_, rfl⟩ ⟨_, e.symm⟩

def ambientWindow : CollaredRegion where
  chamber := w.piece
  surface := Y.toOpenManifold.sum w.piece.bd
  sep := by
    have := w.piece.orientedBoundary.hausdorff
    exact inferInstanceAs (T2Space (Y.X ⊕ w.piece.bd.X))
  slot := σ.AmbientSlot
  anchor := AmbientAnchor
  inj := by
    rintro ⟨y|y,t⟩ ⟨x|x,u⟩ e
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (σ.narrowBand_inj e)
      rfl
    · exact (σ.narrowBand_outer (y, t) (x, u) e).elim
    · exact (σ.narrowBand_outer (x, u) (y, t) e.symm).elim
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((outerWindow w).inj e)
    rfl
  localDiffeo := by
    rintro ⟨x|x,t⟩
    · exact here_descend
        ((hereInl Y.toOpenManifold w.piece.bd x).prod (localDiffeoAt_id (A := openBand) (x := t)))
        (g := σ.AmbientSlot) (σ.narrowBand_positive.regular _)
    · exact here_descend
        ((hereInr Y.toOpenManifold w.piece.bd x).prod (localDiffeoAt_id (A := openBand) (x := t)))
        (g := σ.AmbientSlot) ((outerWindow w).localDiffeo _)
  proper d := by
    have h (x : Y.X) (t : Band) :
        (Sum.inl x,t) ∈ freeInterior (AmbientAnchor (Y := Y) (w := w)) d ↔ |t.val| ≤ d.val := by
      change (∀ i, True → toward i t ≤ d.val) ↔ _
      simp [toward, Bool.forall_bool, abs_le, neg_le]
    convert (σ.narrowBand_proper d).union ((outerWindow w).proper d) using 1
    ext z
    constructor
    · rintro ⟨⟨x|x,t⟩,hz,rfl⟩
      · exact .inl ⟨(x, t), (h x t).mp hz, rfl⟩
      · exact .inr ⟨(x, t), hz, rfl⟩
    · rintro (⟨⟨x,t⟩,hz,rfl⟩|⟨⟨x,t⟩,hz,rfl⟩)
      · exact ⟨(.inl x, t), (h x t).mpr hz, rfl⟩
      · exact ⟨(.inr x, t), hz, rfl⟩

def ambientCollar : BoundaryOverlap σ.ambientWindow where
  surface := w.piece.bd
  endSide := true
  toBase := Sum.inr
  toBoundary := id
  localDiffeo_toBase := hereInr _ _
  localDiffeo_toBoundary _ := localDiffeoAt_id
  anchored _ := rfl
  slot _ _ := rfl

lemma ambientWithCollars :
    CompatibleEnds σ.ambientWindow w.ends (fun i => sumLabels 0 (single true w.ends i)) := by
  have hm : σ.ambientCollar.Match w.ends (fun i => sumLabels 0 (single true w.ends i)) := by
    funext x
    change gaugePull w.piece.bd Sum.inr 1 (labelField (sumLabels (U := Y.toOpenManifold) 0 w.ends))
      x =
      gaugePull w.piece.bd id 1 (labelField w.ends) x
    rw [gaugePull_id, look_apply, sumLabels_inr, pullFiber_send]
  refine ⟨?_, fun x => ⟨_, hm, x, rfl⟩, ?_⟩
  · rintro (x|x) i h
    · exact (sumLabels_inl ..).trans (send_zero ..)
    · rw [show i = true from h]
      exact (sumLabels_inr ..).trans (send_zero ..)
  · rintro (y|y) i h
    · exact (h trivial).elim
    · exact ⟨_, hm, y, rfl⟩

def ambient : BoundaryColor h :=
  ⟨_, σ.ambientWithCollars.boundaryData⟩

end EnhancedSewing.Seam

end

end OAI.Geometry.Skein
