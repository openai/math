import OAI.Geometry.ExoticSphere.Excision.StraightTangles
import OAI.Geometry.Manifold.TransverseHeight

/-!
A transverse slice remains regular as the height and the framed tangle vary locally.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Excision.SeamIsotopy
open Manifold.Gluing Manifold.Cutting
open Function Set Filter _root_.Topology

open Skein.EnhancedSewing hiding chargeDifference
open Skein.FramedFamily hiding derivAt
open Skein.BallGerm Skein.CylinderMovie Skein.PhasedTangle Skein Skein.TangleCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open Skein.BoundaryAction
open Skein.PrismEvaluation (SmoothProbe PointedManifold)

variable {W : Manifold.Collars.CompactPiece 3} {h : PhaseMode} {K : BallOperations}
  {s : Manifold.Collars.CornerCut W}

abbrev closedBand (d : OpenUnit) := Icc (depth false d) (depth true d)
/-- Its interior for choosing cuts. -/
abbrev openBand (d : OpenUnit) := Ioo (depth false d) (depth true d)

lemma openBand_zero (d : OpenUnit) : (0 : Band) ∈ SeamIsotopy.openBand d :=
  ⟨neg_neg_of_pos d.2.1, d.2.1⟩

lemma openBand_nhds (d : OpenUnit) : SeamIsotopy.openBand d ∈ 𝓝 0 :=
  isOpen_Ioo.mem_nhds (openBand_zero d)

lemma openBand_closedBand {d : OpenUnit} : SeamIsotopy.openBand d ⊆ closedBand d :=
  Ioo_subset_Icc_self

lemma closedBand_zero (d : OpenUnit) : (0 : Band) ∈ closedBand d :=
  openBand_closedBand (openBand_zero d)

lemma closedBand_compact (d : OpenUnit) : IsCompact (closedBand d) := by
  let a := depth false d
  let b := depth true d
  have e : Subtype.val '' closedBand d = Icc a.val b.val :=
    le_antisymm (by rintro _ ⟨z, hz, rfl⟩; exact hz)
      (fun t ht => ⟨⟨t, a.2.1.trans_le ht.1, ht.2.trans_lt b.2.2⟩, ht, rfl⟩)
  exact IsEmbedding.subtypeVal.isCompact_iff.mpr (e.symm ▸ isCompact_Icc)

lemma closedBand_mono {d e : OpenUnit} (h : d ≤ e) : closedBand d ⊆ closedBand e :=
  Icc_subset_Icc (show depth false e ≤ depth false d from neg_le_neg (show d.val ≤ e.val from h)) h

lemma closedBand_near {p : Band → Prop} (h : ∀ᶠ t in 𝓝 (0 : Band), p t) :
    ∀ᶠ d in inwardGerm, ∀ t ∈ closedBand d, p t := by
  obtain ⟨a, b, ⟨ha, hb⟩, hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  filter_upwards [(tends_depth false).eventually (eventually_gt_nhds ha),
    (tends_depth true).eventually (eventually_lt_nhds hb)] with d ha hb t ht
  exact hs ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩

variable {d : OpenUnit} {c : Gluing} {p : Marks h s}
variable {l : LeftTangle s p} {n : RightTangle s p} {m : SeamTangle s p}

def ProductBoundaryCollar (c : Gluing) (l : LeftTangle s p) (n : RightTangle s p) (d : OpenUnit) :=
  ∀ t ∈ closedBand d, ProductBoundary (Y := W.toCollaredPiece.orientedBoundary) (outer s).tube p
    (whole c l n) t

lemma productBoundaryCollar (hc : c.PreservesSeam) (l : LeftTangle s p) (n : RightTangle s p) :
    ∀ᶠ d in inwardGerm, ProductBoundaryCollar c l n d := closedBand_near
      (whole_productBoundary hc l n)

abbrev seamInterior (s : Manifold.Collars.CornerCut W) := Inner s.seam.toCollaredPiece

abbrev sliceInclusion (s : Manifold.Collars.CornerCut W) (t : Band) (x : (seamInterior s).X) :=
    (x, t)

lemma put_smoothAt (s : Manifold.Collars.CornerCut W) (t) (x) :
    SmoothAt (seamInterior s) (SeamCollar s) (sliceInclusion s t) x :=
  smoothAt_id.pair (smoothAt_const _)

abbrev extendSlice (s : Manifold.Collars.CornerCut W) :=
  gaugePull (SeamCollar s) Prod.fst (B := seamInterior s) 1

abbrev restrictSlice (s : Manifold.Collars.CornerCut W) (t) :=
  gaugePull (seamInterior s) (sliceInclusion s t) (B := SeamCollar s) 1

lemma cut_extend (s : Manifold.Collars.CornerCut W) (a : Field (seamInterior s)) (t) :
    restrictSlice s t (extendSlice s a) = a := by
  funext x
  unfold restrictSlice extendSlice
  rw [gaugePull_comp (put_smoothAt ..) smoothAt_fst, mul_one]
  exact congrFun (gaugePull_id a) x

abbrev sliceField (s : Manifold.Collars.CornerCut W) (a : Field (Inner W.toCollaredPiece))
    (t : Band) :=
  restrictSlice s t (collarField s a)

lemma collar_pullback {D : PointedManifold} (z : SmoothProbe D (SeamCollar s))
    (a : Field (Inner W.toCollaredPiece)) :
    z.pullbackAt (collarField s a) = (collarPlot s z).pullbackAt a :=
  z.pullbackAt_comp (collar_localDiffeo ..).smoothAt a

abbrev AgreesWithSlice (s : Manifold.Collars.CornerCut W) (a : Field (Inner W.toCollaredPiece))
    (t u : Band) (x : (seamInterior s).X) :=
  collarField s a (x, u) = extendSlice s (sliceField s a t) (x, u)

section Uniform
variable {ι : Type*} {I : Set ι} {a : ι → Field (Inner W.toCollaredPiece)}

lemma ProductBoundaryCollar.uniform_boundaryPlot (hd : ProductBoundaryCollar c l n d)
    (ha : UniformBoundaryCollar I (fun _ => whole c l n) a) :
    ∀ᶠ v in inwardGerm, ∀ j ∈ I, ∀ (D : PointedManifold) (z : SmoothProbe D
        (CollarDomain s.seam.toCollaredPiece)), z.snd.imagePoint = v →
      ∀ t : SmoothProbe D Manifold.Gluing.openBand, t.imagePoint ∈ closedBand d →
      ((boundaryPlot s.seam.toCollaredPiece z).pair t).pullbackAt (collarField s (a j)) =
        z.fst.pullbackAt (marksField p) := by
  filter_upwards [openBasis_inwardGerm (outer_square s), ha] with v he hv j hj D z hz t ht
  subst v
  let R := z.fst.pair t
  let f := ((outer s).here_run R.imagePoint).smoothAt
  let R' := (R.via f).pair z.snd
  rw [collar_pullback]
  calc
    _ = (boundaryPlot W.toCollaredPiece R').pullbackAt (a j) :=
      SmoothProbe.germ _ _ ((z.snd.tendsto_base.eventually he).mono fun _ h => h _ _) _
    _ = (R.via f).pullbackAt (decoratedTangle (whole c l n)).field :=
      R'.across (strip_here ..).smoothAt smoothAt_fst (hv j hj _)
    _ = _ := R.across f smoothAt_fst (hd _ ht _)

lemma ProductBoundaryCollar.uniform_sliceBoundary (hd : ProductBoundaryCollar c l n d)
    (ha : UniformBoundaryCollar I (fun _ => whole c l n) a) :
    ∀ᶠ v in inwardGerm, ∀ j ∈ I, ∀ t ∈ closedBand d, ∀ z,
      MatchesBoundary s.seam.toCollaredPiece (marksField p) (sliceField s (a j) t) (z, v) := by
  filter_upwards [hd.uniform_boundaryPlot ha] with v hv j hj t ht z
  let P := SmoothProbe.self (CollarDomain s.seam.toCollaredPiece) (z, v)
  apply P.recover localDiffeoAt_id
  erw [P.pullbackAt_comp (strip_here ..).smoothAt, P.pullbackAt_comp smoothAt_fst,
    (boundaryPlot s.seam.toCollaredPiece P).pullbackAt_comp (put_smoothAt ..)]
  exact hv j hj _ P rfl (SmoothProbe.fixed _ _ t) ht

theorem ProductBoundaryCollar.agreesWithSlice (hd : ProductBoundaryCollar c l n d)
    (ha : UniformBoundaryCollar I (fun _ => whole c l n) a) :
    ∀ᶠ x in cocompact (seamInterior s).X, ∀ j ∈ I, ∀ t ∈ closedBand d, ∀ u ∈ closedBand d,
      AgreesWithSlice s (a j) t u x := by
  apply (eventually_cocompact_iff_collar s.seam).mpr
  rw [nearBoundary_eq]
  filter_upwards [hd.uniform_boundaryPlot ha] with v hv z j hj t ht u hu
  let P :=
    SmoothProbe.self ((CollarDomain s.seam.toCollaredPiece).prod Manifold.Gluing.openBand)
      ((z, v), u)
  let Q := (boundaryPlot s.seam.toCollaredPiece P.fst).pair P.snd
  apply Q.recover ((strip_here ..).prod localDiffeoAt_id)
  erw [Q.pullbackAt_comp smoothAt_fst, Q.fst.pullbackAt_comp (put_smoothAt ..)]
  exact (hv j hj _ P.fst rfl P.snd hu).trans
    (hv j hj _ P.fst rfl (SmoothProbe.fixed _ _ t) ht).symm

end Uniform

theorem uniformBoundaryCollar_breeze {k : ℕ} {P : OpenManifold k} {I : Set P.X}
    {w : P.X → Sheet K (whole c l n)}
    (hw : SheetFamily P I w) :
    UniformBoundaryCollar I (fun _ => whole c l n) (fun q => (w q).val.field) := by
  rw [UniformBoundaryCollar, ← nearBoundary_eq]
  exact hw.ends

end Excision.SeamIsotopy

end

end OAI.Geometry.ExoticSphere

/-! ## Regular neck levels -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Excision.SeamIsotopy
open Manifold.Gluing Manifold.Cutting
open Function Set Filter _root_.Topology

open Skein.EnhancedSewing hiding chargeDifference
open Skein.FramedFamily hiding derivAt
open Skein.BallGerm Skein.CylinderMovie Skein.PhasedTangle Skein Skein.TangleCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open Skein.BoundaryAction
open Skein.PrismEvaluation (SmoothProbe PointedManifold)

variable {W : Manifold.Collars.CompactPiece 3} {h : PhaseMode} {K : BallOperations}
  {s : Manifold.Collars.CornerCut W}

variable {d : OpenUnit} {c : Gluing} {p : Marks h s}
variable {l : LeftTangle s p} {n : RightTangle s p} {m : SeamTangle s p}
variable {a : UnrestrictedSheet K W} {t : Band} {w : Sheet K (whole c l n)}

/-- `TransverseAt` means transverse for the slice. -/
abbrev TransverseAt (s : Manifold.Collars.CornerCut W) (a : Field (Inner W.toCollaredPiece))
    (z : (SeamCollar s).X) :=
  z ∈ TangleCategory.support (collarField s a).frame →
    Surjective ((sliceField s a z.2 z.1).frame)

structure RegularSlice (s : Manifold.Collars.CornerCut W) (a : UnrestrictedSheet K W) (t : Band) :
    Prop where
  noLabels : ∀ x, collar s (x, t) ∉ a.centers
  transverse : ∀ x, TransverseAt s a.field (x, t)

lemma RegularSlice.relist {b : UnrestrictedSheet K W} (h : RegularSlice s a t) {z}
    (e : SignedPermutation a z b) : RegularSlice s b t :=
  ⟨e.centers ▸ h.noLabels, e.1 ▸ h.transverse⟩

lemma collar_framed (ha : Admissible h 1 a) {z : (SeamCollar s).X}
    (hz : collar s z ∉ a.centers) :
    CompatibleAt h (SeamCollar s) 1 (collarField s a.field) univ z :=
  let hn := collar_localDiffeo s z
  let hg := ha.phaseCompatible _ hz
  hg.pull (W := univ) hn.smoothAt (.of_forall fun _ => trivial) .refl
    (fun hx => (hg.regularFrame.surjective hx).comp hn.bij.2)

lemma transverseAt_agreesWithSlice (ha : Admissible h 1 a) {x : (seamInterior s).X}
    (hx : collar s (x, t) ∉ a.centers)
    (h : AgreesWithSlice s a.field t t x) : TransverseAt s a.field (x, t) := by
  intro hz y
  obtain ⟨v, hv⟩ := (collar_framed ha hx).regularFrame.surjective hz y
  change (collarField s a.field (x, t)).frame v = _ at hv
  rw [h] at hv
  exact ⟨_, hv⟩

lemma RegularSlice.framed (hr : RegularSlice s a t) (ha : Admissible h 1 a) :
    CompatibleField h (seamInterior s) 1 (sliceField s a.field t) :=
  fun x => (collar_framed ha (hr.noLabels x)).pull (W := univ) (put_smoothAt s t x)
    (.of_forall fun _ => trivial) .refl (hr.transverse x)

lemma level_of_center {a : Field (Inner W.toCollaredPiece)} (h : ∀ x, AgreesAtSeam m a (x, t)) :
    sliceField s a t = (decoratedTangle m).field :=
  Eq.trans (funext fun x => gaugePull_mono (h x)) (cut_extend s _ t)

lemma Straight.level (h : SeamIsotopy.Straight m a) :
    sliceField s a.field 0 = (decoratedTangle m).field :=
  level_of_center h.center.self_of_nhds

lemma Straight.regular (hs : SeamIsotopy.Straight m a) (ha : Admissible h 1 a) :
    RegularSlice s a 0 :=
  let hd := fun x => disjoint_left.mp hs.noLabels (mem_range_self x)
  ⟨hd, fun x => transverseAt_agreesWithSlice ha (hd x) (by rw [AgreesWithSlice, hs.level]; exact hs.center.self_of_nhds x)⟩

/-- Reading a seam wire at a given level. -/
abbrev RepresentsSlice (m : SeamTangle s p) (a : UnrestrictedSheet K W) (t : Band) :=
  sliceField s a.field t = (decoratedTangle m).field

lemma RegularSlice.representsSlice (hr : RegularSlice s w.val t)
    (hd : ProductBoundaryCollar c l n d) (ht : t ∈ closedBand d) :
    ∃ m : SeamTangle s p, RepresentsSlice m w.val t := by
  let u := sliceField s w.val.field t
  have hu :
      ∀ᶠ x in nearBoundary s.seam.toCollaredPiece, MatchesBoundary s.seam.toCollaredPiece
        (marksField p) u x := by
    rw [eventually_edge_iff, nearBoundary_eq]
    exact (hd.uniform_sliceBoundary (sheet_uniformBoundaryCollar w univ)).mono fun _ h => h
      () trivial t ht
  have hn : ∀ᶠ x in atInfinity s.seam.toCollaredPiece, u x = 0 := by rw [atInfinity_compactPiece]; exact eventually_bot
  exact ⟨basedTangle _ (realize (hr.framed w.thick) hn hu), rfl⟩

section Sard

abbrev height (s : Manifold.Collars.CornerCut W) (z : (SeamCollar s).X) := z.2.val

lemma smoothAt_band (u : Band) : SmoothAt Manifold.Gluing.openBand R Subtype.val u :=
  LocalDiffeoAt.smoothAt (Manifold.Orientation.positive_band_val.regular u)

lemma smoothAt_height (s : Manifold.Collars.CornerCut W) (z) :
    SmoothAt (SeamCollar s) R (height s) z :=
  (smoothAt_band z.2).comp smoothAt_snd

lemma d_height (s : Manifold.Collars.CornerCut W) (z) :
    Skein.FramedFamily.derivAt (SeamCollar s) R (height s) z = ContinuousLinearMap.snd ℝ _ _ := by
  have h : Skein.FramedFamily.derivAt Manifold.Gluing.openBand R Subtype.val z.2 = .id ℝ ℝ :=
    Orientation.mfderiv_band _
  change Skein.FramedFamily.derivAt (SeamCollar s) R ((Subtype.val : Band → ℝ) ∘ Prod.snd) z = _
  rw [(smoothAt_band z.2).d_comp smoothAt_snd, h, d_snd]; rfl

lemma derivative_slice (s : Manifold.Collars.CornerCut W) (t) (x) (v) :
    Skein.FramedFamily.derivAt (seamInterior s) (SeamCollar s) (sliceInclusion s t) x v = (v, 0) := by
  change Skein.FramedFamily.derivAt (seamInterior s) (SeamCollar s) (fun x => (id x, t)) x v = _
  rw [smoothAt_id.d_pair (smoothAt_const (B := Manifold.Gluing.openBand) (A := seamInterior s) t), d_id, d_const]; rfl

lemma level_frame (s : Manifold.Collars.CornerCut W) (a : Field (Inner W.toCollaredPiece)) (t) (x)
    (v) :
    (sliceField s a t x).frame v = (collarField s a (x, t)).frame (v, 0) := by
  rw [←derivative_slice s t x]
  rfl

lemma transverseAt_iff (ha : Admissible h 1 a) {z : (SeamCollar s).X}
    (hz : collar s z ∉ a.centers) :
    TransverseAt s a.field z ↔ Manifold.TransverseHeight.TransverseAt (SeamCollar s)
      (collarField s a.field).frame (height s) z := by
  constructor
  · intro h hs
    obtain ⟨v, hv⟩ := h hs (-(collarField s a.field z).frame (0, (1 : ℝ)))
    rw [level_frame] at hv
    refine ⟨((v, 0)+(0, (1 : ℝ)) : (SeamCollar s).atlas.E), ?_, ?_⟩
    · change (collarField s a.field z).frame ((v, 0)+(0, (1 : ℝ))) = 0
      rw [map_add]
      exact (congrArg (· + _) hv).trans (neg_add_cancel _)
    · rw [d_height]; exact zero_add _
  · intro h hs w
    obtain ⟨⟨v, r⟩, hv⟩ :=
      (Manifold.TransverseHeight.regularOnKernel_iff_surjective ((collar_framed ha hz).regularFrame.surjective hs)).mp (h hs) (w, 0)
    rw [d_height] at hv
    obtain rfl : r = 0 := congrArg Prod.snd hv
    exact ⟨v, (level_frame ..).trans (congrArg Prod.fst hv)⟩

theorem dense_regular (s : Manifold.Collars.CornerCut W) (ha : Admissible h 1 a) :
    Dense {t | RegularSlice s a t} := by
  have hfin : ((collar s) ⁻¹' a.centers).Finite :=
    (tips_finite a.labeledGerms).preimage (collar_inj s).injOn
  have : SecondCountableTopology (SeamCollar s).X := (orientedSeamCollar s).secondCountable
  have h :=
    Manifold.TransverseHeight.dense_regularValues (n := 2) (SeamCollar s)
      (collarField s a.field).frame (height s)
    (hfin.image (height s)).countable le_rfl
  refine (h.preimage (f := (Subtype.val : Band → ℝ)) isOpen_Ioo.isOpenMap_subtype_val).mono ?_
  intro t ht
  have hd (x) : collar s (x, t) ∉ a.centers := fun hx => ht.1 ⟨(x, t), hx, rfl⟩
  exact ⟨hd, fun x => (transverseAt_iff ha (hd x)).mpr (fun hx =>
    ht.2 _ hx rfl (collar_framed ha (hd x)).regularFrame (smoothAt_height ..))⟩

lemma exists_regular (s : Manifold.Collars.CornerCut W) (ha : Admissible h 1 a) (d : OpenUnit) :
    ∃ t ∈ SeamIsotopy.openBand d, RegularSlice s a t := by
  obtain ⟨t, ht, hr⟩ := (dense_regular s ha).inter_open_nonempty (SeamIsotopy.openBand d)
    isOpen_Ioo ⟨0, openBand_zero d⟩
  exact ⟨t, ht, hr⟩

end Sard

variable {k : ℕ} {P : OpenManifold k} {I : Set P.X} {w : P.X → Sheet K (whole c l n)}

lemma framedAt_fixed {m n : ℕ} {A : OpenManifold m} {B : OpenManifold n}
    {q : P.X} {x} {f : A.X → B.X} {b : P.X → Field B}
    (hq : q ∈ I) (hf : SmoothAt A B f x)
    (hb : FamilyCompatibleAt h P B I 1 b (Prod.fst ⁻¹' I) (q, f x))
    (ht : f x ∈ TangleCategory.support (b q).frame → Surjective ((gaugePull A f 1 (b q) x).frame)) :
    FamilyCompatibleAt h P A I 1 (fun q => gaugePull A f 1 (b q)) (Prod.fst ⁻¹' I) (q, x) :=
  FamilyCompatibleAt.pull (A := A) (B := B) (F := f ∘ Prod.snd) (G := 1)
    (z := (q, x)) (L := 1) (M := 1) (b := b)
    (W := Prod.fst ⁻¹' I) hb (area hq) (hf.comp smoothAt_snd).smoothGermWithin
    self_mem_nhdsWithin .refl ht

lemma collar_family (hw : SheetFamily P I w) {q z} (hq : q ∈ I)
    (hz : collar s z ∉ (w q).val.centers) :
    FamilyCompatibleAt h P (SeamCollar s) I 1 (fun q => collarField s (w q).val.field)
      (Prod.fst ⁻¹' I) (q, z) :=
  let hn := collar_localDiffeo s z
  framedAt_fixed hq hn.smoothAt (hw.spread.phaseCompatible q hq (collar s z) hz)
    (fun hx => (((w q).thick.phaseCompatible _ hz).regularFrame.surjective hx).comp hn.bij.2)

lemma level_family (hw : SheetFamily P I w) (hr : ∀ q ∈ I, RegularSlice s (w q).val t) :
    CompatibleFamily h P (seamInterior s) I 1 (fun q => sliceField s (w q).val.field t) :=
      fun z hz =>
  framedAt_fixed hz (put_smoothAt ..) (collar_family hw hz ((hr _ hz).noLabels z.2))
    ((hr _ hz).transverse z.2)

theorem representsSlice_wide (hw : SheetFamily P I w) (hd : ProductBoundaryCollar c l n d)
    (ht : t ∈ closedBand d)
    (hr : ∀ q, RegularSlice s (w q).val t)
    {m : P.X → SeamTangle s p} (hm : ∀ q, RepresentsSlice (m q) (w q).val t) :
    DecoratedTangleFamilyOn P I (decoratedTangle ∘ m) := by
  have he : (fun q => (decoratedTangle (m q)).field) = (fun q => sliceField s (w q).val.field t) :=
    funext fun q => (hm q).symm
  refine ⟨.const _, ?_, ?_, ?_⟩
  · exact he.symm ▸ level_family hw (fun q _ => hr q)
  · erw [atInfinity_compactPiece s.seam]; exact eventually_bot
  · rw [eventually_edge_iff, nearBoundary_eq]
    exact (hd.uniform_sliceBoundary (uniformBoundaryCollar_breeze hw)).mono fun v hv x q hq =>
      (hm q) ▸ hv q hq t ht x

lemma avoidsLabels_near (hw : SheetFamily P I w) {q} (hq : q ∈ I)
    (h : ∀ x, collar s (x, t) ∉ (w q).val.centers) :
    ∀ᶠ q' in 𝓝[I] q, ∀ x, collar s (x, t) ∉ (w q').val.centers := by
  obtain ⟨l, hl⟩ := hw.spread.chartsRepresent
  have hi (i) (hi : i ∈ l) : ∀ᶠ q' in 𝓝[I] q, i.center q' ∉ slab s {t} := by
    have hp : i.center q ∈ (w q).val.centers :=
      ⟨i.labeledGerm q, by rw [hl.labeledGerms q hq]; exact List.mem_map_of_mem hi, rfl⟩
    have hd : i.center q ∉ slab s {t} := by
      rintro ⟨⟨x, z⟩, hz, e⟩
      obtain rfl : z = t := hz.2
      exact h x (e.symm ▸ hp)
    have hc : ContinuousWithinAt i.center I q :=
      (((hl.coneFamily i hi).smooth q hq).continuous hq).comp (f := fun x => (x, 0))
        (continuousWithinAt_id.prodMk continuousWithinAt_const) (fun _ => id)
    exact hc.tendsto.eventually ((slab_closed s isCompact_singleton).isOpen_compl.mem_nhds hd)
  classical
  have hi' : ∀ᶠ q' in 𝓝[I] q, ∀ i ∈ l.toFinset, i.center q' ∉ slab s {t} :=
    (eventually_all_finset _).mpr fun i hi' => hi i (List.mem_toFinset.mp hi')
  filter_upwards [self_mem_nhdsWithin, hi'] with q' hq' hn x
  rintro ⟨i, hi, e⟩
  rw [hl.labeledGerms q' hq'] at hi
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
  exact hn j (List.mem_toFinset.mpr hj) ⟨(x, t), ⟨trivial, rfl⟩, e⟩

theorem regular_near (hw : SheetFamily P I w) (hd : ProductBoundaryCollar c l n d)
    (ht : t ∈ closedBand d)
    {q} (hq : q ∈ I) (hr : RegularSlice s (w q).val t) :
    ∀ᶠ q' in 𝓝[I] q, RegularSlice s (w q').val t := by
  have hg := avoidsLabels_near hw hq hr.noLabels
  have hu : ∀ᶠ q' in 𝓝[I] q, ∀ x, TransverseAt s (w q').val.field (x, t) := by
    apply tube_cocompact (P := fun z => TransverseAt s (w z.2).val.field (z.1, t))
    · intro x
      have hc :=
        Manifold.TransverseHeight.transverseAt_eventually (t := height s ∘ Prod.snd) hq
          (collar_family hw hq (hr.noLabels x)).regularFrame
        ((smoothAt_height s (x, t)).comp smoothAt_snd).smoothGermWithin
        ((transverseAt_iff (w q).thick (hr.noLabels x)).mp (hr.transverse x))
      have ht : Tendsto (fun z : (seamInterior s).X × P.X => (z.2, (z.1, t)))
          (𝓝 x ×ˢ 𝓝[I] q) (fiberNhds I (q, (x, t))) :=
        tendsto_nhdsWithin_iff.mpr ⟨(tendsto_snd.mono_right nhdsWithin_le_nhds).prodMk_nhds
          (tendsto_fst.prodMk_nhds tendsto_const_nhds), tendsto_snd.eventually self_mem_nhdsWithin⟩
      filter_upwards [ht.eventually hc, tendsto_snd.eventually hg] with z hc hg
      exact (transverseAt_iff (w _).thick (hg z.1)).mpr hc
    · filter_upwards [tendsto_fst.eventually (hd.agreesWithSlice (uniformBoundaryCollar_breeze hw)),
        tendsto_snd.eventually hg, tendsto_snd.eventually self_mem_nhdsWithin] with z ha hg hz
      exact transverseAt_agreesWithSlice (w _).thick (hg z.1) (ha _ hz t ht t ht)
  exact (hg.and hu).mono fun _ h => ⟨h.1, h.2⟩

end Excision.SeamIsotopy

end

end OAI.Geometry.ExoticSphere
