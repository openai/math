import OAI.Geometry.Manifold.TransverseHeight
import OAI.Geometry.Skein.BallGerm.GermComposition
import OAI.Geometry.Skein.SeamNormalization.CylinderInsertion

/-!
A framed film can be changed on a smaller seam band while its marks and its exterior stay fixed.
-/

/-! ## Surgery along an open seam slab -/

namespace OAI.Geometry.Skein.SeamNormalization

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle Cylinder BallGerm CylinderMovie
open _root_.OAI.Geometry.Skein.CupCap hiding constantParam
open scoped ContDiff

variable {K : BallOperations} {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2}

variable {w : PhasedSite h} {σ : Seam w Y} {r : ℝ}
variable {x y : DecoratedTangle (site w)}

abbrev seamSpacetime (Y : Manifold.Collars.OrientedManifold 2) := Ambient Y.cylinder

abbrev onCylinder {M N : Manifold.Collars.CollaredPiece 2}
    (e : Manifold.Collars.OrientedEmbedding M.inside N.inside) :
    Manifold.Collars.OrientedEmbedding (CylinderMovie.cylinder M) (CylinderMovie.cylinder N) where
  f := Prod.map e.f id
  preservesOrientation := by
    change Manifold.Orientation.PreservesOrientation (Manifold.Orientation.withOpenInterval _)
      (Manifold.Orientation.withOpenInterval _) _
    rw [Manifold.Orientation.withOpenInterval_eq, Manifold.Orientation.withOpenInterval_eq]
    exact e.preservesOrientation.prod (.identity _)
  inj := e.inj.prodMap injective_id

def AvoidsMarks (σ : Seam w Y) (r : ℝ) (F : Movie K x y) : Prop :=
  ∀ z ∈ F.val.centers, z.1 ∉ slab σ r

variable {F : Movie K x y}

lemma AvoidsMarks.mono {r' : ℝ} (hF : AvoidsMarks σ r F) (hr : r' ≤ r) : AvoidsMarks σ r' F :=
  fun z hz h => hF z hz (slab_mono σ hr h)

lemma AvoidsMarks.no_dot (hF : AvoidsMarks σ r F) {z} (hz : |z.2.val| < r) (t) :
    (σ.band.f z, t) ∉ F.val.centers :=
  fun h => hF _ h ((slab_mem ..).mpr hz)

lemma AvoidsMarks.regularity (hF : AvoidsMarks σ r F) {z} (hz : |z.2.val| < r) (t) :
    CompatibleAt h (seamSpacetime Y) 1 (bandSample σ F.val.field) univ (z, t) :=
  let a := (Movie.admissible F).phaseCompatible _ (hF.no_dot hz t)
  let e := place_here (onCylinder σ.band) (z, t)
  CompatibleAt.pull (A := seamSpacetime Y) (b := F.val.field) (W := univ)
    (f := (onCylinder σ.band).f) (x := (z, t))
    a e.smoothAt (.of_forall fun _ => trivial) .refl (fun h => (a.regularFrame.surjective h).comp
        e.bij.2)

structure ReplacesBand (σ : Seam w Y) (r : ℝ) (A : Picture K w.piece)
    (P : Field (seamSpacetime Y)) (B : Picture K w.piece) : Prop where
  marks : B.labeledGerms = A.labeledGerms
  read (z) : |z.2.val| < r → ∀ t, bandSample σ B.field (z,t) = P (z,t)
  out (z) : z ∉ slab σ r → ∀ t, B.field (z, t) = A.field (z, t)

variable {A B : Picture K w.piece} {P : Field (seamSpacetime Y)}

lemma ReplacesBand.unique {B'} (h : ReplacesBand σ r A P B) (h' : ReplacesBand σ r A P B') :
    B = B' := by
  refine GermDiagram.ext ?_ (h.marks.trans h'.marks.symm)
  funext ⟨z, t⟩
  by_cases hz : z ∈ slab σ r
  · obtain ⟨z, hz, rfl⟩ := hz
    exact (sample_cancel (band_here' σ z)).mp ((h.read z hz t).trans (h'.read z hz t).symm)
  exact (h.out _ hz t).trans (h'.out _ hz t).symm

lemma exists_replacesBand (σ : Seam w Y) (r : ℝ) (A : Picture K w.piece)
    (P : Field (seamSpacetime Y)) : ∃ B, ReplacesBand σ r A P B := by
  classical
  obtain ⟨v, hv, -⟩ := exists_field (onCylinder σ.band) 1 P A.field
  let B : Picture K w.piece := ⟨fun z => if z.1 ∈ slab σ r then v z else A.field z, A.labeledGerms⟩
  exact ⟨B, rfl, fun z hz t => (sample_mono (ite_eq_left ((slab_mem ..).mpr hz))).trans
    (congrFun hv _), fun _ hz _ => ite_eq_right hz⟩

structure BandDeformation (σ : Seam w Y) (r : ℝ) (F : Movie K x y)
    (g : ℝ → Field (seamSpacetime Y)) : Prop where
  regularity (s) : s ∈ unitIntervalSet → ∀ z, |z.2.val| < r → ∀ t,
    FamilyCompatibleAt h R (seamSpacetime Y) unitIntervalSet 1 g (Prod.fst ⁻¹' unitIntervalSet) (s, (z, t))
  side : ∃ c, c < r ∧ c < 1 ∧ ∀ s ∈ unitIntervalSet, ∀ z, |z.2.val| < r → c < |z.2.val| →
    ∀ t, g s (z, t) = bandSample σ F.val.field (z, t)
  tail : ∀ᶠ y in cocompact Y.X, ∀ s ∈ unitIntervalSet, ∀ b : Band, |b.val| < r →
    ∀ t, g s ((y, b), t) = bandSample σ F.val.field ((y, b), t)

lemma band_bounded (c : ℝ) (hc : c < 1) : IsCompact {x : Band | |x.val| ≤ c} :=
  IsEmbedding.subtypeVal.isCompact_iff.mpr (by
    rw [show Subtype.val '' _ = Icc (-c) c from ?_]
    · exact isCompact_Icc
    ext z
    exact ⟨by rintro ⟨_,h,rfl⟩; exact abs_le.mp h, fun h =>
      ⟨⟨z, (neg_lt_neg hc).trans_le h.1, lt_of_le_of_lt h.2 hc⟩, abs_le.mpr h, rfl⟩⟩)

namespace BandDeformation

variable {g : ℝ → Field (seamSpacetime Y)} {G : ℝ → Picture K w.piece}

lemma located (hg : BandDeformation σ r F g)
    (hG : ∀ s ∈ unitIntervalSet, ReplacesBand σ r F.val (g s) (G s)) :
    ∃ L ⊆ slab σ r, IsCompact L ∧ ∀ z ∉ L, ∀ s ∈ unitIntervalSet,
      ∀ t, (G s).field (z, t) = F.val.field (z, t) := by
  obtain ⟨c, hc, hc', side⟩ := hg.side
  obtain ⟨L, hL, tail⟩ := mem_cocompact.mp hg.tail
  refine ⟨_, ?_, (hL.prod (band_bounded c hc')).image σ.band.embedding.continuous, ?_⟩
  · exact image_mono fun _ h => lt_of_le_of_lt h.2 hc
  intro z hz s hs t
  by_cases h : z ∈ slab σ r
  · obtain ⟨z, h, rfl⟩ := h
    apply (sample_cancel (band_here' σ z)).mp
    refine ((hG s hs).read z h t).trans ?_
    rcases lt_or_ge c |z.2.val| with k|k
    · exact side s hs z h k t
    exact tail (show z.1 ∉ L by exact fun h => hz ⟨z, ⟨h, k⟩, rfl⟩) s hs z.2 h t
  exact (hG s hs).out z h t

lemma off (hg : BandDeformation σ r F g)
    (hG : ∀ s ∈ unitIntervalSet, ReplacesBand σ r F.val (g s) (G s)) :
    ∀ᶠ z in cocompact w.piece.inside.X, ∀ s ∈ unitIntervalSet,
      ∀ t, (G s).field (z, t) = F.val.field (z, t) :=
  let ⟨_, _, hL, h⟩ := hg.located hG
  mem_cocompact.mpr ⟨_, hL, fun _ hz => h _ hz⟩

lemma spread (hg : BandDeformation σ r F g) (dry : AvoidsMarks σ r F)
    (hG : ∀ s ∈ unitIntervalSet, ReplacesBand σ r F.val (g s) (G s)) :
    DiagramFamily h R unitIntervalSet 1 G := by
  obtain ⟨L, hL, hLc, loc⟩ := hg.located hG
  have near (s z) (hz : z.1 ∉ slab σ r) :
      (fun a => (G a.1).field a.2) =ᶠ[fiberNhds unitIntervalSet (s, z)] (fun a => F.val.field a.2) := by
    have ev : ∀ᶠ a in 𝓝 (s, z), a.2.1 ∉ L :=
      continuous_snd.fst.continuousAt.eventually
        (hLc.isClosed.isOpen_compl.mem_nhds (mt (@hL _) hz))
    filter_upwards [ev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with a ha has
    exact loc _ ha _ has _
  have old : DiagramFamily h R unitIntervalSet 1 (fun _ => F.val) := (Movie.admissible F).const
  apply diagramFamily_mk
  · exact ((old.compatibleGerms.congr (P := R) (pen' := fun s => (G s).field)
      fun s _ z hz => near s z (dry z hz))).congr_list (fun s hs => (hG s hs).marks.symm)
  rintro s hs ⟨z, t⟩ hz
  by_cases h : z ∈ slab σ r
  case neg =>
    rw [GermDiagram.centers, (hG s hs).marks] at hz
    exact (old.phaseCompatible s hs _ hz).congr (area hs) .rfl (near s _ h).symm
  obtain ⟨z, hz', rfl⟩ := h

  have pe : GaugedPlacementFamily h R unitIntervalSet 1 1 (fun _ => onCylinder σ.band) 1 :=
    .const .refl
  refine pe.transport_phase (pen := fun s => bandSample σ (G s).field)
    (x := (z, t)) (fun _ _ => rfl) hs ?_
  refine (hg.regularity s hs z hz' t).congr (area hs) .rfl ?_
  have ev : ∀ᶠ a in 𝓝 (s,(z,t)), |a.2.1.2.val| < r :=
    (continuous_subtype_val.comp continuous_snd.fst.snd).abs.continuousAt.eventually
      (gt_mem_nhds hz')
  filter_upwards [ev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with a ha has
  exact ((hG _ has).read _ ha _).symm

lemma extends_to_motion (hg : BandDeformation σ r F g) (dry : AvoidsMarks σ r F)
    (start : ∀ z, |z.2.val| < r → ∀ t, g 0 (z,t) = bandSample σ F.val.field (z,t))
    (ends : ∀ l ∈ ({startFilter, endFilter} : Set (Filter OpenUnit)), ∀ᶠ t in l, ∀ s ∈
        unitIntervalSet,
      ∀ z, |z.2.val| < r → g s (z,t) = g 0 (z,t)) :
    ∃ G : Movie K x y, ReplacesBand σ r F.val (g 1) G.val ∧ Motion h 1 F.val G.val := by
  choose G hG using fun s => exists_replacesBand σ r F.val (g s)
  have raw := fun s (_ : s ∈ unitIntervalSet) => hG s
  have first : G 0 = F.val :=
    (hG 0).unique ⟨rfl, fun z hz t => (start z hz t).symm, fun _ _ _ => rfl⟩
  have ends' l (hl : l ∈ ({startFilter, endFilter} : Set (Filter OpenUnit))) :
      ∀ᶠ t in l, ∀ z s, s ∈ unitIntervalSet → (G s).field (z, t) = F.val.field (z, t) := by
    filter_upwards [ends l hl] with t ht z s hs
    by_cases h : z ∈ slab σ r
    · obtain ⟨z, h, rfl⟩ := h
      exact (sample_cancel (band_here' σ z)).mp
        (((hG s).read z h t).trans ((ht s hs z h).trans (start z h t)))
    exact (hG s).out z h t

  have sp := hg.spread dry raw
  have off :
      ∀ᶠ z in cocompact (CylinderMovie.cylinder w.piece).X, ∀ s ∈ unitIntervalSet, (G s).field z =
        F.val.field z :=
    three_ends.mpr ⟨ends' _ (.inl rfl), ends' _ (.inr rfl),
      (hg.off raw).mono fun _ h t s hs => h s hs t⟩
  have h1 : (1 : ℝ) ∈ unitIntervalSet := right_mem_Icc.mpr zero_le_one
  exact ⟨⟨G 1, sp.admissible _ h1, (strip x y).change (Movie.endCondition F)
    (off.mono fun _ h => (h _ h1).symm)⟩, hG 1, G, first, rfl, sp, off⟩

end BandDeformation

lemma surgery (dry : AvoidsMarks σ r F) {x'} (P : Field (seamSpacetime Y))
    (hx : ∀ z ∉ slab σ r, x'.field z = x.field z)
    (slip : BandDeformation σ r F (fun _ => P))
    (before : ∀ᶠ t in startFilter, ∀ z, |z.2.val| < r →
      P (z, t) = bandSample σ (still x') (z, t))
    (after : ∀ᶠ t in endFilter, ∀ z, |z.2.val| < r →
      P (z, t) = bandSample σ (still y) (z, t)) :
    ∃ G : Movie K x' y, ReplacesBand σ r F.val P G.val := by
  obtain ⟨G, hG⟩ := exists_replacesBand σ r F.val P
  have h1 : (1 : ℝ) ∈ unitIntervalSet := right_mem_Icc.mpr zero_le_one
  have thick := (slip.spread dry (G := fun _ => G) fun _ _ => hG).admissible _ h1
  refine ⟨⟨G, thick, show EndCondition x' y G.field from ?_⟩, hG⟩
  have early : ∀ᶠ t in startFilter, ∀ z, G.field (z, t) = still x' (z, t) := by
    filter_upwards [before, (Movie.endCondition F).initialSlice] with t ht h z
    by_cases hz : z ∈ slab σ r
    · obtain ⟨z, hz, rfl⟩ := hz
      exact (sample_cancel (band_here' σ z)).mp ((hG.read z hz t).trans (ht z hz))
    exact (hG.out z hz t).trans ((h z).trans (pause_cancel.mpr (hx z hz).symm))
  refine ⟨early, ?_, ?_⟩
  · filter_upwards [after, (Movie.endCondition F).finalSlice] with t ht h z
    by_cases hz : z ∈ slab σ r
    · obtain ⟨z, hz, rfl⟩ := hz
      exact (sample_cancel (band_here' σ z)).mp ((hG.read z hz t).trans (ht z hz))
    exact (hG.out z hz t).trans (h z)
  · filter_upwards [slip.off (G := fun _ => G) (fun _ _ => hG),
      (Movie.endCondition F).off] with z hz h t
    refine (hz _ h1 t).trans ((h t).trans (pause_cancel.mpr ?_))
    exact (Movie.endCondition F).start (early.mono fun _ e => (hz _ h1 _).symm.trans (e z))

variable {p : SurfacePoints h Y}

lemma horizontal (σ : Seam w Y) (r : Half)
    {P : w.piece.inside.X → Prop} (hP : ∀ᶠ z in cocompact w.piece.inside.X, P z) :
    ∀ᶠ y in cocompact Y.X, ∀ b : Band, |b.val| ≤ r.val → P (σ.band.f (y,b)) := by
  obtain ⟨L, hL, h⟩ := mem_cocompact.mp hP
  have hc : IsCompact ({z | |z.2.val| ≤ r.val} ∩ σ.band.f ⁻¹' L) := by
    rw [σ.band.embedding.isEmbedding.isCompact_iff, image_inter_preimage]
    exact hL.inter_left (σ.proper _)
  exact mem_cocompact.mpr ⟨_, hc.image continuous_fst,
    fun y hy b hb => h (fun e => hy ⟨(y, b), ⟨hb, e⟩, rfl⟩)⟩

lemma ProductNearSeam.tail (hx : ProductNearSeam σ p r x) (F : Movie K x y)
    (hr : r ∈ Ico (0 : ℝ) 1) :
    ∀ᶠ y in cocompact Y.X, ∀ b : Band, |b.val| < r → ∀ t,
      bandSample σ F.val.field ((y, b), t) = 0 := by
  filter_upwards [horizontal σ ⟨r, hr⟩ (Movie.endCondition F).off,
    (boundaryOfBeads p).trivialAtInfinity] with y hy h b hb t
  trans bandSample σ (still x) ((y, b), t)
  · exact sample_mono (hy b hb.le t)
  rw [hx.band_still hb]
  exact pullField_blank (pullField_blank h.2)

end

end OAI.Geometry.Skein.SeamNormalization

/-! Use time as the band coordinate on the slice. -/

namespace OAI.Geometry.Skein.SeamNormalization

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle Cylinder BallGerm CylinderMovie
open _root_.OAI.Geometry.Skein.CupCap hiding constantParam
open scoped ContDiff

variable {K : BallOperations} {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2}

abbrev timedSurface (Y : Manifold.Collars.OrientedManifold 2) :=
  Y.toOpenManifold.prod openUnitInterval

abbrev sliceAt (j : Band) (z : (timedSurface Y).X) : (seamSpacetime Y).X := ((z.1, j), z.2)

lemma smoothAt_sliceAt {j z} : SmoothAt (timedSurface Y) (seamSpacetime Y) (sliceAt j) z :=
  (smoothAt_fst.pair (smoothAt_const _)).pair smoothAt_snd

def transverse (j : Band) (P : Field (seamSpacetime Y)) :=
  ∀ z, sliceAt j z ∈ TangleCategory.support P.frame → Surjective ⇑(pullFrame (timedSurface Y)
      (sliceAt j) P.frame z)

def height (z : (seamSpacetime Y).X) : ℝ := z.1.2.val

lemma smoothAt_height {z} : SmoothAt (seamSpacetime Y) R height z :=
  (band_here _).smoothAt.comp (smoothAt_snd.comp smoothAt_fst)

lemma d_height (z v) :
    derivAt (seamSpacetime Y) R height z v = v.1.2 := by
  change derivAt ((Y.toOpenManifold.prod openBand).prod openUnitInterval) R
    (Subtype.val ∘ (Prod.snd ∘ Prod.fst)) z v = _
  have h : ∀ z, derivAt openBand R Subtype.val z = ContinuousLinearMap.id ℝ ℝ :=
    Orientation.mfderiv_band
  rw [(band_here _).smoothAt.d_comp (smoothAt_snd.comp smoothAt_fst), h,
    smoothAt_snd.d_comp smoothAt_fst, d_snd, d_fst]
  rfl

lemma d_sliceAt (j z v) :
    derivAt (timedSurface Y) (seamSpacetime Y) (sliceAt j) z v = ((v.1, 0), v.2) := by
  change derivAt (Y.toOpenManifold.prod openUnitInterval)
    ((Y.toOpenManifold.prod openBand).prod openUnitInterval)
    (fun z => ((z.1, j), z.2)) z v = _
  rw [(smoothAt_fst.pair (smoothAt_const _)).d_pair smoothAt_snd,
    smoothAt_fst.d_pair (smoothAt_const _), d_fst, d_snd, d_const]
  rfl

variable {w : PhasedSite h} {σ : Seam w Y} {r : ℝ} {p q : SurfacePoints h Y}
variable {x y : DecoratedTangle (site w)} {F : Movie K x y}

lemma exists_transverse (dry : AvoidsMarks σ r F) (hr : r ∈ Ioo (0 : ℝ) 1) :
    ∃ j : Band, |j.val| < r ∧ transverse j (bandSample σ F.val.field) := by
  let P := bandSample σ F.val.field
  let : SecondCountableTopology (seamSpacetime Y).X :=
    (CylinderMovie.cylinder Y.cylinder).secondCountable
  obtain ⟨j, hj, -, ok⟩ :=
    (Manifold.TransverseHeight.dense_regularValues (n := 2) (seamSpacetime Y) P.frame height
    Set.countable_empty le_rfl).inter_open_nonempty (Ioo (-r) r) isOpen_Ioo
      ⟨0, neg_lt_zero.mpr hr.1, hr.1⟩
  let l : Band := ⟨j, (neg_lt_neg hr.2).trans hj.1, hj.2.trans hr.2⟩
  refine ⟨l, abs_lt.mpr hj, fun z hz u => ?_⟩
  have hn := (dry.regularity (z := (z.1, l)) (abs_lt.mpr hj) z.2).regularFrame
  obtain ⟨⟨⟨v, t⟩, s⟩, e⟩ :=
    (Manifold.TransverseHeight.regularOnKernel_iff_surjective (hn.surjective hz)).mp
    (ok (sliceAt l z) hz rfl hn smoothAt_height) (u, 0)
  obtain rfl : t = 0 := (d_height (sliceAt l z) ((v, t), s)).symm.trans (congrArg Prod.snd e)
  refine ⟨(v, s), ?_⟩
  change P.frame (sliceAt l z) (derivAt (timedSurface Y) (seamSpacetime Y) (sliceAt l) z (v, s)) = _
  rw [d_sliceAt]
  exact congrArg Prod.fst e

def timeToBand (t : OpenUnit) : Band :=
  ⟨bandTime t, by dsimp [bandTime]; constructor <;> linarith [t.property.1, t.property.2]⟩

def bandToTime (b : Band) : OpenUnit :=
  ⟨(b.val+1)/2, by constructor <;> linarith [b.property.1, b.property.2]⟩

lemma bandToTime_timeToBand (t : OpenUnit) : bandToTime (timeToBand t) = t :=
  Subtype.ext (show (2 * t.val - 1 + 1)/2 = t.val by ring)

lemma positive_bandToTime :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.bandOrientation
      Manifold.Orientation.openIntervalOrientation bandToTime :=
  Manifold.Orientation.positive_pos_val.of_comp_left Subtype.val_injective
    (Manifold.Orientation.positive_band_val.comp
    (Manifold.Orientation.positive_real (f := fun t => (t+1)/2) (by fun_prop) fun _ => by norm_num))

lemma positive_timeToBand :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.openIntervalOrientation
      Manifold.Orientation.bandOrientation timeToBand :=
  positive_bandToTime.of_comp_left (by rintro ⟨_, _⟩ ⟨_, _⟩ h; grind [bandToTime])
    (by rw [show bandToTime ∘ timeToBand = id from funext bandToTime_timeToBand]; exact .identity _)

abbrev timeCoordinates (Y : Manifold.Collars.OrientedManifold 2) :
    (TangleCategory.cylinder Y).X → (timedSurface Y).X :=
  Prod.map id bandToTime

lemma timeCoordinates_localDiffeoAt (z) :
    LocalDiffeoAt (TangleCategory.cylinder Y) (timedSurface Y) (timeCoordinates Y) z :=
  localDiffeoAt_id.prod (positive_bandToTime.regular _)

abbrev bandSliceAt (j : Band) : (TangleCategory.cylinder Y).X → (seamSpacetime Y).X :=
  sliceAt j ∘ timeCoordinates Y

lemma smoothAt_bandSlice {j z} :
    SmoothAt (TangleCategory.cylinder Y) (seamSpacetime Y) (bandSliceAt j) z :=
  smoothAt_sliceAt.comp (timeCoordinates_localDiffeoAt _).smoothAt

lemma bandSlice_productNearSeam (p : SurfacePoints h Y) (j : Band) :
    gaugePull (TangleCategory.cylinder Y) (bandSliceAt j) 1 (pause (verticalFrame p)) =
      verticalFrame p := by
  funext z
  exact (pullField_comp smoothAt_bandSlice smoothAt_fst _).trans
    (pullField_comp (smoothAt_fst.comp smoothAt_bandSlice) smoothAt_fst (boundaryOfBeads p).field)

lemma bandSlice_transverse {j} {P : Field (seamSpacetime Y)} (hP : transverse j P) {z}
    (hz : bandSliceAt j z ∈ TangleCategory.support P.frame) :
    Surjective ⇑(pullFrame (TangleCategory.cylinder Y) (bandSliceAt j) P.frame z) := by
  have e :=
    congrArg Fiber.frame (pullField_comp (timeCoordinates_localDiffeoAt z).smoothAt
        (smoothAt_sliceAt (j := j)) P)
  change Surjective ⇑((gaugePull (TangleCategory.cylinder Y) (sliceAt j ∘ timeCoordinates Y) 1 P
        z).frame)
  rw [← e]
  exact (hP (timeCoordinates Y z) hz).comp (timeCoordinates_localDiffeoAt z).bij.2

lemma before_productNearSeam (F : Movie K x y) (hx : ProductNearSeam σ p r x) :
    ∀ᶠ t in startFilter, ∀ z, |z.2.val| < r →
      bandSample σ F.val.field (z, t) = pause (verticalFrame p) (z, t) :=
  (Movie.endCondition F).initialSlice.mono fun _ h _ hz =>
    (sample_mono (h _)).trans (hx.band_still hz _)

lemma after_productNearSeam (F : Movie K x y) (hy : ProductNearSeam σ q r y) :
    ∀ᶠ t in endFilter, ∀ z, |z.2.val| < r →
      bandSample σ F.val.field (z, t) = pause (verticalFrame q) (z, t) :=
  (Movie.endCondition F).finalSlice.mono fun _ h _ hz =>
    (sample_mono (h _)).trans (hy.band_still hz _)

lemma exists_sliceAt_cylinderTangle (dry : AvoidsMarks σ r F) (hr : r ∈ Ico (0 : ℝ) 1)
    (hx : ProductNearSeam σ p r x) (hy : ProductNearSeam σ q r y)
    {j : Band} (hj : |j.val| < r) (tj : transverse j (bandSample σ F.val.field)) :
    ∃ a : SeamNormalization.CylinderTangle p q, a.field = gaugePull (TangleCategory.cylinder Y)
      (bandSliceAt j) 1 (bandSample σ F.val.field) := by
  refine ⟨realize (a := gaugePull (TangleCategory.cylinder Y) (bandSliceAt j) 1
        (bandSample σ F.val.field)) ?_ ?_ ?_, rfl⟩
  · intro z
    have hg := dry.regularity (z := (z.1, j)) hj (bandToTime z.2)
    exact CompatibleAt.pull (A := TangleCategory.cylinder Y) (f := bandSliceAt j) (x := z)
      (W := univ)
      hg smoothAt_bandSlice (.of_forall fun _ => trivial) .refl (bandSlice_transverse tj)
  · exact atInfinity_cylinder.mpr ((hx.tail F hr).mono fun _ h _ => pullField_blank (h j hj _))
  · obtain ⟨l, hl⟩ := eventually_startFilter.mp (before_productNearSeam F hx)
    obtain ⟨u, hu⟩ := eventually_endFilter.mp (after_productNearSeam F hy)
    refine ⟨min l (backward u), ?_⟩
    rintro ⟨y|y,t⟩ ht
    · have h : t.val < l.val := (lt_min_iff.mp ht).1
      have h' : bandToTime (ClosedBand.innerLeft t) < l := by
        change (t.val - 1 + 1)/2 < l.val
        linarith [t.property.1]
      exact (fromBoundary_inl ..).mpr
        ((gaugePull_mono (hl _ h' (y, j) hj)).trans (congrFun (bandSlice_productNearSeam p j) _))
    · have h : t.val < 1 - u.val := (lt_min_iff.mp ht).2
      have h' : u < bandToTime (ClosedBand.innerRight t) := by
        change u.val < (-(t.val - 1)+1)/2
        linarith [t.property.1]
      exact (fromBoundary_inr ..).mpr
        ((gaugePull_mono (hu _ h' (y, j) hj)).trans (congrFun (bandSlice_productNearSeam q j) _))

/-- Time as band coordinate. -/
abbrev timeProjection (z : (seamSpacetime Y).X) : (TangleCategory.cylinder Y).X :=
  (z.1.1, timeToBand z.2)

lemma smoothAt_timeProjection {z} :
    SmoothAt (seamSpacetime Y) (TangleCategory.cylinder Y) timeProjection z :=
  (smoothAt_fst.comp smoothAt_fst).pair ((show LocalDiffeoAt openUnitInterval openBand timeToBand
        z.2 from
    positive_timeToBand.regular _).smoothAt.comp smoothAt_snd)

lemma render_rise {e : Cylinder.Boundary h Y} (a : DecoratedTangle e.signature) {s : SmoothCutoff}
    (hs : Covers s a.flat) :
    render a (fun z => s z.2) = gaugePull (seamSpacetime Y) timeProjection 1 a.field := by
  rw [← stripFrame_sat a hs, stripFrame_eq a s.smooth, render_eq a s.flow_of_cutoff.smooth]
  exact funext fun _ => (pullField_comp smoothAt_timeProjection (foldLine_smoothAt s.smooth) _).symm

abbrev freeze (j : Band) (z : (seamSpacetime Y).X) : (seamSpacetime Y).X := ((z.1.1, j), z.2)

lemma render_sliceAt {a : SeamNormalization.CylinderTangle p q} {s : SmoothCutoff}
    (hs : Covers s a.flat)
    {P : Field (seamSpacetime Y)} {j} (ha : a.field = gaugePull (TangleCategory.cylinder Y)
        (bandSliceAt j) 1 P) :
    render a (fun z => s z.2) = gaugePull (seamSpacetime Y) (freeze j) 1 P := by
  rw [render_rise a hs, ha, ← show bandSliceAt j ∘ timeProjection = freeze (Y := Y) j from
    funext fun z => Prod.ext rfl (bandToTime_timeToBand z.2)]
  exact funext fun _ => pullField_comp smoothAt_timeProjection smoothAt_bandSlice _

end

end OAI.Geometry.Skein.SeamNormalization

/-! ## Completing a leg of slab surgery -/

namespace OAI.Geometry.Skein.SeamNormalization

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle Cylinder BallGerm CylinderMovie
open _root_.OAI.Geometry.Skein.CupCap hiding constantParam
open scoped ContDiff

variable {K : BallOperations} {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2}

variable {w : PhasedSite h} {σ : Seam w Y} {r : ℝ} {p q : SurfacePoints h Y}
variable {x y y' : DecoratedTangle (site w)} {F : Movie K x y}
variable {a : SeamNormalization.CylinderTangle p q} {b b' : ℝ × ℝ → ℝ}

lemma HasProfile.bandDeformation (hF : HasProfile σ r a b F.val.field) {c : ℝ} (hcr : c < r)
    (hc : c < 1)
    (f : ℝ → ℝ × ℝ → ℝ) (hs : ContDiff ℝ ∞ (uncurry f)) (hf : ∀ t, Flow (f t))
    (hout : ∀ t x, c < |x| → ∀ u, f t (x,u) = b (x,u)) :
    BandDeformation σ r F (fun t => render a (f t)) where
  regularity _ ht _ _ _ := render_regular a (smoothly_joint hs) (fun t _ => hf t) _ ht
  side := ⟨c, hcr, hc, by
    intro t _ z hz hx u
    rw [hF z hz u]
    apply render_germ
    exact ((continuous_fst.abs.continuousAt (x := (_, bandTime u))).eventually
        (lt_mem_nhds hx)).mono
      fun _ h => hout t _ h _⟩
  tail := by
    filter_upwards [render_small a] with y hy t _ x hx u
    rw [hF _ hx u, hy, hy]

lemma HasProfile.profileChange (hF : HasProfile σ r a b F.val.field) (dry : AvoidsMarks σ r F)
    {c : ℝ} (hcr : c < r) (hc : c < 1)
    (R : FlowHomotopy (Ioo (-1) 1) {x | c ≤ |x|} b b') :
    ∃ G : Movie K x y, ReplacesBand σ r F.val (render a b') G.val ∧ classOf F = classOf G := by
  have slip := hF.bandDeformation hcr hc (fun t => R.f (2*t-1))
    (R.smooth.comp (show ContDiff ℝ ∞ (fun x : ℝ × ℝ × ℝ => (2*x.1-1, x.2)) by fun_prop))
    (fun _ => R.flow _) (fun _ x h => R.fix _ x h.le)
  obtain ⟨c, hc, col⟩ := R.collar
  apply Exists.imp _ (slip.extends_to_motion dry ?_ ?_)
  · intro G hG
    norm_num [R.finish] at hG
    exact ⟨hG.1, classOf_respectsRelations.motion hG.2⟩
  · intro z hz t
    norm_num [R.start]
    exact (hF z hz t).symm
  · rintro _ (rfl|hd)
    · filter_upwards [tendsto_bandTime_start.eventually (gt_mem_nhds (neg_lt_neg hc))] with t ht s _
        z _
      rw [render_bottom a (R.flow _) (col _) ht, render_bottom a (R.flow _) (col _) ht,
        funext (R.west _), funext (R.west _)]
    · rw [mem_singleton_iff] at hd
      rw [hd]
      filter_upwards [tendsto_bandTime_finish.eventually (lt_mem_nhds hc)] with t ht s _ z _
      rw [render_top a (R.flow _) (col _) ht, render_top a (R.flow _) (col _) ht,
        funext (R.east _), funext (R.east _)]

lemma HasProfile.profileChange_both (hF : HasProfile σ r a b F.val.field) (dry : AvoidsMarks σ r F)
    {c : ℝ} (hcr : c < r) (hc : c < 1)
    {G : Movie K x y} (hG : ReplacesBand σ r F.val (render a b') G.val)
    (hh : ∃ u, Nonempty (FlowHomotopy (Ioo (-1) 1) {x | c ≤ |x|} b u) ∧
      Nonempty (FlowHomotopy (Ioo (-1) 1) {x | c ≤ |x|} b' u)) :
    classOf F = classOf G := by
  obtain ⟨u, ⟨R⟩, ⟨R'⟩⟩ := hh
  have d : AvoidsMarks σ r G := by
    intro z hz
    rw [GermDiagram.centers, hG.marks] at hz
    exact dry z hz
  obtain ⟨H, hH, f⟩ := hF.profileChange dry hcr hc R
  obtain ⟨J, hJ, g⟩ := HasProfile.profileChange hG.read d hcr hc R'
  have e : H = J := Subtype.ext (hH.unique
    ⟨hJ.marks.trans hG.marks, hJ.read, fun z hz t => (hJ.out z hz t).trans (hG.out z hz t)⟩)
  rw [f, g, e]

structure ProductMovie (σ : Seam w Y) (r : ℝ) (a : SeamNormalization.CylinderTangle p q)
    (s : SmoothCutoff)
    (F : Movie K x y) : Prop where
  avoidsMarks : AvoidsMarks σ r F
  hasProfile : HasProfile σ r a (fun z => s z.2) F.val.field

namespace ProductMovie
variable {s : SmoothCutoff} (hF : ProductMovie σ r a s F)
include hF

lemma start : ProductNearSeam σ p r x := by
  intro z hz
  rw [hF.hasProfile.start s.flow_of_cutoff z hz]
  exact stripFrame_low a s.flow_of_cutoff.initial.smooth (s.west le_rfl).le

lemma finish : ProductNearSeam σ q r y := by
  intro z hz
  rw [hF.hasProfile.finish s.flow_of_cutoff z hz]
  exact stripFrame_high a s.flow_of_cutoff.regular_at_one.smooth (s.east le_rfl).ge

lemma sweepOut {d : Depth} (hd : d.val < r) (hb : SweepLift s d b)
    {P : Movie K x y'} (hP : SeamMovie σ a d b P) :
    ∃ G : Movie K y' y, ReplacesBand σ r F.val (render a (d.sweepOut s)) G.val := by
  apply surgery hF.avoidsMarks
  · exact fun _ hz => hP.finish_out (fun h => hz (slab_mono σ hd.le h))
  · exact hF.hasProfile.bandDeformation hd d.lt_one (fun _ => d.sweepOut s)
      ((d.sweepOut_flow s).smooth.comp contDiff_snd) (fun _ => d.sweepOut_flow s)
      fun _ _ h => d.sweepOut_eq_of_far s (by linarith [d.pos])
  · filter_upwards [render_nearStart a (d.sweepOut_flow s)] with t ht z hz
    rw [ht z, funext (d.sweepOut_low s)]
    exact (pause_cancel.mpr (((hP.extend hb hF.start).finishLift hb z hz).symm)).trans
      (sample_pause (band_here' σ z).smoothAt y'.field).symm
  · filter_upwards [render_nearEnd a (d.sweepOut_flow s)] with t ht z hz
    rw [ht z, funext (d.sweepOut_high s), stripFrame_positive]
    exact (hF.finish.band_still hz t).symm

end ProductMovie

/-- Buffered movie through the slab. -/
structure StationaryAtSeam (σ : Seam w Y) (q : SurfacePoints h Y) (r : ℝ) (G : Movie K x y) :
    Prop where
  avoidsMarks : AvoidsMarks σ r G
  read (z) : |z.2.val| < r → ∀ t,
    bandSample σ G.val.field (z, t) = pause (verticalFrame q) (z, t)

lemma StationaryAtSeam.start (hF : StationaryAtSeam σ q r F) : ProductNearSeam σ q r x :=
  fun z hz => (Movie.endCondition F).sample_start (band_here' σ z).smoothAt
    (.of_forall (hF.read z hz))

lemma StationaryAtSeam.static (hF : StationaryAtSeam σ q r F) (z) (hz : z ∈ slab σ r) (t) :
    F.val.field (z, t) = still x (z, t) := by
  obtain ⟨z, hz, rfl⟩ := hz
  exact (sample_cancel (band_here' σ z)).mp
    ((hF.read z hz t).trans (hF.start.band_still hz t).symm)

lemma StationaryAtSeam.sweepOut {G : Movie K y' y} {s : SmoothCutoff} {d : Depth} (hd : d.val < r)
    (dry : AvoidsMarks σ r F)
    (hG : ReplacesBand σ r F.val (render a (d.sweepOut s)) G.val) :
    StationaryAtSeam σ q (d.val/3) G where
  avoidsMarks z hz := by
    rw [GermDiagram.centers, hG.marks] at hz
    exact (dry.mono (by linarith [d.pos])) z hz
  read z hz t :=
    (hG.read z (hz.trans (by linarith [d.pos])) t).trans
      (render_high a (d.sweepOut_flow s).smooth (d.sweepOut_center s hz.le _).ge)

end

end OAI.Geometry.Skein.SeamNormalization

namespace OAI.Geometry.Skein.SeamNormalization.SeamMovie

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle Cylinder BallGerm CylinderMovie
open _root_.OAI.Geometry.Skein.CupCap hiding constantParam
open scoped ContDiff

variable {K : BallOperations} {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2}

variable {w : PhasedSite h} {σ : Seam w Y} {p q : SurfacePoints h Y}
variable {x y y' : DecoratedTangle (site w)} {F : Movie K x y}
variable {a : SeamNormalization.CylinderTangle p q} {b b' : ℝ × ℝ → ℝ} {d : Depth}
  {s : SmoothCutoff}

variable (hF : SeamMovie σ a d b F)
include hF

lemma avoidsMarks (r : ℝ) : AvoidsMarks σ r F := by
  intro z hz
  rw [GermDiagram.centers, hF.marks, centers_nil] at hz
  exact hz.elim

lemma finish_unique (hb : SweepLift s d b)
    {G : Movie K x y'} (hG : SeamMovie σ a d b' G) (hb' : SweepLift s d b') :
    y = y' := by
  refine DecoratedTangle.ext (funext fun z => ?_)
  by_cases hz : z ∈ slab σ d.val
  · obtain ⟨z, hz, rfl⟩ := hz
    exact (gaugePull_cancel (band_here' σ z).bij.2).mp
      ((hF.finish hb z hz).trans (hG.finish hb' z hz).symm)
  exact (hF.finish_out hz).trans (hG.finish_out hz).symm

lemma eval_eq (hb : SweepLift s d b)
    {G : Movie K x y} (hG : SeamMovie σ a d b' G) (hb' : SweepLift s d b') :
    classOf F = classOf G := by
  obtain ⟨c, hc, h⟩ := exists_between (show 2*d.val/3 < d.val by linarith [d.pos])
  apply hF.hasProfile.profileChange_both (hF.avoidsMarks _) h (h.trans d.lt_one)
    ⟨hG.marks.trans hF.marks.symm, hG.hasProfile, fun z hz t => (hG.out z hz t).trans (hF.out z hz t).symm⟩
  exact profileChange_local hb.flow hb'.flow (fun x => (hb.low x).trans (hb'.low x).symm)
    (fun x => (hb.high x).trans (hb'.high x).symm) (by linarith [d.pos]) hc
    (fun _ hx t => (hb.out hx t).trans (hb'.out hx t).symm)

lemma exists_seamMovie_of_sweepLift (hb : SweepLift s d b) (hb' : SweepLift s d b') :
    ∃ G : Movie K x y, SeamMovie σ a d b' G := by
  have w : 2*d.val/3 < d.val := by linarith [d.pos]
  apply Exists.imp _ (surgery (hF.avoidsMarks d.val) (render a b') (x' := x) (fun _ _ => rfl)
    (hF.hasProfile.bandDeformation w (w.trans d.lt_one) (fun _ => b') (hb'.flow.smooth.comp contDiff_snd)
      (fun _ => hb'.flow) (fun _ _ h t => (hb'.out h.le t).trans (hb.out h.le t).symm))
    ?_ ?_)
  · exact fun _ hG => ⟨hG.marks.trans hF.marks, hG.read, fun z hz t => (hG.out z hz t).trans
        (hF.out z hz t)⟩
  · filter_upwards [render_nearStart a hb'.flow] with t ht z hz
    rw [ht z, funext hb'.low, stripFrame_negative]
    exact ((hF.start hb).band_still hz t).symm
  · filter_upwards [render_nearEnd a hb'.flow] with t ht z hz
    rw [ht z, funext hb'.high]
    exact (pause_cancel.mpr (hF.finish hb z hz).symm).trans
      (sample_pause (band_here' σ z).smoothAt y.field).symm

end

end OAI.Geometry.Skein.SeamNormalization.SeamMovie

namespace OAI.Geometry.Skein.SeamNormalization

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle Cylinder BallGerm CylinderMovie
open _root_.OAI.Geometry.Skein.CupCap hiding constantParam
open scoped ContDiff

variable {K : BallOperations} {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2}

variable {w : PhasedSite h} {σ : Seam w Y} {r : ℝ} {p q : SurfacePoints h Y}
variable {x y y' : DecoratedTangle (site w)} {F : Movie K x y} {G : Movie K y y'}
variable {a : SeamNormalization.CylinderTangle p q} {b b' : ℝ × ℝ → ℝ}
variable [HasMovieOperations]

lemma HasProfile.splice (hF : HasProfile σ r a b F.val.field) (hG : HasProfile σ r a b' G.val.field)
    (hf : Flow b) (hg : Flow b') (j : ∀ x, b (x, 1) = b' (x, -1)) :
    HasProfile σ r a (concat b b') (splice G F).val.field :=
  fun z hz => stack_splice_sample a hf hg j (band_here' σ z).smoothAt (hF z hz) (hG z hz)

lemma AvoidsMarks.splice (hf : AvoidsMarks σ r F) (hg : AvoidsMarks σ r G) :
    AvoidsMarks σ r (splice G F) := by
  unfold AvoidsMarks
  rw [GermDiagram.centers, (splice_spec G F).pins, centers_append, centers_map, centers_map]
  rintro _ (⟨z,hz,rfl⟩|⟨z,hz,rfl⟩)
  · exact hg z hz
  · exact hf z hz

omit [HasMovieOperations] in
lemma AvoidsMarks.empty (hf : F.val.labeledGerms = []) : AvoidsMarks σ r F := by
  unfold AvoidsMarks
  rw [GermDiagram.centers, hf, centers_nil]
  exact fun _ hz => hz.elim

lemma ProductNearSeam.constant_hasProfile (hx : ProductNearSeam σ p r x) :
    HasProfile σ r a (fun _ => -1) (idle K x).val.field :=
  fun _ hz _ => (hx.band_still hz _).trans (render_low a contDiff_const le_rfl).symm

namespace ProductMovie
variable {s : SmoothCutoff} {d : Depth} (hF : ProductMovie σ r a s F)
include hF

lemma splice_constant_hasProfile : HasProfile σ r a (delay s) (splice F (idle K x)).val.field := by
  have e : delay s = concat (fun _ => -1) (fun z => s z.2) := by
    funext ⟨x, t⟩
    by_cases h : t ≤ 0
    · rw [concat_low h]
      exact s.west (by dsimp; linarith)
    exact (ite_eq_right h).symm
  rw [e]
  exact hF.start.constant_hasProfile.splice hF.hasProfile Flow.low s.flow_of_cutoff
    (fun _ => (s.west le_rfl).symm)

theorem renew (hd : d.val < r) (hb : SweepLift s d b) {P : Movie K x y'}
    (hP : SeamMovie σ a d b P) {G : Movie K y' y}
    (hG : ReplacesBand σ r F.val (render a (d.sweepOut s)) G.val) :
    classOf (splice F (idle K x)) = classOf (splice G P) := by
  obtain ⟨u, riff, riff'⟩ := hb.recombine
  refine hF.splice_constant_hasProfile.profileChange_both
    ((AvoidsMarks.empty rfl).splice hF.avoidsMarks) hd d.lt_one ?_ ⟨u, riff', riff⟩
  have pins : (idle K x).val.labeledGerms = [] := rfl
  exact ⟨by rw [(splice_spec G P).pins,(splice_spec F _).pins,hP.marks,hG.marks,pins],
    (hP.extend hb hF.start).splice hG.read hb.flow (d.sweepOut_flow s) hb.attach,
    fun z hz =>
      have hz' : z ∉ slab σ d.val := fun h => hz (slab_mono σ hd.le h)
      ((splice_spec G P).closedAt z).compare ((splice_spec F _).closedAt z)
        (hG.out z hz) (hP.finish_out hz') (hP.out z hz')⟩

theorem split (hd : d.val < r) (hb : SweepLift s d b) {P : Movie K x y'}
    (hP : SeamMovie σ a d b P) :
    ∃ G : Movie K y' y, StationaryAtSeam σ q (d.val/3) G ∧
      classOf (splice F (idle K x)) = classOf (splice G P) :=
  let ⟨_, hG⟩ := hF.sweepOut hd hb hP
  ⟨_, .sweepOut hd hF.avoidsMarks hG, hF.renew hd hb hP hG⟩

end ProductMovie

end

end OAI.Geometry.Skein.SeamNormalization
