import OAI.Geometry.Skein.BoundaryAction.Generation
import OAI.Geometry.Skein.BoundaryShift
import OAI.Geometry.Skein.CylinderAction
import OAI.Geometry.Skein.CylinderMovie.Composition
import OAI.Geometry.Skein.PrismEvaluation.LocalReplacement

/-!
A short cylinder insertion agrees with splicing after positive retiming, up to the graded
permutation sign.
-/

/-! ## Short insertion in a cylinder is splice, up to block sign -/

namespace OAI.Geometry.Skein.PrismEvaluation

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open TangleCategory EnhancedSewing FramedFamily PhasedTangle
open BallGerm CylinderMovie Skein SeparatingCut
variable {K : BallOperations} {h : PhaseMode}
variable {M : Manifold.Collars.CollaredPiece 2} {p : Background h M} {x y z : DecoratedTangle p}

attribute [local instance] startFilter_neBot endFilter_neBot

variable {a : Picture K M} {b c : Movie K x y}
variable {f g u v : OpenUnit → OpenUnit}

lemma classOf_reparametrization (d : EndReparametrization f b) (s : ℂ)
    (pen : gaugePull (CylinderMovie.Ambient M) (PrismEvaluation.timeMap M f) 1 b.val.field =
        c.val.field)
    (pins : ViaZ b.val.labeledGerms (c.val.labeledGerms.map (LabeledGerm.map _
            (PrismEvaluation.timeMap M f))) s) :
    classOf c = s • classOf b := by
  let t := reparametrize b d
  have r : SignedPermutation t.val s c.val := by
    have h := d.toAdmissibleReparametrization.spec
    refine ⟨pen, h.via d.toAdmissibleReparametrization.supported b.admissible ?_⟩
    rwa [← h.labeledGerms, d.pins]
  rw [classOf_respectsRelations.toIsotopyAndSwapInvariant.signedPermutation r.symm,
    classOf_respectsRelations.motion (a := b) (b := t) d.motion]

lemma via_overlay {x' y' : DecoratedTangle p} {r : Movie K x' y'}
    (o : Overlay (PrismEvaluation.timeMap M g) (still z) a r.val c.val)
    (hg : ∀ t, LocalDiffeoAt openUnitInterval openUnitInterval g t)
    (d : EndReparametrization f b) (gu : f ∘ g = u)
    (pen : gaugePull (CylinderMovie.Ambient M) (PrismEvaluation.timeMap M u) 1 b.val.field =
        a.field)
    (pen' : gaugePull (CylinderMovie.Ambient M) (PrismEvaluation.timeMap M v) 1 b.val.field =
        r.val.field)
    (off : ∀ t, f =ᶠ[𝓝 t] v ∨
      (Rest r.val t z ∧ (t ∉ range g → Rest b.val (f t) z)))
    (s : ℂ)
    (pins : ViaZ b.val.labeledGerms
      (a.labeledGerms.map (LabeledGerm.map _ (PrismEvaluation.timeMap M u)) ++
       r.val.labeledGerms.map (LabeledGerm.map _ (PrismEvaluation.timeMap M v))) s) :
    classOf c = s • classOf b := by
  subst u
  have germ {t} (h : f =ᶠ[𝓝 t] v) q :
      PrismEvaluation.timeMap M f =ᶠ[𝓝 (q, t)] PrismEvaluation.timeMap M v :=
    ((show Tendsto Prod.snd (𝓝 (q, t)) (𝓝 t) from
      continuous_snd.continuousAt).eventually h).mono (fun _ e => Prod.ext rfl e)
  refine classOf_reparametrization d s (funext ?_) ?_
  · rintro ⟨q, t⟩
    by_cases h : t ∈ range g
    · obtain ⟨t, rfl⟩ := h
      apply (gaugePull_cancel (g := 1) (timeLocalDiffeoAt M hg (q, t)).bij.2).mp
      rw [o.after, gaugePull_comp_one (timeLocalDiffeoAt M hg _).smoothAt
          (d.toAdmissibleReparametrization.supported.smooth _)]
      exact congrFun pen _
    rw [o.out (show (q, t) ∉ range (PrismEvaluation.timeMap M g) from
      fun ⟨w, e⟩ => h ⟨_, congrArg Prod.snd e⟩)]

    rcases off t with e|⟨hr,hb⟩
    · rw [← pen']
      exact gaugePull_germ b.val.field (germ e q) rfl
    · exact (pullTime_still (d.smooth t) ((hb h).still q)).trans (hr.still q).symm
  · have eq : r.val.labeledGerms.map (LabeledGerm.map _ (PrismEvaluation.timeMap M f)) =
        r.val.labeledGerms.map (LabeledGerm.map _ (PrismEvaluation.timeMap M v)) := by
      refine List.map_congr_left fun i hi => (r.admissible.fits i hi).map_congr ?_
      rcases off i.center.2 with e | ⟨hr,-⟩
      · exact germ e _
      · exact (hr.regular.no_tip ⟨i, hi, rfl⟩ rfl).elim
    rw [o.marks, List.map_append, eq, List.map_map, ← LabeledGerm.map_comp]
    exact pins

lemma endReparametrization_of_increasingDiffeo (F : Manifold.Collars.IncreasingDiffeo) (h₀ : F 0 = 0) (h₁ : F 1 = 1)
    (b : Movie K x y) :
    EndReparametrization (F.pos h₀ h₁) b := by
  have h := F.positive_pos h₀ h₁
  have tail (t) (ht : F t = t) : Tendsto (F.pos h₀ h₁)
      (comap Subtype.val (𝓝 t)) (comap Subtype.val (𝓝 t)) := by
    have l := F.continuous.tendsto t
    rw [ht] at l
    exact tendsto_comap_iff.mpr (l.comp tendsto_comap)
  exact ⟨⟨fun t => LocalDiffeoAt.smoothAt (h.regular t), fun _ _ h => F.mono h,
    fun _ => .inl (h.pointwise _)⟩,
    (tail 0 h₀).eventually (initialSlice_often b), (tail 1 h₁).eventually (finalSlice_often b)⟩

lemma weight_marks (a : Movie K x y) (f : OpenUnit → OpenUnit) :
    weight LabeledGerm.gradeZ (a.val.labeledGerms.map (LabeledGerm.map _
          (PrismEvaluation.timeMap M f))) = (CylinderMovie.degree a).1 := by
  simp [weight, CylinderMovie.degree, CylinderMovie.boundaryShift, GermDiagram.degree]
  induction a.val.labeledGerms with
  | nil => rfl
  | cons x l ih => simp [ih]; rfl

open BoundaryAction

lemma range_early (d : OpenUnit) : range (earlyTime d) = Iio d :=
  (invol_flip.surjective.range_comp _).trans (CollarContraction.range_pull d)

lemma late_mem (d t : OpenUnit) :
    t ∈ range (lateTime d) ↔ flipTime d < t := by
  have e : t ∈ range (lateTime d) ↔ flipTime t ∈ range (CollarContraction.pull d) :=
    exists_congr fun _ => invol_flip.eq_iff
  rw [e, CollarContraction.range_pull]
  exact (show 1-t.val < d.val ↔ _ from sub_lt_comm)

variable [HasMovieOperations]

lemma early_eval (a : Movie K x y) (b : Movie K y z) {d e}
    (he : InitialSlice b e) (de : d < e) (c : Movie K x z)
    (o : Overlay (PrismEvaluation.timeMap M (earlyTime d)) (still y) a.val b.val c.val) :
    classOf c = CategoryTheory.BigradedDG.koszulSign (CylinderMovie.degree b)
      (CylinderMovie.degree a) • classOf (splice b a) := by
  have dp := d.property.1
  let L := Manifold.Collars.IncreasingDiffeo.affine (1/(2*d.val)) 0 (by positivity)
  let U := Manifold.Collars.IncreasingDiffeo.affine (1/2) (1/2) (by norm_num)
  have seam : L d.val = 1/2 := by
    dsimp [L, Manifold.Collars.IncreasingDiffeo.affine]; field_simp; ring
  obtain ⟨F, hl, hu⟩ := L.splice' U (show d.val < e.val from de) (by
    rw [seam]; dsimp [U, Manifold.Collars.IncreasingDiffeo.affine]; linarith [e.property.1])
  have h₀ : F 0 = 0 := by rw [hl 0 dp.le]; simp [L,Manifold.Collars.IncreasingDiffeo.affine]
  have h₁ : F 1 = 1 := by rw [hu 1 e.property.2.le]; norm_num [U,Manifold.Collars.IncreasingDiffeo.affine]

  let f := F.pos h₀ h₁
  have low : f ∘ earlyTime d = lower := by
    funext t
    apply Subtype.ext
    change F (earlyTime d t).val = t.val / 2
    have i := (range_early d).le (mem_range_self t)
    rw [hl _ (show earlyTime d t < d from i).le, early_val]
    dsimp [L, Manifold.Collars.IncreasingDiffeo.affine]
    field_simp; ring
  have high t (ht : e ≤ t) : f t = upper t := by
    apply Subtype.ext
    change F t.val = (1+t.val)/2
    rw [hu _ ht]
    dsimp [U, Manifold.Collars.IncreasingDiffeo.affine]; ring
  have mid : f d = midTime := Subtype.ext ((hl _ le_rfl).trans seam)
  have dr := endReparametrization_of_increasingDiffeo F h₀ h₁ (splice b a)
  have sp := splice_spec b a
  refine via_overlay o (early_localDiffeoAt d) dr low sp.lower (v := upper) sp.upper ?_ _ ?_
  · intro t
    rcases lt_or_ge e t with lt|le
    · exact .inl ((lt_mem_nhds lt).mono (fun _ h => high _ h.le))
    · refine .inr ⟨he.rest le, fun h => ?_⟩
      rw [range_early] at h
      obtain ⟨l, ha⟩ := (finalSlice_often a).exists
      exact sp.middle ha he (f t)
        ⟨(half_before l).le.trans (mid ▸ dr.mono (le_of_not_gt h)),
          (high e le_rfl ▸ dr.mono le)⟩
  · have k := SignedPerm.block LabeledGerm.gradeZ
      (b.val.labeledGerms.map (LabeledGerm.map _ (PrismEvaluation.timeMap M upper)))
      (a.val.labeledGerms.map (LabeledGerm.map _ (PrismEvaluation.timeMap M lower)))
    rw [weight_marks, weight_marks] at k
    rw [sp.pins]
    exact k

lemma late_eval (a : Movie K y z) (b : Movie K x y) {d e}
    (he : FinalSlice b e) (de : e < flipTime d) (c : Movie K x z)
    (o : Overlay (PrismEvaluation.timeMap M (lateTime d)) (still y) a.val b.val c.val) :
    classOf c = classOf (splice a b) := by
  have dp := d.property.1
  let L := Manifold.Collars.IncreasingDiffeo.affine (1/2) 0 (by norm_num)
  let U := Manifold.Collars.IncreasingDiffeo.affine (1/(2*d.val)) (1-1/(2*d.val)) (by positivity)
  have seam : U (flipTime d).val = 1/2 := by
    dsimp [U, Manifold.Collars.IncreasingDiffeo.affine, flipTime]; field_simp; ring
  obtain ⟨F, hl, hu⟩ := L.splice' U (show e.val < (flipTime d).val from de) (by
    rw [seam]; dsimp [L, Manifold.Collars.IncreasingDiffeo.affine]; linarith [e.property.2])
  have h₀ : F 0 = 0 := by rw [hl 0 e.property.1.le]; simp [L,Manifold.Collars.IncreasingDiffeo.affine]
  have h₁ : F 1 = 1 := by
    rw [hu 1 (flipTime d).property.2.le]
    dsimp [U, Manifold.Collars.IncreasingDiffeo.affine]; ring
  let f := F.pos h₀ h₁
  have high : f ∘ lateTime d = upper := by
    funext t
    apply Subtype.ext
    change F (lateTime d t).val = (1+t.val)/2
    have i := (late_mem d _).mp (mem_range_self t)
    rw [hu _ i.le, late_val]
    dsimp [U, Manifold.Collars.IncreasingDiffeo.affine]
    field_simp; ring
  have low t (ht : t ≤ e) : f t = lower t := by
    apply Subtype.ext
    change F t.val = t.val/2
    rw [hl _ ht]
    dsimp [L, Manifold.Collars.IncreasingDiffeo.affine]; ring
  have mid : f (flipTime d) = midTime := Subtype.ext ((hu _ le_rfl).trans seam)
  have dr := endReparametrization_of_increasingDiffeo F h₀ h₁ (splice a b)
  have sp := splice_spec a b
  rw [← one_smul ℂ (classOf (splice a b))]
  refine via_overlay o (late_localDiffeoAt d) dr high sp.upper (v := lower) sp.lower ?_ _ ?_
  · intro t
    rcases lt_or_ge t e with lt|le
    · exact .inl ((gt_mem_nhds lt).mono (fun _ h => low _ h.le))
    · refine .inr ⟨he.rest le, fun h => ?_⟩
      rw [late_mem] at h
      obtain ⟨l, ha⟩ := (initialSlice_often a).exists
      exact sp.middle he ha (f t)
        ⟨(low e le_rfl ▸ dr.mono le),
          le_trans (mid ▸ dr.mono (le_of_not_gt h)) (half_after l).le⟩
  · rw [sp.pins]; exact .refl _

theorem shortInsertion (K) : ShortInsertion K where
  early a b := by
    obtain ⟨e, he⟩ := (initialSlice_often b).exists
    exact eventually_startFilter.mpr ⟨e, fun _ hd => early_eval a b he hd⟩
  late a b := by
    obtain ⟨e, he⟩ := (finalSlice_often b).exists
    exact eventually_startFilter.mpr ⟨flipTime e, fun d hd =>
      late_eval a b he (lt_sub_comm.mp (show d.val < 1-e.val from hd))⟩

end

end OAI.Geometry.Skein.PrismEvaluation

/-! Use a patch on the cylinder pulled from wall coordinates. -/

namespace OAI.Geometry.Skein.PrismEvaluation

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle BallGerm CylinderMovie
  BoundaryAction
open _root_.OAI.Geometry.Skein.CupCap hiding field
open Cylinder

open scoped ContDiff

variable {K : BallOperations} {h : PhaseMode} {W : Manifold.Collars.CompactPiece 3}
  {M : Manifold.Collars.CompactPiece 2}
variable {s : Equator W M} (v : PrismParametrization s)

abbrev surface (M : Manifold.Collars.CompactPiece 2) := M.toCollaredPiece.cell.frame

abbrev boundarySeam (s : Equator W M) (h : PhaseMode) : Seam (boundarySite h W) (surface M) :=
  s.capSpan.seam h

def cylinderChart : M.bd.X × XY → M.toCollaredPiece.inside.X × OpenUnit :=
  v.interiorDiffeo.symm ∘ onWall s

lemma view_remove (z) :
    v.interiorDiffeo (cylinderChart v z) = onWall s z :=
  v.interiorDiffeo.apply_symm_apply _

lemma view_localDiffeoAt {z} (hz : z.2 ∈ square 1) :
    LocalDiffeoAt (M.bd.prod Flat) (Ambient M.toCollaredPiece) (cylinderChart v) z :=
  (localDiffeoAt_diffeo v.interiorDiffeo.symm _).comp (localDiffeoAt_wall hz)

lemma view_chart {r : ℝ} (hr : r ≤ 1) :
    Chart (surface M) (CylinderMovie.cylinder M.toCollaredPiece) r (cylinderChart v) where
  domain := square_open.preimage continuous_snd
  inj := fun _ hx _ hy e => wall_inj (square_mono hr hx) (square_mono hr hy)
    (v.interiorDiffeo.symm.injective e)
  localDiffeoAt _ hz := view_localDiffeoAt v (square_mono hr hz)

namespace SmoothProbe

variable {e : PointedManifold}

abbrev toCylinderChart (z : SmoothProbe e (M.bd.prod Flat)) (hz : z.imagePoint.2 ∈ square 1) :=
  z.via (view_localDiffeoAt v hz).smoothAt

end SmoothProbe

variable {p q : SurfacePoints h (surface M)} {a : SeamNormalization.CylinderTangle p q}
variable {t : SmoothCutoff} {d : SeamNormalization.Depth}

abbrev SideTangle (p : SurfacePoints h (surface M)) :=
  SeamNormalization.SideTangle (Y := surface M) M.toCollaredPiece.cell p

variable {x x' : SideTangle p} {y y' : SideTangle q}
variable {H : Movie K x x'} {G : Movie K y y'}
variable {u : ℝ}

lemma cylinder_high (z : M.bd.X × XY) :
    M.toCollaredPiece.interiorDepth (onCylinder M z).1 = (toOpenTime z.2.1).val :=
  M.toCollaredPiece.interiorDepth_innerCollar ..

lemma SmoothProbe.cylinder_insertedProfile {e : PointedManifold} (hu : u ≤ 1)
    (buf : SeamNormalization.FixedNearBoundary u H) (step : SeamNormalization.ShiftedMovie a t d H
        G)
    (z : SmoothProbe e (extendedDomain (surface M))) (hz : z.imagePoint.2 ∈ inside u) :
    (z.cylinder M (inside_mono hu hz)).pullbackAt G.val.field =
      z.pullbackAt (pullFlow a.flat (d.hillProfile t ∘ Prod.fst)) := by
  have hi := inside_mono hu hz
  let U := z.fst.pair (z.snd.horizontal.via (localDiffeoAt_p' hi.1).smoothAt)
  let V := U.pair (z.snd.vertical.via (localDiffeoAt_p' hi.2).smoothAt)
  have lt : U.imagePoint.2.val < u := (pos_val hi.1).trans_lt hz.1.2
  have eq :
      (z.cylinder M hi).pullbackAt G.val.field = U.pullbackAt
        (SeamNormalization.insertedProfile a t d) :=
    V.across ((strip_here M.toCollaredPiece _).prod localDiffeoAt_id).smoothAt smoothAt_fst (step.extend buf lt _)
  have sm := (d.hillProfile_span t).smooth
  have g (z) : SmoothAt (M.bd.prod openUnitInterval) (infiniteCylinder (surface M))
      (fun z => (z.1, d.hillProfile t z.2.val)) z :=
    smoothAt_prodMap_id ((smooth_line sm).comp (show LocalDiffeoAt openUnitInterval straightR _ _ from Manifold.Orientation.positive_pos_val.regular _).smoothAt)
  rw [eq, SeamNormalization.insertedProfile_eq, draw_framePhase _ _ (sm.comp contDiff_fst)]
  refine (U.pullbackAt_comp (g _) _).trans ?_
  apply germ
  filter_upwards [z.snd.tendsto_base.eventually (inside_open.mem_nhds hi)]
    with y hy using Prod.ext rfl (congrArg (d.hillProfile t) (pos_val hy.1))

variable {v} {F : CornerChart} {r : ℝ}

lemma view_cornerChart (hF : FactorsCorner v F) (y) {z} (hz : z ∈ inside F.d) :
    cylinderChart v (y, F.f z) = onCylinder M (y, z) :=
  v.interiorDiffeo.injective ((view_remove v _).trans (hF.factor y hz).symm)

private lemma view_insertedProfile (hu : u ≤ F.d) (buf : SeamNormalization.FixedNearBoundary u H)
    (hF : FactorsCorner v F) (k : F.Field r d.val)
    (step : SeamNormalization.ShiftedMovie a t d H G)
    (y) {p} (hp : p ∈ inside u) :
    gaugePull (extendedDomain (surface M)) (B := Ambient M.toCollaredPiece)
      (cylinderChart v) 1 G.val.field (y, F.f p) =
      pullFlow a.flat (F.lift (d.hillProfile t)) (y, F.f p) := by
  have hi := inside_mono hu hp
  have hu1 := hu.trans F.small.le
  let z := SmoothProbe.self (extendedDomain (surface M)) (y, p)
  let z' : SmoothProbe _ (extendedDomain (surface M)) := z.cornerChart hi
  have hj := hF.maps hi
  refine z'.recover (localDiffeoAt_id.prod (F.localDiffeoAt hi)) ?_
  calc
    _ = (z'.toCylinderChart v hj).pullbackAt G.val.field := z'.pullbackAt_comp _ _
    _ = (z.cylinder M (inside_mono hu1 hp)).pullbackAt G.val.field := by
      apply SmoothProbe.germ
      filter_upwards [z.snd.tendsto_base.eventually (inside_open.mem_nhds hi)]
        with y hy using view_cornerChart hF _ hy
    _ = z.pullbackAt (pullFlow a.flat (d.hillProfile t ∘ Prod.fst)) := z.cylinder_insertedProfile hu1 buf step hp

    _ = _ := by
      rw [z.draw_framePhase a ((d.hillProfile_span t).smooth.comp contDiff_fst),
        z'.draw_framePhase a (CornerChart.lift_regularProfile (peakProfile_hillProfile t d) k).smooth]
      apply SmoothProbe.germ
      filter_upwards [z.snd.tendsto_base.eventually (inside_open.mem_nhds hi)]
        with y hy using Prod.ext rfl (F.lift_inner (b := d.hillProfile t) hy).symm

private lemma view_covers (hF : FactorsCorner v F) (k : F.Field r d.val)
    {z : M.toCollaredPiece.inside.X × OpenUnit} (hz : M.toCollaredPiece.interiorDepth z.1 < d.val) :
    z ∈ cylinderChart v '' rectangle (surface M) r := by
  obtain ⟨z, t⟩ := z
  obtain ⟨y, e, rfl⟩ := M.toCollaredPiece.interiorDepth_low (hz.trans d.lt_one)
  let p : XY := (e.val, t.val)
  have hp : p ∈ inside d.val :=
    ⟨⟨e.2.1, (M.toCollaredPiece.interiorDepth_innerCollar ..).symm.trans_lt hz⟩, t.2⟩
  have hhalf := (half_lt_self k.pos).le
  refine ⟨(y, F.f p), square_mono hhalf (k.fits hp), ?_⟩
  rw [view_cornerChart hF y (inside_mono (k.le.trans (hhalf.trans k.lt.le)) hp)]
  have pe : toOpenTime p.1 = e := Subtype.ext (pos_val e.2)
  have pt : toOpenTime p.2 = t := Subtype.ext (pos_val t.2)
  rw [onCylinder]
  dsimp only
  rw [pe, pt]

  rfl

lemma insertedProfile_replaceProfile (hu : u ≤ F.d) (buf : SeamNormalization.FixedNearBoundary u H)
    (hF : FactorsCorner v F) (k : F.Field r d.val)
    (cov : square r ⊆ F.f '' inside u)
    (step : SeamNormalization.ShiftedMovie a t d H G) :
    ReplaceProfile (Y := surface M) (W := CylinderMovie.cylinder M.toCollaredPiece) r
      (cylinderChart v) a (F.lift (d.hillProfile t)) H.val G.val where
  marks := step.marks
  reads := by
    rintro ⟨y, p⟩ hp
    obtain ⟨p, hp', rfl⟩ := cov hp
    exact view_insertedProfile hu buf hF k step y hp'
  eq_off_image := fun _ hz => step.out _ _ (le_of_not_gt fun h => hz (view_covers hF k h))
  disjoint_marks := by
    rw [Set.disjoint_right]
    rintro _ ⟨⟨y, p⟩, hp, rfl⟩
    obtain ⟨p, hp', rfl⟩ := cov hp
    have hi := inside_mono hu hp'
    rw [view_cornerChart hF y hi]
    rintro ⟨i, hi', e⟩
    have ge : u ≤ M.toCollaredPiece.interiorDepth i.center.1 := buf.avoidsMarks i hi'
    rw [← e, cylinder_high] at ge
    change u ≤ (toOpenTime p.1).val at ge
    rw [pos_val (inside_mono F.small.le hi).1] at ge
    exact hp'.1.2.not_ge ge

lemma insertedProfile_idle [IsEmpty M.bd.X] (step : SeamNormalization.ShiftedMovie a t d H G) :
    G.val = H.val := by
  refine GermDiagram.ext ?_ step.marks
  funext ⟨z, t⟩
  refine step.out z t (le_of_not_gt (fun h => ?_))
  obtain ⟨y, _⟩ := M.toCollaredPiece.interiorDepth_low (h.trans d.lt_one)
  exact isEmptyElim (α := M.bd.X) y

variable {n : EnhancedSewing.PhasedTangle (boundarySite h W)} {w : Sheet K n}

lemma blend (through : Placed v.interiorDiffeo 1 [] [] H.val w.val)
    (collar : ∃ r : OpenUnit, SeamNormalization.ProductNearSeam (boundarySeam s h) p r.val
        (decoratedTangle n)) :
    ∃ e > (0 : ℝ), ∀ {d : SeamNormalization.Depth} {k : OpenUnit}, d.val < e → k.val < e →
      ∀ {q : SurfacePoints h (surface M)} {a : SeamNormalization.CylinderTangle p q}
        {t : SmoothCutoff} {b : XY → ℝ}
        {n' : EnhancedSewing.PhasedTangle (boundarySite h W)} {F : Movie K (decoratedTangle n)
            (decoratedTangle n')}
        {w' : Sheet K n'} {y y' : SideTangle q} {G G' : Movie K y y'},
        SeamNormalization.SweepLift t d b → SeamNormalization.SeamMovie (boundarySeam s h) a d b F →
        Inserted k F w w' →
        Placed v.interiorDiffeo 1 [] [] G'.val w'.val →
        SeamNormalization.ShiftedMovie a t d H G →
        classOf G' = classOf G := by
  obtain ⟨r₁, h₁⟩ := collar
  obtain ⟨r₂, h₂⟩ := (collaredThrough w).exists
  let r₀ := min r₁ r₂
  obtain ⟨u, hu, buf⟩ := SeamNormalization.fixedNearBoundary_some H
  have choice : ∃ (r : OpenUnit), r ≤ r₀ ∧ ∃ e ∈ Ioc 0 r.val,
      IsEmpty (surface M).X ∨ ∃ F, FactorsCorner v F ∧ F.Field r.val e ∧
        ∃ l, l ≤ u ∧ l ≤ F.d ∧ square r.val ⊆ F.f '' inside l := by

    rcases isEmpty_or_nonempty (surface M).X with h|⟨⟨y⟩⟩
    · exact ⟨r₀, le_rfl, _, ⟨r₀.2.1, le_rfl⟩, Or.inl h⟩
    obtain ⟨F, hF⟩ := factorsCorner v y
    obtain ⟨l, l0, h⟩ := exists_between (lt_min (lt_min hu r₀.2.1) F.pos)
    rw [lt_min_iff, lt_min_iff] at h
    obtain ⟨r, hr, e, he, k, cov⟩ := F.exists_field ⟨l0, h.2⟩
    have rr := hr.2.trans h.1.2
    exact ⟨⟨r, hr.1, rr.trans r₀.2.2⟩, rr.le, e, ⟨he.1, he.2.le⟩,
      Or.inr ⟨F, hF, k, l, h.1.1.le, h.2.le, cov⟩⟩
  obtain ⟨r, hr, e, he, choice⟩ := choice
  have hw := h₂.mono (hr.trans (min_le_right ..))
  have hx : SeamNormalization.ProductNearSeam (boundarySeam s h) p r.val (decoratedTangle n) :=
    h₁.mono (show r ≤ r₁ from hr.trans (min_le_left ..))
  refine ⟨e, he.1, ?_⟩
  intro d k hd hk q a t b n' T w' y y' G G' hb hT i through' step
  have kd := hk.trans_le he.2
  have chart := view_chart v r.2.2.le

  have wall := wall_replaceProfile hw hx hb (hd.le.trans he.2) hT kd.le i
  have pene := wall.pull (fun z => (localDiffeoAtIso v z).smoothAt) v.interiorDiffeo.injective chart
    (fun z _ => view_remove v z) through through'
  rcases choice with h|⟨F,hF,fd,l,lu,lf,cov⟩
  · have : IsEmpty M.bd.X := h
    exact congrArg classOf (Subtype.ext (pene.eq_of_empty_source.trans
          (insertedProfile_idle step).symm))
  have fd := fd.shrink hd.le
  have gate := insertedProfile_replaceProfile lf (buf.mono lu) hF fd cov step
  exact classOf_respectsRelations.motion (pene.profileDeformation gate
      (rescaleTime_compactDeformation hb fd ⟨k.2.1, kd⟩)
    chart (Movie.admissible G'))

end

end OAI.Geometry.Skein.PrismEvaluation

namespace OAI.Geometry.Skein.PrismEvaluation

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle BallGerm CylinderMovie
  BoundaryAction
open _root_.OAI.Geometry.Skein.CupCap hiding field

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {K : BallOperations} {h : PhaseMode} {M : Manifold.Collars.CompactPiece 2}
  {W : Manifold.Collars.CompactPiece 3} {r : PhasedCategories}
variable {s : Equator W M} {v : PrismParametrization s} {c : Gluing}
variable {R : FilmEvaluation K r}

variable [HasMovieOperations]
variable {P : GradedEvaluation R} {D : DoubleModule r c s h} (O : SheetCorrespondence K v c h)

lemma plates (rigid : c.PreservesSeam) (active : CylinderAction P D) :
    RespectsPlateMoves P M.toCollaredPiece.cell.side M.toCollaredPiece.cell.side
      (sheetEvaluation P D O) := by
  intro p q a t covers x y w
  let B := (O p x y).toMovie w
  have hx :
      ∃ r : OpenUnit, SeamNormalization.ProductNearSeam (boundarySeam s h) p r.val
        (decoratedTangle (c.join s p x y)) :=
    let ⟨r, h⟩ := rigid.collar s p x y
    ⟨r, fun z => h z.1 z.2⟩
  obtain ⟨e, he, exchange⟩ := blend ((O p x y).correspondence w) hx
  obtain ⟨r₀, hr, buf⟩ := SeamNormalization.fixedNearBoundary_some B

  filter_upwards [active p q a t covers (reorientTangle x) y, SeamNormalization.nearZero_lt he,
      SeamNormalization.nearZero_lt hr]
    with d act₀ de dr
  obtain ⟨b, u, F, lift, squeeze, pic, law⟩ := act₀
  refine ⟨b, lift, ?_⟩
  intro x' y' F' hF'
  obtain ⟨eq, eqF⟩ := hF'.unique pic
  obtain ⟨rfl, rfl⟩ := c.join_inj s q ((basedTangleEquiv _).injective eq)
  cases Subtype.ext eqF

  let x₂ := (u.obj (reorientTangle x)).minus
  let y₂ := u.obj y
  have step : SeamNormalization.ShiftedMovie a t d B (mapWire u B) :=
    squeeze.advance_finish dr buf (pic.east lift)
  apply SheetEvaluation.preservesInsertion_of_nearBoundary
  have tend : Tendsto Subtype.val startFilter (𝓝 (0 : ℝ)) := tendsto_comap
  filter_upwards [tend.eventually (eventually_lt_nhds he)] with k ke v' ins
  have j := congrArg (P.linear (reorientTangle x₂) y₂)
    (exchange de ke lift pic ins ((O q x₂ y₂).correspondence v') step)
  have value : P.evaluate ((O q x₂ y₂).toMovie v') = (r.one u).mapCohomology (P.evaluate B) := by
    exact (P.linear_classOf _).symm.trans (j.trans ((P.linear_classOf (mapWire u B)).trans
          (P.placeUnary u B)))
  simp only [sheetEvaluation]
  change D.doubleMap x₂ y₂ (P.evaluate ((O q x₂ y₂).toMovie v')) =
    P.evaluate F ▷ D.doubleMap (reorientTangle x).minus y (P.evaluate B)
  exact (congrArg (D.doubleMap x₂ y₂) value).trans (law (P.evaluate B)).symm

variable [BallRealization]
include O

lemma exists_evaluation (g : GenerationLaws K c)
    (clk : ShortInsertion K) (active : CylinderAction P D) :
    Nonempty (EnhancedSewing.PrismEvaluation R v D) := by
  obtain ⟨T, hT, t, ht⟩ := g.evaluation (wings P D O clk) (plates O g.rigid active)
  exact ⟨evaluation P D O T t ht hT (fun x => (sheetPresentation K x).to_generator)⟩

end

end OAI.Geometry.Skein.PrismEvaluation

namespace OAI.Geometry.Skein.PrismEvaluation

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open TangleCategory EnhancedSewing FramedFamily PhasedTangle
open BallGerm CylinderMovie BoundaryAction Skein
variable {K : BallOperations} {h : PhaseMode} {M : Manifold.Collars.CompactPiece 2}
  {W : Manifold.Collars.CompactPiece 3}
variable {s : Equator W M} (v : PrismParametrization s) {c : Gluing}
variable {p : PhasedPoints h M.bd}
variable (x : EnhancedSewing.PhasedTangle (endAt M.toCollaredPiece.cell.neg p))
  (y : EnhancedSewing.PhasedTangle (endAt M.toCollaredPiece.cell p))

def cylinderEmbedding :
    Manifold.Collars.OrientedEmbedding (CylinderMovie.cylinder M.toCollaredPiece)
      W.toCollaredPiece.inside :=
  ⟨v.interiorDiffeo, iso_positive v, v.interiorDiffeo.injective⟩

lemma boundaryEquiv_cylinderEmbedding (g : c.PreservesSeam) :
    BoundaryEquiv (CylinderMovie.strip (decoratedTangle (reorientTangle x)) (decoratedTangle y))
      (scope (W := W) (c.join s p x y))
      (cylinderEmbedding v) 1 where
  onto := v.interiorDiffeo.surjective
  gaugeCompatible := GaugeOn.refl
  ends _ := ends_iff_cylinderEnds v g

private lemma honest_reverse {U T : Manifold.Collars.OrientedManifold 4} {A : BoundaryCondition h U}
    {D : BoundaryCondition h T}
    {e g} (m : BoundaryEquiv A D e g) :
    BallGerm.RespectsRelations (fun w : BallGerm.Generator K D => classOf
        (m.generator.symm w)) := by
  have eq (w : BallGerm.Generator K D) :
      m.skeinModule (classOf (m.generator.symm w)) = classOf w := by
    rw [m.skeinModule_classOf, Equiv.apply_symm_apply]
  exact {
    motion h := m.skeinModule.injective (by rw [eq, eq, classOf_respectsRelations.motion h])
    swap h := m.skeinModule.injective (by rw [eq, map_smul, eq, classOf_respectsRelations.swap h])
    edit h := m.skeinModule.injective (by
      rw [eq, map_add, map_smul, map_smul, eq, eq, classOf_respectsRelations.edit h])
  }

def constructCorrespondence (g : c.PreservesSeam) : SheetCorrespondence K v c h := by
  intro p x y
  let m := boundaryEquiv_cylinderEmbedding v x y g
  exact {
    toMovie := m.generator.symm
    correspondence := by
      intro w
      obtain ⟨a, rfl⟩ := m.generator.surjective w
      rw [Equiv.symm_apply_apply]; exact m.matched _
    honest := honest_reverse m
    degree := by
      intro w
      obtain ⟨a, rfl⟩ := m.generator.surjective w
      rw [Equiv.symm_apply_apply, m.degree_generator, CylinderMovie.degree,
          degreeShift_eq_boundaryShift y]
      ext <;> simp
  }

variable [HasMovieOperations] [BallRealization]
variable {r : PhasedCategories} {R : FilmEvaluation K r}

def prismLaw (P : GradedEvaluation R) (u : Sewing r) (gen : GenerationLaws K u.gluing)
    (active : ∀ {W : Manifold.Collars.CompactPiece 3} {M : Manifold.Collars.CompactPiece 2}
        (s : Equator W M) (h : PhaseMode),
      CylinderAction P (u.doubleModule s h)) :
    PrismLaw R u :=
  fun {_ _ s} v h => Classical.choice
    (exists_evaluation (constructCorrespondence v gen.rigid) gen (shortInsertion K) (active s h))

end

end OAI.Geometry.Skein.PrismEvaluation
