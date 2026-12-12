import OAI.Geometry.ExoticSphere.Annulus.MixedPlacement
import OAI.Geometry.ExoticSphere.Holonomy.Stacking
import OAI.Geometry.ExoticSphere.SlotActions.GeometricActions
import OAI.Geometry.ExoticSphere.SlotActions.LayeredPictures
import OAI.Geometry.ExoticSphere.VertexCharge.TorusClasses

/-!
Evaluation assigns graded classes to layered slot pictures before localization.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace SlotActions.SlideInvariance

open Decomposition Skein.EnhancedSewing Skein.FramedCurve Skein.PhasedTangle Annulus.MixedDiagrams
open Charge.Collar Skein.TorusSlopes Manifold.TorusGluing
open OAI.Algebra.BigradedComplex

abbrev tor := AnnularWords.models.torus

abbrev torusPiece := tor.cylinder

abbrev emptyTorusColor (h : PhaseMode) := Skein.TangleOperad.Color.empty h torusPiece

abbrev chargeOfTorusLabel := VertexCharge.torusBandChargeClass.symm

variable {F : Skein.TangleOperad} {h : PhaseMode}

lemma free : NoTwoTorsion thickenedTorus.X := by
  intro u hu
  apply VertexCharge.torusBandChargeClass.injective
  rw [map_zero]
  have h := congrArg VertexCharge.torusBandChargeClass hu
  rw [map_zero, map_add] at h
  have a := congrArg Prod.fst h
  have b := congrArg Prod.snd h
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero] at *
  exact Prod.ext (by simpa using show (VertexCharge.torusBandChargeClass u).1 = 0 by omega)
    (by simpa using show (VertexCharge.torusBandChargeClass u).2 = 0 by omega)

def chargeLabels (g : MixedEvaluation F) (h : PhaseMode) : ChargeLabels (F.nil h torusPiece) where
  assigned b ps k x := ∃ s : OrderedSlopes, ps = s.slopes ∧
    x ∈ g.normalizedValues (emptyTorusColor h) (chargeOfTorusLabel b) s.link k
  valid := by
    rintro _ _ _ _ ⟨s, rfl, _⟩; exact s.valid
  shift := by
    rintro _ _ _ _ _ _ ⟨s, rfl, hx⟩ e; exact ⟨_, rfl, g.normalizedValues_shift hx e⟩

variable (g : MixedEvaluation F) {b : TorusLabel} {k : ℤ}

lemma preservesMark_iff {x} (s : OrderedSlopes) :
    (chargeLabels g h).assigned b s.slopes k x ↔
      x ∈ g.normalizedValues (emptyTorusColor h) (chargeOfTorusLabel b) s.link k := by
  refine ⟨?_, fun hx => ⟨_, rfl, hx⟩⟩
  rintro ⟨t, e, hx⟩
  rwa [g.move _ _ (OrderedSlopes.slide_all e)]

lemma hasLabel_iff {x} (s : OrderedSlopes) :
    (chargeLabels g h).HasLabel b s.slopes x ↔
      x ∈ g.val (emptyTorusColor h) (chargeOfTorusLabel b) s.link :=
  exists_congr (fun _ => preservesMark_iff _ _)

lemma preservesMark_zero_iff {x} (s : OrderedSlopes) :
    (chargeLabels g h).assigned 0 s.slopes k x ↔ x ∈ g.normalizedValues (emptyTorusColor h) 0 s.link k := by
  rw [preservesMark_iff, map_zero]

lemma neutralLabel_iff {x} (s : OrderedSlopes) :
    (chargeLabels g h).NeutralLabel s.slopes x ↔ x ∈ g.normalizedValues (emptyTorusColor h) 0 s.link 0 :=
  preservesMark_zero_iff ..

lemma uniq : (chargeLabels g .bare).Uniq := by
  rintro _ _ _ _ _ _ ⟨s, rfl, hx⟩ hy
  obtain ⟨d, u, e⟩ := g.normalizedValues_bare free hx ((preservesMark_iff _ _).mp hy)
  exact ⟨_, fun h => u (by rw [h, map_zero]), e⟩

lemma vac : (chargeLabels g h).NeutralLabel [] (F.objectOfBasedTangle emptyTangle) := by
  have e :
      F.objectOfBasedTangle emptyTangle ∈ g.normalizedValues (emptyTorusColor h) 0 (Ribbon.empty _) 0 := by
    have t :=
      g.normalizedValues_actual (emptyTorusColor h) (decoratedTangle emptyTangle) rfl
        Ribbon.compatibleFrame_empty
    change F.objectOfBasedTangle emptyTangle ∈ g.normalizedValues _
      (cohomologyClass (Inner torusPiece) 0) _ (-g.writhe _ (ColoredLink.empty _)) at t
    rwa [cohomologyClass_zero, g.writhe_empty, neg_zero] at t
  exact ⟨OrderedSlopes.nil, rfl, by rw [map_zero, OrderedSlopes.link_nil]; exact e⟩

lemma doubleCharge (b : TorusLabel) : ∃ x, (chargeLabels g .bare).HasLabel (b+b) [] x := by
  change ∃ x, (chargeLabels g .bare).HasLabel (b+b) OrderedSlopes.nil.slopes x
  simp only [hasLabel_iff, OrderedSlopes.link_nil, map_add]
  apply g.val_ne.mpr
  refine ⟨g.live_bare (i := (emptyTorusColor .bare).background) rfl _, ?_⟩
  rw [←zero_add (chargeOfTorusLabel b + chargeOfTorusLabel b)]
  exact Ribbon.accept_empty.even _

lemma parity {h' b' ps x y}
    (u : (chargeLabels g h).HasLabel b ps x) (v : (chargeLabels g h').HasLabel b' ps y) :
    ∃ r, b = b' + (r + r) := by
  obtain ⟨s, rfl⟩ := u.valid.orderedSlopes
  obtain ⟨w, tw, fw⟩ := g.orient _ s.link
  obtain ⟨a, p⟩ := g.parity _ (g.val_accept ((hasLabel_iff _ _).mp u)) tw fw.1
  obtain ⟨a', q⟩ := g.parity _ (g.val_accept ((hasLabel_iff _ _).mp v)) tw fw.1
  refine ⟨chargeOfTorusLabel.symm (a - a'), chargeOfTorusLabel.injective ?_⟩
  rw [map_add, map_add, chargeOfTorusLabel.apply_symm_apply, p, q]; abel

lemma lit_zero {ps x} (u : (chargeLabels g .lifted).HasLabel b ps x) : b = 0 := by
  obtain ⟨s, rfl⟩ := u.valid.orderedSlopes
  apply chargeOfTorusLabel.injective
  rw [map_zero]
  exact g.unique_live (g.val_live ((hasLabel_iff _ _).mp u))
    (nil_realizedClosedWeight .lifted torusPiece)

lemma erase {ps x} (u : (chargeLabels g .lifted).assigned b ps k x) :
    (chargeLabels g .bare).assigned b ps k ((F.forgetPhase (emptyTorusColor .lifted)).obj x) := by
  obtain ⟨s, rfl, hx⟩ := u
  exact ⟨_, rfl, g.normalizedValues_erase hx⟩

lemma lift {ps x} (u : (chargeLabels g .bare).assigned 0 ps k x) :
    ∃ y, (chargeLabels g .lifted).assigned 0 ps k y := by
  obtain ⟨s, rfl⟩ := ((chargeLabels g .bare).valid u).orderedSlopes
  obtain ⟨m, f, w, _, _, d, p, _⟩ := g.normalizedValues_spec.mp ((preservesMark_zero_iff _ _).mp u)
  obtain ⟨z, hz⟩ := (g.coloredValues_ne (m := m) (i := emptyTorusColor .lifted)).mpr
    (by rw [w]; exact nil_realizedClosedWeight .lifted torusPiece)
  have e := (F.shift (emptyTorusColor .lifted)).iso (AnnularWords.writheShift d) z
  exact ⟨_, (preservesMark_zero_iff _ _).mpr (g.normalizedValues_spec.mpr ⟨m, f, w, z, hz, d, p,
          ⟨e⟩⟩)⟩

section Stack
open Manifold.Gluing Skein.TangleCategory

variable (r : CylinderOps)

abbrev pair (r : CylinderOps) (h) := AnnularWords.stackingOperation r tor h

lemma pair_perfectHull : (pair r h).Supported :=
  binary_forget _ (Holonomy.pair_vacuum ..)

private lemma level_wt {p : Band → Band} (c : Continuous p) (m : StrictMono p)
    (f : Manifold.Collars.OrientedEmbedding thickenedTorus thickenedTorus) (e : f.f = Prod.map id p)
      (z) :
    pushCharge f z = z := by
  apply VertexCharge.torusBandChargeClass.injective
  have k : f.f = Prod.map (1 : TorusMatrix).act p := by
    rw [e]
    funext a; exact Prod.ext (TorusMatrix.one_act _).symm rfl
  have q := VertexCharge.torusBandChargeClass_turn 1 (VertexCharge.orientedBandEmbedding_pos c m) z
  rw [Topology.HermitianLine.Hc.push_congr (hf' := f.embedding) k.symm] at q
  exact q.trans (move_one _)

private lemma txL_mono : StrictMono leftHalf := by
  intro x y e
  change x.val < y.val at e
  change (x.val-1)/2 < (y.val-1)/2; linarith

private lemma txR_mono : StrictMono rightHalf := by
  intro x y e
  change x.val < y.val at e
  change (x.val+1)/2 < (y.val+1)/2; linarith

def lower :=
  TorusReparametrization.level leftHalf txL_mono Holonomy.leftCompression_positive.regular

def upper := TorusReparametrization.level rightHalf txR_mono Holonomy.txR_pos.regular

lemma wt_left (z) : pushCharge (pair r h).leftEmbedding z = z :=
  level_wt (continuous_iff_continuousAt.mpr (fun x => (SlideInvariance.lower.reg x).continuous))
    txL_mono _ (r.stack_maps ..).1 z

lemma wt_right (z) : pushCharge (pair r h).rightEmbedding z = z :=
  level_wt (continuous_iff_continuousAt.mpr (fun x => (SlideInvariance.upper.reg x).continuous))
    txR_mono _ (r.stack_maps ..).2 z

lemma pair_le (s t : OrderedSlopes) :
    (SlideInvariance.lower.orderedSlopes s).Before (SlideInvariance.upper.orderedSlopes t) := by
  intro a ha b hb
  obtain ⟨a, _, rfl⟩ := SlideInvariance.lower.mem_orderedSlopes.mp ha
  obtain ⟨b, _, rfl⟩ := SlideInvariance.upper.mem_orderedSlopes.mp hb
  change (a.height.val-1)/2 < (b.height.val+1)/2
  linarith [a.height.prop.right, b.height.prop.left]

def overlay (s t : OrderedSlopes) :=
  (SlideInvariance.lower.orderedSlopes s).join (SlideInvariance.upper.orderedSlopes t) (pair_le s t)

lemma slopes (s t : OrderedSlopes) :
    (overlay s t).slopes = s.slopes ++ t.slopes := by
  rw [overlay, OrderedSlopes.slopes_join, SlideInvariance.lower, SlideInvariance.upper,
      TorusReparametrization.level_slopes, TorusReparametrization.level_slopes]

lemma overlay_diagram (h) (s t : OrderedSlopes) :
    (overlay s t).link =
      (s.link.place (pair r h).leftEmbedding).union (t.link.place (pair r h).rightEmbedding)
        ((pair r h).disjoint_placedLinks ..) := by
  rw [overlay, OrderedSlopes.link_join]
  congr 1
  · exact (SlideInvariance.lower.orderedSlopes_place
        ((r.stack_maps ..).1.trans TorusReparametrization.level_fn.symm) _).symm
  · exact (SlideInvariance.upper.orderedSlopes_place
        ((r.stack_maps ..).2.trans TorusReparametrization.level_fn.symm) _).symm

lemma hasLabel_pair {b' ps ps' x y}
    (u : (chargeLabels g h).HasLabel b ps x) (v : (chargeLabels g h).HasLabel b' ps' y) :
    (chargeLabels g h).HasLabel (b+b') (ps ++ ps') (F.insertTwo (pair r h) x y) := by
  obtain ⟨s, rfl⟩ := u.valid.orderedSlopes
  obtain ⟨t, rfl⟩ := v.valid.orderedSlopes
  rw [← slopes, hasLabel_iff, overlay_diagram r h, map_add]
  have k :=
    g.val_two (pair r h) (pair_perfectHull r) ((hasLabel_iff _ _).mp u) ((hasLabel_iff _ _).mp v)

  rwa [wt_left, wt_right] at k

lemma neutralLabel_pair {ps ps' k' x y}
    (u : (chargeLabels g h).assigned 0 ps k x) (v : (chargeLabels g h).assigned 0 ps' k' y) :
    (chargeLabels g h).assigned 0 (ps ++ ps') (k+k') (F.insertTwo (pair r h) x y) := by
  obtain ⟨s, rfl⟩ := ((chargeLabels g h).valid u).orderedSlopes
  obtain ⟨t, rfl⟩ := ((chargeLabels g h).valid v).orderedSlopes
  rw [← slopes, preservesMark_zero_iff, overlay_diagram r h]
  exact g.normalizedValues_two (pair r h) (pair_perfectHull r)
    ((preservesMark_zero_iff _ _).mp u) ((preservesMark_zero_iff _ _).mp v)

end Stack

lemma turn_slopes (t : TorusMatrix) (s : OrderedSlopes) :
    ((TorusReparametrization.byTurn t).orderedSlopes s).slopes = ChargeLabels.swung t s.slopes := by
  unfold ChargeLabels.swung
  rcases det_or t with g|g
  · rw [ite_eq_left g]
    exact TorusReparametrization.turn_slopes g s
  · rw [ite_eq_right (by omega)]
    refine (TorusReparametrization.byTurn t).slopes_down ?_ s
    intro x y e
    change (signedHeight t y).val < (signedHeight t x).val
    simpa only [signedHeight_val, g, Int.cast_neg, Int.cast_one, neg_one_mul, neg_lt_neg_iff]

section Ops
variable {r : HeightSplitting} {P : SeamDecomposition r} (m : PlacementData AnnularWords.models P)

lemma turn_eq (t : TorusMatrix) : m.turn t = turn t := by
  apply Manifold.Collars.OrientedEmbedding.ext_fun
  funext ⟨z, w⟩
  rw [turn_apply]
  exact Prod.ext (m.chart t z w).1 (Subtype.ext (m.chart t z w).2)

lemma wt_turn (t : TorusMatrix) (b) :
    pushCharge (m.turn t) (chargeOfTorusLabel b) = chargeOfTorusLabel (transform t b) := by
  apply VertexCharge.torusBandChargeClass.injective
  refine (VertexCharge.torusBandChargeClass_form t (hf := (m.turn t).embedding) (m.chart t)
      (chargeOfTorusLabel b)).trans ?_
  rw [VertexCharge.torusBandChargeClass.apply_symm_apply,
    VertexCharge.torusBandChargeClass.apply_symm_apply]
  rfl

variable (R : PhasedCategories)

abbrev translationLoop (h) (t : TorusMatrix) :=
  R.emptyBoundaryOps.one h torusPiece torusPiece (m.turn t)

lemma preservesMark_translationLoop (t : TorusMatrix) {ps x}
    (u : (chargeLabels g h).assigned b ps k x) :
    (chargeLabels g h).assigned (transform t b) (ChargeLabels.swung t ps) k
      (F.insertOne (translationLoop m R h t) x) := by
  obtain ⟨s, rfl⟩ := ((chargeLabels g h).valid u).orderedSlopes
  obtain ⟨e, d⟩ := R.emptyBoundaryOps.unary_supported h torusPiece torusPiece (m.turn t)
  rw [← turn_slopes]
  by_cases hb : b = 0
  · subst b
    rw [move_zero, preservesMark_zero_iff]
    have p := g.normalizedValues_uno (translationLoop m R h t) d ((preservesMark_zero_iff _ _).mp u)
    rwa [e, turn_eq, TorusReparametrization.turn_orderedSlopes] at p

  · have nb : chargeOfTorusLabel (transform t b) ≠ 0 := by
      intro z
      exact hb (move_injective t (chargeOfTorusLabel.injective (by rw [z, move_zero, map_zero])))
    rw [preservesMark_iff, g.normalizedValues_const nb]
    have p :=
      g.val_uno (translationLoop m R h t) d (g.normalizedValues_val ((preservesMark_iff _ _).mp u))
    rwa [e, wt_turn, turn_eq, TorusReparametrization.turn_orderedSlopes] at p

variable (a : CylinderOps)

lemma compatible :
    (chargeLabels g h).Compatible (F.objectOfBasedTangle emptyTangle) (F.insertTwo (pair a h))
      (fun t => F.insertOne (translationLoop m R h t)) where
  eye := vac g
  turn t := preservesMark_translationLoop g m R t
  stack := hasLabel_pair g a
  neutralLabel := neutralLabel_pair g a

end Ops

section Hat
variable {H : CategoryTheory.BigradedDG.Morita.PerfectHulls} {R : PhasedCategories}
  {F : Skein.TangleOperad.PerfectAction H R} (g : MixedEvaluation F.action)

abbrev raw (h) : ChargeLabels (AnnularWords.SurfaceCategory R h tor) :=
  (chargeLabels g h).pulled (H.hull (R.emptyBoundaryCategory h torusPiece)).inclusionFunctor

lemma rawUniq : (raw g .bare).Uniq :=
  (uniq g).pulled (H.hull _).fullyFaithful

variable {r : HeightSplitting} {P : SeamDecomposition r} (m : PlacementData AnnularWords.models P)
  (a : CylinderOps)

lemma compatibleRaw (f : F.action.OperadLaws) :
    (raw g h).CompatibleSlotOperations (m.slotOperations R a h) :=
  (compatible (h := h) g m R a).pulled (T := AnnularWords.SurfaceCategory R h tor)
    (H.hull (R.emptyBoundaryCategory h torusPiece)).inclusionFunctor (.refl ..)
    (fun x y => (f.insertTwo_objectOfBasedTangle (pair a h) x y).symm)
    (fun t x => (f.insertOne_objectOfBasedTangle (translationLoop m R h t) x).symm)

lemma shiftedIso_generatedBy (f : F.action.OperadLaws) (w : WordTree)
    (x : Bool → AnnularWords.SurfaceCategory R .bare tor)
    (ax : ∀ b, (raw g .bare).HasLabel (WordTree.axis b) [WordTree.axis b] (x b))
    (y : AnnularWords.SurfaceCategory R .bare tor)
    (hy : (raw g .bare).HasLabel w.wt w.slopes y) :
    ∃ d, Nonempty ((AnnularWords.SurfaceCategory R .bare tor).ShiftedIso
      (w.generatedBy (m.slotOperations R a .bare) x) y (AnnularWords.writheShift d)) :=
  (rawUniq g).change ((compatibleRaw g m a f).generatedBy ax w) hy

end Hat

lemma flip_stack (s : OrderedSlopes) {ps : List TorusLabel}
    (r : List.Forall₂ EqualUpToSign s.slopes ps) :
    ∃ t : OrderedSlopes, t.slopes = ps ∧ t.link = s.link ∧
      (∀ b ∈ t.framedSlopes, ∃ a ∈ s.framedSlopes, b.height = a.height) := by
  induction s using OrderedSlopes.induction generalizing ps with
  | base =>
    cases r
    exact ⟨OrderedSlopes.nil, rfl, rfl, fun b m => ⟨_, m, rfl⟩⟩
  | step a s rise ih =>
    rw [OrderedSlopes.slopes_join] at r
    change List.Forall₂ EqualUpToSign (a.slope :: s.slopes) _ at r
    cases ps with
    | nil => cases r
    | cons q qs =>
      cases r with
      | cons p rel =>
        obtain ⟨t, e, i, h⟩ := ih rel
        obtain ⟨b, hq, hb, j⟩ :
            ∃ b : FramedSlope, b.slope = q ∧ b.height = a.height ∧ b.link = a.link := by
          rcases p with p|p
          · exact ⟨a, p, rfl, rfl⟩
          · exact ⟨a.rev, show -a.slope = q by rw [p, neg_neg], rfl, a.link_rev⟩
        have rise' : (OrderedSlopes.one b).Before t := by
          intro x hx y hy
          obtain rfl : x = b := List.mem_singleton.mp hx
          obtain ⟨z, m, u⟩ := h y hy
          rw [hb, u]; exact rise a (by simp [OrderedSlopes.one]) z m

        refine ⟨(OrderedSlopes.one b).join t rise', ?_, ?_, ?_⟩
        · rw [OrderedSlopes.slopes_join, e, ←hq]; rfl
        · rw [OrderedSlopes.link_join, OrderedSlopes.link_join]
          congr 1
          · rw [OrderedSlopes.link_one, OrderedSlopes.link_one, j]
        · intro x m
          change ∃ _ ∈ a :: s.framedSlopes, _
          rcases List.mem_cons.mp m with m|m
          · exact ⟨a, List.mem_cons_self .., m ▸ hb⟩
          obtain ⟨y, my, e⟩ := h x m
          exact ⟨_, List.mem_cons_of_mem _ my, e⟩

lemma flip {x ps qs} (r : List.Forall₂ EqualUpToSign ps qs)
    (u : (chargeLabels g h).assigned b ps k x) :
    (chargeLabels g h).assigned b qs k x := by
  obtain ⟨s, rfl, hx⟩ := u
  obtain ⟨t, rfl, e, _⟩ := flip_stack s r
  exact ⟨_, rfl, by rw [e]; exact hx⟩

end SlotActions.SlideInvariance

end

end OAI.Geometry.ExoticSphere
