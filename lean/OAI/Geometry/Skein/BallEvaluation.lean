import OAI.Geometry.ExoticSphere.SurfaceDegree
import OAI.Geometry.Skein.BallEvaluation.Presentation
import OAI.Geometry.Skein.FillingRelations
import OAI.Geometry.Skein.FramedFamily.CompactIsotopies

/-!
Evaluation respects the filling relations. Radial insertion of a single label gives its inverse.
-/

namespace OAI.Geometry.Skein.BallEvaluation

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Skein Set Filter Function _root_.Topology _root_.Manifold TangleCategory
open scoped ContDiff
open DiskReading FramedFamily

variable {K : BallOperations} {L : FramedLink}

lemma back_move (s : Surface) (f : Manifold.SmoothPartialEquiv AmbientSpace AmbientSpace
      AmbientSpace AmbientSpace) {x : AmbientSpace} (hx : x ∈ f.source) :
    pullFrame Ambient (B := Ambient) f (s.pushforward f).frame x = s.frame x :=
  ContinuousLinearMap.ext (s.pushforward_frame_apply f hx)

def motion (r : CompactIsotopy Ambient) : Isotopy (M := AmbientSpace) (r.f 1) :=
  ⟨r.f, Diffeomorph.ext (congrFun r.start), rfl, r.smooth, r.smooth_rev⟩

def TransportsLabel (r : CompactIsotopy Ambient) (p q : Slot K) : Prop :=
  label q = label p ∧
    ∀ x ∈ closedDisk 4, (r.f 1) ∘ p.port.chart =ᶠ[𝓝 x] q.port.chart

lemma ambientMotion (S : EvaluationLaws K) (r : CompactIsotopy Ambient)
    (h : ∀ x ∉ disk 4, ∀ᶠ y in 𝓝 x, ∀ t, r.f t y = y)
    {f g : DiskReading.Filling K L} (hs : f.sheet.frame = pullFrame Ambient (B := Ambient)
        (r.f 1) g.sheet.frame)
    (ht : List.Forall₂ (TransportsLabel r) f.holes g.holes) :
    f.evaluation = g.evaluation := by
  apply S.isotopy
  exact {
    e := r.f 1
    positive := SeparatingCut.positive_step ℬ (motion r) 1
    move := motion r
    fixed_off_disk := h
    slots := List.forall₂_map_left_iff.mpr
      (ht.imp (fun _ _ m => same_labelledPort.mpr ⟨m.1, m.2⟩))
    transportsSheet := by
      apply FramedSubmanifold.ext_frame
      funext y
      obtain ⟨x, rfl⟩ := (r.f 1).surjective y
      exact (r.localDiffeoAt 1 x).cancel.mp
        ((back_move _ (r.f 1).toPartialDiffeomorph trivial).trans (congrFun hs x)) }

lemma eval_represents (S : EvaluationLaws K) {s : DiskReading.Filling K L} {b : ballFillings K L}
    (h : BallEvaluation.Represents s b.val) :
    (presentation b).evaluation = s.evaluation := by
  symm
  refine ambientMotion S (.refl _) (fun _ _ => Eventually.of_forall fun _ _ => rfl) ?_ ?_
  · change _ = pullFrame Ambient id (extendByCone L b.val.w)
    rw [pullFrame_id, h.tail]
  · exact h.holes.imp (fun _ _ m => same_labelledPort.mp m)

def extendIsotopy (r : CompactIsotopy OpenBall) : CompactIsotopy Ambient :=
  r.embed inc_here Subtype.val_injective

lemma extendIsotopy_inside (r : CompactIsotopy OpenBall) (t x) :
    (extendIsotopy r).f t (inc x) = inc (r.f t x) :=
  r.embed_inside _ _ t x

lemma extendIsotopy_off (r : CompactIsotopy OpenBall) (x : AmbientSpace) (hx : x ∉ disk 4) :
    ∀ᶠ y in 𝓝 x, ∀ t, (extendIsotopy r).f t y = y :=
  r.embed_off inc_here _ (by rintro ⟨x, rfl⟩; exact hx x.prop)

lemma extendIsotopy_tail (r : CompactIsotopy OpenBall) {w u : Frame OpenBall}
    (e : w = pullFrame OpenBall (r.f 1) u) :
    extendByCone L w = pullFrame Ambient ((extendIsotopy r).f 1) (extendByCone L u) := by
  funext x
  by_cases hx : x ∈ disk 4
  · apply (inc_here ⟨x, hx⟩).cancel.mp
    rw [back_tail, e,
      (inc_here _).smoothAt.pullFrame_comp ((extendIsotopy r).localDiffeoAt _ _).smoothAt,
      show ((extendIsotopy r).f 1) ∘ inc = inc ∘ (r.f 1) from funext (extendIsotopy_inside r 1),
      ← (r.localDiffeoAt _ _).smoothAt.pullFrame_comp (inc_here _).smoothAt, back_tail]
  · have h : ((extendIsotopy r).f 1 : Ambient.X → Ambient.X) =ᶠ[𝓝 x] id :=
      (extendIsotopy_off r x hx).mono fun _ h => h 1
    rw [pullFrame_germ _ h, pullFrame_id]
    rw [extendByCone, dite_eq_right hx, extendByCone, dite_eq_right hx]

variable {a b c : ballFillings K L}

lemma eval_move (S : EvaluationLaws K) (h : a.val.Isotopic b.val) :
    (presentation a).evaluation = (presentation b).evaluation := by
  obtain ⟨f, s, u, v, w, t⟩ := h
  let r : CompactIsotopy OpenBall := ⟨f, s, u, v⟩
  refine ambientMotion S (extendIsotopy r) (extendIsotopy_off r) (extendIsotopy_tail r w) ?_
  rw [presentation_holes, presentation_holes, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact t.imp fun _ _ m => ⟨m.1.symm, fun x hx =>
    (m.2 x hx).mono fun _ e => (extendIsotopy_inside r _ _).trans (congrArg inc e)⟩

lemma tail_eqOn (L : FramedLink) {w u : Frame OpenBall} {S : Set AmbientSpace}
    (h : EqOn w u (inc ⁻¹' S)) : EqOn (extendByCone L w) (extendByCone L u) S := by
  intro x hx
  unfold extendByCone
  split
  · exact h hx
  · rfl

lemma eval_reparam (S : EvaluationLaws K)
    (e : List.Forall₂ LabelledBall.Reparametrizes a.val.list b.val.list)
    (h : EqOn a.val.w b.val.w a.val.exterior) :
    (presentation a).evaluation = (presentation b).evaluation := by
  apply S.reparam
  constructor
  · rw [presentation_holes, presentation_holes, List.forall₂_map_left_iff,
        List.forall₂_map_right_iff]
    exact e.imp fun _ _ => reparam_toLabelledPort
  · exact tail_eqOn _ (fun x hx => h ((openings_labelledPorts _ _).mp hx))

lemma eval_insert (S : EvaluationLaws K) (hp : a.val.Insert b.val) :
    (presentation a).evaluation = (presentation b).evaluation := by
  obtain ⟨l, r, m, i, N, D, ha, hb, ht, hout, hin⟩ := hp
  refine S.substitute ⟨N, toOperation D, asPort i, l.map toLabelledPort, r.map toLabelledPort, ?_,
      ?_, ?_, ?_⟩
  · rw [presentation_holes, ha, List.map_append, List.map_cons]
    rfl
  · rw [presentation_holes, hb, List.append_assoc, List.map_append, List.map_append]
    have refl (l : List (Slot K)) : List.Forall₂ Slot.Same l l :=
      List.forall₂_iff_get.mpr ⟨rfl, fun _ _ _ => Slot.Same.refl _⟩
    refine List.rel_append (refl _) (List.rel_append ?_ (refl _))
    rw [IndexedFilling.children, List.ofFn_eq_map, List.forall₂_map_left_iff,
        List.forall₂_map_right_iff]
    exact ht.imp fun _ _ m => same_labelledPort.mpr ⟨m.1, fun x hx =>
      (m.2 x hx).mono fun _ => congrArg inc⟩
  · rw [asPort_inside]
    exact tail_eqOn _ (fun x hx => hout (fun he => hx ⟨x, he, rfl⟩))
  · rintro _ ⟨x, hx, rfl⟩
    rw [presentation_frame]
    have e := Metric.ball_subset_closedBall hx
    apply (portChart (asPort i) ((asPort i).disk_subset_source e)).cancel.mp
    refine (back_move _ _ ((asPort i).disk_subset_source e)).trans ?_
    refine (hin hx).symm.trans ?_
    have E :=
      (chartHere i (i.covers e)).smoothAt.pullFrame_comp (inc_here _).smoothAt
        (extendByCone L b.val.w)
    rw [back_tail] at E
    exact E

lemma eq_sheet (e : a.val.w = b.val.w) : (presentation a).sheet = (presentation b).sheet :=
  FramedSubmanifold.ext_frame _ _ (congrArg (extendByCone L) e)

lemma eval_permute (S : EvaluationLaws K) {l r i j}
    (ha : a.val.list = l ++ (i :: j :: r))
    (hb : b.val.list = l ++ (j :: i :: r))
    (hw : a.val.w = b.val.w) :
    (presentation a).evaluation = ((-1 : ℂ) ^ (i.lbl.g.1 * j.lbl.g.1)) •
      (presentation b).evaluation := by
  apply S.exchange _ (eq_sheet hw)
  simp only [presentation_holes, ha, hb, List.map_append, List.map_cons]
  exact SeparatingCut.SignedPerm.swap ..

lemma eval_linearity (S : EvaluationLaws K) {l r h N g} {x y : K.Label N g} {α β : ℂ}
    (ha : a.val.list = relist l r h (α • x + β • y))
    (hb : b.val.list = relist l r h x)
    (hc : c.val.list = relist l r h y)
    (e : a.val.w = b.val.w) (d : a.val.w = c.val.w) :
    (presentation a).evaluation = α • (presentation b).evaluation +
      β • (presentation c).evaluation := by
  refine S.linear ⟨l.map toLabelledPort, r.map toLabelledPort, asPort h, N, g, x, y, ?_, ?_, ?_,
      eq_sheet e, eq_sheet d⟩
  all_goals simp only [presentation_holes, ha, hb, hc, relist, List.map_append, List.map_cons]; rfl

end

end OAI.Geometry.Skein.BallEvaluation

/-! Thin outer-shell factorization. -/

namespace OAI.Geometry.Skein.BallEvaluation

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Skein Set Filter Function _root_.Topology _root_.Manifold TangleCategory
open scoped ContDiff
open DiskReading FramedFamily

variable {K : BallOperations} {L : FramedLink}

open Filling

def evalClass (S : EvaluationLaws K) (L) : SkeinModule (ballFillings K L) →ₗ[ℂ] GradedLabel K L :=
  RespectsRelations.lift (f := fun b => (presentation b).evaluation) {
    isotopy := fun _ _ => eval_move S
    insert := fun _ _ => eval_insert S
    reparametrize := fun _ _ => eval_reparam S
    permute := fun _ _ _ _ _ _ => eval_permute S
    linear := fun _ _ _ _ _ _ _ _ _ _ _ _ => eval_linearity S
  }

lemma evalClass_mkClass (S : EvaluationLaws K) (b : ballFillings K L) :
    evalClass S L (mkClass b) = (presentation b).evaluation :=
  RespectsRelations.lift_class ..

lemma evaluation_amount (S : EvaluationLaws K) (D : BallOperation K L) {b : ballFillings K L}
    (h : TangleCategory.Represents D b.val) :
    evalClass S L (mkClass b) = DirectSum.of _ D.degree D.value := by
  rw [evalClass_mkClass, eval_represents S ((represents_toOperation _ _).mpr h),
      Filling.evaluation_list]
  rfl

lemma draw_items_mkPresentation {W : OrientedAmbient} (s : DiskReading.Filling K L)
    (c : AmbientSpace → W.X) (l : List (LabelledBall K W))
    (h : List.Forall₂ (fun (p : Slot K) (a : LabelledBall K W) =>
       a.lbl = label p ∧ ∀ x ∈ closedDisk 4, c ∘ p.port.chart =ᶠ[𝓝 x] a.c)
      s.holes l) :
    (fromOperation s.toIndexed).Items c l := by
  rw [← s.toIndexed_list] at h
  change List.Forall₂ _ (List.ofFn _) _ at h
  rw [List.ofFn_eq_map, List.forall₂_map_left_iff] at h
  exact h

lemma radialPort_here (t : ℝ) (x : AmbientSpace) :
    LocalDiffeoAt Ambient Ambient (roundPort t).chart x :=
  portChart (roundPort t) trivial

lemma radialPort_back (L : FramedLink) (t : ℝ) :
    pullFrame Ambient (B := Ambient) (roundPort t).chart L.cone.frame = L.cone.frame := by
  funext x
  change (L.cone.frame (radialDilation t x)).comp ((Manifold.PartialDiffeomorph.ofLinearEquiv
    (radialDilation t)).tangent x) = _
  rw [Manifold.PartialDiffeomorph.tangent_ofLinearEquiv]
  exact cyl_pull L t x

variable {t : ℝ}

lemma radialPort_fits (h : t < 0) : (roundPort t).body ⊆ disk 4 := by
  rw [body_roundPort]
  exact Metric.closedBall_subset_ball (Real.exp_lt_one_iff.mpr h)

def radialPresentation (h : t < 0) (g : Bidegree) (x : K.Label L g) : DiskReading.Filling K L where
  holes := [⟨roundPort t, L, g, x⟩]
  sheet := L.cone
  valid := {
    apart := by simp
    fits := by simpa using radialPort_fits h
    matching := by
      simp only [List.mem_singleton, forall_eq]
      apply (matches_iff _ _).mpr
      exact fun _ _ => eventuallyEq_of_mem univ_mem
        (fun _ _ => congrFun (radialPort_back L t) _)
    outerCollar := fun _ _ => .refl ..
    compact := by
      rw [slotInteriors_one]
      apply (isCompact_closedBall _ _).inter_left
      have e : L.cone.support ∩ (roundPort t).insideᶜ =
          closure L.cone.support ∩ (roundPort t).insideᶜ := by
        rw [inside_roundPort]
        apply le_antisymm (inter_subset_inter_left _ subset_closure)
        rintro y ⟨hy, hey⟩
        exact ⟨L.cone_closed_away_from_zero (by rintro rfl; exact hey (Metric.mem_ball_self (Real.exp_pos _))) hy, hey⟩
      rw [e]
      exact isClosed_closure.inter (roundPort t).inside_open.isClosed_compl }

def radialBall (h : t < 0) : InputBall ball :=
  asHole (roundPort t) (radialPort_fits h)

def generatorFilling (h : t < 0) (g : Bidegree) (x : K.Label L g) : ballFillings K L :=
  ⟨{ w := pullFrame OpenBall (B := Ambient) inc L.cone.frame
     neat := neat_iff.mpr fun x hx =>
       (inc_here x).pull (regularFrameAt_of_neat (neat4 _) _ ((inc_here x).supp_iff.mp hx))
     list := [⟨radialBall h, L, g, x⟩]
     pair := by simp
     collar := by
       simp only [List.mem_singleton, forall_eq]
       refine (agreesNearBall_toLabelledPort (K := K) ⟨radialBall h, L, g, x⟩ L.cone.frame _ rfl).mp
         ?_
       have a := (radialPresentation h g x).valid.matching _ (List.mem_cons_self)
       exact ((matches_iff _ _).mp a).same (toLabelledPort_toLabelledBall (K := K) ⟨roundPort t, L, g, x⟩ (radialPort_fits h)) },
   (ballFillings_iff _).mpr ⟨radialPresentation h g x, rfl, .cons (toLabelledPort_toLabelledBall (K := K) ⟨roundPort t, L, g, x⟩ (radialPort_fits h)) .nil⟩⟩

lemma evalClass_generatorFilling (S : EvaluationLaws K) (h : t < 0) (g : Bidegree)
    (x : K.Label L g) :
    evalClass S L (mkClass (generatorFilling h g x)) = includeLabel K L g x := by
  rw [evalClass_mkClass, eval_represents S (s := radialPresentation h g x)
      (b := generatorFilling h g x)
    ⟨rfl, .cons (toLabelledPort_toLabelledBall (K := K) ⟨roundPort t, L, g, x⟩ (radialPort_fits h)) .nil⟩]
  exact S.id t _ _ _ h rfl rfl

lemma linearity_generatorFilling (h : t < 0) (g : Bidegree) (x y : K.Label L g) (α β : ℂ) :
    mkClass (generatorFilling h g (α • x + β • y)) = α • mkClass (generatorFilling h g x) +
      β • mkClass (generatorFilling h g y) :=
  respectsRelations_class.linear _ _ _ [] [] (radialBall h) L g x y α β rfl rfl rfl rfl rfl

def generatorMap (h : t < 0) (g : Bidegree) : K.Label L g →ₗ[ℂ] SkeinModule (ballFillings K L) where
  toFun x := mkClass (generatorFilling h g x)
  map_add' x y := by simpa using linearity_generatorFilling h g x y 1 1
  map_smul' α x := by simpa using linearity_generatorFilling h g x x α 0

def inclusion (h : t < 0) : GradedLabel K L →ₗ[ℂ] SkeinModule (ballFillings K L) :=
  DirectSum.toModule ℂ Bidegree _ (generatorMap h)

lemma inclusion_give (h : t < 0) (g : Bidegree) (x : K.Label L g) :
    inclusion h (includeLabel K L g x) = mkClass (generatorFilling h g x) :=
  DirectSum.toModule_lof ℂ (φ := generatorMap h) g x

lemma evalClass_inclusion (S : EvaluationLaws K) (h : t < 0) (u : GradedLabel K L) :
    evalClass S L (inclusion h u) = u := by
  induction u using DirectSum.induction_on with
  | zero => simp
  | of g x =>
    change evalClass S L (inclusion h (includeLabel K L g x)) = _
    rw [inclusion_give, evalClass_generatorFilling]
    rfl
  | add a b ia ib => rw [map_add,map_add,ia,ib]

structure Fits (s : DiskReading.Filling K L) (t : ℝ) : Prop where
  parcels : ∀ p ∈ s.holes, p.port.body ⊆ (roundPort t).inside
  agreesNearExterior : ∀ x ∉ (roundPort t).inside, s.sheet.frame =ᶠ[𝓝 x] L.cone.frame

lemma eventually_inside {U : Set AmbientSpace} (hc : IsCompact U) (hf : U ⊆ disk 4) :
    ∀ᶠ t in 𝓝 (0 : ℝ), U ⊆ (roundPort t).inside := by
  rcases U.eq_empty_or_nonempty with rfl|h
  · exact Eventually.of_forall fun _ => empty_subset _
  obtain ⟨x, hx, hm⟩ := hc.exists_isMaxOn h continuous_norm.continuousOn
  have h0 : ‖x‖ < Real.exp 0 := by simpa using hf hx
  filter_upwards [(Real.continuous_exp.continuousAt (x := 0)) (lt_mem_nhds h0)] with t ht
  rw [inside_roundPort]
  intro y hy
  simpa using lt_of_le_of_lt (hm hy) (show ‖x‖ < Real.exp t from ht)

lemma eventually_fits (s : DiskReading.Filling K L) : ∀ᶠ t in 𝓝 (0 : ℝ), Fits s t := by
  have p : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ p ∈ s.holes, p.port.body ⊆ (roundPort t).inside :=
    (eventually_all_finite s.holes.finite_toSet).mpr fun p hp =>
      eventually_inside p.port.body_compact (s.valid.fits p hp)
  let U : Set AmbientSpace := {x | s.sheet.frame =ᶠ[𝓝 x] L.cone.frame}
  have c : IsClosed Uᶜ :=
    (isOpen_iff_mem_nhds.mpr fun x (h : x ∈ U) => eventually_eventually_nhds.mpr h).isClosed_compl
  have i : Uᶜ ⊆ disk 4 := by
    intro x hx
    by_contra e
    exact hx (s.valid.outerCollar x e)
  have k : IsCompact Uᶜ :=
    (isCompact_closedBall _ _).of_isClosed_subset c (i.trans Metric.ball_subset_closedBall)
  filter_upwards [p, eventually_inside k i] with t h j
  refine ⟨h, fun x hx => ?_⟩
  by_contra e
  exact hx (j e)

abbrev inverseRadialMap (t : ℝ) :
    Manifold.SmoothPartialEquiv AmbientSpace AmbientSpace AmbientSpace AmbientSpace :=
  (roundPort t).chart.symm

lemma radial_apply_symm (t : ℝ) (x : AmbientSpace) :
    (roundPort t).chart (inverseRadialMap t x) = x :=
  (roundPort t).chart.apply_symm_apply trivial

lemma radial_symm_apply (t : ℝ) (x : AmbientSpace) :
    inverseRadialMap t ((roundPort t).chart x) = x :=
  (roundPort t).chart.symm_apply_apply trivial

def shift (t : ℝ) (p : Slot K) : Slot K :=
  p.rechart (p.port.place (inverseRadialMap t) (ℬ.preservesOrientation_symm
        (roundPort t).preserves_orientation) (fun _ _ => trivial))

lemma shift_in (t : ℝ) (p : Slot K) :
    (roundPort t).chart ∘ (shift t p).port.chart = p.port.chart :=
  funext fun _ => radial_apply_symm ..

lemma shift_body (t : ℝ) (p : Slot K) (x : AmbientSpace) :
    x ∈ (shift t p).port.body ↔ (roundPort t).chart x ∈ p.port.body := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, (radial_apply_symm _ _).symm⟩
  · rintro ⟨y, hy, e⟩
    exact ⟨y, hy, (congrArg (inverseRadialMap t) e).trans (radial_symm_apply _ _)⟩

lemma shift_inside (t : ℝ) (p : Slot K) (x : AmbientSpace) :
    x ∈ (shift t p).port.inside ↔ (roundPort t).chart x ∈ p.port.inside := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, (radial_apply_symm _ _).symm⟩
  · rintro ⟨y, hy, e⟩
    exact ⟨y, hy, (congrArg (inverseRadialMap t) e).trans (radial_symm_apply _ _)⟩

lemma shift_openings (t : ℝ) (l : List (Slot K)) (x : AmbientSpace) :
    x ∈ slotInteriors (l.map (shift t)) ↔ (roundPort t).chart x ∈ slotInteriors l := by
  simp only [slotInteriors_mem, List.mem_map, exists_exists_and_eq_and, shift_inside]

lemma radialPort_inside_iff (t : ℝ) (x : AmbientSpace) :
    (roundPort t).chart x ∈ (roundPort t).inside ↔ x ∈ disk 4 :=
  (show Injective (roundPort t).chart from (radialDilation t).injective).mem_set_image

lemma radialPort_body_iff (t : ℝ) (x : AmbientSpace) :
    (roundPort t).chart x ∈ (roundPort t).body ↔ x ∈ closedDisk 4 :=
  (show Injective (roundPort t).chart from (radialDilation t).injective).mem_set_image

lemma pull_surface (t : ℝ) (s : Surface) :
    (s.pushforward (inverseRadialMap t)).frame = pullFrame Ambient (B := Ambient)
      (roundPort t).chart s.frame :=
  funext fun _ => s.pushforward_frame (inverseRadialMap t) trivial

lemma shift_matches {p : Slot K} {s : Surface} (h : p.Matches s) :
    (shift t p).Matches (s.pushforward (inverseRadialMap t)) := by
  apply (matches_iff _ _).mpr
  intro x hx
  rw [pull_surface]
  refine ((portChart (shift t p).port ((shift t p).port.disk_subset_source
          hx)).smoothAt.pullFrame_near
    (radialPort_here t _).smoothAt s.frame).trans ?_
  rw [shift_in]
  exact (matches_iff _ _).mp h x hx

private lemma shift_compact (h : t < 0) (s : DiskReading.Filling K L) :
    IsCompact ((s.sheet.pushforward (inverseRadialMap t)).support ∩
      (slotInteriors (s.holes.map (shift t)))ᶜ ∩ closedDisk 4) := by
  have c :=
    s.valid.compact.isClosed.preimage (f := (roundPort t).chart) (radialDilation t).continuous
  have k := (isCompact_closedBall (0 : AmbientSpace) 1).inter_left c
  refine Eq.mp (congrArg IsCompact ?_) k
  ext x
  simp only [mem_inter_iff, mem_preimage, mem_compl_iff, shift_openings]
  have e :
      x ∈ (s.sheet.pushforward (inverseRadialMap t)).support ↔ (roundPort t).chart x ∈
        s.sheet.support :=
    s.sheet.mem_pushforward (inverseRadialMap t) trivial
  rw [e]
  exact and_congr_left (fun hx => and_iff_left
    (Metric.ball_subset_closedBall (radialPort_fits h ((radialPort_body_iff t x).mpr hx))))

def enlarge {s : DiskReading.Filling K L} (h : t < 0) (e : Fits s t) : DiskReading.Filling K L where
  holes := s.holes.map (shift t)
  sheet := s.sheet.pushforward (inverseRadialMap t)
  valid := {
    apart := List.pairwise_map.mpr (s.valid.apart.imp (fun hd => disjoint_left.mpr fun _ hx hy =>
      disjoint_left.mp hd ((shift_body _ _ _).mp hx) ((shift_body _ _ _).mp hy)))
    fits := by
      simp only [List.mem_map, forall_exists_index, and_imp]
      rintro _ p hp rfl x hx
      exact (radialPort_inside_iff _ _).mp (e.parcels p hp ((shift_body _ _ _).mp hx))
    matching := by
      simp only [List.mem_map, forall_exists_index, and_imp]
      rintro _ p hp rfl
      exact shift_matches (s.valid.matching _ hp)
    outerCollar x hx := by
      rw [pull_surface, ← radialPort_back L t]
      exact (radialPort_here t x).cancel_near.mpr
        (e.agreesNearExterior _ fun hi => hx ((radialPort_inside_iff _ _).mp hi))
    compact := shift_compact h s }

lemma radialBall_inside (h : t < 0) (x : OpenBall.X) :
    x ∈ (radialBall h).opening ↔ inc x ∈ (roundPort t).inside := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, (inc_pp (radialPort_fits h ⟨_, Metric.ball_subset_closedBall hy, rfl⟩)).symm⟩
  · rintro ⟨y, hy, e⟩
    exact ⟨y, hy, (congrArg toOpenBall e).trans (pp_inc _)⟩

lemma radialBall_for (h : t < 0) (b : ballFillings K L) :
    List.Forall₂ (fun (p : Slot K) (a : LabelledBall K ball) =>
       a.lbl = label p ∧ ∀ x ∈ closedDisk 4,
         (radialBall h).c ∘ p.port.chart =ᶠ[𝓝 x] a.c)
      ((presentation b).holes.map (shift t)) b.val.list := by
  rw [presentation_holes, List.map_map, List.forall₂_map_left_iff]
  exact List.forall₂_same.mpr (fun a _ =>
    ⟨rfl, fun _ _ => Eventually.of_forall fun _ =>
      (congrArg toOpenBall (radial_apply_symm t _)).trans (pp_inc _)⟩)

lemma radialBall_within (h : t < 0) (b : ballFillings K L) :
    EqOn (pullFrame Ambient (radialBall h).c b.val.w) ((presentation b).sheet.pushforward
        (inverseRadialMap t)).frame (disk 4) := by
  intro x hx
  have hx' := Metric.ball_subset_closedBall hx
  rw [pull_surface, presentation_frame]
  have e : inc ∘ (radialBall h).c =ᶠ[𝓝 x] (roundPort t).chart :=
    mem_of_superset ((radialPort_here t x).continuous (Metric.isOpen_ball.mem_nhds
      (radialPort_fits h ((radialPort_body_iff _ _).mpr hx')))) (fun _ => inc_pp)
  rw [← pullFrame_germ (A := Ambient) _ e,
    ← (chartHere _ ((radialBall h).covers hx')).smoothAt.pullFrame_comp (inc_here _).smoothAt,
    back_tail]

lemma factor (h : t < 0) (b : ballFillings K L) (e : Fits (presentation b) t) :
    ∃ g, ∃ x : K.Label L g, (generatorFilling h g x).val.Insert b.val := by
  let D := fromOperation (enlarge h e).toIndexed
  refine ⟨D.degree, D.value,[],[], b.val.list, radialBall h, L, D, rfl, (List.append_nil _).symm,
    draw_items_mkPresentation _ _ _ (radialBall_for h b), ?_, radialBall_within h b⟩
  intro x hx
  have p := e.agreesNearExterior _ (fun hi => hx ((radialBall_inside h x).mpr hi))
  rw [presentation_frame] at p
  change pullFrame OpenBall (B := Ambient) inc L.cone.frame x = _
  rw [back_inc]
  exact p.eq_of_nhds.symm.trans (tail_inc _ _ _)

lemma eventual_inclusion (S : EvaluationLaws K) (x : SkeinModule (ballFillings K L)) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ h : t < 0, inclusion h (evalClass S L x) = x := by
  induction x using skeinModule_induction with
  | zero => simp
  | add _ _ i j =>
    filter_upwards [i, j] with t u v h
    rw [map_add, map_add, u h, v h]
  | smul _ _ i =>
    filter_upwards [i] with t u h
    rw [map_smul, map_smul, u h]
  | gen b =>
    filter_upwards [eventually_fits (presentation b)] with t e h
    obtain ⟨g, x, r⟩ := factor h b e
    rw [← respectsRelations_class.insert (generatorFilling h g x) b r, evalClass_generatorFilling,
        inclusion_give]

lemma evalClass_bijective (S : EvaluationLaws K) : Bijective (evalClass S L) := by
  constructor
  · intro x y e
    obtain ⟨t, h, hx, hy⟩ :=
      ((show ∀ᶠ t in 𝓝[<] (0 : ℝ), t < 0 from self_mem_nhdsWithin).and
        (((eventual_inclusion S x).and (eventual_inclusion S y)).filter_mono nhdsWithin_le_nhds)).exists
    exact (hx h).symm.trans ((congrArg (inclusion h) e).trans (hy h))
  · exact fun _ => ⟨_, evalClass_inclusion S (t := -1) (by norm_num) _⟩

def evaluation (S : EvaluationLaws K) : TangleCategory.BallEvaluation K where
  exists_rep D := by
    obtain ⟨b, h⟩ := restrict (toOperation D).list
    exact ⟨b, (represents_toOperation D b).mp h⟩
  read L := LinearEquiv.ofBijective (evalClass S L) (evalClass_bijective S)
  eval_class := evaluation_amount S

end

end OAI.Geometry.Skein.BallEvaluation

namespace OAI.Geometry.Skein.BallEvaluation

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Skein Set Filter Function _root_.Topology _root_.Manifold TangleCategory
open DiskReading FramedFamily Filling
open EulerShift OAI.Topology.AlexanderSpanier

variable {K : BallOperations} {L : FramedLink} {t : ℝ}

lemma reparam_id (S : EvaluationLaws K) {g : Bidegree} (x : K.Label L g) :
    K.reparam (.refl L) g x = x := by
  let h : (-1:ℝ) < 0 := by norm_num
  have e :
      mkClass (generatorFilling h g x) = mkClass (generatorFilling h g (K.reparam (.refl L) g x)) :=
    respectsRelations_class.reparametrize _ _
      (.cons ⟨rfl, rfl, .refl L, fun _ => rfl, rfl⟩ .nil) (fun _ _ => rfl)
  have g' := congrArg (evalClass S L) e.symm
  rw [evalClass_generatorFilling, evalClass_generatorFilling] at g'
  exact DirectSum.of_injective (β := fun i => K.Label L i) g g'

lemma reparam_refl (S : EvaluationLaws K) {W : OrientedAmbient} (i : LabelledBall K W) :
    i.Reparametrizes i :=
  ⟨rfl, rfl, .refl i.lbl.boundaryLink, fun _ => rfl, by rw [reparam_id S]⟩

lemma cone_counts (L : FramedLink) (A : Set ℝ) (ha : ContractibleSpace A) :
    HasEuler (L.cone.support ∩ {x | x ≠ 0 ∧ Real.log ‖x‖ ∈ A} : Set AmbientSpace) 0 := by
  let T := L.sheet.support
  let g := Homeomorph.prodComm A T
  have ht := Topology.NeighborhoodRetract.euler_link L.sheet L.closed.isCompact
  have hprod : HasEuler (A ×ˢ T) 0 :=
    hasEuler_homeomorph (Homeomorph.Set.prod A T).symm
      (hasEuler_homeomorph g.symm (Euler.prod_contractible ht ha))
  refine hasEuler_homeomorph
    (RadialCoordinates.radial.toOpenPartialHomeomorph.homeomorphOfImageSubsetSource
      (fun _ _ => trivial) ?_) hprod
  ext x
  constructor
  · rintro ⟨⟨r, y⟩, ⟨hr, hy⟩, rfl⟩
    exact ⟨(L.cone_radial ..).mpr hy,
      RadialCoordinates.radial.map_source' trivial,
      (show (RadialCoordinates.radial.symm (RadialCoordinates.radial (r, y))).1 ∈ A by
        rw [show RadialCoordinates.radial.symm (RadialCoordinates.radial (r, y)) =
            _ from RadialCoordinates.radial.left_inv' trivial]
        exact hr)⟩
  · rintro ⟨hx, h0, hA⟩
    let p := RadialCoordinates.radial.symm x
    have e : RadialCoordinates.radial (p.1, p.2) = x := RadialCoordinates.radial.right_inv' h0
    exact ⟨p, ⟨hA, (L.cone_radial p.1 p.2).mp (e.symm ▸ hx)⟩, e⟩

lemma generatorFilling_exteriorSurface (h : t < 0) {g : Bidegree} (x : K.Label L g) :
    inc '' (generatorFilling h g x).val.exteriorSurface =
      L.cone.support ∩ {z | z ≠ 0 ∧ Real.log ‖z‖ ∈ Ico t 0} := by
  have mem (z : OpenBall.X) :
      z ∈ (generatorFilling h g x).val.exteriorSurface ↔ Real.exp t ≤ ‖inc z‖ ∧ inc z ∈ L.cone.support := by
    change (_ ∧ z ∈ TangleCategory.support (pullFrame OpenBall (B := Ambient) inc L.cone.frame)) ↔ _
    rw [(inc_here z).supp_iff]
    refine and_congr ?_ L.cone.frame_ne
    rw [Filling.exterior]
    change z ∉ (⋃ i ∈ [({ toInputBall := radialBall h, lbl := ⟨L, g, x⟩ } : LabelledBall K ball)], i.opening) ↔ _
    simp only [List.mem_singleton, iUnion_iUnion_eq_left]
    rw [radialBall_inside, inside_roundPort]
    simp
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨a, b⟩ := (mem z).mp hz
    have n := (Real.exp_pos t).trans_le a
    exact ⟨b, norm_pos_iff.mp n, (Real.le_log_iff_exp_le n).mpr a, (Real.log_neg_iff n).mpr
      (by rw [← dist_zero_right]; exact (show inc z ∈ disk 4 from z.prop))⟩
  · rintro ⟨b, hy, l, r⟩
    have n := norm_pos_iff.mpr hy
    exact ⟨⟨y, by simpa using (Real.log_neg_iff n).mp r⟩,
      (mem _).mpr ⟨(Real.le_log_iff_exp_le n).mp l, b⟩, rfl⟩

lemma generatorFilling_counts (h : t < 0) {g : Bidegree} (x : K.Label L g) :
    HasEuler (generatorFilling h g x).val.exteriorSurface 0 := by
  refine hasEuler_homeomorph ((show IsEmbedding inc from .subtypeVal).homeomorphImage _).symm ?_
  rw [generatorFilling_exteriorSurface]
  exact cone_counts _ _ ((convex_Ico t 0).contractibleSpace (nonempty_Ico.mpr h))

lemma generatorFilling_degree (h : t < 0) {g : Bidegree} (x : K.Label L g) :
    (generatorFilling h g x).val.degree = g := by
  rw [TangleCategory.Filling.degree, (generatorFilling_counts h x).2]
  change (g + 0) + ((0, -0) : Bidegree) = _
  rw [neg_zero]
  exact add_zero _ |>.trans (add_zero g)

lemma evaluation_read_mkClass (S : EvaluationLaws K)
    (q : ExoticSphere.SurfaceDegree.CompatibleShift K) (b : ballFillings K L) :
    ∃ x : K.Label L b.val.degree, (evaluation S).read L (mkClass b) = DirectSum.of _ _ x := by
  obtain ⟨t, h, e⟩ := ((show ∀ᶠ t in 𝓝[<] (0 : ℝ), t < 0 from self_mem_nhdsWithin).and
    ((eventually_fits (presentation b)).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨g, x, r⟩ := factor h b e
  have : TopologicalSpace.MetrizableSpace ball.X :=
    inferInstanceAs (TopologicalSpace.MetrizableSpace (disk 4))
  have eq :=
    ExoticSphere.SurfaceDegree.degree_insert q (closed_of_ballFillings
        (generatorFilling h g x).prop) (generatorFilling_counts h x).1 r
  rw [generatorFilling_degree] at eq
  rw [←eq, ← respectsRelations_class.insert (generatorFilling h g x) b r]
  exact ⟨x, evalClass_generatorFilling S h g x⟩

end

end OAI.Geometry.Skein.BallEvaluation
