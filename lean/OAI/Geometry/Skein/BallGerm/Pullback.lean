import OAI.Algebra.KoszulUnshuffle

/-!
Admissible pullback restricts a field to a chart and transports its marked germs. The construction
extends to families with fixed centers.
-/

namespace OAI.Geometry.Skein.BallGerm

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology _root_.Manifold
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle Manifold.TransverseHeight

variable {h : PhaseMode} {K : BallOperations} {U V W : Manifold.Collars.OrientedManifold 4}
variable {k : ℕ} {P : OpenManifold k} {s : Set P.X}

abbrev GermDiagram.marked (a : GermDiagram K W) (t : Set W.X) :=
  Algebra.KoszulSign.restrict a.labeledGerms (LabeledGerm.center ⁻¹' t)

structure Restriction (f : U.X → W.X) (g : U.X → Circle)
    (a : GermDiagram K W) (b : GermDiagram K U) : Prop where
  pull_mark : gaugePull U.toOpenManifold f g a.field = b.field
  labeledGerms : b.labeledGerms.map (LabeledGerm.map W f) = a.marked (range f)

def InjectiveAtRegularPoints (U W : Manifold.Collars.OrientedManifold 4) (f : U.X → W.X) : Prop :=
  ∀ ⦃x y⦄, LocalDiffeoAt U.toOpenManifold W.toOpenManifold f x → f x = f y → x = y

structure AdmissiblePullback (f : U.X → W.X) (a : GermDiagram K W) : Prop where
  smooth : ∀ x, SmoothAt U.toOpenManifold W.toOpenManifold f x
  injectiveAtRegularPoints : InjectiveAtRegularPoints U W f
  center : ∀ x, f x ∈ a.centers → Manifold.Orientation.PreservesOrientationAt U.orientation W.orientation f x
  cross : ∀ x, f x ∉ a.centers → f x ∈ TangleCategory.support a.w →
    Surjective (pullFrame U.toOpenManifold f a.w x)

variable {f : U.X → W.X}

theorem InjectiveAtRegularPoints.left [Nonempty U.X] (hf : InjectiveAtRegularPoints U W f) {x}
    (hr : LocalDiffeoAt U.toOpenManifold W.toOpenManifold f x) :
    invFun f (f x) = x :=
  (hf hr (invFun_eq (mem_range_self x)).symm).symm

theorem right_near [Nonempty U.X] {x} (hr : LocalDiffeoAt U.toOpenManifold W.toOpenManifold f x) :
    f ∘ invFun f =ᶠ[𝓝 (f x)] id :=
  hr.lift (.of_forall fun y => invFun_eq (mem_range_self y))

theorem injectiveAtRegularPoints_place (e : Manifold.Collars.OrientedEmbedding U W) :
    InjectiveAtRegularPoints U W e.f :=
  fun _ _ _ h => e.inj h

section
variable {a : GermDiagram K W} {L : W.X → LocalPhases}

theorem admissiblePullback_place (e : Manifold.Collars.OrientedEmbedding U W)
    (ha : Admissible h L a) :
    AdmissiblePullback (U := U) e.f a :=
  ⟨fun x => (show LocalDiffeoAt U.toOpenManifold W.toOpenManifold e.f
        x from e.preservesOrientation.regular x).smoothAt, injectiveAtRegularPoints_place e,
      fun x _ => e.preservesOrientation.pointwise x,
    fun x hx he => ((ha.phaseCompatible _ hx).regularFrame.surjective he).comp (show LocalDiffeoAt U.toOpenManifold W.toOpenManifold e.f x from e.preservesOrientation.regular x).bij.2⟩

theorem AdmissiblePullback.right [Nonempty U.X] (hf : AdmissiblePullback (U := U) f a)
    (ha : Admissible h L a) {i} (hi : i ∈ a.marked (range f)) :
    LabeledGerm.map W f (LabeledGerm.map U (invFun f) i) = i := by
  obtain ⟨hi, x, hx⟩ := Algebra.KoszulSign.mem_restrict.mp hi
  obtain ⟨c, hb, hp, _⟩ := ha.fits i hi
  refine LabeledGerm.ext ?_ rfl
  change ((i.chartGerm.map _).map _) = _
  rw [← hb]
  have hc : f x = c 0 := hx.trans (congrArg ChartGerm.center hb).symm
  exact ChartGerm.mk_eq.mpr ((show f ∘ invFun f =ᶠ[𝓝 (c 0)] id by
    rw [← hc]; exact right_near (U := U) (W := W) (hf.center x ⟨i, hi, hx⟩).regular
      ).comp_tendsto (LocalDiffeoAt.continuous hp.regular))

theorem AdmissiblePullback.left [Nonempty U.X] (hf : AdmissiblePullback (U := U) f a)
    (ha : Admissible h L a) {j} (hj : LabeledGerm.map W f j ∈ a.labeledGerms) :
    LabeledGerm.map U (invFun f) (LabeledGerm.map W f j) = j := by

  obtain ⟨c, hb, hp, _⟩ := ha.fits _ hj
  have hr : LocalDiffeoAt U.toOpenManifold W.toOpenManifold f j.center :=
    (hf.center _ ⟨_, hj, (LabeledGerm.center_map ..).symm⟩).regular
  have hl : ∀ᶠ y in 𝓝 (c 0), ∀ x, f x = y → invFun f y = x := by
    rw [show c 0 = f j.center from (congrArg ChartGerm.center hb).trans (LabeledGerm.center_map ..)]
    exact hr.lift (hr.near.mono fun _ hy x hx => (hf.injectiveAtRegularPoints.left hy).trans
        (hf.injectiveAtRegularPoints hy hx.symm))
  refine LabeledGerm.ext ?_ rfl
  obtain ⟨d, hd⟩ := ChartGerm.surj j.chartGerm
  change ((j.chartGerm.map _).map _) = _
  rw [← hd]
  apply ChartGerm.mk_eq.mpr
  have he : c =ᶠ[𝓝 0] f ∘ d :=
    ChartGerm.mk_eq.mp (hb.trans (congrArg (ChartGerm.map f) hd).symm)
  filter_upwards [(LocalDiffeoAt.continuous hp.regular).eventually hl, he] with z hz h
  rw [h] at hz
  exact hz _ rfl

theorem AdmissiblePullback.list_inj (hf : AdmissiblePullback (U := U) f a) (ha : Admissible h L a)
    {l m : List (LabeledGerm K U)} (he : l.map (LabeledGerm.map W f) = m.map (LabeledGerm.map W f))
    (h : ∀ i ∈ l.map (LabeledGerm.map W f), i ∈ a.labeledGerms) : l = m := by
  induction l generalizing m with
  | nil => cases m <;> simp_all
  | cons j l ih =>
    cases m with
    | nil => simp at he
    | cons k m =>
      simp only [List.map_cons, List.cons.injEq] at he
      let : Nonempty U.X := ⟨j.center⟩
      have hj := h _ List.mem_cons_self
      exact List.cons.injEq .. |>.mpr
        ⟨(hf.left ha hj).symm.trans (by rw [he.1]; exact hf.left ha (he.1 ▸ hj)),
         ih he.2 (fun i hi => h i (List.mem_cons_of_mem _ hi))⟩

variable {b : GermDiagram K U} {g : U.X → Circle}

theorem AdmissiblePullback.unique (hf : AdmissiblePullback (U := U) f a) (ha : Admissible h L a)
    {b' : GermDiagram K U} (hb : Restriction f g a b) (hb' : Restriction f g a b') :
    b = b' :=
  GermDiagram.ext (hb.pull_mark.symm.trans hb'.pull_mark)
    (hf.list_inj ha (hb.labeledGerms.trans hb'.labeledGerms.symm) (by
      rw [hb.labeledGerms]; exact fun _ he => (Algebra.KoszulSign.mem_restrict.mp he).1))

open scoped Classical in
def restriction (U : Manifold.Collars.OrientedManifold 4) (f : U.X → W.X) (g : U.X → Circle)
    (a : GermDiagram K W) :
    GermDiagram K U :=
  ⟨gaugePull U.toOpenManifold f g a.field, if _ : Nonempty U.X then
    (a.marked (range f)).map (LabeledGerm.map U (invFun f)) else []⟩

theorem restriction_labeledGerms [Nonempty U.X] (a : GermDiagram K W) :
    (restriction U f g a).labeledGerms = (a.marked (range f)).map (LabeledGerm.map U (invFun f)) :=
  by
    classical
    unfold restriction; simp only [dite_eq_left (inferInstance : Nonempty U.X)]

theorem AdmissiblePullback.isRestriction (hf : AdmissiblePullback (U := U) f a)
    (ha : Admissible h L a) (g : U.X → Circle) :
    Restriction f g a (restriction U f g a) := by
  classical
  refine ⟨rfl, ?_⟩
  by_cases h : Nonempty U.X
  · rw [restriction_labeledGerms, List.map_map]
    exact (List.map_congr_left (g := id) (fun i hi => hf.right ha hi)).trans (List.map_id _)
  · unfold restriction
    simp only [dite_eq_right h, List.map_nil]
    symm; exact Algebra.KoszulSign.restrict_none (fun _ _ ⟨x, _⟩ => h ⟨x⟩)

theorem Restriction.hit (hb : Restriction f g a b) {j} (hj : j ∈ b.labeledGerms) :
    LabeledGerm.map W f j ∈ a.labeledGerms := by
  have he := List.mem_map_of_mem (f := LabeledGerm.map W f) hj
  rw [hb.labeledGerms] at he
  exact (Algebra.KoszulSign.mem_restrict.mp he).1

theorem Restriction.centers (hb : Restriction f g a b) (hf : AdmissiblePullback (U := U) f a) (x) :
    x ∈ b.centers ↔ f x ∈ a.centers := by
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨_, hb.hit hj, (LabeledGerm.center_map ..).symm⟩
  · intro hx
    have hr := hf.center x hx
    obtain ⟨i, hi, e⟩ := hx
    have hi : i ∈ a.marked (range f) := Algebra.KoszulSign.mem_restrict.mpr ⟨hi, x, e⟩
    rw [← hb.labeledGerms] at hi
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
    exact ⟨j, hj, hf.injectiveAtRegularPoints hr.regular (e.trans (LabeledGerm.center_map ..))⟩

theorem Restriction.distinctCenters (hb : Restriction f g a b)
    (ha : (a.labeledGerms.map LabeledGerm.center).Nodup) :
    (b.labeledGerms.map LabeledGerm.center).Nodup := by
  apply List.Nodup.of_map f
  rw [List.map_map, ← show LabeledGerm.center ∘ LabeledGerm.map W f = f ∘ LabeledGerm.center
      (K := K) from
    funext (LabeledGerm.center_map f), ← List.map_map, hb.labeledGerms]
  exact ha.sublist ((List.filter_sublist).map _)

theorem Restriction.fits (hb : Restriction f g a b) (hf : AdmissiblePullback (U := U) f a)
    (ha : Admissible h L a) {j} (hj : j ∈ b.labeledGerms) : j.Fits b.w := by
  let : Nonempty U.X := ⟨j.center⟩
  obtain ⟨c, he, hp, hc⟩ := ha.fits _ (hb.hit hj)
  have hx : c 0 = f j.center := (congrArg ChartGerm.center he).trans (LabeledGerm.center_map ..)
  have ht := hf.center _ ((hb.centers hf _).mp ⟨j, hj, rfl⟩)
  have hr : LocalDiffeoAt U.toOpenManifold W.toOpenManifold f j.center := ht.regular
  have hi :
      Manifold.Orientation.PreservesOrientationAt W.orientation U.orientation (invFun f) (c 0) := by
    rw [hx]
    exact ht.of_comp_right (((Manifold.Orientation.PreservesOrientation.identity _).pointwise
          _).germ
      (hr.near.mono fun _ hy => (hf.injectiveAtRegularPoints.left hy).symm))
  refine ⟨_, ?_, hp.comp hi, ?_⟩
  · exact (congrArg (ChartGerm.map (invFun f)) he).trans
      (congrArg LabeledGerm.chartGerm (hf.left ha (hb.hit hj)))
  · have e : f ∘ (invFun f ∘ c) =ᶠ[𝓝 0] c :=
      (show f ∘ invFun f =ᶠ[𝓝 (c 0)] id by rw [hx]; exact right_near hr).comp_tendsto
        (LocalDiffeoAt.continuous hp.regular)
    rw [← show pullFrame U.toOpenManifold f a.w = b.w from congrArg Field.frame hb.pull_mark]
    refine EventuallyEq.trans ?_ ((pullFrame_congr a.w e).trans hc)
    exact (LocalDiffeoAt.smoothAt (hp.comp hi).regular).near.mono fun _ hz => hz.pullFrame_comp
      (hf.smooth _) _

theorem Restriction.admissible {B : U.X → LocalPhases} (hb : Restriction f g a b)
    (hf : AdmissiblePullback (U := U) f a) (ha : Admissible h L a)
    (hg : GaugeOn h B (L ∘ f) g univ) : Admissible h B b where
  fits _ hj := hb.fits hf ha hj
  distinctCenters := hb.distinctCenters ha.distinctCenters
  bare h := by
    funext x
    rw [GermDiagram.u, ← hb.pull_mark]
    change a.u (f x) / g x = 1
    rw [ha.bare h, hg.unphased h trivial]
    exact div_one _
  phaseCompatible x hx := by
    have hx : f x ∉ a.centers := mt (hb.centers hf x).mpr hx
    rw [← hb.pull_mark]
    exact (ha.phaseCompatible _ hx).pull (hf.smooth x) (.of_forall fun _ => trivial)
      (hg.loc trivial) (hf.cross x hx)

theorem Restriction.mark (hb : Restriction f g a b) (t : Set W.X) :
    (b.marked (f ⁻¹' t)).map (LabeledGerm.map W f) = a.marked (t ∩ range f) := by
  have e :
      LabeledGerm.center ⁻¹' (f ⁻¹' t) = (LabeledGerm.map W f) ⁻¹'
        ((LabeledGerm.center (K := K)) ⁻¹' t) := by
    ext; simp [LabeledGerm.center_map]
  rw [GermDiagram.marked, e, ← Algebra.KoszulSign.restrict_map, hb.labeledGerms, GermDiagram.marked,
      Algebra.KoszulSign.restrict_restrict]
  rfl

theorem Restriction.mark_image (hb : Restriction f g a b) (hf : AdmissiblePullback (U := U) f a)
    (r : Set U.X) :
    (b.marked r).map (LabeledGerm.map W f) = a.marked (f '' r) := by
  rw [← inter_eq_self_of_subset_left (image_subset_range _ _), ← hb.mark]
  refine congrArg _ (Algebra.KoszulSign.restrict_congr ?_)
  intro i hi
  have ht := hf.center _ ((hb.centers hf _).mp ⟨i, hi, rfl⟩)
  change i.center ∈ r ↔ f i.center ∈ f '' r
  exact ⟨fun h => ⟨_, h, rfl⟩, by
    rintro ⟨x, hx, e⟩; rwa [hf.injectiveAtRegularPoints ht.regular e.symm]⟩

theorem Restriction.comp (hb : Restriction f g a b) (hf : AdmissiblePullback (U := U) f a)
    {c : GermDiagram K V} {i : V.X → U.X} {j : V.X → Circle}
    (hc : Restriction i j b c) (hi : ∀ x, SmoothAt V.toOpenManifold U.toOpenManifold i x) :
    Restriction (f ∘ i) (g ∘ i * j) a c where
  pull_mark := by
    funext x
    rw [← gaugePull_comp (hi x) (hf.smooth _), hb.pull_mark, hc.pull_mark]
  labeledGerms := by rw [LabeledGerm.map_comp,← List.map_map,hc.labeledGerms,hb.mark_image hf,range_comp]

end

abbrev FixedCenters (P : OpenManifold k) (s : Set P.X) (a : P.X → GermDiagram K W)
    (t : P.X → Set W.X) :=
  ∀ x : P.X → W.X, ContinuousOn x s →
    (∀ p ∈ s, x p ∈ (a p).centers) →
    ∀ p ∈ s, ∀ q ∈ s, x p ∈ t p → x q ∈ t q

structure PullbackFamily (P : OpenManifold k) (s : Set P.X)
    (f : P.X → U.X → W.X) (a : P.X → GermDiagram K W) : Prop where
  bears : ∀ p ∈ s, AdmissiblePullback (U := U) (f p) (a p)
  smooth (z : P.X × U.X) : z.1 ∈ s →
    SmoothGermWithin (P.prod U.toOpenManifold) W.toOpenManifold (uncurry f) (Prod.fst ⁻¹' s) z
  still : FixedCenters P s a (fun p => range (f p))

variable {a : P.X → GermDiagram K W} {L : P.X → W.X → LocalPhases}
    {b : P.X → GermDiagram K U}
    {f : P.X → U.X → W.X} {g : P.X → U.X → Circle}

section
variable [Nonempty U.X]

def ChartFamily.lower (i : ChartFamily K P W) (f : P.X → U.X → W.X) : ChartFamily K P U where
  c p := invFun (f p) ∘ i.c p
  label := i.label

private theorem lower_control (hf : PullbackFamily (U := U) P s f a) {i : ChartFamily K P W}
    {p} (hp : p ∈ s)
    (hi : SmoothGermWithin (P.prod (TangleCategory.Euclidean 4)) W.toOpenManifold (uncurry i.c)
        (Prod.fst ⁻¹' s) (p, 0))
    (hd : i.center p ∈ (a p).centers) (hr : i.center p ∈ range (f p)) :
    let j := i.lower (U := U) f
    SmoothGermWithin (P.prod (TangleCategory.Euclidean 4)) U.toOpenManifold (uncurry j.c)
      (Prod.fst ⁻¹' s) (p, 0) ∧
    ∀ᶠ z : P.X × AmbientSpace in fiberNhds s (p, 0), f z.1 (j.c z.1 z.2) = i.c z.1 z.2 := by
  let j := i.lower (U := U) f
  let g (z : P.X × W.X) := invFun (f z.1) z.2
  have e : f p (j.center p) = i.center p := invFun_eq hr
  have ev : «over» (uncurry f) (p, j.center p) = «over» (uncurry i.c) (p, 0) :=
    Prod.ext rfl e
  have h : FiberwiseDiffeoAt P U.toOpenManifold W.toOpenManifold (uncurry f) s (p, j.center p) :=
    ⟨hp, hf.smooth _ hp, ((hf.bears p hp).center _ (e.symm ▸ hd)).regular⟩
  have hl : «over» g ∘ «over» (uncurry f) =ᶠ[fiberNhds s (p, j.center p)] id :=
    h.near.mono fun _ hz => Prod.ext rfl ((hf.bears _ hz.mem).injectiveAtRegularPoints.left hz.localDiffeoAt)
  have hg := h.of_left hl
  rw [ev] at hg

  have hright : ∀ᶠ z in fiberNhds s («over» (uncurry i.c) (p, 0)), f z.1 (g z) = z.2 := by
    rw [← ev]
    exact h.lift (.of_forall fun _ => invFun_eq (mem_range_self _))
  exact ⟨SmoothGermWithin.comp (A := P.prod (TangleCategory.Euclidean 4))
      (B := P.prod W.toOpenManifold) (f := «over» (uncurry i.c))
      (x := (p, 0)) hg.smoothGermWithin (smoothAt_fst.smoothGermWithin.pair hi) hp self_mem_nhdsWithin,
    (hi.over_tends hp).eventually hright⟩

private theorem lower_coneFamily (hf : PullbackFamily (U := U) P s f a)
    (hb : ∀ p ∈ s, Restriction (f p) (g p) (a p) (b p))
    {i : ChartFamily K P W} (hi : ConeFamily s i (fun p => (a p).w))
    (hd : ∀ p ∈ s, i.center p ∈ (a p).centers)
    (hr : ∀ p ∈ s, i.center p ∈ range (f p)) :
    ConeFamily s (i.lower f) (fun p => (b p).w) := by
  have h p hp := lower_control hf hp (hi.smooth p hp) (hd p hp) (hr p hp)
  refine ⟨fun p hp => (h p hp).1, fun p hp => ?_⟩
  filter_upwards [(h p hp).1.near.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin,
    eventually_eventually_nhdsWithin.mpr (h p hp).2, hi.cone p hp]
    with z hs hz he hc
  change pullFrame _ _ _ _ = _
  rw [← show pullFrame U.toOpenManifold (f z.1) (a z.1).w = (b z.1).w from
    congrArg Field.frame (hb z.1 hz).pull_mark]

  have eq : f z.1 ∘ (i.lower (U := U) f).c z.1 =ᶠ[𝓝 z.2] i.c z.1 :=
    (tends_slice (show z.1 ∈ s from hz)).eventually he
  exact ((hs.slice hz).pullFrame_comp ((hf.bears _ hz).smooth _) _).trans
    ((pullFrame_germ (A := TangleCategory.Euclidean 4) (B := W.toOpenManifold) _ eq).trans hc)

end

theorem ChartsRepresent.stationary {l : List (ChartFamily K P W)} (hl : ChartsRepresent s a l)
    {t : P.X → Set W.X} (ht : FixedCenters P s a t)
    (p) (hp : p ∈ s) :
    (a p).marked (t p) =
      (Algebra.KoszulSign.restrict l {i | ∀ q ∈ s, i.center q ∈ t q}).map (ChartFamily.labeledGerm p) := by
  rw [GermDiagram.marked, hl.labeledGerms _ hp, Algebra.KoszulSign.restrict_map]
  refine congrArg _ (Algebra.KoszulSign.restrict_congr ?_)
  intro i hi
  have c : ContinuousOn (fun q => i.center q) s := fun q hq =>
    ((hl.coneFamily i hi).smooth q hq).continuous hq |>.comp (f := fun q => (q, 0)) (s := s)
      (continuousWithinAt_id.prodMk continuousWithinAt_const) (fun _ => id)
  have d : ∀ q ∈ s, i.center q ∈ (a q).centers := fun q hq =>
    ⟨i.labeledGerm q, by rw [hl.labeledGerms q hq]; exact List.mem_map_of_mem hi, rfl⟩
  exact ⟨fun he q hq => ht _ c d p hp q hq he, fun he => he p hp⟩

private theorem restriction_chartsRepresent (ha : DiagramFamily h P s L a)
    (hf : PullbackFamily (U := U) P s f a)
    (hb : ∀ p ∈ s, Restriction (f p) (g p) (a p) (b p)) :
    ∃ l, ChartsRepresent s b l := by
  by_cases hu : Nonempty U.X
  · obtain ⟨l, hl⟩ := ha.chartsRepresent
    let m := Algebra.KoszulSign.restrict l {i | ∀ p ∈ s, i.center p ∈ range (f p)}
    refine ⟨m.map (fun i => i.lower f), ?_, ?_⟩
    · intro p hp
      have h := hf.bears p hp
      rw [h.unique (ha.admissible p hp) (hb p hp) (h.isRestriction (ha.admissible p hp) (g p)),
          restriction_labeledGerms,
        hl.stationary hf.still p hp, List.map_map, List.map_map]
      · rfl
    · intro j hj
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
      obtain ⟨hi, hr⟩ := Algebra.KoszulSign.mem_restrict.mp hi
      exact lower_coneFamily hf hb (hl.coneFamily i hi) (fun p hp =>
        ⟨i.labeledGerm p, by rw [hl.labeledGerms p hp]; exact List.mem_map_of_mem hi,rfl⟩) hr
  · refine ⟨[], fun p _ => ?_, by simp⟩
    cases (b p).labeledGerms with
    | nil => rfl
    | cons i _ => exact (hu ⟨i.center⟩).elim

theorem PullbackFamily.diagramFamily {B : P.X → U.X → LocalPhases}
    (hf : PullbackFamily (U := U) P s f a)
    (ha : DiagramFamily h P s L a)
    (hg : GaugeOn h (uncurry B) (fun z => L z.1 (f z.1 z.2))
      (uncurry g) (Prod.fst ⁻¹' s))
    (hb : ∀ p ∈ s, Restriction (f p) (g p) (a p) (b p)) :
    DiagramFamily h P s B b where
  admissible p hp :=
    (hb p hp).admissible (hf.bears p hp) (ha.admissible p hp)
      (hg.comp (f := Prod.mk p) (continuous_const.prodMk continuous_id).continuousOn
        (fun _ _ => hp))
  phaseCompatible p hp x hx := by
    have he := mt ((hb p hp).centers (hf.bears p hp) x).mpr hx
    refine ((ha.phaseCompatible p hp _ he).pull (L := B) (F := uncurry f)
      (area hp) (hf.smooth (p, x) hp) self_mem_nhdsWithin
      (hg.loc hp) ((hf.bears p hp).cross x he)).congr
      (area hp) (.refl ..) ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact congrFun (hb z.1 hz).pull_mark z.2
  chartsRepresent := restriction_chartsRepresent ha hf hb

end

end OAI.Geometry.Skein.BallGerm
