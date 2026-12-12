import OAI.Geometry.Manifold.Collars.IncreasingDiffeomorphisms
import OAI.Geometry.Skein.BallGerm.DiagramIsotopy
import OAI.Geometry.Skein.SewingOperations

/-!
A field with prescribed labeled germs is realized by thickening the germs to compatible balls. This
gives generators and relations for the diagram presentation.
-/

namespace OAI.Geometry.Skein.BallGerm

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting
open Function Set Filter _root_.Topology

open Skein TangleCategory EnhancedSewing PhasedTangle

variable {K : BallOperations} {h : PhaseMode} {U V : Manifold.Collars.OrientedManifold 4}

structure RepresentsGerms (a : GermDiagram K U) (p : PhasedDiagram h K (fillingAmbient U)) : Prop
    extends Realizes a p.diagram where
  phase : EqOn a.u p.phase p.diagram.exterior

abbrev markOfDiagram (p : PhasedDiagram h K (fillingAmbient U)) : Field U.toOpenManifold :=
  makeField p.diagram.w p.phase

variable {a : GermDiagram K U} {p : PhasedDiagram h K (fillingAmbient U)}

theorem RepresentsGerms.field (h : RepresentsGerms a p) :
    EqOn a.field (markOfDiagram p) p.diagram.exterior :=
  fun _ hx => Fiber.ext (congrFun h.frame.symm _) (h.phase hx)

theorem RepresentsGerms.tail (h : RepresentsGerms a p) :
    a.field =ᶠ[cocompact U.X] markOfDiagram p :=
  Eventually.mono ((balls_compact p.diagram.list).compl_mem_cocompact) fun _ hx =>
    h.field (show _ ∉ openings p.diagram.list from fun hm => hx (openings_subset hm))

theorem center_toGerm (i : LabeledBall K U) : (toGerm i).center ∈ i.opening :=
  ⟨0, Metric.mem_ball_self zero_lt_one, rfl⟩

theorem centers_toGerms (l : List (LabeledBall K U)) : centers (l.map toGerm) ⊆ openings l := by
  rintro _ ⟨i, hi, rfl⟩
  obtain ⟨_, hj, rfl⟩ := List.mem_map.mp hi
  exact mem_openings.mpr ⟨_, hj, center_toGerm _⟩

theorem RepresentsGerms.centers (h : RepresentsGerms a p) :
    a.centers ⊆ openings p.diagram.list := by
  rw [GermDiagram.centers, ← h.labeledGerms]; exact centers_toGerms _

variable {f : U.X → V.X}
variable {b : GermDiagram K V} {q : PhasedDiagram h K (fillingAmbient V)}

theorem toGerm_map {i : LabeledBall K U} {j : LabeledBall K V}
    (h : LabelledBall.Reparametrization f i j) :
    (toGerm i).map V f = toGerm j :=
  LabeledGerm.ext (ChartGerm.mk_eq.mpr (h.2 0 (Metric.mem_closedBall_self zero_le_one))) h.1

theorem toGerms_map {l : List (LabeledBall K U)} {r : List (LabeledBall K V)}
    (h : List.Forall₂ (LabelledBall.Reparametrization f) l r) :
    (l.map toGerm).map (LabeledGerm.map V f) = r.map toGerm := by
  induction h with
  | nil => rfl
  | cons h _ ih => rw [List.map_cons,List.map_cons,List.map_cons,toGerm_map h,ih]

private theorem labeledGerm_inj (hf : Injective f) :
    Injective (LabeledGerm.map (K := K) (U := U) V f) := by
  rintro ⟨i, _⟩ ⟨j, _⟩ e
  obtain ⟨_, rfl⟩ := ChartGerm.surj i
  obtain ⟨_, rfl⟩ := ChartGerm.surj j
  have el := congrArg LabeledGerm.label e
  have eb := congrArg LabeledGerm.chartGerm e
  refine LabeledGerm.ext (ChartGerm.mk_eq.mpr ?_) el
  exact (ChartGerm.mk_eq.mp eb).mono fun _ hx => hf hx

theorem RepresentsGerms.pull_slot {l : List (LabeledBall K V)} (h : RepresentsGerms b q)
    (hf : Injective f)
    (hw : p.diagram.w = pullFrame U.toOpenManifold (B := V.toOpenManifold) f q.diagram.w)
    (hu : EqOn p.phase (q.phase ∘ f) p.diagram.exterior) (hs : p.diagram.Sends f l)
    (hg : range f ∩ openings q.diagram.list ⊆ openings l)
    (ha : gaugePull U.toOpenManifold f 1 b.field = a.field)
    (hi : a.labeledGerms.map (LabeledGerm.map V f) = l.map toGerm) : RepresentsGerms a p where
  frame := hw.trans <| by
    rw [h.frame]
    exact congrArg Field.frame ha
  labeledGerms := List.map_injective_iff.mpr (labeledGerm_inj hf) ((toGerms_map hs).trans hi.symm)
  phase := by
    intro x hx
    have he : f x ∉ openings q.diagram.list := by
      intro hm
      have hm' := hg ⟨mem_range_self x, hm⟩
      rw [← openings_map hs] at hm'
      obtain ⟨y, hy, e⟩ := hm'
      obtain rfl := hf e
      exact hx hy
    rw [hu hx, Function.comp_apply, ← h.phase (show f x ∈ q.diagram.exterior from he)]
    have e := congrArg Fiber.phase (congrFun ha x)
    exact e.symm.trans (by simp [gaugePull, GermDiagram.u, Field.phase])

theorem RepresentsGerms.pull (h : RepresentsGerms b q)
    (hf : Injective f)
    (hw : p.diagram.w = pullFrame U.toOpenManifold (B := V.toOpenManifold) f q.diagram.w)
    (hu : EqOn p.phase (q.phase ∘ f) p.diagram.exterior)
    (hs : p.diagram.Sends f q.diagram.list)
    (ha : gaugePull U.toOpenManifold f 1 b.field = a.field)
    (hi : b.labeledGerms = a.labeledGerms.map (LabeledGerm.map V f)) : RepresentsGerms a p :=
  h.pull_slot hf hw hu hs inter_subset_right ha (hi.symm.trans h.labeledGerms.symm)

end

end OAI.Geometry.Skein.BallGerm

namespace OAI.Geometry.Skein.BallGerm

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology _root_.Manifold
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle

variable {K : BallOperations} {h : PhaseMode} {W : Manifold.Collars.OrientedManifold 4}
    {L : W.X → LocalPhases} {D : BoundaryCondition h W}

abbrev DiagramFamilyBallDiagram (K : BallOperations) (D : BoundaryCondition h W) :=
  {p : PhasedDiagram h K (fillingAmbient W) // IsClosed p.diagram.exteriorSurface ∧ D.ends (markOfDiagram p)}

abbrev CompatibleEvaluation {V : Type} (f : BallGerm.Generator K D → V)
    (v : DiagramFamilyBallDiagram K D → V) :=
  ∀ a p, RepresentsGerms a.val p.val → f a = v p

class BallRealization : Prop where
  realize {K : BallOperations} {h : PhaseMode} {W : Manifold.Collars.OrientedManifold 4} {L} {a : GermDiagram K W}
    (ha : Admissible h L a) : ∃ b, Realizes a b
  closed {K : BallOperations} {h : PhaseMode} {W : Manifold.Collars.OrientedManifold 4} {L} {a : GermDiagram K W} {b}
    (ha : Admissible h L a) (r : Realizes a b) : IsClosed b.exteriorSurface
  degree {K : BallOperations} {W : Manifold.Collars.OrientedManifold 4} {a : GermDiagram K W} {b}
    (r : Realizes a b) : a.degree = b.degree
  lift_evaluation {K : BallOperations} {W : Manifold.Collars.OrientedManifold 4} {a : GermDiagram K W} {b}
    (r : Realizes a b) : Topology.AlexanderSpanier.FiniteCohomology (TangleCategory.support a.w) ↔ Topology.AlexanderSpanier.FiniteCohomology b.exteriorSurface
  framingCondition {K : BallOperations} {h : PhaseMode} {W : Manifold.Collars.OrientedManifold 4} {a : GermDiagram K W} {b}
    (ha : Admissible h 1 a) (r : Realizes a b) : CompatiblePhase h b.w b.exterior a.u
  exists_diagram {K : BallOperations} {h : PhaseMode} {W : Manifold.Collars.OrientedManifold 4} {p : PhasedDiagram h K (fillingAmbient W)}
    (cp : IsClosed p.diagram.exteriorSurface) : ∃ a, Admissible h 1 a ∧ RepresentsGerms a p
  respectsBallRelations {K : BallOperations} {h : PhaseMode} {W : Manifold.Collars.OrientedManifold 4} {D : BoundaryCondition h W}
    {V : Type} [AddCommGroup V] [Module ℂ V] {f : BallGerm.Generator K D → V}
    (flat : D.L = 1) (rr : ReparamRefl K) (hf : BallGerm.RespectsRelations f) :
    ∃ v, EnhancedSewing.RespectsRelations Subtype.val v ∧ CompatibleEvaluation f v
  respectsRelations {K : BallOperations} {h : PhaseMode} {W : Manifold.Collars.OrientedManifold 4} {D : BoundaryCondition h W}
    {V : Type} [AddCommGroup V] [Module ℂ V] {v : DiagramFamilyBallDiagram K D → V}
    (flat : D.L = 1) (rr : ReparamRefl K) (hv : EnhancedSewing.RespectsRelations Subtype.val v) :
    ∃ f, BallGerm.RespectsRelations f ∧ CompatibleEvaluation f v

variable [BallRealization]

lemma generator_representsGerms (flat : D.L = 1) (a : BallGerm.Generator K D) :
    ∃ p : DiagramFamilyBallDiagram K D, RepresentsGerms a.val p.val ∧ p.val.phase = a.val.u := by
  have ha : Admissible h 1 a.val := flat ▸ a.prop.1
  obtain ⟨b, r⟩ := BallRealization.realize ha
  let p : PhasedDiagram h K (fillingAmbient W) := ⟨b, a.val.u, BallRealization.framingCondition ha r⟩
  have hp : RepresentsGerms a.val p := ⟨r, fun _ _ => rfl⟩
  exact ⟨⟨p, BallRealization.closed ha r, D.change a.prop.2 hp.tail⟩, hp, rfl⟩

lemma representsGerms_ballDiagram (flat : D.L = 1) (p : DiagramFamilyBallDiagram K D) :
    ∃ a : BallGerm.Generator K D, RepresentsGerms a.val p.val := by
  obtain ⟨a, ha, h⟩ := BallRealization.exists_diagram p.prop.1
  exact ⟨⟨a, flat.symm ▸ ha, D.change p.prop.2 h.tail.symm⟩, h⟩

end

end OAI.Geometry.Skein.BallGerm

namespace OAI.Geometry.Skein.BallGerm

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology _root_.Manifold
open Skein TangleCategory EnhancedSewing OAI.Topology.HermitianLine FramedFamily PhasedTangle

variable {K : BallOperations} {h : PhaseMode} {W : Manifold.Collars.OrientedManifold 4}
    {L : W.X → LocalPhases} {D : BoundaryCondition h W}

open scoped ContDiff

section Cone
open RadialCoordinates

private lemma sndT (p : SphereCylinder) :
    mfderiv 𝓘(ℝ, CylinderModel) (𝓡 3) (Prod.snd : SphereCylinder → ThreeSphere) p =
    (show CylinderModel →L[ℝ] Skein.Euclidean 3 from ContinuousLinearMap.snd ℝ ℝ
        (Skein.Euclidean 3)) := by
  have h := mfderiv_snd (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 3) (x := p)
  rw [← modelWithCornersSelf_prod] at h
  exact h

theorem frame_dir (L : FramedLink) (x : AmbientSpace) (p : x ≠ 0) :
    L.cone.frame x = (L.sheet.frame (direction x)).comp (mfderiv (𝓡 4) (𝓡 3) direction x) := by
  have t : x ∈ radial.target := p
  rw [FramedLink.cone, FramedSubmanifold.pushforward_frame _ _ t]
  apply Eq.symm
  rw [show direction = Prod.snd ∘ radial.symm from rfl,
    mfderiv_comp x ?_ (radial.symm.mdifferentiableAt (by simp) t), sndT]
  · ext v : 1; rfl
  apply ContMDiffAt.mdifferentiableAt _ (n:=∞) (by simp)
  change ContMDiffAt 𝓘(ℝ, CylinderModel) (𝓡 3) ∞ (Prod.snd : SphereCylinder → ThreeSphere) _
  suffices h :
      ContMDiff 𝓘(ℝ, CylinderModel) (𝓡 3) ∞ (Prod.snd : SphereCylinder →
          ThreeSphere) from h.contMDiffAt
  rw [modelWithCornersSelf_prod]; exact contMDiff_snd

lemma dir_smul (x : AmbientSpace) {r : ℝ} (hr : 0 < r) :
    direction (r • x) = direction x := by
  by_cases hx : x = 0
  · simp [hx]
  apply Subtype.ext
  rw [direction_val (smul_ne_zero hr.ne' hx), direction_val hx, norm_smul,
      Real.norm_eq_abs, abs_of_pos hr, smul_smul]
  rw [mul_inv_rev, mul_assoc, inv_mul_cancel₀ hr.ne', mul_one]

lemma back_cone (L : FramedLink) (f : AmbientSpace → AmbientSpace)
    (hf : ∀ x, SmoothAt (TangleCategory.Euclidean 4) (TangleCategory.Euclidean 4) f x)
    (hr : ∀ x, ∃ r : ℝ, 0 < r ∧ f x = r • x) :
    pullFrame (TangleCategory.Euclidean 4) (B := TangleCategory.Euclidean 4) f L.cone.frame =
      L.cone.frame := by
  have e : direction ∘ f = direction := by
    funext x; obtain ⟨_, hr, rx⟩ := hr x
    rw [comp_apply, rx, dir_smul x hr]

  funext x
  obtain ⟨r, hr, fx⟩ := hr x
  rw [pullFrame_eq]
  by_cases hx : x = 0
  · subst x
    rw [fx, smul_zero, L.cone.frame_zero_off_support 0 L.zero_not_mem_cone]
    rfl
  have hfx : f x ≠ 0 := by rw [fx]; exact smul_ne_zero hr.ne' hx
  have d := mfderiv_comp x ((smooth_direction hfx).mdifferentiableAt (by simp))
    (show MDifferentiableAt (𝓡 4) (𝓡 4) f x from (hf x).diff)
  rw [e] at d
  rw [frame_dir L _ hfx, frame_dir L _ hx, d, show direction (f x) = direction x from congrFun e x]
  rfl

lemma nice_cone (L : FramedLink) {x : AmbientSpace} (hx : x ≠ 0) :
    RegularFrameAt (TangleCategory.Euclidean 4) L.cone.frame x := by
  by_cases h : x ∈ TangleCategory.support (M := TangleCategory.Euclidean 4) L.cone.frame
  · exact regularFrameAt_of_neat (M := TangleCategory.Euclidean 4)
      (neat_sheet (E := AmbientSpace) (TangleCategory.Euclidean 4).atlas.dim L.cone) x h
  have ho : x ∉ closure L.cone.support := fun hx' =>
    h (L.cone.frame_ne.mpr (L.cone_closed_away_from_zero hx hx'))
  have he : L.cone.frame =ᶠ[𝓝 x] 0 := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds ho] with y hy
    exact L.cone.frame_zero_off_support y (fun hy' => hy (subset_closure hy'))
  exact regularFrameAt_zero.congr he.symm

lemma Cone.regularOffCenter {i : LabeledBall K W} {w : Frame W.toOpenManifold} (h : Cone i w)
    {x} (hx : x ∈ i.body) (hn : x ≠ i.c 0) :
    RegularFrameAt W.toOpenManifold w x := by
  obtain ⟨y, hy, rfl⟩ := hx
  exact (localDiffeoAt_partialDiffeo i.c (i.covers hy)).regular_of_pullback <|
    (nice_cone _ (fun e => hn (congrArg _ e))).congr (h _ hy).symm

lemma Cone.fits {i : LabeledBall K W} {w : Frame W.toOpenManifold} (h : Cone i w) :
    (toGerm i).Fits w :=
  have h0 : (0 : AmbientSpace) ∈ closedDisk 4 := Metric.mem_closedBall_self zero_le_one
  ⟨i.c, rfl, hole_positive _ (i.covers h0), h _ h0⟩

end Cone

open Metric

structure RadialIsotopy (b : ℝ) where
  f : ℝ → AmbientSpace → AmbientSpace
  radial (t x) : ∃ r : ℝ, 0 < r ∧ f t x = r • x
  start : f 0 = id
  inside (t) : f t =ᶠ[𝓝 0] id
  outside (t x) : b ≤ ‖x‖ → f t x = x
  smooth (z) : SmoothAt (R.prod (TangleCategory.Euclidean 4)) (TangleCategory.Euclidean 4) (uncurry f) z
  bij (t) : Bijective (f t)
  positive (t) : Manifold.Orientation.PreservesOrientation standard standard (f t)

lemma RadialIsotopy.cone {b : ℝ} (g : RadialIsotopy b) (t) (L : FramedLink) :
    pullFrame (TangleCategory.Euclidean 4) (B := TangleCategory.Euclidean 4) (g.f t) L.cone.frame =
      L.cone.frame :=
  back_cone L _ (fun x => (g.smooth (t, x)).slice) (g.radial t)

namespace RadialIsotopy

private def scale (p : Manifold.Collars.IncreasingDiffeo) (x : AmbientSpace) := (p ‖x‖ / ‖x‖) • x

private lemma scale_id {p : Manifold.Collars.IncreasingDiffeo} {x : AmbientSpace}
    (h : p ‖x‖ = ‖x‖) :
    scale p x = x := by
  by_cases hx : x = 0
  · simp [scale, hx]
  rw [scale, h, div_self (norm_ne_zero_iff.mpr hx), one_smul]

private lemma scale_inside {p : Manifold.Collars.IncreasingDiffeo} (hp : p.fn =ᶠ[𝓝 0] id) :
    scale p =ᶠ[𝓝 0] id := by
  have h : Tendsto (fun x : AmbientSpace => ‖x‖) (𝓝 0) (𝓝 0) := by
    simpa using (continuousAt_id (x := (0 : AmbientSpace))).norm.tendsto
  exact (h.eventually hp).mono fun _ => scale_id

private lemma scale_sm {p : Manifold.Collars.IncreasingDiffeo} (hp : p.fn =ᶠ[𝓝 0] id) :
    ContDiff ℝ ∞ (scale p) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x; exact contDiffAt_id.congr_of_eventuallyEq (scale_inside hp)
  have h : ContDiffAt ℝ ∞ (fun x : AmbientSpace => ‖x‖) x := contDiffAt_norm ℝ hx
  exact ((p.smooth.contDiffAt.comp x h).div h (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id

private lemma scale_norm {p : Manifold.Collars.IncreasingDiffeo} (hp : p 0 = 0) (x) :
    ‖scale p x‖ = p ‖x‖ := by
  by_cases hx : x = 0
  · simp [scale, hx, hp]
  have h : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have h' : 0 < p ‖x‖ := hp ▸ p.strict h

  rw [scale, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos h' h), div_mul_cancel₀ _ h.ne']

private lemma scale_inverse {p q : Manifold.Collars.IncreasingDiffeo} (hp : p 0 = 0)
    (h : LeftInverse q p) : LeftInverse (scale q) (scale p) := by
  intro x
  by_cases hx : x = 0
  · simp [scale, hx]
  rw [scale, scale_norm hp, scale, h, smul_smul]
  have h : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have h' : 0 < p ‖x‖ := hp ▸ p.strict h
  rw [div_mul_div_comm, mul_comm ‖x‖, div_self (mul_ne_zero h'.ne' h.ne'), one_smul]

private lemma scale_home {p : Manifold.Collars.IncreasingDiffeo} (hp : p.fn =ᶠ[𝓝 0] id) :
    Bijective (scale p) ∧ Manifold.Orientation.PreservesOrientation standard standard
      (scale p) := by
  have hq : p.symm.fn =ᶠ[𝓝 0] id :=
    hp.mono fun x hx => by simpa only [hx,id_eq] using p.left x
  let e : Diffeo (TangleCategory.Euclidean 4) (TangleCategory.Euclidean 4) := {
    toFun := scale p, invFun := scale p.symm
    left_inv := scale_inverse hp.eq_of_nhds p.left
    right_inv := scale_inverse hq.eq_of_nhds p.right
    contMDiff_toFun := (scale_sm hp).contMDiff
    contMDiff_invFun := (scale_sm hq).contMDiff }
  have h0 :=
    ((Manifold.Orientation.PreservesOrientation.identity standard).pointwise 0).germ
      (scale_inside hp).symm
  exact ⟨e.bijective, Manifold.Orientation.positive_of fun x =>
    h0.extend (isPreconnected_univ (α := AmbientSpace)) (fun z _ => localDiffeoAt_diffeo e z) trivial trivial⟩

/-- Compress into a prescribed zero-neighborhood. -/
lemma exists_shrinkInto {b : ℝ} (hb : 1 < b) {s} (hs : s ∈ 𝓝 (0 : AmbientSpace)) :
    ∃ g : RadialIsotopy b, MapsTo (g.f 1) (closedDisk 4) s := by
  obtain ⟨ε, hε, sub⟩ := Metric.mem_nhds_iff.mp hs
  obtain ⟨d, hd, h⟩ := exists_between (lt_min hε zero_lt_one)
  obtain ⟨hdε, hd'⟩ := lt_min_iff.mp h
  let j := Manifold.Collars.IncreasingDiffeo.translate (d-1)
  have hj : j 1 = d := by change 1+(d-1) = d; ring
  obtain ⟨k, l, u, hl, hu, k0, k1⟩ :=
    Manifold.Collars.IncreasingDiffeo.refl.splice j zero_lt_one (hj.symm ▸ hd)
  have h1 : k 1 = d := (k1 1 hu.le).trans hj
  obtain ⟨p, p0, pb⟩ := k.splice' Manifold.Collars.IncreasingDiffeo.refl hb (h1.symm ▸ hd'.trans hb)
  have hp : p.fn =ᶠ[𝓝 0] id := by
    filter_upwards [eventually_lt_nhds hl, eventually_lt_nhds zero_lt_one] with x hx hx'
    exact (p0 x hx'.le).trans (k0 x hx.le)
  let w := Real.smoothTransition
  let q t := Manifold.Collars.IncreasingDiffeo.refl.blend p (w t)
               ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have qe (t x) : q t x = (1-w t) * x + w t * p x := rfl
  have qid (t x) (hx : p x = x) : q t x = x := by rw [qe,hx]; ring
  have q0 (t) : (q t).fn =ᶠ[𝓝 0] id := hp.mono fun x => qid t x

  refine ⟨⟨fun t => scale (q t), ?_, ?_, fun t => scale_inside (q0 t),
           fun t x hx => scale_id (qid t _ (pb _ hx)), ?_,
           fun t => (scale_home (q0 t)).1, fun t => (scale_home (q0 t)).2⟩, ?_⟩
  · intro t x
    by_cases hx : x = 0
    · exact ⟨1, zero_lt_one, by simp [scale, hx]⟩
    have h : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have h0 : q t 0 = 0 := (q0 t).eq_of_nhds
    exact ⟨_, div_pos (h0 ▸ (q t).strict h : 0 < q t ‖x‖) h, rfl⟩
  · funext x; exact scale_id (by simp [qe, w])
  · have e (t x) : scale (q t) x = (1 - w t) • x + w t • scale p x := by
      by_cases hx : x = 0
      · simp [scale, hx]
      rw [scale, qe, scale, add_div, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hx),
          mul_div_assoc, add_smul, smul_smul]
    have hw : ContDiff ℝ ∞ (fun z : ℝ × AmbientSpace => w z.1) :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    have sm : ContDiff ℝ ∞ (Function.uncurry fun t => scale (q t)) := by
      change ContDiff ℝ ∞ (fun z : ℝ × AmbientSpace => scale (q z.1) z.2)
      simp only [e]
      exact ((contDiff_const.sub hw).smul contDiff_snd).add
        (hw.smul ((scale_sm hp).comp contDiff_snd))
    have hm := sm.contMDiff
    rw [← chartedSpaceSelf_prod, modelWithCornersSelf_prod] at hm
    exact smoothAt_of_global hm

  · intro x hx; apply sub
    change scale (q 1) x ∈ ball 0 ε
    rw [mem_ball, dist_zero_right, scale_norm (q0 1).eq_of_nhds]
    have hq : q 1 1 = d := by simp [qe,w,p0 1 le_rfl,h1]
    exact lt_of_le_of_lt ((q 1).mono (by simpa [closedDisk] using hx : ‖x‖ ≤ 1))
      (hq.symm ▸ hdε)

end RadialIsotopy

local instance : Nonempty (TangleCategory.Euclidean 4).X := ⟨0⟩

lemma LabeledGerm.Fits.thicken {i : LabeledGerm K W} {w : Frame W.toOpenManifold}
    (h : i.Fits w) {s} (hs : s ∈ 𝓝 i.center) :
    ∃ j : LabeledBall K W, toGerm j = i ∧ Cone j w ∧ j.body ⊆ s := by
  obtain ⟨c, hc, hp, hf⟩ := h
  have hr : LocalDiffeoAt (TangleCategory.Euclidean 4) W.toOpenManifold c 0 := hp.regular
  obtain ⟨u, hu, hj⟩ := hr.inj
  obtain ⟨v, hsub, hv, hm⟩ := _root_.mem_nhds_iff.mp (show
      ∀ᶠ x in 𝓝 0, x ∈ u ∧ Manifold.Orientation.PreservesOrientationAt standard W.orientation c x ∧
        pullFrame (TangleCategory.Euclidean 4) c w x = i.label.boundaryLink.cone.frame x ∧ c x ∈ s from
      Eventually.and hu (hp.eventually.and (hf.and (hr.continuous (LabeledGerm.center_repr hc ▸ hs)))))
  obtain ⟨g, hg⟩ := RadialIsotopy.exists_shrinkInto one_lt_two (hv.mem_nhds hm)
  let f := g.f 1
  have ps (x) := (g.positive 1).pointwise x
  have sm (x) : SmoothAt (TangleCategory.Euclidean 4) (TangleCategory.Euclidean 4) f x :=
    LocalDiffeoAt.smoothAt (ps x).regular
  have ov := hv.preimage (continuous_iff_continuousAt.mpr fun x => (sm x).continuous)
  have pos x (hx : f x ∈ v) :
      Manifold.Orientation.PreservesOrientationAt standard W.orientation (c ∘ f) x :=
    (ps x).comp (hsub hx).2.1

  let hole : InputBall (fillingAmbient W) := {
    c := openPartialDiffeo ov (fun x hx => (pos x hx).regular)
      (hj.comp (g.bij 1).1.injOn (fun _ hx => (hsub hx).1))
    covers := hg
    pos x hx := ⟨(pos x hx).regular, (pos x hx).preserves⟩ }
  refine ⟨⟨hole, i.label⟩, LabeledGerm.ext ?_ rfl, ?_, ?_⟩
  · exact (ChartGerm.mk_eq.mpr ((g.inside 1).fun_comp c)).trans hc
  · intro x hx
    change pullFrame (TangleCategory.Euclidean 4) (c ∘ f) w =ᶠ[𝓝 x] i.label.boundaryLink.cone.frame
    conv_rhs => rw [← g.cone 1]
    filter_upwards [ov.mem_nhds (hg hx)] with y hy
    rw [← (sm y).pullFrame_comp (LocalDiffeoAt.smoothAt (hsub hy).2.1.regular)]
    exact pullFrame_mono (hsub hy).2.2.1
  · rintro _ ⟨x, hx, rfl⟩; exact (hsub (hg hx)).2.2.2

structure CompatibleBalls (w : Frame W.toOpenManifold) (l : List (LabeledBall K W)) : Prop where
  pair : l.Pairwise LabelledBall.Disjoint
  cone : ∀ i ∈ l, Cone i w

namespace CompatibleBalls

variable {w : Frame W.toOpenManifold} {l r : List (LabeledBall K W)} {i : LabeledBall K W}

lemma nil : CompatibleBalls (K := K) w [] := ⟨.nil, by simp⟩

private lemma iff : CompatibleBalls w l ↔ l.Pairwise LabelledBall.Disjoint ∧ ∀ i ∈ l, Cone i w :=
  ⟨fun h => ⟨h.pair, h.cone⟩, fun h => ⟨h.1, h.2⟩⟩

lemma cons :
    CompatibleBalls w (i :: l) ↔ Cone i w ∧ CompatibleBalls w l ∧ Disjoint i.body (balls l) := by
  simp only [iff, pair_cons, List.forall_mem_cons]
  tauto

lemma append :
    CompatibleBalls w (l ++ r) ↔ CompatibleBalls w l ∧ CompatibleBalls w r ∧
      Disjoint (balls l) (balls r) := by
  simp only [iff, pair_append, List.forall_mem_append]
  tauto

lemma single : CompatibleBalls w [i] ↔ Cone i w := by simp [cons, CompatibleBalls.nil, balls_nil]

lemma perm (h : CompatibleBalls w l) (e : l.Perm r) : CompatibleBalls w r :=
  ⟨(e.pairwise_iff (fun d => Disjoint.symm d)).mp h.pair,
   fun i hi => h.cone i (e.mem_iff.mpr hi)⟩

lemma germ (h : CompatibleBalls w l) {w' : Frame W.toOpenManifold}
    (e : ∀ x ∈ balls l, w =ᶠ[𝓝 x] w') : CompatibleBalls w' l :=
  ⟨h.pair, fun i hi => (h.cone i hi).germ
    (fun x hx => e x (mem_balls.mpr ⟨_, hi, hx⟩))⟩

lemma fits (h : CompatibleBalls w l) : ∀ i ∈ l.map toGerm, i.Fits w := by
  intro i hi; obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
  exact (h.cone j hj).fits

lemma distinctCenters (h : CompatibleBalls w l) : DistinctCenters (l.map toGerm) := by
  induction l with
  | nil => exact .nil
  | cons i l ih =>
    obtain ⟨_, h, d⟩ := cons.mp h
    exact List.nodup_cons.mpr
      ⟨fun hi => disjoint_left.mp d (i.opening_subset (center_toGerm i))
        (openings_subset (centers_toGerms l (mem_centers.mpr hi))), ih h⟩

lemma of_filling (b : TangleCategory.Filling K (fillingAmbient W)) : CompatibleBalls b.w b.list :=
  ⟨b.pair, b.collar⟩

def toFilling (h : CompatibleBalls w l) (hn : Neat (n := 2) W.toOpenManifold w) :
    TangleCategory.Filling K (fillingAmbient W) :=
  ⟨w, hn, l, h.pair, h.cone⟩

lemma thicken {l : List (LabeledGerm K W)} (ha : DistinctCenters l) (hf : ∀ i ∈ l, i.Fits w)
    {s : Set W.X} (hs : IsOpen s) (ht : centers l ⊆ s) :
    ∃ r, CompatibleBalls w r ∧ r.map toGerm = l ∧ balls r ⊆ s := by
  induction l generalizing s with
  | nil => exact ⟨[],CompatibleBalls.nil,rfl,by simp [balls_nil]⟩
  | cons i l ih =>
    obtain ⟨hi, hf⟩ := List.forall_mem_cons.mp hf
    obtain ⟨hn, ha⟩ := List.nodup_cons.mp ha
    rw [← mem_centers] at hn
    rw [centers_cons, insert_subset_iff] at ht
    obtain ⟨j, hj, hc, hs'⟩ := hi.thicken ((hs.sdiff finite_centers.isClosed).mem_nhds ⟨ht.1, hn⟩)
    obtain ⟨r, hr, he, hs''⟩ :=
      ih ha hf (hs.sdiff j.compact_body.isClosed) (fun _ hx => ⟨ht.2 hx, fun hm => (hs' hm).2 hx⟩)
    refine ⟨j :: r, cons.mpr ⟨hc, hr, disjoint_right.mpr (fun _ hx => (hs'' hx).2)⟩,
            by rw [List.map_cons,hj,he], ?_⟩
    rw [balls_cons]
    exact union_subset (fun _ hx => (hs' hx).1) (fun _ hx => (hs'' hx).1)

end CompatibleBalls

lemma admissible_realize {a : GermDiagram K W} (ha : Admissible h L a) : ∃ b, Realizes a b := by
  obtain ⟨_, h, e, _⟩ :=
    CompatibleBalls.thicken ha.distinctCenters ha.fits isOpen_univ (subset_univ _)
  exact ⟨h.toFilling ha.regularOffCenters, rfl, e⟩

lemma Realizes.compatibleBalls {a : GermDiagram K W} {b} (r : Realizes a b) :
    CompatibleBalls a.w b.list :=
  r.frame ▸ CompatibleBalls.of_filling b

end

end OAI.Geometry.Skein.BallGerm

namespace OAI.Geometry.Skein

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting
open Function Set Filter _root_.Topology

open Skein TangleCategory EnhancedSewing PhasedTangle BallGerm

lemma EnhancedSewing.RespectsRelations.pull {W : OrientedAmbient} {K : BallOperations}
    {h : PhaseMode}
    {I J V : Type} [AddCommGroup V] [Module ℂ V]
    {p : I → PhasedDiagram h K W} {v : I → V} (h : EnhancedSewing.RespectsRelations p v)
      (f : J → I) :
    EnhancedSewing.RespectsRelations (p ∘ f) (v ∘ f) where
  isotopy _ _ := h.isotopy _ _
  phaseEquiv _ _ := h.phaseEquiv _ _
  insert _ _ := h.insert _ _
  reparametrize _ _ := h.reparametrize _ _
  gradedSwap _ _ := h.gradedSwap _ _
  linearInLabel _ _ _ := h.linearInLabel _ _ _

namespace BallGerm

variable {K : BallOperations} {h : PhaseMode} {W : Manifold.Collars.OrientedManifold 4}
variable {I : Type}

structure DiagramPresentation (D : BoundaryCondition h W) (p : I → PhasedDiagram h K (fillingAmbient W)) where
  flat : D.L = 1
  valid (i : I) : IsClosed (p i).diagram.exteriorSurface ∧ D.ends (markOfDiagram (p i))
  any : DiagramFamilyBallDiagram K D → I
  spec (a) : p (any a) = a.val
  -- Including this field for convenience.
  uniq (i) : any ⟨p i, valid i⟩ = i

namespace DiagramPresentation

variable {D : BoundaryCondition h W} {p : I → PhasedDiagram h K (fillingAmbient W)}
  (m : DiagramPresentation D p)

abbrev equiv : I ≃ DiagramFamilyBallDiagram K D :=
  ⟨fun i => ⟨_, m.valid i⟩, m.any, m.uniq, fun _ => Subtype.ext (m.spec _)⟩

variable [BallRealization]

include m

theorem to_ballDiagram (a : BallGerm.Generator K D) :
    ∃ i : I, RepresentsGerms a.val (p i) ∧ (p i).phase = a.val.u := by
  obtain ⟨b, hb⟩ := generator_representsGerms m.flat a
  exact ⟨m.any b, m.spec b ▸ hb⟩

theorem to_generator (i : I) :
    ∃ a : BallGerm.Generator K D, RepresentsGerms a.val (p i) :=
  representsGerms_ballDiagram m.flat (m.equiv i)

variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem to_respectsBallRelations (rr : ReparamRefl K) {f : BallGerm.Generator K D → V}
    (hf : BallGerm.RespectsRelations f) :
    ∃ v : I → V, EnhancedSewing.RespectsRelations p v ∧
      ∀ a i, RepresentsGerms a.val (p i) → f a = v i := by
  obtain ⟨v, hv, h⟩ := BallRealization.respectsBallRelations m.flat rr hf
  exact ⟨_, hv.pull m.equiv, fun a i => h a (m.equiv i)⟩

theorem to_respectsRelations (rr : ReparamRefl K) {v : I → V}
    (hv : EnhancedSewing.RespectsRelations p v) :
    ∃ f : BallGerm.Generator K D → V, BallGerm.RespectsRelations f ∧
      ∀ a i, RepresentsGerms a.val (p i) → f a = v i := by
  have g := hv.pull m.any
  have e : p ∘ m.any = Subtype.val := funext m.spec
  rw [e] at g
  obtain ⟨f, hf, h⟩ := BallRealization.respectsRelations m.flat rr g
  exact ⟨f, hf, fun a i he => (h a (m.equiv i) he).trans (congrArg v (m.uniq i))⟩

end DiagramPresentation
end BallGerm

end

end OAI.Geometry.Skein
