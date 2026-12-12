import OAI.Geometry.Skein.DotSliding
import OAI.Geometry.Skein.Khovanov.TwoCircles

/-!
Contraction in the standard disk identifies insertion at the origin with the label itself. The dot
operator sends the disk unit to the chosen label and squares to zero.
-/

namespace OAI.Geometry.Skein.DiskLabels.UnknotLabels

open scoped ContDiff _root_.Manifold _root_.Topology Function Real Matrix
open Function Set Filter _root_.Topology Manifold.PartialDiffeomorph
open Skein DiskReading SeparatingCut CompactIsotopy
noncomputable section

private def cutoff (x : AmbientSpace) := fade ((3/4 : ℝ)^2) ((7/8 : ℝ)^2) (‖x‖^2)

private lemma cutoff_one {x} (i : ‖x‖ ≤ 3/4) : cutoff x = 1 :=
  fade.lower (by norm_num) (by nlinarith [norm_nonneg x])

private lemma cutoff_zero {x} (i : 7/8 ≤ ‖x‖) : cutoff x = 0 :=
  fade.upper (by norm_num) (by nlinarith [norm_nonneg x])

private lemma smooth_cutoff : ContDiff ℝ ∞ cutoff :=
  (fade.smooth _ _).comp (contDiff_norm_sq (𝕜 := ℝ))

private def dilationRatio (t : ℝ) (x : AmbientSpace) :=
  normalFactor (axial x) / normalFactor (Real.exp t • axial x) / Real.exp t

private def factor (t : ℝ) (x : AmbientSpace) : ℝ := 1+ cutoff x * (dilationRatio t x-1)

private def deform (t : ℝ) (x : AmbientSpace) :=
  splitCoordinates.symm (axial x, factor t x • normal x)

private lemma dilationRatio_zero (x) : dilationRatio 0 x = 1 := by
  simp [dilationRatio, (normalFactor_pos _).ne']

private lemma deform_zero (x) : deform 0 x = x := by
  rw [deform, factor, dilationRatio_zero]; simp [←splitCoordinates_apply]

private lemma deform_eq_self {t : ℝ} {x : AmbientSpace} (i : 7/8 ≤ ‖x‖) : deform t x = x := by
  rw [deform, factor, cutoff_zero i]; simp [←splitCoordinates_apply]

private lemma factor_eq_ratio {t : ℝ} (v : 3/4 ≤ Real.exp t) {x : AmbientSpace} (d : normal x = 0) :
    factor t x = dilationRatio t x := by
 unfold factor; by_cases j : ‖x‖ ≤ 3/4; rw [cutoff_one j]; ring
 have a : 1/2 ≤ ‖axial x‖ := by rw [←norm_axial _ d]; linarith
 have b : 1/2 ≤ ‖Real.exp t • axial x‖ := by
   rw [norm_smul_of_nonneg (Real.exp_pos t).le, ←norm_axial x d]; nlinarith
 have i : dilationRatio t x = 1 := by
   rw [dilationRatio, normalFactor_eq_inv a, normalFactor_eq_inv b, norm_smul_of_nonneg (Real.exp_pos t).le]; field_simp [(Real.exp_pos t).ne', (ne_of_gt (lt_of_lt_of_le (show (0 : ℝ) < 1/2 by norm_num) a))]
 rw [i]; ring

private lemma smooth_factor : ContDiff ℝ ∞ (fun p : ℝ×AmbientSpace => factor p.1 p.2) := by
 let m (p : ℝ×AmbientSpace) := axial p.2; have c : ContDiff ℝ ∞ m := axial.contDiff.comp contDiff_snd
 let b (p : ℝ×AmbientSpace) := Real.exp p.1; have p : ContDiff ℝ ∞ b := Real.contDiff_exp.comp contDiff_fst
 have r : ContDiff ℝ ∞ (fun p : ℝ×AmbientSpace => dilationRatio p.1 p.2) :=
   (((smooth_normalFactor.comp c).div (smooth_normalFactor.comp (p.smul c))
         (fun x => (normalFactor_pos _).ne')).div p (fun _ => Real.exp_ne_zero _))
 exact contDiff_const.add ((smooth_cutoff.comp contDiff_snd).mul (r.sub contDiff_const))

lemma smooth_deform : ContMDiff (TimeProductModel AmbientSpace) (𝓡 4) ∞ (uncurry deform) := by
 have p : ContDiff ℝ ∞ (uncurry deform) :=
   splitCoordinates.symm.contDiff.comp ((axial.contDiff.comp contDiff_snd).prodMk
       (smooth_factor.smul (normal.contDiff.comp contDiff_snd)))
 convert! p.contMDiff using 1 <;> first |exact Eq.symm modelWithCornersSelf_prod|exact chartedSpaceSelf_prod

-- Any sufficiently small negative t.
private lemma exists_disk_contraction :
    ∃ (t : ℝ), t < 0 ∧ 3/4 ≤ Real.exp t ∧ ∃ (f : AmbientSpace≃ₘ[ℝ] AmbientSpace),
  ℬ.PreservesOrientation ℬ f.toPartialDiffeomorph ∧ ∀ x, f x = deform t x := by
 let h := SmallDeformation.realize (a := uncurry deform) (t := 0) (K := unitBall) (isCompact_closedBall ..) (fun x => Eventually.of_forall (fun y => smooth_deform y)) deform_zero (fun t x p => deform_eq_self (by have i : ¬‖x‖ < 1 := fun h => p (mem_closedBall_zero_iff.mpr h.le); linarith))
 obtain ⟨t, r, e, j⟩ :=
   Filter.nonempty_of_mem (inter_mem (self_mem_nhdsWithin : Iio 0 ∈ 𝓝[<] (0 : ℝ))
       (inter_mem (mem_nhdsWithin_of_mem_nhds h) (mem_nhdsWithin_of_mem_nhds
           (Real.continuous_exp.continuousAt.eventually (lt_mem_nhds (show 3/4 <
           Real.exp 0 by norm_num))))))
 obtain ⟨f, γ, k, l⟩ := e; exact ⟨t, r, (show _ < _ from j).le, f, γ.ends ▸ positive_step ℬ γ 1, fun x => (by rw [←γ.ends, l, smoothInterpolate_one]; rfl)⟩

private lemma preservesFrame {t : ℝ} (v : 3/4 ≤ Real.exp t) {f : AmbientSpace≃ₘ[ℝ] AmbientSpace}
    (u : ∀ x, f x = deform t x) :
    ∀ x, PullsFrame (f.toPartialDiffeomorph.trans (roundPort t).chart) framedPlane x := by
 let c := f.toPartialDiffeomorph.trans (roundPort t).chart
 have b (x : AmbientSpace) :
     axial (c x) = Real.exp t • axial x ∧ normal (c x) = Real.exp t • factor t x • normal x := by
   change axial (Real.exp t • f x) = _ ∧ normal (Real.exp t • f x) = _
   rw [u, map_smul, map_smul, deform, axial_split_symm, normal_split_symm]; exact ⟨rfl, rfl⟩
 have w (x:AmbientSpace) (i:normal x=0) : f x=x := by rw [u,deform,i,smul_zero,←i,←splitCoordinates_apply,splitCoordinates.symm_apply_apply]
 intro x; by_cases i : normal x = 0
 · have m : normal (c x)=0 := by rw [(b x).2,i]; simp
   change PullsFrame c framedPlane x
   have d : fderiv ℝ (normal ∘ c) x = (Real.exp t * factor t x) • normal := by
      let g (x : AmbientSpace) := Real.exp t * factor t x
      have k : ContDiff ℝ ∞ g :=
        contDiff_const.mul (smooth_factor.comp (f := fun x : AmbientSpace => (t, x))
            (contDiff_const.prodMk contDiff_id))
      rw [show normal ∘ c = fun x : AmbientSpace => g x • normal x from funext
          (fun x => ((b x).2).trans (smul_smul ..))]
      exact ((k.differentiable (by simp) x).hasFDerivAt.smul normal.hasFDerivAt).fderiv.trans (by rw [i]; simp; rfl)
   have q := mdifferentiableAt_iff_differentiableAt.mp (c.mdifferentiableAt (x := x) (by simp) (by trivial))
   rw [fderiv_comp _ normal.differentiableAt q, normal.fderiv] at d
   rw [PullsFrame, framedPlane_frame m, framedPlane_frame i, ContinuousLinearMap.smul_comp, tangent,
       mfderiv_eq_fderiv, d, smul_smul, factor_eq_ratio v i, dilationRatio, (b x).1]
   rw [show normalFactor (Real.exp t • axial x) * (Real.exp t * (_ / _ / _)) = normalFactor (axial x) from ?_];
   field_simp [(normalFactor_pos _).ne', Real.exp_ne_zero]
 have p := framedPlane.frame_zero_off_support _ (mt framedPlane_on.mp i)
 have j : c x ∉ framedPlane.support := by
    intro k; have T : normal (f x) = 0 := smul_eq_zero.mp (show Real.exp t • normal (f x) = 0 from (map_smul normal (Real.exp t) (f x)).symm.trans (framedPlane_on.mp k))|>.resolve_left (Real.exp_ne_zero _)
    have q : f x = x := f.injective (w (f x) T); exact i ((congrArg normal q).symm.trans T)
 unfold PullsFrame; rw [show _ = _ from framedPlane.frame_zero_off_support _ j, framedPlane.frame_zero_off_support _ (mt framedPlane_on.mp i), ContinuousLinearMap.zero_comp]

open Puncture Puncture.BoundaryValue
open EulerShift
variable {H : BallOperations}
local notation "U" => diskFilling (H:=H)
lemma insertionValue_disk (s : EvaluationLaws H) (i : Reparametrization.PreservesIdentity H)
    (y : H.Label unknot (0, 1)) :
    insertionValue (diskFilling (H := H)) s _ y 0 = includeLabel H unknot _ y := by
 obtain ⟨t, v, q, f, w, d⟩ := exists_disk_contraction
 let c := f.toPartialDiffeomorph.trans (roundPort t).chart
 have e (x : AmbientSpace) (h : 7/8 ≤ ‖x‖) : f x = x := (d _).trans (deform_eq_self h)
 have h (x : AmbientSpace) (s : x ∈ unitSphere 4) : c x = (roundPort t).chart x := by
   change (roundPort t).chart (f x) = _; rw [e]; rw [show ‖x‖ = 1 from mem_sphere_zero_iff_norm.mp s]; norm_num
 have j (x) : x ∈ disk 4 ↔ f x ∈ disk 4 := by
   have U' (x : AmbientSpace) (q : x ∉ disk 4) : f x = x := e x (by have v : ¬ ‖x‖ < 1 := mt mem_ball_zero_iff.mpr q; linarith)
   constructor
   · by_contra! a; have j : f x = x := f.injective (U' _ a.2); exact a.2 (by rw [j]; exact a.1)
   intro t; by_contra h; rw [U' _ h] at t; contradiction
 have k : f '' disk 4 = disk 4 := by
   ext x; obtain ⟨x, rfl⟩ := f.surjective x; change f x ∈ (f '' _) ↔ f x ∈ _; rw [(show Injective f from f.injective).mem_set_image]; exact j x
 let B : EmbeddedBall ℬ :=
   ⟨c, fun _ _ => ⟨trivial, trivial⟩, ℬ.preservesOrientation_comp w
       (roundPort t).preserves_orientation⟩
 have T : B.Reparametrization (roundPort t) (LinkEquiv.refl unknot).map := by
   have I : B.inside = (roundPort t).inside := by
     change (roundPort t).chart ∘ (f : AmbientSpace→AmbientSpace) '' disk 4 = _; rw [image_comp, k]; rfl
   refine ⟨?_, I, fun x => h x x.prop⟩
   rw [B.body_eq, (roundPort t).body_eq, I]; exact congrArg _ (show B.boundary = (roundPort t).boundary from EqOn.image_eq h)
 have p : FramedBall (diskFilling (H := H)).sheet (usable U) B := by
   constructor
   · change B.body ⊆ disk 4 \ holeBodies ([] : List (DiskReading.Slot H)); rw [T.body, body_roundPort, show holeBodies ([] : List (DiskReading.Slot H))=∅ from (by simp [holeBodies]), sdiff_empty]; exact Metric.closedBall_subset_ball (Real.exp_lt_one_iff.mpr v)
   exact fun _ _ => Eventually.of_forall (preservesFrame q d)
 rw [show (0 : AmbientSpace) = B.center ℬ from ((congrArg (roundPort t).chart (show f 0 = 0 from (by rw [d, deform, map_zero, map_zero, smul_zero]; exact splitCoordinates.symm.map_zero))).trans (roundPort_center t)).symm, insertionValue_eq_evaluation _ s _ y p]
 let R : DiskReading.Filling H unknot := insertLabel U p y

 have l (x : AmbientSpace) (h : x ∉ B.inside) : R.sheet.frame x = unknot.cone.frame x := by
   apply (p.patch_out h).self_of_nhds.trans (b := framedPlane.frame x); apply framedPlane_eq_cone; rw [T.inside, inside_roundPort] at h
   exact le_trans (by linarith : (1 : ℝ)/2 ≤ Real.exp t) (le_of_not_gt (mt mem_ball_zero_iff.mpr h))
 have a : IsCompact ((unknot.cone.support∩ (roundPort t).insideᶜ)∩closedDisk 4) := by
   suffices R.body = ((unknot.cone.support∩ (roundPort t).insideᶜ)∩closedDisk
         4) from this ▸ R.body_compact
   rw [← T.inside]; unfold Filling.body; rw [show slotInteriors R.holes = B.inside from (show slotInteriors ([⟨B, unknot, (0, 1), y⟩] : List (DiskReading.Slot H)) = B.inside from slotInteriors_one _)]; ext x
   simp only [mem_inter_iff, mem_compl_iff, ← FramedSubmanifold.frame_ne]; by_cases b : x ∈ B.inside; simp [b]; rw [l x b]
 let P : DiskReading.Filling H unknot :=
                         { holes := [⟨roundPort t, unknot, (0, 1), y⟩]
                           sheet := unknot.cone
                           valid := by
                             constructor
                             · simp
                             · intro i h; rw [List.mem_singleton.mp h]; exact T.body ▸ (p.body_subset.trans sdiff_subset)
                             · intro i h; rw [List.mem_singleton.mp h]; refine ⟨?_, ?_⟩; change (roundPort t).center ℬ ∉ unknot.cone.support; rw [roundPort_center]; exact unknot.zero_not_mem_cone
                               intro z v i; refine Eventually.of_forall (fun m => ?_); change (unknot.cone.frame _).comp ((ofLinearEquiv (radialDilation t)).tangent _) = _; rw [tangent_ofLinearEquiv]; exact cyl_pull _ _ _
                             · exact fun _ _ => EventuallyEq.rfl
                             rw [slotInteriors_one]; exact a }
 refine Eq.trans (b := P.evaluation) (s.reparam (f := R) ⟨.cons ⟨LinkEquiv.refl _, T, ?_⟩ .nil, ?_⟩)
   (s.id t P (0, 1) y v rfl rfl)
 · change (⟨roundPort t, unknot, (0, 1), y⟩ : DiskReading.Slot H) = ⟨_, _, _, H.reparam (LinkEquiv.refl unknot) _ y⟩; rw [i]; rfl
 intro x i; exact l x ((show slotInteriors R.holes = B.inside from slotInteriors_one _) ▸ i)

private lemma isPreconnected_disk : IsPreconnected (framedPlane.support∩unitBall) := by
 rw [show framedPlane.support = normal ⁻¹' {0} from Set.ext fun _ => framedPlane_on]
 exact (((convex_singleton (0 : Euclidean 2)).linear_preimage normal.toLinearMap).inter
     (convex_closedBall _ _)).isPreconnected

lemma insert_eq_label (s : EvaluationLaws H) (i : Reparametrization.PreservesIdentity H)
    (h : HasEulerShift H) (y : H.Label unknot (0, 1)) {z : ThreeSphere}
    (t : z ∈ unknot.sheet.support) :
    (DotInsertion.dot s h y).onTotal _ z ((U).evaluation) = includeLabel H unknot _ y := by
 rw [← DotNaturality.insertionValue_eq_dot s h (diskFilling ..) y z t, ←insertionValue_disk s i y]; refine insertionValue_constant U s (0, 1) y (A := framedPlane.support∩closedDisk 4) diskFilling_body.ge isPreconnected_disk (diskFilling_body ▸ DotNaturality.rim_mem_body U t) ⟨framedPlane_on.mpr (map_zero _), by simp [closedDisk]⟩

end

end OAI.Geometry.Skein.DiskLabels.UnknotLabels

namespace OAI.Geometry.Skein.DiskLabels.UnknotLabels

open scoped ContDiff _root_.Manifold _root_.Topology Function Real Matrix DirectSum
open Function Set Filter _root_.Topology Manifold.PartialDiffeomorph
open Skein DiskReading SeparatingCut
open Khovanov

noncomputable section

open EulerShift SphereCharts Khovanov.PlanarDiagram Khovanov.PlanarDiagram.ColumnSubdivision
  Khovanov.PlanarDiagram.ColumnSubdivision.Resolution
  Khovanov.PlanarDiagram.ColumnSubdivision.Resolution.Framing
open _root_.OAI.Geometry.Skein.ProductCharts (axes)

private lemma unknot_subset_target : unknot.sheet.support ⊆ SphereCharts.stereographic.target := by
 intro x p; change SphereCharts.height x < 1; rw [height_apply, unknot_on.mp p]; change (0 : ℝ) < 1; norm_num

private def picture : LinkChart unknot := ⟨SphereCharts.stereographic, rfl, unknot_subset_target⟩

lemma mem_diagram_support (x : SphereCharts.HorizontalSpace) :
    x ∈ picture.drawing.support ↔ ‖x.1‖ = 1 ∧ x.2 = 0 := by
 rw [picture.drawing_mem, unknot_on]
 have e : (picture.f x).val = combine _ _ := SphereCharts.inverseProject_apply x
 change normal (↑(SphereCharts.inverseProject x) : AmbientSpace) = 0 ↔ _; rw [SphereCharts.inverseProject_apply x]; rw [combine, normal_split_symm]; change axes.symm ((SphereCharts.normSq x-1)/(SphereCharts.normSq x+1), ( (2/(SphereCharts.normSq x+1)) • x).2) = 0 ↔ _
 have j : 2/(SphereCharts.normSq x+1) ≠ 0 :=
   ne_of_gt (div_pos (by norm_num) (lt_of_lt_of_le (by norm_num) (le_add_of_nonneg_left
           (normSq_nonneg x))))
 have k : SphereCharts.normSq x+1≠0:= by linarith [normSq_nonneg x]
 rw [axes.symm.map_eq_zero_iff, Prod.ext_iff]; change (_ = 0 ∧ 2/(SphereCharts.normSq x+1)*x.2 = 0) ↔ _
 rw [div_eq_zero_iff, mul_eq_zero, or_iff_left k, or_iff_right j, sub_eq_zero]; apply and_congr_left; intro v; unfold normSq; rw [v]; constructor<;> (intro p; nlinarith [norm_nonneg x.1])
-- Heading at every point in this chart.
private lemma frame_normal {x : SphereCharts.HorizontalSpace} (i : x ∈ picture.drawing.support) :
    picture.drawing.frame x verticalVector = axes.symm (0, 1) := by
 let g := SphereCharts.stereographic
 let Y : ℝ→SphereCharts.HorizontalSpace := fun t => (x.1, t)
 have y := (mem_diagram_support _).mp i; have d : Y 0 = x := Prod.ext rfl y.2.symm
 have t : ∀ v : ℝ, latitude (g (Y v)) = axes.symm ((v^2)/(2+v^2), 2/(2+v^2)*v) := by
   intro v; unfold latitude; rw [SphereCharts.stereographic_apply, inverseProject_apply]; rw [combine, normal_split_symm]; change axes.symm ((normSq (Y v)-1)/(normSq (Y v)+1), 2/(normSq (Y v)+1)*v) = _
   apply congrArg axes.symm; rw [show normSq (Y v) = 1+v^2 from (by change ‖x.1‖^2+_ = _; rw [y.1]; ring)]; congr 1 <;> ring
 have H : mfderiv (𝓡 3) (𝓡 2) latitude (g x) (g.tangent x verticalVector) = axes.symm (0, 1) := by
   let P := latitude ∘ g
   have j :=
     mfderiv_comp (g := latitude) x (smooth_latitude.mdifferentiable (by simp) _)
       (g.mdifferentiableAt (by simp) (show x ∈ _ from trivial))
   rw [mfderiv_eq_fderiv] at j
   change ( (mfderiv (𝓡 3) (𝓡 2) latitude _).comp _) verticalVector = _
   rw (transparency := .default) [←j]; have v : DifferentiableAt ℝ P x := mdifferentiableAt_iff_differentiableAt.mp ((smooth_latitude.mdifferentiable (by simp) _).comp x (g.mdifferentiableAt (by simp) (show x ∈ _ from trivial)))
   have w : HasDerivAt Y verticalVector 0 :=
     (hasDerivAt_const (x := (0 : ℝ)) x.1).prodMk (hasDerivAt_id' (0 : ℝ))
   refine HasDerivAt.unique ?_ (x := (0 : ℝ)) (f := P ∘ Y) ?_
   · have h : HasDerivAt (P ∘ Y) (fderiv ℝ P x verticalVector) 0 := by
       refine HasFDerivAt.comp_hasDerivAt 0 ?_ w; rw [d]; exact v.hasFDerivAt
     exact h
   rw [show P ∘ Y = (axes.symm ∘ fun v : ℝ => ((v^2)/(2+v^2), 2/(2+v^2)*v)) from funext t]
   let m := fun v : ℝ => (v^2)/(2+v^2); let n := fun v : ℝ => 2/(2+v^2)*v
   have e : HasDerivAt m 0 0 := by
      have R := (hasDerivAt_id' (0 : ℝ)).pow 2; unfold m; convert! (R.div ((hasDerivAt_const (x := (0 : ℝ)) (2 : ℝ)).add R) (by norm_num)) using 1; norm_num
   have u : HasDerivAt n 1 0 := by
      unfold n; convert! ((HasDerivAt.div (hasDerivAt_const (x := (0 : ℝ)) (2 : ℝ)) ((hasDerivAt_const (x := (0 : ℝ)) (2 : ℝ)).add ((hasDerivAt_id' (0 : ℝ)).pow 2)) (by norm_num)).mul (hasDerivAt_id' (0 : ℝ))) using 1; norm_num
   exact axes.symm.hasFDerivAt.comp_hasDerivAt _ (e.prodMk u)
 rw [show picture.drawing = unknot.sheet.pushforward g.symm from rfl,
     FramedSubmanifold.pushforward_frame _ _ (by trivial)]
 have t0 : unknot.sheet.frame (g x) = mfderiv (𝓡 3) (𝓡 2) latitude (g x) :=
   ite_eq_left ((picture.drawing_mem x).mp i)
 change unknot.sheet.frame (g x) (g.tangent x _) = _; exact (DFunLike.congr_fun t0 _).trans H

private lemma diagram_crossingFree : picture.TrivialDiagram := by
 have v : axes.symm ((0:ℝ),(1:ℝ))≠0 := by simp
 have i : InjOn RegularProjection.XY picture.drawing.support :=
   fun _ a _ b y => Prod.ext y ((mem_diagram_support _|>.1 a).2.trans
       (mem_diagram_support _|>.1 b).2.symm)
 exact ⟨i, picture.regular_of_injective i (fun x a => fun h => v ((complexEquiv.map_eq_zero_iff).1
         ((congrArg complexEquiv (frame_normal a)).symm.trans h))),
     fun T m p x k y b => (congrArg complexEquiv (frame_normal (m k))).trans
     ((congrArg complexEquiv (frame_normal (m b))).symm)⟩

variable (F : DiagramChoice) (G : F.BallOperations)
local notation "T" => F unknot
lemma projection_crossingFree : (F unknot).chart.TrivialDiagram :=
  (T).prefersTrivialDiagram _ diagram_crossingFree

-- Exactly one component.
private def equator (z : Circle) : SphereCharts.HorizontalSpace := (z, 0)

lemma equator_mem_support (z : Circle) : equator z ∈ picture.drawing.support :=
  (mem_diagram_support ..).2 ⟨Circle.norm_coe _, rfl⟩

lemma range_eq_support : range (picture.f ∘ equator) = unknot.sheet.support := by
 rw [← picture.drawing_range, range_comp]; congr 1; ext x
 refine ⟨?_, ?_⟩
 · rintro ⟨p, rfl⟩; exact equator_mem_support _
 intro i; refine ⟨(show Circle from ⟨x.1, mem_sphere_zero_iff_norm.mpr (mem_diagram_support x|>.mp i).1⟩), Prod.ext rfl (mem_diagram_support x|>.mp i).2.symm⟩

lemma on_unknot (x : Circle) : SphereCharts.stereographic (equator x) ∈ unknot.sheet.support :=
  range_eq_support ▸ mem_range_self x

abbrev basePoint := picture.f (equator 1)

lemma basePoint_mem : basePoint ∈ unknot.sheet.support := on_unknot _

lemma connected : IsPreconnected unknot.sheet.support := by
 have p : Continuous picture.f :=
   continuousOn_univ.mp (picture.source_eq_univ ▸ picture.f.continuousOn)
 rw [←range_eq_support]; exact isPreconnected_range (p.comp (show Continuous equator from (by unfold equator; fun_prop)))

private abbrev Diagram (A : DiagramChoice) := (A unknot).Component

private def component := (F unknot).componentAt basePoint basePoint_mem

private lemma component_unique (t : UnknotLabels.Diagram F) : t = component F := by
 obtain ⟨x, p⟩ := (F unknot).componentSet_nonempty t
 exact (F unknot).same_componentSet p ((T).preconnected_subset basePoint basePoint_mem Subset.rfl
     basePoint_mem connected x ((T).componentSet_sub _ p))

local notation "K" => Diagram.normalizedCube T
local notation "E" => Diagram.projection T
local notation "π₀" => Diagram.crossingCount_zero T (projection_crossingFree F)
-- Produce two nonzero graded λ's.
private abbrev cube := Resolution.cube E

private abbrev LoopIndex := Orbit ((Resolution.cube E).permutation ∅)

private def circleIndex : LoopIndex F :=
  (componentEquiv E (Diagram.crossingCount_zero _ (projection_crossingFree F)) ∅).symm (component F)
private local instance subsingleton_loop : Subsingleton (LoopIndex F) := ⟨fun _ _=> (componentEquiv E π₀ ∅).injective ((component_unique F _).trans (component_unique F _).symm)⟩
private def constantState (b : Bool) : Khovanov.Cube.State (Resolution.cube E) := ⟨∅, fun _ => b⟩

lemma grade_constantState (b) :
    (F unknot).normalizedCube.gr (constantState F b) = (0, Khovanov.Frobenius.quantumDegree b) := by
 rw [NormalizedCube.no_shifts K (Diagram.crossingCount_zero _ (projection_crossingFree F)) (Diagram.framingShift_zero _ (projection_crossingFree F))]; refine Prod.ext rfl ?_
 change ∑ i : LoopIndex F, Khovanov.Frobenius.quantumDegree b = _
 rw [Fintype.sum_eq_single (circleIndex F)]; exact fun x h => (h (Subsingleton.elim ..)).elim

private lemma exists_constantState (x : (UnknotLabels.cube F).State) :
    ∃ b, x = constantState F b := by
 let e := π₀; obtain ⟨i, k⟩ := x; let : IsEmpty (Fin (crossingCount E)) := e ▸ inferInstanceAs (IsEmpty (Fin 0)); obtain rfl : i=∅ := Subsingleton.elim ..
 let d : (UnknotLabels.cube F).StateLabel ∅ := k; use d (circleIndex F)
 refine congrArg (fun x : (UnknotLabels.cube F).StateLabel ∅=> (⟨_, x⟩ : (UnknotLabels.cube F).State)) (funext fun x => ?_); exact congrArg d (Subsingleton.elim ..)

private def basisAt (b) := (K).toClass ( (K).basisCycle π₀ (constantState F b))

private lemma basis_ne_zero (b) : basisAt F b ≠ 0 := by
 intro e; have m : ((K).basisCycle π₀ (constantState F b)) ∈ (⊥:Submodule ℂ _) := ((K).boundaries_eq_bot π₀ _) ▸ ((Submodule.Quotient.mk_eq_zero _).1 e : ((K).basisCycle π₀ (constantState F b)) ∈ (K).boundaries _)
 have a := Submodule.mem_bot ℂ|>.1 m
 have v := congrArg (fun (x : (K).cycles ((K).gr (constantState F b))) => x.val (constantState F b)) a; simp [NormalizedCube.basisCycle, NormalizedCube.basis] at v

lemma exists_basis_multiple (b) (x : (F unknot).normalizedCube.homology
      ((F unknot).normalizedCube.gr (constantState F b))) :
    ∃ c : ℂ, x = c • basisAt F b := by
 obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
 let y := (K).basisCycle π₀ (constantState F b); let c := x.val (constantState F b)
 suffices e:x=c • y by use c; exact (congrArg (K|>.boundaries (_)|>.mkQ) e).trans (map_smul _ _ y)
 apply Subtype.ext; funext i; obtain ⟨t, rfl⟩ := exists_constantState F i; change _ = c* NormalizedCube.basis _ _ _
 by_cases p : b = t
 · subst t; simp [c, NormalizedCube.basis]
 have j : (K).gr (constantState F t) ≠ (K).gr (constantState F b) := by
   rw [grade_constantState, grade_constantState]; cases b <;> cases t <;> simp_all [Khovanov.Frobenius.quantumDegree]
 rw [x.prop.2 _ j]; simp [NormalizedCube.basis, show constantState F t ≠ _ from (fun m => j (congrArg (NormalizedCube.gr K) m) : constantState F t ≠ constantState F b)]

abbrev labelSystem := F.labels G

lemma exists_basis (b : Bool) :
    ∃ y : (labelSystem F G).Label unknot (0, Frobenius.quantumDegree b), y ≠ 0 ∧ ∀ v, ∃ r : ℂ,
      v = r • y := by
 let p := grade_constantState F b
 change ∃ y : (K).homology (0, Frobenius.quantumDegree b), _
 rw [←p]; exact ⟨basisAt F b, basis_ne_zero F b, exists_basis_multiple F b⟩

def dotLabel : (labelSystem F G).Label unknot (0, 1) := (exists_basis F G true).choose

lemma dotLabel_ne_zero : dotLabel F G ≠ 0 := (exists_basis F G true).choose_spec.1

lemma exists_dotLabel_multiple (x : (labelSystem F G).Label unknot (0, 1)) :
    ∃ r : ℂ, x = r • dotLabel F G :=
  (exists_basis F G true).choose_spec.2 x

lemma subsingleton_of_grade_ne {j : Bidegree} (i : j ≠ (0, 1)) (v : j ≠ (0, -1)) :
    Subsingleton ((labelSystem F G).Label unknot j) := by
 have p : j∉ (K).degrees := by intro p; obtain ⟨x,m,rfl⟩:=Finset.mem_image.mp p; obtain ⟨t,z⟩:=exists_constantState F x; rw [z,grade_constantState] at i v; cases t; exacts [v rfl,i rfl]
 change Subsingleton ((K).homology j); exact ⟨fun x y => ((K).zero_off_support p x).trans ((K).zero_off_support p y).symm⟩

open DotInsertion Substitution
variable (s : EvaluationLaws (labelSystem F G))

def mark := dot s (F.euler G) (dotLabel F G)

def diskValue (F : DiagramChoice) (G : DiagramChoice.BallOperations F) :=
  Filling.evaluation (diskFilling (H := labelSystem F G))

lemma diskValue_homogeneous :
    diskValue F G ∈ LinearMap.range (includeLabel (labelSystem F G) unknot (0, -1)) := by
 let U := diskFilling (H := labelSystem F G); have p (i j : Bidegree) (k : i = j) (x : (labelSystem F G).Label unknot i) : includeLabel _ _ _ x ∈ LinearMap.range (includeLabel _ _ j) := k ▸ LinearMap.mem_range_self _ x
 exact p U.degree _ (diskFilling_degree (F.euler G)) U.label

def unitLabel : (labelSystem F G).Label unknot (0, -1) := (diskValue_homogeneous F G).choose

@[simp] lemma unitLabel_eq_diskValue :
    includeLabel (labelSystem F G) unknot (0, -1) (unitLabel F G) = diskValue F G :=
  (diskValue_homogeneous F G).choose_spec

lemma dot_diskValue {x} (i : x ∈ unknot.sheet.support) :
    (mark F G s).onTotal unknot x (diskValue F G) = includeLabel (labelSystem F G) unknot _
      (dotLabel F G) :=
  insert_eq_label s (F.preservesIdentity G) (F.euler G) _ i

lemma dot_unit {x} (i : x ∈ unknot.sheet.support) :
    (mark F G s).dot unknot x (0, -1) (unitLabel F G) = dotLabel F G := by
 have e := dot_diskValue F G s i
 rw [←unitLabel_eq_diskValue, DotAction.onTotal_includeLabel] at e
 exact (show Injective (includeLabel (labelSystem F G) unknot (0,
         1)) from DFinsupp.single_injective) e
include s
lemma unitLabel_ne_zero : unitLabel F G ≠ 0 :=
  fun t => by have k := dot_unit F G s basePoint_mem; rw [t, map_zero] at k; exact dotLabel_ne_zero F G k.symm

lemma exists_unitLabel_multiple (x : (labelSystem F G).Label unknot (0, -1)) :
    ∃ c : ℂ, x = c • unitLabel F G := by
 obtain ⟨v, i, d⟩ := exists_basis F G false; obtain ⟨j, t⟩ := d (unitLabel F G); obtain ⟨a, r⟩ := d x
 have u : j≠0:= by intro p; apply unitLabel_ne_zero F G s; rw [t,p,zero_smul]; rfl
 refine ⟨a/j, Eq.trans r ?_⟩; rw (transparency := .default) [t, smul_smul, div_mul_cancel₀ a u]; rfl

lemma dot_dot (x : ThreeSphere) : (mark F G s).dot unknot x (0, 1) (dotLabel F G) = 0 := by
 let := subsingleton_of_grade_ne F G (j := dotDegree (0, 1)) (by decide) (by decide); exact Subsingleton.elim ..

end

end OAI.Geometry.Skein.DiskLabels.UnknotLabels
