import OAI.Geometry.Manifold.ProductCoordinates
import OAI.Geometry.Skein.PlanarDisk
import OAI.LinearAlgebra.PositiveDet.Plane

/-!
Local motions of disks extend to surface-preserving isotopies. Flattening the framed surface
provides a disk chart near any interior point.
-/

/-! ## Surface-preserving disk motions -/

namespace OAI.Geometry.Skein.DiskLabels.ChartPath

open scoped ContDiff _root_.Manifold _root_.Topology Function Real
open Function Set Filter _root_.Topology Manifold.PartialDiffeomorph
open Skein DiskReading SeparatingCut CompactIsotopy

noncomputable section

abbrev LocalChart := Manifold.SmoothPartialEquiv AmbientSpace AmbientSpace AmbientSpace AmbientSpace

abbrev Surface := FramedSubmanifold AmbientSpace AmbientSpace 2

variable (p q : Surface) (c : ℝ → LocalChart) (V K W : Set AmbientSpace)

structure FramedPath : Prop extends ChartFamily c V where
 frame_comp_tangent : ∀ t x, x ∈ V → (q.frame (c t x)).comp ((c t).tangent x) = p.frame x

variable {p q c V K W}
-- Converted time smoothness to plain Euclidean.
private lemma contMDiffAt_iff (f : ℝ×AmbientSpace→ AmbientSpace) (p : ℝ×AmbientSpace) :
    ContMDiffAt (TimeProductModel AmbientSpace) (𝓡 4) ∞ f p ↔ ContDiffAt ℝ ∞ f p := by
 rw [←contMDiffAt_iff_contDiffAt]; constructor <;> intro v <;> (convert! v using 1) <;> first | exact Eq.symm modelWithCornersSelf_prod| exact modelWithCornersSelf_prod | exact chartedSpaceSelf_prod | exact chartedSpaceSelf_prod.symm

namespace FramedPath
variable (r : FramedPath p q c V)
include r
lemma mem_support_iff {a} {x : AmbientSpace} (j : x ∈ V) : c a x ∈ q.support ↔ x ∈ p.support := by
 rw [←p.frame_ne, ← r.frame_comp_tangent a _ j]; constructor
 · intro s h; apply (q.frame_ne.mpr s); apply ContinuousLinearMap.ext; intro v; obtain ⟨v, k⟩ := ((c a).tangentIso (r.subset_source a j)).surjective v; rw [← k]; exact DFunLike.congr_fun h v
 intro t; by_contra h; rw [q.frame_zero_off_support _ h, ContinuousLinearMap.zero_comp] at t; contradiction

omit r in
lemma frame_comp_velocity {f : ℝ→AmbientSpace} {t : ℝ} (p : DifferentiableAt ℝ f t)
    (e : ∀ᶠ s in 𝓝 t, f s ∈ q.support) :
    (q.frame (f t)).comp (fderiv ℝ f t) = 0 := by
 obtain ⟨c, j, i⟩ := q.exists_flattening_chart (f t) e.self_of_nhds
 let g : ℝ→ NormalPlane := (Skein.normalProjection 2) ∘ ((c : AmbientSpace→SplitSpace) ∘ f)
 have u : g=ᶠ[𝓝 t] 0 :=
   ((e).and (p.continuousAt.eventually (c.open_source.eventually_mem j))).mono fun x
     k => (i _ k.2).1.mpr k.1
 have d := mdifferentiableAt_iff_differentiableAt.mp (c.mdifferentiableAt (by simp) j)
 have a :=
   ( (Skein.normalProjection 2).hasFDerivAt.comp t (d.hasFDerivAt.comp t p.hasFDerivAt)).fderiv
 rw [(i _ j).2 e.self_of_nhds]; rw [tangent, mfderiv_eq_fderiv, ContinuousLinearMap.comp_assoc]
 exact a.symm.trans ((u.fderiv_eq).trans (fderiv_const_apply _))

-- Near pulled via all charts.
variable (t : ℝ) (ρ : AmbientSpace→ℝ) (d : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ρ)
    (w : ∀ x ∉ c t '' V, ∀ᶠ y in 𝓝 x, ρ y = 0) (s : ℝ)

private def transition (c : ℝ→LocalChart) V t ρ s :=
  fun x : AmbientSpace => ChartFamily.interpolate c V t ρ (s, x)
include d w
lemma transition_preserves_frame (x : AmbientSpace) :
    (q.frame (transition c V t ρ s x)).comp (fderiv ℝ (transition c V t ρ s) x) = q.frame x := by
 let F := transition c V t ρ s
 by_cases i : x ∈ c t '' V; swap
 · have j : F =ᶠ[𝓝 x] _root_.id := (w x i).mono fun y k => r.interpolate_eq_id t ρ (x := y) (.inr k)
   change (q.frame (F x)).comp (fderiv ℝ F x) = _; rw [j.self_of_nhds, j.fderiv_eq, fderiv_id, ContinuousLinearMap.comp_id]; rfl
 obtain ⟨y, p', rfl⟩ := i
 have i : y ∈ (c t).source := r.subset_source _ p'
 let C : AmbientSpace → ℝ := fun x => towards t s (ρ (c t x)); let u := C y; let g := fun x : ℝ×AmbientSpace => c x.1 x.2
 have k : F ∘ (c t) =ᶠ[𝓝 y] (fun z : AmbientSpace => g (C z, z)) := by
   filter_upwards [r.isOpen.mem_nhds p'] with z i
   change ChartFamily.interpolate _ _ _ _ _ = _; unfold ChartFamily.interpolate; rw [ite_eq_left (mem_image_of_mem _ i), (c t).symm_apply_apply (r.subset_source t i)]
 have l : F (c t y) = c u y := k.self_of_nhds
 change (q.frame (F _)).comp _ = q.frame ((c t) y)
 by_cases v : y ∈ p.support; swap
 · have a : ∀ s : ℝ, (q.frame (c s y)) = 0 :=
     fun s => q.frame_zero_off_support _ (mt ((r.mem_support_iff p').mp) v)
   rw [l, a u, a t, ContinuousLinearMap.zero_comp]
 let U := (c t).tangentIso i
 have sm₀ := r.interpolate_smooth d w
 have df : DifferentiableAt ℝ F (c t y) :=
   (((contMDiffAt_iff (ChartFamily.interpolate c V t ρ) _).1 (sm₀ _)).differentiableAt
       (by simp)).comp _ ((differentiableAt_const s).prodMk differentiableAt_id)
 have dc := (c t).tangentIso (r.subset_source _ p')
 have dt := mdifferentiableAt_iff_differentiableAt.mp ((c t).mdifferentiableAt (by simp) i)
 have db : DifferentiableAt ℝ C y := by
   unfold C towards; exact (differentiableAt_const _).add ((((contMDiff_iff_contDiff.mp d).differentiable (by simp) _).comp _ dt).mul (differentiableAt_const _))
 have dg : DifferentiableAt ℝ g (u, y) :=
   ((contMDiffAt_iff _ _).1 (r.smooth _ y p')).differentiableAt (by simp)
 let D := fderiv ℝ g (u, y); let in1 := ContinuousLinearMap.inl ℝ ℝ AmbientSpace; let in2 := ContinuousLinearMap.inr ℝ ℝ AmbientSpace
 let B : ℝ→AmbientSpace := fun s => c s y
 have z1 : HasFDerivAt (fun x : ℝ => (x, y)) in1 u :=
   (hasFDerivAt_id u).prodMk (hasFDerivAt_const y u)
 have v1 := HasFDerivAt.comp u (g := g) dg.hasFDerivAt z1
 have z2 : HasFDerivAt (fun x : AmbientSpace => (u, x)) in2 y :=
   (hasFDerivAt_const u y).prodMk (hasFDerivAt_id y)
 have v2 : HasFDerivAt (c u) (D.comp in2) y := HasFDerivAt.comp y (g := g) dg.hasFDerivAt z2
 have a : fderiv ℝ (F ∘ c t) y = D.comp ((fderiv ℝ C y).prod (ContinuousLinearMap.id ..)) :=
   k.fderiv_eq.trans (dg.hasFDerivAt.comp (f := fun x : AmbientSpace => (C x, x)) y
       (db.hasFDerivAt.prodMk (hasFDerivAt_id y))).fderiv
 have z : (q.frame (c u y)).comp (D.comp in1) = 0 :=
   v1.fderiv ▸ frame_comp_velocity v1.differentiableAt (q := q) (Eventually.of_forall
       (fun _ => (r.mem_support_iff p').mpr v))
 apply ContinuousLinearMap.ext; intro x; obtain ⟨m, rfl⟩ := U.surjective x
 rw [fderiv_comp y df dt] at a
 rw [l]; change q.frame (c u y) (( (fderiv ℝ F (c t y)).comp ((c t).tangent y)) m) = q.frame _ ((c t).tangent y m)
 rw [tangent, mfderiv_eq_fderiv, a]

 refine Eq.trans (b := p.frame y m) ?_ ?_; rotate_left
 · have s := DFunLike.congr_fun (r.frame_comp_tangent t y p') m; rw [tangent, mfderiv_eq_fderiv] at s; exact s.symm
 apply Eq.trans (b := (q.frame (c u y)).comp ((c u).tangent y) m) ?_
   (DFunLike.congr_fun (r.frame_comp_tangent _ _ p') m)
 rw [tangent, mfderiv_eq_fderiv, v2.fderiv]
 change q.frame (c u y) (D (fderiv ℝ C y m, m)) = _
 rw [show (fderiv ℝ C y m, m) = in1 (fderiv ℝ C y m)+in2
     m from by simp [in1, in2], map_add, map_add, show (q.frame _) (D (in1 _)) = 0 from DFunLike.congr_fun z _, zero_add]
 rfl

omit w d r

def ExtendsToIsotopy (c : ℝ→ LocalChart) (K W : Set AmbientSpace) (t s : ℝ) (q : Surface) :=
  ∃ f : IsotopySupport.SelfDiffeomorph AmbientSpace, CompactlyIsotopic f W ∧
    (q.pushforward f.toPartialDiffeomorph = q) ∧ ∀ x ∈ K, f ∘ c t =ᶠ[𝓝 x] c s

namespace ExtendsToIsotopy
variable {t s}

lemma refl : ExtendsToIsotopy c K W t t q :=
 ⟨_, CompactlyIsotopic.id _, FramedSubmanifold.pushforward_refl _, fun _ _ => EventuallyEq.rfl⟩

lemma trans {u v w} (h : ExtendsToIsotopy c K W u v q) (p : ExtendsToIsotopy c K W v w q) :
    ExtendsToIsotopy c K W u w q := by
 obtain ⟨f, a, e, H⟩ := h; obtain ⟨g, b, t, G⟩ := p
 refine ⟨f.trans g, a.comp b, ?_, fun x i => ((H _ i).fun_comp g).trans (G x i)⟩
 rw [← Diagram.surface_move_diff_comp q f g, e, t]

lemma symm (h : ExtendsToIsotopy c K W t s q) : ExtendsToIsotopy c K W s t q := by
 obtain ⟨f, a, e, H⟩ := h
 exact ⟨f.symm, a.inv, (congrArg (fun t : Surface => t.pushforward f.symm.toPartialDiffeomorph)
       e).symm.trans (q.pushforward_diff_symm f), fun x i => (H x i).mono
     (fun y v => (congrArg f.symm v).symm.trans (f.symm_apply_apply _))⟩

end ExtendsToIsotopy

variable (k : IsCompact K) (e : K ⊆ V) (u : ∀ t, c t '' K ⊆ W) (ho : IsOpen W)
include k e ho r
lemma extends_eventually (u : c t '' K ⊆ W) : ∀ᶠ s in 𝓝 t, ExtendsToIsotopy c K W t s q := by
 let P := c t '' K
 have P' : IsCompact P :=
   k.image_of_continuousOn ((c t).continuousOn.mono (e.trans (r.subset_source _)))
 obtain ⟨J, hJ, a, b⟩ :=
   exists_compact_between P' (ho.inter (r.isOpen_image t)) (subset_inter u (image_mono e))
 obtain ⟨ρ, R', -, w, f⟩ :=
   Manifold.exists_smooth_cutoff (𝓡 4) isOpen_interior.isClosed_compl P'.isClosed
     (Set.disjoint_right.mpr fun _ j g => g (a j))
 have Hb (x : AmbientSpace) (g : x ∉ c t '' V) : ∀ᶠ y in 𝓝 x, ρ y = 0 :=
   w x (fun j => g ((b (interior_subset j)).2))
 filter_upwards [SmallDeformation.realize (t := t) (a := ChartFamily.interpolate c V t ρ) hJ
     (fun _ => Eventually.of_forall (r.interpolate_smooth R' Hb)) (fun _ => r.interpolate_eq_id t _
       (Or.inl rfl)) (fun _ x m => r.interpolate_eq_id t _
       (Or.inr (w x (fun u => m (interior_subset u)) |>.self_of_nhds)))] with s l
 obtain ⟨L, γ', g, h⟩ := l
 have c0 : (L : AmbientSpace→AmbientSpace) = transition c V t ρ s := by
   funext x; unfold transition; rw [←γ'.ends, h, smoothInterpolate_one]
 have m : q.pushforward L.toPartialDiffeomorph = q := by
    apply FramedSubmanifold.ext_frame; funext y
    obtain ⟨x, rfl⟩ := L.surjective y; apply ContinuousLinearMap.ext; intro v
    obtain ⟨v, rfl⟩ := (L.toPartialDiffeomorph.tangentIso (x := x) (by trivial)).surjective v
    change (q.pushforward _).frame (L.toPartialDiffeomorph x)
      ((L.toPartialDiffeomorph.tangent x) v) = q.frame (L x) ((L.toPartialDiffeomorph.tangent x) v)
    rw [FramedSubmanifold.pushforward_frame_apply q _ (show x ∈ _ from Set.mem_univ _), tangent,
        mfderiv_eq_fderiv]
    have a : fderiv ℝ L x= fderiv ℝ (transition c V t ρ s) x := by rw [c0]
    rw (transparency := .default) [a, congrFun c0 x]; exact (DFunLike.congr_fun (r.transition_preserves_frame t ρ R' Hb s x) v).symm
 refine ⟨L, ⟨J, γ', hJ, b.trans inter_subset_left, g⟩, m, fun x hx => ?_⟩
 filter_upwards [(c t).continuousAt (r.subset_source t (e hx))|>.eventually
     (f _ (Set.mem_image_of_mem _ hx)), r.isOpen.mem_nhds (e hx)] with y l q
 rw [←γ'.ends]; simp only [comp_apply, h, smoothInterpolate_one, ChartFamily.interpolate, ite_eq_left (mem_image_of_mem _ q), l, towards, (c t).symm_apply_apply (r.subset_source t q), one_mul, add_sub_cancel]
include u
lemma extendsToIsotopy : ExtendsToIsotopy c K W t s q := by
 let H:= {x|ExtendsToIsotopy c K W t x q}
 have z (t) := r.extends_eventually t k e ho (u t)
 have a : IsOpen H :=
   isOpen_iff_mem_nhds.mpr fun x h => (z x).mono fun _ v => ExtendsToIsotopy.trans h v
 have b : IsOpen Hᶜ :=
   isOpen_iff_mem_nhds.mpr fun x h => (z x).mono fun _ w v => h (ExtendsToIsotopy.trans v
       (ExtendsToIsotopy.symm w))
 exact (show s ∈ H from (show IsClopen H from ⟨isOpen_compl_iff.mp b, a⟩).eq_univ
     ⟨t, ExtendsToIsotopy.refl⟩ ▸ Set.mem_univ _)

end FramedPath

end

end OAI.Geometry.Skein.DiskLabels.ChartPath

namespace OAI.Geometry.Skein.DiskLabels

open scoped ContDiff _root_.Manifold _root_.Topology Function Real Matrix
open Function Set Filter _root_.Topology Manifold.PartialDiffeomorph
open Skein DiskReading SeparatingCut CompactIsotopy

noncomputable section

open Compression

abbrev unitBall := closedDisk 4

open ChartPath

abbrev PullsFrame (c : LocalChart) (s : Surface) (x : AmbientSpace) :=
  (s.frame (c x)).comp (c.tangent x) = framedPlane.frame x

lemma pullsFrame_of_preserves (c : AmbientSpace ≃ₘ[ℝ] AmbientSpace)
    (h : framedPlane.pushforward c.toPartialDiffeomorph = framedPlane) (x : AmbientSpace) :
    PullsFrame c.toPartialDiffeomorph framedPlane x := by
 apply ContinuousLinearMap.ext; intro v
 exact (DFunLike.congr_fun (congrFun (congrArg FramedSubmanifold.frame h.symm) (c x)) _).trans
   (framedPlane.pushforward_frame_apply c.toPartialDiffeomorph (by trivial) v)

lemma compress_pullsFrame (s b) (x : AmbientSpace) :
    PullsFrame (Compression.compress s b).toPartialDiffeomorph framedPlane x :=
  pullsFrame_of_preserves _ (compress_preserves_plane s b) x

lemma compress_positive (s : ℝ) (e : s ∈ rate) :
    ℬ.PreservesOrientation ℬ (Compression.compress s e).toPartialDiffeomorph := by
 let f := smoothInterpolate 1 s
 have r (x : ℝ) : f x ∈ rate := by
   have ⟨a, b⟩ := transition_mem x; have j := e.2; have k := e.1; unfold f smoothInterpolate towards; exact ⟨by nlinarith, by nlinarith⟩
 let g := fun t => (Compression.compress (f t) (r t)).toPartialDiffeomorph
 have l : FramedPath framedPlane framedPlane g univ := {
   isOpen := isOpen_univ
   subset_source := fun _ _ _ => trivial
   smooth := fun _ _ _ => (contMDiff_compress f r (smoothInterpolate_smooth 1 s)).contMDiffAt
   frame_comp_tangent := fun t x _ => compress_pullsFrame _ _ x }
 refine ℬ.chart_preservesOrientation _ (fun x _ => ?_)
 obtain ⟨v, a, p, j⟩ :=
   l.extendsToIsotopy (W := univ) 0 1 (isCompact_singleton (x := x)) (subset_univ _)
     (fun _ => subset_univ _) isOpen_univ
 have k : ∀ y, g 1 y = (Compression.compress s e).toPartialDiffeomorph y ∧ g 0 y = y := by
   intro y; simp only [g, f, ofDiffeomorph_apply, smoothInterpolate_zero, smoothInterpolate_one, compress_at, and_self]
 refine (ℬ.positive_congr (a := v.toPartialDiffeomorph) (x := x) (by trivial) (by trivial) ?_).1
   ((ℬ.chart_preservesOrientation_iff _).1 (a.preserves_orientation _) _ (by trivial))
 filter_upwards [j x rfl] with y z
 exact (congrArg v (k y).2).symm.trans (z.trans (k y).1)

lemma compress_in (s b) : MapsTo (Compression.compress s b) (closedDisk 4) (closedDisk 4) :=
  fun x i => mem_closedBall_zero_iff.mpr ((norm_compress_le s b x).trans
      (mem_closedBall_zero_iff.mp i))

structure FramedBall (p : Surface) (W : Set AmbientSpace) (B : EmbeddedBall ℬ) : Prop where
  body_subset : B.body ⊆ W
  near (x : AmbientSpace) (i : x ∈ unitBall) : ∀ᶠ y in 𝓝 x, PullsFrame B.chart p y

namespace FramedBall
variable {p : Surface} {W : Set AmbientSpace} {B : EmbeddedBall ℬ} (e : FramedBall p W B)
include e
lemma center_mem : B.center ℬ ∈ p.support := by
 have h: 0∈unitBall := by simp [unitBall,closedDisk]
 have k := (e.near 0 h).self_of_nhds; unfold PullsFrame at k
 rw [EmbeddedBall.center, ←p.frame_ne]; intro v; rw [v, ContinuousLinearMap.zero_comp] at k; exact (framedPlane.frame_ne.mpr (framedPlane_on.mpr (map_zero _))) k.symm

lemma neighborhood :
    ∃ V : Set AmbientSpace, IsOpen V ∧ unitBall ⊆ V ∧ V ⊆ B.chart.source ∧ ∀ x ∈ V,
      PullsFrame B.chart p x := by
 let V:=B.chart.source∩ {x | PullsFrame B.chart p x}
 exact ⟨interior V, isOpen_interior, (fun x i => mem_interior_iff_mem_nhds.mpr
       (inter_mem (B.chart.open_source.mem_nhds (B.disk_subset_source i)) (e.near x i))),
     interior_subset.trans inter_subset_left, fun _ i => (interior_subset i).2⟩
omit e
section inward
variable (B) (s : ℝ) (b : s ∈ rate)

def shrink : EmbeddedBall ℬ := {
 chart := (Compression.compress s b).toPartialDiffeomorph.trans B.chart
 preserves_orientation := ℬ.preservesOrientation_comp (compress_positive s b)
   B.preserves_orientation
 disk_subset_source x i := ⟨by trivial,B.disk_subset_source (compress_in s b i)⟩ }

lemma shrink_subset : (shrink B s b).body ⊆ B.body := by
  rintro _ ⟨p, k, rfl⟩; exact mem_image_of_mem _ (compress_in s b k)

end inward

variable (wo : IsOpen W)
include e wo
lemma exists_shrinking_isotopy (s : ℝ) (b : s ∈ rate) :
    ∃ f : AmbientSpace≃ₘ[ℝ] AmbientSpace, ∃ j : CompactlyIsotopic f W,
      (p.pushforward f.toPartialDiffeomorph = p) ∧ (B.place f.toPartialDiffeomorph
        (j.preserves_orientation _) (fun _ _ => trivial)).SameGerm (shrink B s b) := by
 let a := smoothInterpolate 1 s; have i t : a t ∈ rate := by
   have ⟨g, t⟩ := transition_mem t; have j := b.2; have l := b.1; unfold a smoothInterpolate towards; exact ⟨by nlinarith, by nlinarith⟩
 let c := fun t => (shrink B (a t) (i t)).chart
 obtain ⟨U, v, k, g, u⟩ := e.neighborhood
 -- Tiny moves on neighborhood uniform for all t.
 obtain ⟨ε, z, H⟩ := (isCompact_closedBall (0 : AmbientSpace) 1).exists_thickening_subset_open v k
 let Q := Metric.ball (0 : AmbientSpace) (ε+1)
 have j : Q⊆U := by rw [thickening_closedBall z zero_le_one (0:AmbientSpace)] at H; exact H
 have toQ : unitBall ⊆ Q := Metric.closedBall_subset_ball (by linarith)
 have d (t : ℝ) : MapsTo (Compression.compress (a t) (i t)) Q U :=
   fun y p => j (mem_ball_zero_iff.mpr (lt_of_le_of_lt (norm_compress_le _ _ _)
         (mem_ball_zero_iff.mp p)))
 have o t : Q ⊆ (c t).source := fun _ h => ⟨by trivial, g (d t h)⟩
 have l : FramedPath framedPlane p c Q := {
  isOpen := Metric.isOpen_ball
  subset_source := o
  smooth := fun t x h => (B.chart.contMDiffAt (g (d t h))).comp (t, x) ((contMDiff_compress _ i (smoothInterpolate_smooth 1 s)).contMDiffAt)
  frame_comp_tangent := fun t x h => by
    let f : LocalChart := (Compression.compress (a t) (i t)).toPartialDiffeomorph; change (p.frame (B.chart (f x))).comp ((f.trans B.chart).tangent x) = _
    rw [tangent_trans f B.chart (o t h), ←ContinuousLinearMap.comp_assoc,
        show PullsFrame B.chart p (f x) from u _ (d t h)]
    exact compress_pullsFrame .. }
 obtain ⟨v, J, m, w⟩ :=
   l.extendsToIsotopy (W := W) 0 1 (isCompact_closedBall (0 : AmbientSpace) 1) toQ
     (fun t => ((shrink_subset B _ (i t)).trans e.body_subset)) wo
 refine ⟨v, J, m, fun x hx => ?_⟩
 have e₀ (x) : c 0 x = B.chart x :=
   congrArg B.chart (show Compression.compress (a 0) _ x = x from (by simp [a, compress_at]))
 have e₁ : c 1=(shrink B s b).chart := by unfold c; simp only [a,smoothInterpolate_one]
 specialize w x hx; rw [e₁] at w
 filter_upwards [w] with y z; exact (congrArg v (e₀ y).symm).trans z
omit e

/- Local existence chart. First construct flattened chart in right orientation. -/
omit wo in
private lemma exists_centered_chart {x} (u : x ∈ p.support) :
    ∃ c : LocalChart, (x ∈ c.source ∧ c x = 0 ∧ ℬ.PreservesOrientation ℬ c) ∧ ∀ y ∈ c.source,
  (y ∈ p.support ↔ normal (c y) = 0) ∧ (y ∈ p.support → p.frame y = normal.comp (c.tangent y)) := by
 obtain ⟨f, i, h⟩ := p.exists_flattening_chart x u
 let T := ProductCharts.translate SplitSpace (-f x)
 let A := ((f.trans T.toPartialDiffeomorph).trans (ofLinearEquiv splitCoordinates.symm))
 have a : x ∈ A.source := ⟨⟨i, trivial⟩, trivial⟩
 have b' : A x=0 := by change splitCoordinates.symm (f x+-f x)=0; rw [add_neg_cancel,map_zero]
 have g (y:AmbientSpace) : normal (A y)=(f y).2 := by rw [show A y=splitCoordinates.symm (f y+-f x) from rfl, normal_split_symm]; simp [(h _ i).1.mpr u]
 obtain ⟨w, r⟩ := exists_negative_det NormalPlane
 let U : SplitSpace ≃L[ℝ] SplitSpace := w.prodCongr (ContinuousLinearEquiv.refl ℝ NormalPlane)
 let W := (splitCoordinates.trans U).trans splitCoordinates.symm
 have t : W.toContinuousLinearMap.det < 0 := by
   have e' : W.toContinuousLinearMap.det = U.toContinuousLinearMap.det :=
     Manifold.SupportedIsotopy.det_conj splitCoordinates.symm U.toContinuousLinearMap
   rw [e']; change (ContinuousLinearMap.prodMap w.toContinuousLinearMap (ContinuousLinearMap.id ℝ NormalPlane)).det < _
   rw [Manifold.SupportedIsotopy.det_prod]; exact mul_neg_of_neg_of_pos r (by change (0 : ℝ) < LinearMap.det (LinearMap.id (R := ℝ) (M := NormalPlane)); simp)
 have l :
     ∃ D : LocalChart, x ∈ D.source ∧ ℬ.positive D x ∧ D x = 0 ∧ D.source = A.source ∧ normal ∘ D =
       (Skein.normalProjection 2) ∘ f := by
   by_cases p : ℬ.positive A x
   · exact ⟨A, a, p, b', rfl, funext g⟩
   refine ⟨A.trans (ofLinearEquiv W), ⟨a, trivial⟩, (ℬ.positive_trans_negative_det_iff A x a W t).2
       p, by simp [b'], by simp, funext (fun z => ?_ )⟩
   change normal (splitCoordinates.symm (U (splitCoordinates _))) = _; rw [normal_split_symm]; exact g z
 obtain ⟨D, j, q, v, s, R⟩ := l
 obtain ⟨L, m, n, y⟩ := mem_nhds_iff.mp ((ℬ.local_const D x j).mono fun _ p => p.mpr q)
 let c := D.restrSource L n
 have Q : (f x).2 = 0 := (h _ i).1.mpr u
 refine ⟨c, ⟨⟨j, y⟩, v, ℬ.chart_preservesOrientation _
       (fun z t => (ℬ.positive_congr (a := D) (b := D.restrSource L n) t.1 t
         (EventuallyEq.refl ..)).mp (m t.2))⟩, fun z t => ?_⟩
 have H (z) : normal (D z) = (f z).2 := congrFun R z
 have g : z ∈ D.source := t.1
 have f' : z ∈ f.source := (show z ∈ A.source from s ▸ g).1.1
 refine ⟨(h z f').1.symm.trans (by rw [show normal (c z) = (f z).2 from H z]), fun w => ?_⟩
 have K := congrArg (fun f : AmbientSpace→NormalPlane => fderiv ℝ f z) R
 rw [fderiv_comp z normal.differentiableAt (mdifferentiableAt_iff_differentiableAt.mp
       (D.mdifferentiableAt (by simp) g)), fderiv_comp _ (Skein.normalProjection 2).differentiableAt
     (mdifferentiableAt_iff_differentiableAt.mp (f.mdifferentiableAt (by simp) f')), normal.fderiv,
     (Skein.normalProjection 2).fderiv] at K
 have p' := (h z f').2 w; rw [tangent, mfderiv_eq_fderiv] at p'
 rw [show c.tangent z = D.tangent z from rfl, tangent, mfderiv_eq_fderiv]; exact p'.trans K.symm

omit wo
private def flattenPlane : AmbientSpace ≃ₘ[ℝ] AmbientSpace :=
  flatten.trans splitCoordinates.symm.toDiffeomorph

@[simp] private lemma flattenPlane_apply (x : AmbientSpace) :
    flattenPlane x = splitCoordinates.symm (flatten x) := rfl

lemma flattenPlane_positive : ℬ.PreservesOrientation ℬ flattenPlane.toPartialDiffeomorph := by
 let c : LocalChart := flattenPlane.toPartialDiffeomorph
 apply ℬ.chart_preservesOrientation
 intro x i; apply (ℬ.positive_iff_of_isPreconnected (s := univ) isPreconnected_univ c Subset.rfl (mem_univ 0) (mem_univ x)).mp
 let N := (4 : ℝ) • ContinuousLinearMap.id ℝ NormalPlane; let B : SplitSpace→L[ℝ] SplitSpace := (ContinuousLinearMap.id ℝ NormalPlane).prodMap N; let D := splitCoordinates.symm.toContinuousLinearMap.comp (B.comp splitCoordinates.toContinuousLinearMap)
 have t : c.tangent 0 = D := by
   rw [tangent, mfderiv_eq_fderiv]; refine (D.hasFDerivAt.congr_of_eventuallyEq ?_).fderiv
   filter_upwards [axial.continuous.continuousAt.eventually
       (((axial.map_zero).symm ▸ normalFactor_eventually_constant) : ∀ᶠ y in 𝓝 (axial 0),
         normalFactor y = 4)] with y k
   change splitCoordinates.symm (flatten y) = _; rw [flatten_e, k]; rfl
 have g : N.det>0 := by change ((4:ℝ) • (LinearMap.id : NormalPlane→ₗ[ℝ] NormalPlane)).det>0; rw [LinearMap.det_smul,LinearMap.det_id]; positivity
 change 0 < (c.tangent 0).det
 rw [t, show D.det = B.det from Manifold.SupportedIsotopy.det_conj splitCoordinates.symm B, show B.det = (ContinuousLinearMap.id ℝ NormalPlane).det * N.det from Manifold.SupportedIsotopy.det_prod .., show (ContinuousLinearMap.id ℝ NormalPlane).det = 1 from LinearMap.det_id, one_mul]; exact g

lemma normal_tangent_flattenPlane (x : AmbientSpace) (h : x ∈ framedPlane.support) :
    normal.comp (flattenPlane.toPartialDiffeomorph.tangent x) = framedPlane.frame x := by
 let c := flatten.toPartialDiffeomorph
 have v := framedPlane_on.mp h
 have p : (flatten x).2=0 := by rw [flatten_e,v]; simp
 have s :=
   tangent_trans c (ofLinearEquiv splitCoordinates.symm) (show _ from (show x ∈
         (c.trans (ofLinearEquiv splitCoordinates.symm)).source from ⟨trivial, trivial⟩))
 apply ContinuousLinearMap.ext; intro z; change normal (( (c.trans (ofLinearEquiv splitCoordinates.symm)).tangent x) z) = _
 rw (transparency := .default) [s, ContinuousLinearMap.comp_apply, tangent_ofLinearEquiv,
     show normal _ = _ from normal_split_symm (c.tangent x z)]
 symm; unfold framedPlane; rw (transparency := .default) [FramedSubmanifold.pushforward_frame (FramedSubmanifold.slice (d := 2) 0) flatten.symm.toPartialDiffeomorph (by trivial), show (FramedSubmanifold.slice (d := 2) 0).frame _ = Skein.normalProjection 2 from (show (FramedSubmanifold.slice (d := 2) 0).frame _ = Skein.normalProjection 2 from ite_eq_left p)]; rfl
include wo
lemma exists_ball_at {x} (k : x ∈ W) (t : x ∈ p.support) :
    ∃ B, FramedBall p W B ∧ B.center ℬ = x := by
 obtain ⟨f, ⟨a, v, i⟩, r⟩ := exists_centered_chart t
 let u : LocalChart := flattenPlane.toPartialDiffeomorph
 let g := u.trans f.symm
 have s : (0 : AmbientSpace) ∈ g.source := ⟨trivial, (show u 0 ∈ f.target from (by change flattenPlane _ ∈ _; rw [flattenPlane_apply, flatten_0, map_zero, ←v]; exact f.mem_target a))⟩
 have m : g 0=x := by change f.symm (flattenPlane 0)=x; rw [flattenPlane_apply,flatten_0,map_zero,←v,f.symm_apply_apply a]
 have q {x} (h : x ∈ g.source) : PullsFrame g p x := by
   have z : f (g x) = flattenPlane x := f.apply_symm_apply h.2
   have e : g x ∈ f.source := f.mem_source h.2
   have J : g x ∈ p.support ↔ x ∈ framedPlane.support := by
     rw [(r _ e).1, z, flattenPlane_apply, normal_split_symm, flatten_e]; change normalFactor _ • normal x = 0 ↔ _; rw [smul_eq_zero, framedPlane_on, or_iff_right (normalFactor_pos _).ne']
   by_cases k : x ∈ framedPlane.support
   · rw [PullsFrame, (r _ e).2 (J.mpr k)]; unfold g; rw [tangent_trans u f.symm h]
     apply ContinuousLinearMap.ext; intro y
     rw [←normal_tangent_flattenPlane x k]
     exact congrArg normal ((f.symm.tangentIso h.2).symm_apply_apply (u.tangent x y))
   unfold PullsFrame; rw [p.frame_zero_off_support _ (mt J.mp k), framedPlane.frame_zero_off_support _ k, ContinuousLinearMap.zero_comp]
 obtain ⟨t, b, H⟩ :=
   exists_compression (inter_mem (g.open_source.mem_nhds s) (g.continuousAt s
         (wo.mem_nhds (m.symm ▸ k)))) (isCompact_closedBall (0 : AmbientSpace) 1)
 let d : LocalChart := (Compression.compress t b).toPartialDiffeomorph
 let l := d.trans g
 have a0 : MapsTo d unitBall g.source ∧ ∀ y ∈ unitBall, l y ∈ W :=
   ⟨fun _ i => (H (mem_image_of_mem _ i)).1, fun _ i => (H (mem_image_of_mem _ i)).2⟩
 let j : EmbeddedBall ℬ :=
   ⟨l, fun _ i => ⟨trivial, a0.1 i⟩, ℬ.preservesOrientation_comp (compress_positive t b)
       (ℬ.preservesOrientation_comp flattenPlane_positive (ℬ.preservesOrientation_symm i))⟩
 have w : FramedBall p W j := by
   refine ⟨image_subset_iff.mpr a0.2, fun x k => ?_⟩
   filter_upwards [j.chart.open_source.mem_nhds (j.disk_subset_source k)] with y k
   change (p.frame (g (d y))).comp (l.tangent y) = _
   unfold l; rw [tangent_trans d g k, ← ContinuousLinearMap.comp_assoc, show PullsFrame g p (d y) from q k.2]; exact compress_pullsFrame t b _
 exact ⟨j, w, (congrArg g (compress_0 ..)).trans m⟩

end FramedBall

end

end OAI.Geometry.Skein.DiskLabels
