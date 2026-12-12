import OAI.Geometry.Manifold.Surface.ChartExtension

/-!
Local changes of coordinates near the centers of disjoint disks adjust a diffeomorphism to match
prescribed orthogonal maps along entire collars.
-/

/-! ## Exact coincidence near all filled leg centers -/

namespace OAI.Geometry.Manifold.Surface.ChartExtension

open Function Set _root_.Topology TopologicalSpace Filter Metric
open _root_.Manifold Gluing
open scoped ContDiff
noncomputable section
variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
  {A : SmoothStructure M 2} {B : SmoothStructure N 2}

abbrev PlaneIsometry := ℂ ≃ₗᵢ[ℝ] ℂ

namespace PlaneIsometry

def onCircle (q : PlaneIsometry) (x : Circle) : Circle :=
  ⟨q x, mem_sphere_zero_iff_norm.mpr ((q.norm_map _).trans (Circle.norm_coe _))⟩

private lemma smooth_onCircle (q : PlaneIsometry) :
    circleStructure.SmoothMap circleStructure (onCircle q) :=
  smooth_of_circle_coe circleStructure _ ((show ContMDiff (modelWithCornersSelf ℝ ℂ)
        (modelWithCornersSelf ℝ ℂ) ∞ q from
  q.toContinuousLinearEquiv.toDiffeomorph.contMDiff).comp (show ContMDiff circleStructure.I (modelWithCornersSelf ℝ ℂ) ∞ (fun x : Circle => (x : ℂ)) from smooth_circle_inclusion))

def circleEquiv (q : PlaneIsometry) : circleStructure.Diffeo circleStructure where
  toFun := onCircle q
  invFun := onCircle q.symm
  left_inv x := Circle.coe_injective (q.symm_apply_apply (x : ℂ))
  right_inv x := Circle.coe_injective (q.apply_symm_apply (x : ℂ))
  contMDiff_toFun := smooth_onCircle q
  contMDiff_invFun := smooth_onCircle q.symm

lemma map_logPolar (q : PlaneIsometry) (x t) : q (logPolar (x, t)) = logPolar (q.onCircle x, t) :=
  q.map_smul (Real.exp t) _

end PlaneIsometry

namespace CollarMatching
-- Coordinates match on area.
def MapsCoord (C : DiskChart A) (D : DiskChart B) (e : A.Diffeo B) (z w : ℂ) : Prop :=
  ∃ (u : openDisk C.radius) (v : openDisk D.radius), u.val = z ∧ v.val = w ∧ e (C.map u) = D.map v

lemma apply_eq_of_mapsCoord {C : DiskChart A} {D : DiskChart B} {e : A.Diffeo B} {x y}
    (h : MapsCoord C D e x.val y.val) : e (C.map x) = D.map y := by
  obtain ⟨u, v, hu, hv, e⟩ := h; rw [Subtype.ext hu, Subtype.ext hv] at e; exact e

/-- Infinitesimal hypothesis in the primary charts. -/
structure TransitionGerm (C : DiskChart A) (D : DiskChart B) (q : PlaneIsometry)
    (e : A.Diffeo B) where
  map : ℂ → ℂ
  domain : Set ℂ
  domain_mem_nhds : domain ∈ 𝓝 (0 : ℂ)
  map_zero : map 0 = 0
  smooth : ∀ x ∈ domain, ContDiffAt ℝ ∞ map x
  slope : ℂ
  slope_ne_zero : slope ≠ 0
  hasDerivAt : HasDerivAt map slope 0
  eventually_mapsCoord : ∀ᶠ t in 𝓝 (0 : ℂ), MapsCoord C D e t (map (q t))

lemma linearize_germ [T2Space M] [T2Space N] {C : DiskChart A} {D : DiskChart B} {q : PlaneIsometry}
    {e : A.Diffeo B} (P : TransitionGerm C D q e) (f : planeStructure.Diffeo planeStructure)
    (x : f =ᶠ[𝓝 0] P.map) (S : SupportedInChart D f)
    (g : B.Diffeo B) (T : ∀ x, g (D.map x) = D.map (S.restrictDisk x)) : ∀ᶠ t in 𝓝 (0 : ℂ),
      MapsCoord C D (e.trans g.symm) t (q t) := by
  have H : Tendsto q (𝓝 (0:ℂ)) (𝓝 0) := by simpa using q.continuous.tendsto (0:ℂ)
  filter_upwards [P.eventually_mapsCoord, H x, H (IsOpen.mem_nhds (openDisk D.radius).2
        (show (0 : ℂ) ∈ openDisk D.radius from mem_openDisk.mpr
          (by simpa using (zero_lt_one.trans D.one_lt_radius))))] with t ht k hD
  obtain ⟨a, b, A, B, i⟩ := ht
  refine ⟨a, ⟨q t, hD⟩, A, rfl, ?_⟩
  let u : openDisk D.radius := ⟨q t, hD⟩
  change g.symm (e (C.map a)) = _
  rw [i]
  have b' : S.restrictDisk u = b :=
    Subtype.ext (show f (q t) = b.val from (k : f (q t) = _).trans B.symm)
  exact (Equiv.symm_apply_eq (e := g.toEquiv)).2 ((congrArg D.map b').symm.trans (T u).symm)

lemma extend_reindexed [T2Space M] {θ κ : Type} [Finite θ] (a : θ ≃ κ)
    (C : DiskFamily A κ) (f : θ → planeStructure.Diffeo planeStructure) (d : ∀ i : θ,
        SupportedInChart (C.chart (a i)) (f i)) :
    ∃ E : A.Diffeo A, ∀ i x, E ((C.chart (a i)).map x) = (C.chart (a i)).map
      ((d i).restrictDisk x) :=
  extend_on_disks (DiskFamily.mk (A := A) (fun i : θ => C.chart (a i))
      (fun _ _ h => C.pairwise_disjoint (a.injective.ne h))) f d

variable {ι θ : Type} [Finite ι]

theorem exists_linearized [T2Space M] [T2Space N] (α : ι ≃ θ) (O : ι → PlaneIsometry)
    (P : DiskFamily A ι) (Q : DiskFamily B θ) (e : A.Diffeo B)
    (h : ∀ i, TransitionGerm (P.chart i) (Q.chart (α i)) (O i) e) :
    ∃ e' : A.Diffeo B, ∀ i, ∀ᶠ t in 𝓝 (0 : ℂ), MapsCoord (P.chart i) (Q.chart (α i)) e' t
      (O i t) := by
  choose W r u using
    fun i => (Bump.extend_germ (h i).map (h i).domain (h i).domain_mem_nhds (h i).smooth (h i).slope_ne_zero (h i).map_zero (h i).hasDerivAt _ zero_lt_one)
  let s (i : ι) : SupportedInChart (Q.chart (α i)) (W i) := ⟨1, (Q.chart (α i)).one_lt_radius, r i⟩
  obtain ⟨V, hV⟩ := extend_reindexed α Q W s
  exact ⟨e.trans V.symm, fun i => linearize_germ (h i) (W i) (u i) (s i) V (hV i)⟩

end CollarMatching
end

end OAI.Geometry.Manifold.Surface.ChartExtension

namespace OAI.Geometry.Manifold.Surface.ChartExtension.CollarMatching

open Set Filter Function _root_.Topology TopologicalSpace Real _root_.Manifold Metric
open Gluing
open scoped ContDiff
noncomputable section
variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
  [T2Space M] [T2Space N] {A : SmoothStructure M 2} {B : SmoothStructure N 2}
variable (C : DiskChart A) {D : DiskChart B}

structure NormalizesRadius (s : ℝ) (e : planeStructure.Diffeo planeStructure) : Prop where
  supported : SupportedInChart C e
  mem_disk_iff (z : openDisk C.radius) : ‖(z : ℂ)‖ < 1 ↔ ‖e z.val‖ < exp s
  on_collar (x : Circle × Band) : e (C.annulusMap x : ℂ) = logPolar (x.1, x.2.val+s)

omit [T2Space M] in
lemma exists_normalization :
    ∃ u : ℝ, ∀ s, s ≤ u → ∃ e : planeStructure.Diffeo planeStructure, NormalizesRadius C s e := by
  have h : C.collarWidth.width < log C.radius := exp_lt_exp.mp (by rw [exp_log (zero_lt_one.trans C.one_lt_radius)]; exact C.outerRadius_lt)
  obtain ⟨d, K, J⟩ := exists_between h
  obtain ⟨u, k⟩ := RadialProfile.exists_rescaling C.collarWidth.positive K; refine ⟨u, fun s hs => ?_⟩
  obtain ⟨f, P, p⟩ := k s hs
  let a : AngularProfile (fun _ => 1) d 1 := ⟨contMDiff_const, fun _ _ => rfl, 0, fun _ _ => rfl⟩
  let e := spiralEquiv P a
  have E : f 0 = s := by simpa using p 0 (by simp)
  refine ⟨e, ⟨⟨exp d, (exp_lt_exp.mpr J).trans_eq (exp_log (zero_lt_one.trans C.one_lt_radius)),
          fun x hx => spiral_eq_self P a x hx⟩, fun z => ?_, fun x => ?_⟩⟩
  · generalize h : z.val = y
    by_cases hx : y = 0
    · subst hx; rw [show e 0 = 0 from spiral_center P a]; simp [exp_pos]
    obtain ⟨⟨y, t⟩, rfl⟩ := mem_range_logPolar y hx
    rw [norm_logPolar, show e (logPolar (y, t)) = logPolar (y, f t) from (spiral_logPolar P a
          (y, t)).trans
       (congrArg (fun z => logPolar (z, f t)) (one_mul y)), norm_logPolar]
    rw [← E]; exact Real.exp_lt_one_iff.trans (exp_lt_exp.trans P.toIsIncreasingDiffeomorph.strictMono.lt_iff_lt).symm
  · change e (logPolar (x.1, _)) = _
    exact (spiral_logPolar P a (x.1, C.collarWidth.width*x.2.val)).trans
      (congrArg logPolar (Prod.ext (one_mul _) (p x.2.val ⟨x.2.2.1.le, x.2.2.2.le⟩)))

structure MatchesCollar (q : PlaneIsometry) (f : A.Diffeo B) : Prop where
  openImage_iff (x) : x ∈ C.openImage ↔ f x ∈ D.openImage
  on_collar (x : Circle × Band) : f (C.collar x) = D.collar (q.onCircle x.1, x.2)

variable {C} {e : A.Diffeo B} {q : PlaneIsometry}

omit [T2Space M] [T2Space N] in
private lemma exists_common_radius (C : DiskChart A) (D : DiskChart B)
    (H : ∀ᶠ t in 𝓝 (0 : ℂ), MapsCoord C D e t (q t)) :
    ∃ (s : ℝ) (f g : planeStructure.Diffeo planeStructure), NormalizesRadius C s f ∧
      NormalizesRadius D s g ∧
      ∀ t, ‖t‖ ≤ exp (1+s) → MapsCoord C D e t (q t) := by
  obtain ⟨r, R, w⟩ := Metric.mem_nhds_iff.mp H
  obtain ⟨u, K⟩ := exists_normalization C; obtain ⟨v, J⟩ := exists_normalization D
  let s := min (min u v) (log r - 2)
  obtain ⟨f, F⟩ := K s ((min_le_left ..).trans (min_le_left ..))
  obtain ⟨g, G⟩ := J s ((min_le_left ..).trans (min_le_right ..))
  refine ⟨s, f, g, F, G, fun t hx => w ?_⟩
  rw [Metric.mem_ball, dist_zero_right]
  exact hx.trans_lt ((exp_lt_exp.mpr (show 1+s < log r from by
    linarith only [show s ≤ log r - 2 from min_le_right ..])).trans_eq (exp_log R))

variable {f g : planeStructure.Diffeo planeStructure} {s : ℝ}
variable (F : NormalizesRadius C s f) (G : NormalizesRadius D s g)
variable (a : A.Diffeo A) (b : B.Diffeo B)
  (ha : ∀ x, a (C.map x) = C.map (F.supported.restrictDisk x)) (hb : ∀ x, b (D.map x) =
      D.map (G.supported.restrictDisk x))
  (H : ∀ t, ‖t‖ ≤ exp (1+s) → MapsCoord C D e t (q t))
include ha hb H
omit [T2Space M] [T2Space N] in
private lemma maps_openImage (x : M) (h : x ∈ C.openImage) :
    (a.trans (e.trans b.symm)) x ∈ D.openImage := by
  obtain ⟨t, u, rfl⟩ := h; let z := F.supported.restrictDisk t
  have j : ‖z.1‖ < exp s := (F.mem_disk_iff t).1 (mem_openDisk.1 u)
  obtain ⟨v,w,k,l,E⟩ := H z.1 (j.le.trans <| exp_le_exp.2 (by linarith))
  rw [Subtype.ext k] at E
  obtain ⟨w, rfl⟩ := G.supported.restrictDisk.surjective w
  have A : (G.supported.restrictDisk w).1 = q z.1 := l
  have g : ‖w.1‖ < 1 := (G.mem_disk_iff w).2 (show ‖(G.supported.restrictDisk w).1‖ < exp s by rw [A, q.norm_map]; exact j)
  refine ⟨w, mem_openDisk.mpr g, ?_⟩
  change D.map w = b.symm (e (a (C.map t)))
  refine ((Equiv.symm_apply_eq (e := b.toEquiv)).2 ((congrArg e (ha t)).trans
        (E.trans (hb w).symm))).symm

omit [T2Space M] [T2Space N] in
private lemma openImage_iff (x : M) :
    x ∈ C.openImage ↔ (a.trans (e.trans b.symm)) x ∈ D.openImage := by
  have h : ∀ t, ‖t‖ ≤ exp (1+s) → MapsCoord D C e.symm t (q.symm t) := fun t A => by
    obtain ⟨x, y, u, v, w⟩ := H (q.symm t) ((q.symm.norm_map _).symm ▸ A)
    exact ⟨y, x, v.trans (q.apply_symm_apply _), u, (Equiv.symm_apply_eq (e := e.toEquiv)).2 w.symm⟩
  refine ⟨maps_openImage F G a b ha hb H x, fun y => ?_⟩
  have I := maps_openImage G F b a hb ha h _ y
  change a.symm (e.symm (b (b.symm (e (a x))))) ∈ _ at I
  rwa [Diffeomorph.apply_symm_apply, Diffeomorph.symm_apply_apply,
      Diffeomorph.symm_apply_apply] at I

omit [T2Space M] [T2Space N] in
private lemma matchesCollar_of_normalization :
    MatchesCollar C (D := D) q (a.trans (e.trans b.symm)) := by
  refine ⟨fun x => openImage_iff F G a b ha hb H x, fun x => ?_⟩
  let t := F.supported.restrictDisk (C.annulusMap x); let u := G.supported.restrictDisk (D.annulusMap (q.onCircle x.1, x.2))
  have p : t.val = logPolar (x.1, x.2.val+s) := F.on_collar x
  have u' : u.val = q t.val := by rw [p]; exact (G.on_collar (q.onCircle x.1,x.2)).trans (q.map_logPolar ..).symm
  have l :=
    apply_eq_of_mapsCoord (y := u) (x := t) (u'.symm ▸ H t.val (show ‖t.val‖ ≤ exp (1+s) from by
    rw [p, norm_logPolar]; exact exp_le_exp.2 (add_le_add_left x.2.2.2.le s)))
  exact (Equiv.symm_apply_eq (e := b.toEquiv)).2 ((congrArg e (ha (C.annulusMap x))).trans
      (l.trans (hb (D.annulusMap _)).symm))

variable {ι θ : Type} [Finite ι]

omit ha hb H in
theorem exists_matching_of_germs (P : DiskFamily A ι) (Q : DiskFamily B θ) (l : ι ≃ θ)
    (O : ι → PlaneIsometry)
    {f : A.Diffeo B} (h : ∀ i, TransitionGerm (P.chart i) (Q.chart (l i)) (O i) f) :
    ∃ e : A.Diffeo B, ∀ i, MatchesCollar (P.chart i) (D := Q.chart (l i)) (O i) e := by
  obtain ⟨e, k⟩ := exists_linearized l O P Q f h
  choose s f' g' A' B' H' using fun i => exists_common_radius _ _ (k i)
  obtain ⟨a, x⟩ := extend_on_disks P f' (fun i => (A' i).supported)
  obtain ⟨b, y⟩ := extend_reindexed l Q g' (fun i => (B' i).supported)
  exact ⟨_, fun i => matchesCollar_of_normalization (A' i) (B' i) a b (x i) (y i) (H' i)⟩

end

end OAI.Geometry.Manifold.Surface.ChartExtension.CollarMatching

/-! ## Turn the orientation comparison into whole surface data -/

namespace OAI.Geometry.Manifold.Surface.ChartExtension.CollarMatching

open Set Filter Function _root_.Topology TopologicalSpace _root_.Manifold
open scoped ContDiff
open Gluing
noncomputable section
variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
  [T2Space M] [T2Space N] {A : SmoothStructure M 2} {B : SmoothStructure N 2}
variable {ι θ : Type} [Finite ι] [TopologicalSpace ι] [DiscreteTopology ι] [Finite θ]
  [TopologicalSpace θ] [DiscreteTopology θ]
  {P : DiskFamily A ι} {Q : DiskFamily B θ} {l : ι ≃ θ} {O : ι → PlaneIsometry}
variable {e : A.Diffeo B} (H : ∀ i, MatchesCollar (P.chart i) (D := Q.chart (l i)) (O i) e)
include H

omit [T2Space M] [T2Space N] [Finite ι] [TopologicalSpace ι] [DiscreteTopology ι] [Finite θ]
  [TopologicalSpace θ] [DiscreteTopology θ] in
lemma mem_complement_iff (x) : x ∈ P.complement ↔ e x ∈ Q.complement := by
  change ¬ (_ ∈ iUnion _) ↔ ¬ (_ ∈ iUnion _)
  apply not_congr
  simp only [mem_iUnion]; constructor
  · rintro ⟨i, h⟩; exact ⟨l i, ((H i).openImage_iff x).1 h⟩
  rintro ⟨i, h⟩; obtain ⟨u, rfl⟩ := l.surjective i; exact ⟨u, ((H u).openImage_iff x).2 h⟩

def complementEquiv : P.complement ≃ₜ Q.complement :=
  e.toHomeomorph.toOpenPartialHomeomorph.homeomorphOfImageSubsetSource (subset_univ _) (by
  ext x; constructor
  · rintro ⟨x, h, rfl⟩; exact (mem_complement_iff H _).1 h
  intro h; obtain ⟨x, rfl⟩ := e.surjective x; exact ⟨x, (mem_complement_iff H _).2 h, rfl⟩)

variable (l O) in
def boundaryEquiv :
    (DiskFamily.boundaryCircles ι).atlas.Diffeo (DiskFamily.boundaryCircles θ).atlas :=
  DiscreteProduct.prodCongr circleStructure circleStructure l fun i => (O i).circleEquiv

lemma complementEquiv_collar (t u) :
    complementEquiv H (P.collaredSurface.collar.map (t, u)) = Q.collaredSurface.collar.map
      (boundaryEquiv l O t, u) := by
  rcases t with ⟨x, t⟩; apply Subtype.ext; exact (H x).on_collar (t, Band.pos u)

theorem complementEquiv_preservesCollar :
    P.collaredSurface.PreservesCollar Q.collaredSurface (boundaryEquiv l O)
      (complementEquiv H) := by
  have K (x : P.collaredSurface.inner.domain.X) :
      complementEquiv H (P.collaredSurface.inner.f x) ∈ range Q.collaredSurface.inner.f := by
    apply (Q.collaredSurface.mem_inner_iff _).2; rintro ⟨u, x'⟩
    obtain ⟨a, rfl⟩ := (boundaryEquiv l O).surjective u
    exact P.collaredSurface.inner_not_boundary x ⟨a, (complementEquiv H).injective
        ((complementEquiv_collar H a 0).trans x')⟩
  let k := Q.collaredSurface.inner.pull ((complementEquiv H) ∘ P.collaredSurface.inner.f) K
  have h (x) : Q.collaredSurface.inner.f (k x) = complementEquiv H (P.collaredSurface.inner.f x) :=
    Q.collaredSurface.inner.map_pull ..
  refine CollaredManifold.PreservesCollar.certify (complementEquiv_collar H) h ?_
  intro x
  apply SmoothStructure.cancel_left (f := k) (SmoothStructure.localDiffeoAt_inclusion
      (A := B) Q.oneSidedRegion.inside (show Q.oneSidedRegion.inside from k x))
    Subtype.val_injective
  apply SmoothStructure.LocalDiffeoAt.congr_of_eventuallyEq ((SmoothStructure.LocalDiffeo.comp (SmoothStructure.localDiffeoAt_inclusion (A := A) P.oneSidedRegion.inside) e.isLocalDiffeomorph) (show P.oneSidedRegion.inside from x)); exact Eventually.of_forall fun x => congrArg Subtype.val (h x).symm

end

end OAI.Geometry.Manifold.Surface.ChartExtension.CollarMatching
