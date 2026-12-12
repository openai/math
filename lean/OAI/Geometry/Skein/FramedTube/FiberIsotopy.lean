import OAI.Geometry.Manifold.PlanarInterpolation

/-!
Contracting a disk fiber extends a comparison of chart germs near the torus core to a supported
isotopy matching the charts on an entire smaller closed disk.
-/

namespace OAI.Geometry.Skein.FramedTube.FiberIsotopy

open scoped ContDiff _root_.Manifold _root_.Topology Function ExoticSphere.Cap
open Function Set Filter Manifold.PartialDiffeomorph _root_.Topology
open Skein SeparatingCut ExoticSphere.ParallelCore Retiming Sector Sector.Region
open AnnularTrace ExoticSphere.WesternCollar
open _root_.OAI.Geometry.Skein.ProductCharts (prod)
open _root_.OAI.Geometry.Skein.Isotopy.ParallelTori (mix mix_zero mix_one frameOfDetNeZero coe_frameOfDetNeZero)
noncomputable section

open FiberContraction
local notation "η" => Real.smoothTransition
local notation "Op" => Euclidean 2

local notation "TT" => Icc (0:ℝ) 1
abbrev zeroSection : Set TorusTube := ((univ : Set Torus) ×ˢ ({0} : Set Op))

variable {S : Ambient} (c : Manifold.SmoothPartialEquiv TubeModel AmbientSpace TorusTube S.X)
variable {V : Set (Euclidean 2)} (v : IsOpen V) (y : Convex ℝ V) (s : cylinder V ⊆ c.source)
variable {f g : Euclidean 2 → Euclidean 2}

def fiberMap (f : Euclidean 2 → Euclidean 2) (p : TorusTube) : S.X := c (p.1, f p.2)

def fiberChart (A : Manifold.SmoothPartialEquiv Op Op Op Op) :=
  (prod (refl TorusModel Torus) A).trans c

include c v y s
private lemma exists_near_core_of_det_ne_zero {U : Set Op} (o : IsOpen U) (p : U ∈ 𝓝 (0 : Op))
    (a : ContDiffOn ℝ ∞ f U) (b : ContDiffOn ℝ ∞ g U) (e : f 0 ∈ V) (h : g 0 ∈ V)
    (r : ∀ t ∈ TT, (mix t (fderiv ℝ f 0) (fderiv ℝ g 0)).det ≠ 0) :
    ∃ m : PositiveDiffeomorph S, m.IsotopicIn (cylinderImage c V) ∧ ∀ z ∈ zeroSection,
      m.f ∘ fiberMap c f =ᶠ[𝓝 z] fiberMap c g := by
  obtain ⟨D, i, k, d, j⟩ := Manifold.PlanarInterpolation.exists_common_domain f g p o a b r y v e h
  have T (t : ℝ) : Real.smoothTransition t ∈ TT :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  let X (t : ℝ) : Manifold.SmoothPartialEquiv Op Op Op Op :=
    ExoticSphere.SlotChart.patch D k _ (j _ (T t)).2.2 (j _ (T t)).2.1
  let W (t : ℝ) := fiberChart c (X t)
  let E (t : ℝ) (x : TorusTube) :
      W t x = c (x.1, Manifold.PlanarInterpolation.interpolate f g (η t) x.2) := rfl
  let Q := cylinder D
  have l (t : ℝ) (x : TorusTube) (a : x ∈ Q) :
      (x.1, Manifold.PlanarInterpolation.interpolate f g (η t) x.2) ∈ cylinder V :=
    ⟨trivial, (j _ (T t)).1 a.2⟩
  let B : ChartFamily S TubeModel TorusTube Q := {
    chart := W
    isOpen := isOpen_univ.prod k
    subset_source t := fun x p => ⟨p, s (l t x p)⟩
    smooth t x p := by
      change ContMDiffAt (TimeProductModel TubeModel) (𝓡 4) ∞ (fun v : ℝ ×
          TorusTube => c (v.2.1, Manifold.PlanarInterpolation.interpolate f g (η v.1) v.2.2)) (t, x)
      refine (c.contMDiffAt (s (l t x p))).comp (t, x) (f := fun v : ℝ ×
          TorusTube => (v.2.1, Manifold.PlanarInterpolation.interpolate f g (η v.1) v.2.2)) ?_
      change ContMDiffAt ((modelWithCornersSelf ℝ ℝ).prod _) _ ∞ _ _
      rw [modelWithCornersSelf_prod (E := TorusModel) (F := Op)]
      exact contMDiffAt_snd.fst.prodMk ((Manifold.PlanarInterpolation.contDiffAt_interpolate f g o a
            b _ _ (d p.2)).contMDiffAt.comp
        (t, x) (f := fun p : ℝ × TorusTube => (η p.1, p.2.2))
        ((Real.smoothTransition.contDiff.contMDiff.contMDiffAt.comp (t, x) contMDiffAt_fst).prodMk_space contMDiffAt_snd.snd)) }
  have I : zeroSection ⊆ Q := prod_mono subset_rfl (singleton_subset_iff.mpr (mem_of_mem_nhds i))
  obtain ⟨m, h, u⟩ :=
    ExoticSphere.SlotChart.Framing.AmbientSlide.slides_of_isPreconnected (b := B) (K := zeroSection)
      (isCompact_univ.prod isCompact_singleton)
    I (c.isOpen_image (U := cylinder V) (isOpen_univ.prod v) s)
      (fun t => by rintro _ ⟨x, w, rfl⟩; exact ⟨_, l t x (I w), rfl⟩) 0 1
  refine ⟨m, h, fun z d => ?_⟩
  have K (t : ℝ) (z : TorusTube) :
      B.chart t z = fiberMap c (Manifold.PlanarInterpolation.interpolate f g (η t)) z := rfl
  filter_upwards [u z d] with w h
  change m.f (B.chart 0 w) = B.chart 1 w at h
  rw [K, K, Real.smoothTransition.one, Real.smoothTransition.zero,
    show Manifold.PlanarInterpolation.interpolate f g 0 = f from funext (fun _ => mix_zero ..),
    show Manifold.PlanarInterpolation.interpolate f g 1 = g from funext (fun _ => mix_one ..)] at h
  exact h

variable (a b : Manifold.SmoothPartialEquiv Op Op Op Op)
variable (i : 0 ∈ a.source) (j : 0 ∈ b.source) (e : a 0 ∈ V) (f' : b 0 ∈ V)
variable (h : 0 < (a.tangent 0).det * (b.tangent 0).det)
include h
include i j e f'
lemma exists_near_core :
    ∃ m : PositiveDiffeomorph S, m.IsotopicIn (cylinderImage c V) ∧ ∀ z ∈ zeroSection,
      m.f ∘ fiberMap c a =ᶠ[𝓝 z] fiberMap c b := by
  obtain ⟨C, p, q⟩ := Isotopy.ParallelTori.exists_common_frame (a.tangentIso i) (b.tangentIso j) (by exact h)
  let r (x : Euclidean 2) := (a 0)+C x
  have V : r 0∈V := by simpa [r]
  have w (a : Manifold.SmoothPartialEquiv Op Op Op Op) : ContDiffOn ℝ ∞ (a : Op→Op) a.source :=
    fun x p => (contMDiffAt_iff_contDiffAt.mp (a.contMDiffAt p)).contDiffWithinAt
  have k : ContDiff ℝ ∞ r := contDiff_const.add C.contDiff
  have u : fderiv ℝ r 0 = C.toContinuousLinearMap := (C.hasFDerivAt.const_add _).fderiv
  obtain ⟨m₁, t₁, s₁⟩ :=
    exists_near_core_of_det_ne_zero (g := r) c v y s a.open_source (a.open_source.mem_nhds i)
      (w a) k.contDiffOn
    e V (fun t l => by rw [← mfderiv_eq_fderiv, u]; exact p t l)
  obtain ⟨m₂, t₂, s₂⟩ :=
    exists_near_core_of_det_ne_zero (g := r) c v y s b.open_source (b.open_source.mem_nhds j)
      (w b) k.contDiffOn
    f' V (fun t l => by rw [← mfderiv_eq_fderiv, u]; exact q t l)
  refine ⟨m₁.trans m₂.symm, t₁.trans t₂.symm, fun z i => ?_⟩
  filter_upwards [s₁ z i, s₂ z i] with x t s
  change m₂.f.symm (m₁.f (fiberMap c a x)) = _
  rw [show m₁.f _ = _ from t, ← (show m₂.f (fiberMap c b x) = _ from s),
      Diffeomorph.symm_apply_apply]
omit i j e f' h

/- Compress in the home-chart. -/
private abbrev closedDisk (R : ℝ) : Set Op := Metric.closedBall 0 R

private abbrev openDisk (R : ℝ) : Set Op := Metric.ball 0 R

variable {R r : ℝ} (u : 0 < R)
variable (A : openDisk R ⊆ a.source) (M : MapsTo a (openDisk R) V)
variable (D : openDisk R ⊆ b.source) (N : MapsTo b (openDisk R) V)

include u A M
include v s
omit y
private lemma exists_compression (L : ℝ) (k : L < R) (p : 0 < r) (q : r ≤ 1) :
    ∃ m : PositiveDiffeomorph S, m.IsotopicIn (cylinderImage c V) ∧ ∀ z ∈
      (FiberContraction.cylinder (FiberIsotopy.closedDisk L)),
      m.f ∘ fiberMap c a =ᶠ[𝓝 z] fiberMap c a ∘ (tubeChart p q 0 1) := by
  let χ := fiberChart c a
  let U := cylinder (openDisk R)
  have i : U ⊆ χ.source := fun x t => ⟨⟨trivial, A t.2⟩, s ⟨trivial, M t.2⟩⟩
  let a' : (0 : Op) ∈ openDisk R := Metric.mem_ball_self u
  let t :=
    FiberContraction.chartFamily χ (S := S) p q (0 : Op) Metric.isOpen_ball (convex_ball 0 R) a' i
  let W := cylinder (FiberIsotopy.closedDisk L)
  have w : W ⊆ U := prod_mono subset_rfl (Metric.closedBall_subset_ball k)
  obtain ⟨m, h, s⟩ :=
    ExoticSphere.SlotChart.Framing.AmbientSlide.slides_of_isPreconnected (b := t) (K := W)
      (Z := cylinderImage c V) (isCompact_univ.prod (isCompact_closedBall ..))
    w (c.isOpen_image (isOpen_univ.prod v) s) (by
      rintro t x ⟨p', p'', rfl⟩
      have y := mapsTo_cylinder p q 0 a' (convex_ball 0 R) t (w p'')
      exact mem_image_of_mem _ ⟨trivial, M y.2⟩) 0 1
  exact ⟨m, h, fun z w => (s z w).mono (fun y i => by
      change m.f (fiberMap c a (tubeChart p q 0 0 y)) = fiberMap c a (tubeChart p q 0 1 y) at i
      rw [tubeChart_zero] at i; exact i)⟩

include D N y h

theorem exists_on_closedDisk (L : ℝ) (k : L < R) :
    ∃ m : PositiveDiffeomorph S, m.IsotopicIn (cylinderImage c V) ∧ ∀ z ∈
      (FiberContraction.cylinder (FiberIsotopy.closedDisk L)),
      m.f ∘ fiberMap c a =ᶠ[𝓝 z] fiberMap c b := by
  classical
  let w : 0 ∈ openDisk R := Metric.mem_ball_self u
  obtain ⟨m, p, q⟩ := exists_near_core c v y s a b (A w) (D w) (M w) (N w) h

  -- Compress the closed disk, transport near the core, then undo the compression.
  let X := _root_.interior {z : TorusTube | m.f (fiberMap c a z) = fiberMap c b z}
  let B : ℝ → TorusTube → TorusTube := fun t z => (z.1, t • z.2)
  have H : Continuous (uncurry B) := by unfold B Function.uncurry; fun_prop
  have i : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ z ∈ cylinder (FiberIsotopy.closedDisk L), B t z ∈ X := by
    apply (IsCompact.eventually_forall_of_forall_eventually (isCompact_univ.prod
          (isCompact_closedBall ..)))
    intro p _; apply H.continuousAt.eventually
    have j : (0 : ℝ) • p.2 = 0 := zero_smul _ _
    exact isOpen_interior.mem_nhds (show B 0 p ∈ X from mem_interior_iff_mem_nhds.mpr
        (q (p.1, (0 : ℝ) • p.2) ⟨trivial, j⟩))
  obtain ⟨rate, ⟨ri, r⟩, p'⟩ := Filter.nonempty_of_mem (inter_mem
    (mem_nhdsWithin_of_mem_nhds (i.and (eventually_lt_nhds (zero_lt_one : (0 : ℝ) < 1))))
    (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)))
  have G : 0 < rate := p'
  let F := tubeChart G r.le 0 1
  obtain ⟨f, fu, fs⟩ := exists_compression c v s a u A M L k G r.le
  obtain ⟨g, gu, gs⟩ := exists_compression c v s b u D N L k G r.le
  refine ⟨(f.trans m).trans g.symm, (fu.trans p).trans gu.symm, fun z a' => ?_⟩
  have v : B rate z = F z := (tubeChart_one G r.le _ z |>.trans (by
    dsimp only [B]; simp [FiberContraction.contract])).symm
  have u : m.f ∘ fiberMap c a =ᶠ[𝓝 (F z)] fiberMap c b :=
    mem_interior_iff_mem_nhds.mp (v ▸ ri z a' : F z ∈ X)
  have H : ContinuousAt (F : TorusTube → TorusTube) z := F.continuousAt ⟨trivial, trivial⟩
  filter_upwards [H.eventually u, fs z a', gs z a'] with t vu vf vg
  change g.f.symm (m.f (f.f (fiberMap c a t))) = _
  rw [show f.f (fiberMap c a t) = fiberMap c a (F t) from vf, (show m.f (fiberMap c a (F t)) =
        fiberMap c b (F t) from vu), ←(show g.f _ = fiberMap c b (F t) from vg),
      Diffeomorph.symm_apply_apply]

end

end OAI.Geometry.Skein.FramedTube.FiberIsotopy
