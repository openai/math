import OAI.Geometry.Skein.Diagram

/-!
A height function with a product collar defines a separating slice, two sides and the framed link
traced by a surface at that slice.
-/

namespace OAI.Geometry.Skein.Cut

open scoped ContDiff _root_.Manifold _root_.Topology Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

variable (X Y : Type) [TopologicalSpace X] [ChartedSpace AmbientSpace X]
  [TopologicalSpace Y] [ChartedSpace (Euclidean 3) Y]

scoped instance productCharts : ChartedSpace (ℝ × Euclidean 3) (ℝ × Y) := prodChartedSpace _ _ (Euclidean 3) Y

abbrev levels : Set ℝ := Ioo (-1) 1

abbrev Level := ↥levels

/-- Include height data (convenient when comparing many parallel cuts). -/
structure Separator where
  height : X → ℝ
  continuous_height : Continuous height
  collar : Manifold.SmoothPartialEquiv (ℝ × Euclidean 3) AmbientSpace (ℝ × Y) X
  source : collar.source = Prod.fst ⁻¹' levels
  target : collar.target = height ⁻¹' levels
  height_collar : ∀ r ∈ levels, ∀ y, height (collar (r, y)) = r

/-- The actual full links possible on slices. -/
structure Link where
  sheet : FramedSubmanifold (Euclidean 3) Y 1
  closed : IsClosed sheet.support

variable {X Y}

inductive Side
  | incoming
  | outgoing
  deriving DecidableEq

def Side.flip : Side → Side | .incoming => .outgoing | .outgoing => .incoming

namespace Separator
variable (S : Separator X Y) (a b : Level)

def seam : Set X := S.height ⁻¹' {a.val}

def carrier : Side → Set X
  | .incoming => {x | a.val ≤ S.height x}
  | .outgoing => {x | S.height x ≤ a.val}

def embed (y : Y) := S.collar (a.val, y)

-- Collar-coordinate conormal along the seam.
variable (s : FramedSubmanifold AmbientSpace X 2)

def sliceFrame (y : Y) : Euclidean 3 →L[ℝ] Euclidean 2 :=
  (s.frame (S.embed a y)).comp ((S.collar.tangent (a.val, y)).comp (ContinuousLinearMap.inr ℝ ℝ
        (Euclidean 3)))

structure Trace (L : Link Y) : Prop where
  support_eq : ∀ y : Y, S.embed a y ∈ s.support ↔ y ∈ L.sheet.support
  frame_eq : L.sheet.frame = S.sliceFrame a s

end Separator

end

end OAI.Geometry.Skein.Cut

/-! ## Localizing changes by ambient diffeotopy -/

namespace OAI.Geometry.Skein

open scoped _root_.Topology _root_.Manifold Function ContDiff
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

variable {X Y : Type} [TopologicalSpace X] [ChartedSpace AmbientSpace X]

variable {f g k : X ≃ₘ⟮𝓡 4, 𝓡 4⟯ X}
namespace Isotopy

def comp (γ : Isotopy f) (ν : Isotopy g) : Isotopy (f.trans g) where
  step t := (γ.step t).trans (ν.step t)
  starts := by rw [γ.starts, ν.starts]; rfl
  ends := by rw [γ.ends, ν.ends]
  smooth := ν.smooth.comp (contMDiff_fst.prodMk γ.smooth)
  smooth_inv := γ.smooth_inv.comp (contMDiff_fst.prodMk ν.smooth_inv)

lemma along (γ : Isotopy f) (x : X) : Continuous fun t : ℝ => γ.step t x :=
  γ.smooth.continuous.comp (continuous_id.prodMk continuous_const)

end Isotopy

lemma preservesOrientation_refl (o : Manifold.ChartOrientation AmbientSpace X) :
    o.PreservesOrientation o (Diffeomorph.refl _ _ _).toPartialDiffeomorph := by
  intro b x _ hb
  refine o.positive_congr ⟨by trivial, hb⟩ hb ?_
  exact EventuallyEq.refl _ _

namespace Isotopy

private def PreservesOrientationAt (o : Manifold.ChartOrientation AmbientSpace X)
    (f : X ≃ₘ⟮𝓡 4, 𝓡 4⟯ X) (x : X) :=
  ∀ (b : Manifold.SmoothChart AmbientSpace X), f x ∈ b.source →
    (o.positive (f.toPartialDiffeomorph.trans b) x ↔ o.positive b (f x))

variable (o : Manifold.ChartOrientation AmbientSpace X) (γ : Isotopy f)

-- Independent of chart.
private lemma orientation_criterion (x : X) (b : Manifold.SmoothChart AmbientSpace X)
    (hb : f x ∈ b.source) :
    PreservesOrientationAt o f x ↔ (o.positive (f.toPartialDiffeomorph.trans b) x ↔
        o.positive b (f x)) := by
  refine ⟨fun p => p b hb, fun h a ha => ?_⟩
  have h' := o.compatible _ a _ hb ha
  have ht :=
    o.compatible (f.toPartialDiffeomorph.trans b) (f.toPartialDiffeomorph.trans a) x
      ⟨by trivial, hb⟩ ⟨by trivial, ha⟩
  have he :
      Manifold.PositiveTransition _ _ (f.toPartialDiffeomorph.trans b)
        (f.toPartialDiffeomorph.trans a) x ↔
      Manifold.PositiveTransition _ _ b a (f x) := by
    unfold Manifold.PositiveTransition
    rw [tangent_congr _ (b.symm.trans a) (Eventually.of_forall fun z => by
      change a (f (f.symm (b.symm z))) = _; rw [f.apply_symm_apply]; rfl)]; rfl
  tauto

private lemma step_local (x : X) (t : ℝ) (b : Manifold.SmoothChart AmbientSpace X)
    (h : γ.step t x ∈ b.source) :
    ∀ᶠ s in 𝓝 t, PreservesOrientationAt o (γ.step s) x = PreservesOrientationAt o (γ.step t) x := by
  let c (s : ℝ) := (γ.step s).toPartialDiffeomorph.trans b
  let a := c t
  have hU : x ∈ a.source := ⟨by trivial, h⟩
  have hx : a.symm (a x) = x := a.symm_apply_apply hU
  let K (s : ℝ) := a.symm.trans (c s)
  have hs : ContDiffAt ℝ ∞ (uncurry fun s : ℝ => (K s : AmbientSpace → AmbientSpace)) (t, a x) := by
    apply contMDiffAt_iff_contDiffAt.mp
    let z : ℝ × AmbientSpace := (t, a x)
    have hd := (a.symm.contMDiffAt (a.mem_target hU)).comp z contDiff_snd.contMDiff.contMDiffAt
    have hf := γ.smooth.contMDiffAt.comp z (contDiff_fst.contMDiff.contMDiffAt.prodMk hd)
    apply (b.contMDiffAt _).comp z hf; change γ.step t (a.symm (a x)) ∈ b.source; rwa [hx]
  have hg : ContinuousAt (fun s : ℝ => ((K s).tangent (a x)).det) t := by
    simp_rw [tangent, mfderiv_eq_fderiv]
    apply ContinuousLinearMap.continuous_det.continuousAt.comp
    exact (ContDiffAt.fderiv (g := fun _ => a x) (m := ∞) hs contDiffAt_const
        (by simp)).continuousAt
  have hp : Manifold.PositiveTransition AmbientSpace X a (c t) x :=
    (o.compatible a a x hU hU).mp Iff.rfl
  have hop : ∀ᶠ s in 𝓝 t, Manifold.PositiveTransition AmbientSpace X a (c s) x :=
    hg (lt_mem_nhds hp)
  have ho : Tendsto (fun s => γ.step s x) (𝓝 t) (𝓝 (γ.step t x)) := (γ.along x).continuousAt
  filter_upwards [ho.eventually (o.local_const b _ h), ho (b.open_source.mem_nhds h),
      hop] with s he he' hx'
  rw [eq_iff_iff, orientation_criterion o _ _ he', orientation_criterion o x b h]
  have hd := (o.compatible a (c s) x hU ⟨by trivial, he'⟩).mpr hx'
  change (o.positive (c s) _ ↔ o.positive b _) ↔ (o.positive a _ ↔ o.positive b _)
  rw [← hd];
  exact iff_congr Iff.rfl he

variable [IsManifold (𝓡 4) ∞ X]

theorem oriented_time (t : ℝ) : o.PreservesOrientation o (γ.step t).toPartialDiffeomorph := by
  intro b x _ hb
  have h : IsLocallyConstant fun s : ℝ => PreservesOrientationAt o (γ.step s) x := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro s; exact step_local o γ x s (ofChartAt AmbientSpace X (γ.step s x)) (mem_ofChartAt_source ..)
  have ht : PreservesOrientationAt o (γ.step t) x := by
    have hs : PreservesOrientationAt o (γ.step t) x = PreservesOrientationAt o (γ.step 0) x :=
      h.apply_eq_of_preconnectedSpace t 0
    rw [hs, γ.starts]; exact fun c hc => preservesOrientation_refl o c x (by trivial) hc
  exact ht b hb

include γ in
theorem oriented : o.PreservesOrientation o f.toPartialDiffeomorph := by
  rw [← γ.ends]; exact γ.oriented_time o 1

end Isotopy

end

end OAI.Geometry.Skein
