module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Flow.String
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.GoodFil
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AnalyticPt
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.OpenImpl

/-!
# A log-growth criterion
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Flow

open BSD.Common TruncPath BSD.Plate AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Analytic Topology

variable {X Y : Sch ℂ} {M : Stage (X.pts ℂ)} {d : ℕ}
  {a : X.pts ℂ} {fil : Flag d a} {R : Scale M}

/-- Form hypotheses for compactness and variation. -/
structure Fret (R : Scale M) (j : X ⟶ Y) : Prop where
  smooth (x : ℂ → X.pts ℂ) (z) : X.AnalyticPtAt x z → (Room ℂ).SmoothAt M x z
  high (x : ℂ → X.pts ℂ) (z) : X.AnalyticPtAt x z →
    ∀ v ∈ R.f 1, (Turn.std ℂ).High 1 ((Room ℂ).pull M x v.val z)
  growth (u : ℂ → X.pts ℂ) (v : ℂ → Y.pts ℂ) : Y.AnalyticPtAt v 0 →
    (j.onPts ℂ ∘ u) =ᶠ[𝓝[≠] 0] v →
    ∀ t, ∀ w ∈ R.f t, ∃ C : ℝ, ∀ z : ℂ, z.re ≤ -C →
      ‖show Blade ℂ from (Room ℂ).pull M (u ∘ Complex.exp) w.val z‖ ≤ C

variable (j : X ⟶ Y) [IsOpenImmersion j.scheme.left] [IsProper Y.scheme.hom]

omit [IsOpenImmersion j.scheme.left] in
private lemma closeDisk {x : ℂ → X.pts ℂ} (h : Cusp X (Real.exp 1) x) :
    ∃ v : ℂ → Y.pts ℂ, (∀ z, ‖z‖ < Real.exp 1 → Y.AnalyticPtAt v z) ∧
      ∀ z ∈ halfPlane (Real.exp 1), j.onPts ℂ (x z) = v (Complex.exp z) := by
  obtain ⟨C, U, i, f, u, curve, op, a, hit⟩ := h
  have : C.IsCurve := ⟨curve⟩
  have := C.integral_curve
  have := C.smooth_dim_curve
  have : Nonempty U.scheme.left := by
    obtain ⟨t, -⟩ := hit 0 (by simp [halfPlane])
    exact ⟨U.support t⟩
  obtain ⟨g, e⟩ := C.extend_open_proper_curve i (f ≫ j)
  refine ⟨_, fun z hz => (a z (by simpa)).app g, fun z hz => ?_⟩
  obtain ⟨t, t₁, t₂⟩ := hit z hz
  rw [←t₁, ←t₂]
  exact congrArg (fun k : U ⟶ Y => k.onPts ℂ t) e.symm

private lemma plane :
    halfPlane (Real.exp 1) = {z | z.re < 1} := by simp [halfPlane, Complex.norm_exp]

theorem Band.good (B : Band R fil) (s : Solvable) (log : Fret R j)
    (unit : 1 ∈ fil a) : GoodFil X d a fil where
  unit := unit
  graded _ := B.graded s
  interior D h p a hp := B.interior s h p hp
    (fun z hz => log.smooth _ _ (a z hz)) (fun z hz => log.high _ _ (a z hz))
  cusp p h hp K k := by
    obtain ⟨v, a, e⟩ := closeDisk j h
    let D : Opens ℂ := ⟨halfPlane (Real.exp 1),
      by rw [plane]; exact isOpen_lt Complex.continuous_re continuous_const⟩
    have sub : left ⊆ D := fun z hz =>
      plane.ge (lt_of_le_of_lt (show z.re ≤ 0 from hz) zero_lt_one)
    have cv : Convex ℝ (halfPlane (Real.exp 1)) := by
      rw [plane]
      exact convex_halfSpace_lt Complex.reCLM.isLinear _
    let u z := p.x (Complex.log z)
    have eq z (hz : ‖z‖ < Real.exp 1) (nz : z ≠ 0) : j.onPts ℂ (u z) = v z := by
      simpa [Complex.exp_log nz] using e (Complex.log z)
        (by simpa [halfPlane, Complex.exp_log nz])
    have z : ‖(0:ℂ)‖ < Real.exp 1 := by simp [Real.exp_pos]
    refine B.cusp s D sub cv p hp ?_ ?_ (log.growth u v (a 0 z) ?_) k
    · intro z
      exact j.app_injective_of_mono _ ((e z z.2).trans (eq _ z.2 (Complex.exp_ne_zero _)).symm)
    · intro z
      apply log.smooth
      refine j.analytic_of_open ((a _ z.2).congr ?_)
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds z.2,
        eventually_ne_nhds (Complex.exp_ne_zero _)] with w b n
      exact (eq w b n).symm
    · rw [EventuallyEq, eventually_nhdsWithin_iff]
      exact (continuous_norm.continuousAt.eventually_lt continuousAt_const z).mono eq

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Flow
