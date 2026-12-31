module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteAssets
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EmitterCurvatureResult
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsMetricBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal

/-!
# Winding through nearby moves

Re-use stability of the emitter's strict curvature test. It suffices
to know metric convergence (or that of agreeing germs) on the limiting
tested track. No symmetry assumption on the approximants.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal

set_option autoImplicit false

noncomputable section
open SmoothBranching.Extensions

open _root_.Set _root_.Filter Emitter Bichar
open scoped Topology Matrix.Norms.Elementwise

def combine (x : Mat 4 4 × T4 4) : ℂ :=
  ⟨Curvature.k x.1 x.2, Curvature.p x.1 x.2⟩

lemma combine_cd {x : Mat 4 4 × T4 4} (hx : x.1.det ≠ 0) : ContDiffAt ℝ 0 combine x := by
  refine contDiffAt_zero.mpr ⟨{x | x.1.det ≠ 0},
    continuous_fst.matrix_det.continuousAt.eventually (eventually_ne_nhds hx), ?_⟩
  intro y hy
  exact ContinuousAt.continuousWithinAt (Curvature.tends_complex
    (Curvature.tends_k hy continuous_fst.continuousAt continuous_snd.continuousAt)
    (Curvature.tends_p hy continuous_fst.continuousAt continuous_snd.continuousAt))

variable {ι : Type} {l : Filter ι}
    {g : ι → Met} {g₀ : Met} {pos : ι → ℝ → V 4} {pos₀ : ℝ → V 4} {T : ℝ}

lemma wind_stable
    (hn : ∀ t, (g₀ (pos₀ t)).det ≠ 0)
    (hg : ∀ t, TendsCAt 2 l g g₀ (pos₀ t))
    (hp : TendsCOn 0 l pos pos₀ univ)
    (hw : StationWinds (Coord.K g₀ ∘ pos₀) (Coord.P g₀ ∘ pos₀) T) :
    ∀ᶠ i in l, StationWinds (Coord.K (g i) ∘ pos i) (Coord.P (g i) ∘ pos i) T := by
  let pair (g : Met) (x : V 4) : ℂ := ⟨Coord.K g x, Coord.P g x⟩
  have ht (t) : TendsCAt 0 l (fun i => pair (g i) ∘ pos i) (pair g₀ ∘ pos₀) t :=
    (hp t trivial).andThen ((((hg t).of_le (by decide)).prodMk
      ((hg t).riemann (by decide) (hn t))).andThen
        (combine_cd (x := (g₀ (pos₀ t), Coord.riemann g₀ (pos₀ t))) (hn t)).tendsCAt)
  obtain ⟨a, b, sub, ht₀⟩ := hw
  have hc : ∀ᶠ p in l ×ˢ 𝓝ˢ (Icc a b), ContDiffAt ℝ 0 (pair (g p.1) ∘ pos p.1) p.2 :=
    isCompact_Icc.mem_prod_nhdsSet_of_forall fun t _ =>
      (ht t).eventually_contDiffAt le_rfl (by decide)
  obtain ⟨_, _, hev⟩ := ht₀.stable (F := fun i => pair (g i) ∘ pos i)
    (fun t _ => (ht t).tendsto)
    (hc.curry.mono fun _ hi _ hx =>
      ContDiffAt.continuousAt (𝕜 := ℝ) (n := 0) (subset_of_mem_nhdsSet hi hx))
  exact hev.mono fun _ hi => ⟨a, b, sub, hi.2⟩

lemma contracting_conv {x : V 4} (h : TendsCAt 2 l g g₀ x) :
    TendsCAt 2 l (fun i => contracting 0 (g i)) (contracting 0 g₀) x := by
  have hc : ContDiffAt ℝ 2 (fun x => Real.exp (2 * stamp 0 (x 0))) x := by
    simp [stamp]
    fun_prop
  exact hc.tendsCAt.smul h

lemma congr_wind {g g' : Met} {pos : ℝ → V 4} (h : ∀ t, g =ᶠ[𝓝 (pos t)] g')
    (hw : StationWinds (Coord.K g ∘ pos) (Coord.P g ∘ pos) T) :
    StationWinds (Coord.K g' ∘ pos) (Coord.P g' ∘ pos) T := by
  have hk : Coord.K g ∘ pos = Coord.K g' ∘ pos := by
    funext t
    simp only [Function.comp_apply, Coord.K, (h t).eq_of_nhds, Coord.riemann_congr (h t)]
  have hp : Coord.P g ∘ pos = Coord.P g' ∘ pos := by
    funext t
    simp only [Function.comp_apply, Coord.P, (h t).eq_of_nhds, Coord.riemann_congr (h t)]
  rwa [← hk, ← hp]

public theorem windProvider : WindLaw where
  stable hs := wind_stable (fun t => (hs t).det_ne)
  via {ι l _ s s₀ g} hs hg he hp hP hw := by
    have hn (t) : (contracting 0 s₀.i (s₀.redPoint t)).det ≠ 0 := by
      rw [contracting, Matrix.det_smul]
      exact mul_ne_zero (pow_ne_zero _ (Real.exp_pos _).ne') (hs t).det_ne
    filter_upwards [wind_stable hn (fun t => contracting_conv (hg t)) hp hw, he, hP] with i hi h hP
    rw [Shell.Winds, hP]
    refine congr_wind ?_ hi
    intro t
    filter_upwards [h t] with x hx
    rw [Shell.contractingI, contracting, contracting, hx]

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Cal.windProvider

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal
