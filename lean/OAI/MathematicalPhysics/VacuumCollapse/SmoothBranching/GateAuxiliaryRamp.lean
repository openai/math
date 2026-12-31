module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GraphRadial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Coords
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipal
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsBasic

/-!
# Cutoffs along periodic radial fronts

Common geometry for two constructions:

* Localizing the gate argument between a buffer near the inflow
  and a strictly spacelike outflow boundary.
* Transitioning damping coefficients for an auxiliary torus problem.
  In that application we can also have a characteristic boundary.

We use smooth ramps (up to the given regularity of the front) with
width as small as desired, monotone as functions of the gap. The sign
of their derivative along vectors of interest follows from knowing
the derivative of the gap.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

noncomputable section

section
namespace RadGraph

open Set Filter
open scoped Topology ContDiff

variable {G : RadGraph} {P a b r : ℝ} {k : ℕ∞ω} {x : V 4}

lemma periodic_gap (h : Function.Periodic G.r (P, 0)) :
    Function.Periodic G.gap (tx P 0) := by
  intro y
  have hs : sp (y + tx P 0) = sp y := by
    change sp y + sp (tx P 0) = sp y
    rw [sp_tx, add_zero]
  have hb : base (y + tx P 0) = base y + (P, 0) := by
    unfold base
    rw [hs]
    exact Prod.ext rfl (add_zero _).symm
  unfold gap
  rw [hs, hb, h]

/-- A round, constant-radius front. -/
def const (r : ℝ) : RadGraph := ⟨fun _ => r⟩

lemma reg_const (hr : 0 < r) : (const r).Reg k univ :=
  ⟨fun _ _ => hr, fun _ _ => contDiffAt_const⟩

lemma gap_const (r : ℝ) (x : V 4) :
    (const r).gap x = rad (sp x) - r := rfl

lemma periodic_gap_const (P r : ℝ) :
    Function.Periodic (const r).gap (tx P 0) :=
  periodic_gap (fun _ => rfl)

lemma fderiv_gap_const (r : ℝ) (x : V 4) :
    fderiv ℝ (const r).gap x = fderiv ℝ (fun y => rad (sp y)) x :=
  fderiv_sub_const _

lemma grad_gap_const (r : ℝ) (x : V 4) :
    grad (const r).gap x = grad (fun y => rad (sp y)) x := by
  funext i
  unfold grad pd
  rw [fderiv_gap_const]

lemma outflow_const {g : V 4 → Mat 4 4}
    (h : ∀ x : V 4, rad (sp x) = r →
      (Cone.ofSlice (g x)).temporal (grad (fun y => rad (sp y)) x)) :
    (const r).Outflow g univ := by
  intro x _ hx v hv
  rw [fderiv_gap_const]
  by_cases hz : v = 0
  · rw [hz, map_zero]
  have hh := h x (sub_eq_zero.mp hx) v hv hz
  rw [dotProduct_comm] at hh
  rw [fderiv_apply_eq_sum_pd]
  exact hh.le

/-- Small violations of radial inequalities imply proximity to the
closed annulus, with no loss in the width. -/
lemma Reg.mem_thickening (hg : G.Reg k univ)
    (hr : 0 < r) (hlow : ∀ t z, rad z = 1 → r ≤ G.r (t, z))
    {w : ℝ} (hw : 0 < w)
    (hi : r - rad (sp x) < w) (ho : G.gap x < w) :
    x ∈ Metric.thickening w {y : V 4 | r ≤ rad (sp y) ∧ G.gap y ≤ 0} := by
  rw [Metric.mem_thickening_iff]
  rcases le_or_gt r (rad (sp x)) with hi' | hi'
  · rcases le_or_gt (G.gap x) 0 with ho' | ho'
    · exact ⟨x, ⟨hi', ho'⟩, by rwa [dist_self]⟩
    have hz := hg.gap_proj (p := x) trivial
    refine ⟨G.proj x, ⟨?_, hz.le⟩, lt_of_le_of_lt (G.dist_proj_le x) ?_⟩
    · rw [sub_eq_zero.mp hz]
      exact hlow _ _ (rad_angle _)
    · rwa [abs_of_pos ho']
  · have hz := (reg_const (k := 0) hr).gap_proj (p := x) trivial
    rw [gap_const, sub_eq_zero] at hz
    refine ⟨(const r).proj x, ⟨hz.ge, ?_⟩, lt_of_le_of_lt ((const r).dist_proj_le x) ?_⟩
    · exact sub_nonpos.mpr (hz.le.trans (hlow _ _ (rad_angle _)))
    · rwa [gap_const, abs_sub_comm, abs_of_pos (sub_pos.mpr hi')]

/-- For a property holding locally along a front, get a uniform collar width,
also varying an auxiliary parameter. -/
lemma Reg.uniform_collar_prod {E : Type*} [PseudoMetricSpace E] (hg : G.Reg k univ)
    (hP : 0 < P) (per : Function.Periodic G.gap (tx P 0))
    {q : V 4 → E → Prop} (hp : Function.Periodic q (tx P 0)) {e : E}
    (hq : ∀ x, G.gap x = 0 → ∀ᶠ z in 𝓝 (x, e), q z.1 z.2) :
    ∃ δ > (0 : ℝ), ∀ x, |G.gap x| ≤ δ → ∀ d, dist d e ≤ δ → q x d := by
  let K := {x : V 4 | x 0 ∈ Icc 0 P ∧ G.gap x = 0}
  have hc : IsCompact K :=
    (hg.mono (subset_univ _)).compact_zero isCompact_Icc
  have hsub : K ×ˢ {e} ⊆ interior {z | q z.1 z.2} := by
    rintro ⟨x, _⟩ ⟨hx, rfl⟩
    exact mem_interior_iff_mem_nhds.mpr (hq x hx.2)
  obtain ⟨w, hw, h⟩ := (hc.prod isCompact_singleton).exists_thickening_subset_open
    isOpen_interior hsub
  obtain ⟨δ, hδ, hδw⟩ := exists_between hw
  refine ⟨δ, hδ, fun x hx d hd => ?_⟩
  obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico hP (x 0) 0
  rw [← hp.zsmul n x]
  let y := x + n • tx P 0
  have hy : y 0 ∈ Icc 0 P := by
    simpa [y] using Ico_subset_Icc_self hn
  have hy' : |G.gap y| ≤ δ := by rwa [show G.gap y = G.gap x from per.zsmul n x]
  apply interior_subset (h (a := (y, d)) ?_)
  rw [Metric.mem_thickening_iff]
  refine ⟨(G.proj y, e), ⟨⟨hy, hg.gap_proj trivial⟩, rfl⟩, ?_⟩
  exact lt_of_le_of_lt (max_le ((G.dist_proj_le y).trans hy') hd) hδw

lemma Reg.uniform_collar (hg : G.Reg k univ)
    (hP : 0 < P) (per : Function.Periodic G.gap (tx P 0))
    {q : V 4 → Prop} (hp : Function.Periodic q (tx P 0))
    (hq : ∀ x, G.gap x = 0 → ∀ᶠ y in 𝓝 x, q y) :
    ∃ δ > (0 : ℝ), ∀ x, |G.gap x| ≤ δ → q x := by
  have hp' : Function.Periodic (fun x (_ : ℝ) => q x) (tx P 0) :=
    fun x => funext fun _ => hp x
  obtain ⟨δ, hδ, h⟩ := hg.uniform_collar_prod hP per hp' (e := 0)
    (fun x hx => continuousAt_fst.eventually (hq x hx))
  exact ⟨δ, hδ, fun x hx => h x hx 0 (by simpa using hδ.le)⟩

/-- A regular monotone transition across a periodic front.
Derivative proportionality needed only in the transition;
off it we have the simpler `IsRamp.fderiv_zero`. -/
structure IsRamp (G : RadGraph) (k : ℕ∞ω) (P a b : ℝ) (f : V 4 → ℝ) : Prop where
  cd : ContDiff ℝ k f
  per : Function.Periodic f (tx P 0)
  nonneg : ∀ x, 0 ≤ f x
  le_one : ∀ x, f x ≤ 1
  zero : ∀ {x}, G.gap x ≤ a → f x = 0
  one : ∀ {x}, b ≤ G.gap x → f x = 1
  deriv : ∀ {x}, G.gap x ∈ Ioo a b →
    ∃ c : ℝ, 0 ≤ c ∧ fderiv ℝ f x = c • fderiv ℝ G.gap x

lemma IsRamp.fderiv_zero {f : V 4 → ℝ}
    (hf : G.IsRamp k P a b f) (hx : G.gap x ∉ Ioo a b) :
    fderiv ℝ f x = 0 := by
  rcases le_or_gt (G.gap x) a with h | h
  · exact IsLocalMin.fderiv_eq_zero
      (Eventually.of_forall fun y => (hf.zero h).le.trans (hf.nonneg y))
  · have hb : b ≤ G.gap x := le_of_not_gt fun hb => hx ⟨h, hb⟩
    exact IsLocalMax.fderiv_eq_zero
      (Eventually.of_forall fun y => (hf.le_one y).trans (hf.one hb).ge)

private lemma hasStep (hab : a < b) :
    ∃ u : ℝ → ℝ, ContDiff ℝ ∞ u ∧ Monotone u ∧
      (∀ x, 0 ≤ u x) ∧ (∀ x, u x ≤ 1) ∧
      (∀ x ≤ a, u x = 0) ∧ (∀ x, b ≤ x → u x = 1) := by
  have h := sub_pos.mpr hab
  refine ⟨fun x => Real.smoothTransition ((x - a) / (b - a)),
    Real.smoothTransition.contDiff.comp (by fun_prop),
    fun _ _ hxy => Real.smoothTransition.monotone
      (div_le_div_of_nonneg_right (sub_le_sub_right hxy a) h.le),
    fun _ => Real.smoothTransition.nonneg _,
    fun _ => Real.smoothTransition.le_one _, ?_, ?_⟩
  · exact fun _ hx => Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) h.le)
  · exact fun _ hx => Real.smoothTransition.one_of_one_le
      ((one_le_div h).mpr (sub_le_sub_right hx a))

lemma Reg.exists_ramp (hg : G.Reg k univ) (hk : k ≠ 0) (ht : k ≤ ∞)
    (per : Function.Periodic G.gap (tx P 0)) (hab : a < b)
    (hlow : ∀ t z, rad z = 1 → -a < G.r (t, z)) :
    ∃ f, G.IsRamp k P a b f := by
  let G' : RadGraph := ⟨fun y => G.r y + a⟩
  have reg' : G'.Reg k univ :=
    ⟨fun _ hx => neg_lt_iff_pos_add.mp (hlow _ _ hx),
      fun hx hy => (hg.cd hx hy).add contDiffAt_const⟩
  have e (x) : G'.gap x = G.gap x - a := (sub_sub ..).symm
  have axis (x : V 4) (hx : sp x = 0) : ∀ᶠ y in 𝓝 x, G.gap y < a := by
    simpa only [e, sub_neg] using reg'.eventually_neg_axis trivial hx
  obtain ⟨u, cd, hm, h0, h1, ha, hb⟩ := hasStep hab
  refine ⟨u ∘ G.gap, ?_, per.comp _, fun _ => h0 _, fun _ => h1 _,
    fun hx => ha _ hx, fun hx => hb _ hx, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : sp x = 0
    · apply (contDiffAt_const (c := 0)).congr_of_eventuallyEq
      exact (axis x hx).mono fun y hy => ha _ hy.le
    · exact (cd.of_le ht).contDiffAt.comp _ (hg.cd_gap trivial hx)
  · intro x hx
    have hs : sp x ≠ 0 := fun hs => hx.1.asymm (axis x hs).self_of_nhds
    have hu := ((cd.of_le ht).differentiable hk (G.gap x)).hasDerivAt
    have hd := ((hg.cd_gap trivial hs).differentiableAt hk).hasFDerivAt
    exact ⟨_, hm.deriv_nonneg, (hu.comp_hasFDerivAt x hd).fderiv⟩

end RadGraph
end

namespace Gate.Auxiliary

open Set
open scoped ContDiff

/-- Geometry of a good gate for the merger. A smooth strictly spacelike
outflow, close to the outer surface of the core, containing the neutral pin
strictly on its inner side. `u` is a radial width. -/
structure GateFit (P : ℝ) (g : V 4 → Mat 4 4) (Γ : RadGraph)
    (src : ℝ → V 4) (G : RadGraph) (u : ℝ) : Prop where
  reg : G.Reg ∞ univ
  per : Function.Periodic G.r (P, 0)
  above : ∀ t z, rad z = 1 → World.rim < G.r (t, z)
  strict : ∀ x, G.gap x = 0 → (Cone.ofSlice (g x)).temporal (grad G.gap x)
  post : ∀ t, G.gap (src t) < 0
  near : ∀ t z, rad z = 1 → |G.r (t, z) - Γ.r (t, z)| < u / 4

end Gate.Auxiliary

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
