module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoConvergence
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorNormalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSpaceIso
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSecondDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
public import Mathlib.Analysis.Calculus.Deriv.AffineMap
public import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathIso
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoPath
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cone
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.NormalProof
import Mathlib.Analysis.Convex.Deriv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManVel
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricEval
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTangentBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManProd
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsManMore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsMetricBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Two-scale diamond comparison

The key local argument for exclusion of tip.

I. Geometric preliminaries on normal neighborhoods and coincidence.

## Common normal neighborhoods for converging metrics

`SmoothLimit` (here C⁵ suffices), on a fixed open set of coordinates.
Around each point we find arbitrarily small neighborhoods that are
totally normal for the limit and, eventually, for the family as well.
Then use stable local inversion again for convergence of the log
and world function throughout the neighborhood.

## World function coincidence test

If `γ` is a geodesic and we form the second derivative of the world
function between `γ(t)` and a perturbed `γ(s)` (in any direction `w`),
*its* second derivative in t at coincidence s is
`-2/3 * R(v, w, v, w)`, where v = γ'(s). See `synge`.

We work in arbitrary local coordinates. We recover Christoffel symbols
from third derivatives of the world function and hence curvature from
fourth derivatives. The second derivative of the perturbation itself
is irrelevant, and we simply use coordinate-linear perturbations.

II. Comparison.

## Diamonds in overlapping coordinate domains

A diamond in an overlap stays compactly in the overlap, provided
its counterparts in both domains stay compactly in their domains.
Hence if a causal path in one domain stays in the overlap, so will
paths in any continuous deformation of it through causal paths there
with the given endpoints.

Apply when one side is a convex normal neighborhood, the other
a coordinate box (not necessarily smooth metric), with a straight
segment in the overlap in box coordinates.

Also, proper time comparisons (we only need simple speed bounds and
not a theory of Lorentzian arclength).

Then a limit of such experiments with the box metrics tending to
Minkowski, forcing null separation and zero transverse tidal curvature
on the connecting geodesic in the limiting normal neighborhood. This
is the second comparison in our variant of Gd2.
The shorter scale for this comparison is the length of the straight
segment, which here we allow asymptotically vertical instead of vertical.
The box metric convergence is used just through upper/lower comparison
flat metrics also tending to Minkowski (`Sandwich`).
The key results are `TrialLimit.vanishes`, `TrialLimit.interpolate`
and `Experiment.tide`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Tip

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

open Cone.Extensions SmoothBranching.Extensions
open scoped RealArith

open Lor
open scoped FastInstances FastInstances.Elementwise
attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

local notation "M" => flat 4
local notation "E" => V 4

/-! # I. Normal neighborhoods and coincidence -/
section Geometry

section Common

variable {ι : Type}

structure SmoothLimit (l : Filter ι) (G : ι → Lor M) (g : Lor M) (U : Set E) : Prop where
  reg : g.Regular 5 U
  eventually_reg : ∀ᶠ i in l, (G i).Regular 2 U
  tends {x} : x ∈ U → TendsCAt 5 l (fun i => (G i).mat) g.mat x

variable {l : Filter ι} {G : ι → Lor M} {g : Lor M} {U Ω : Set E}
  {x y : E} {p : Tangent M} {t : ℝ}

local notation "P" => Mfd.TM M reg_flat

namespace SmoothLimit

lemma mono (h : SmoothLimit l G g U) (ho : IsOpen Ω) (hs : Ω ⊆ U) :
    SmoothLimit l G g Ω where
  reg := h.reg.mono ho hs
  eventually_reg := h.eventually_reg.mono fun _ hi => hi.mono ho hs
  tends hx := h.tends (hs hx)

lemma reg₂ (h : SmoothLimit l G g U) : g.Regular 2 U :=
  h.reg.of_le (by decide)

lemma fixed (h : g.Regular 5 U) : SmoothLimit l (fun _ => g) g U where
  reg := h
  eventually_reg := .of_forall fun _ => h.of_le (by decide)
  tends hx := (h.contDiffAt hx).tendsCAt

variable [GeoConvergenceAPI]

lemma flow (h : SmoothLimit l G g U) (hp : g.Lives U p t) :
    (∀ᶠ z in l ×ˢ 𝓝 (p, t), (G z.1).Lives U z.2.1 z.2.2) ∧
      TendsMCAt (P ×ᵐ line) P 4 l
        (fun i => Function.uncurry ((G i).flow U)) (Function.uncurry (g.flow U)) (p, t) :=
  hp.flow_limit h.reg (by decide) (by decide) h.eventually_reg
    (fun _ hx => tendsto_snd.eventually (h.reg.isOpen.eventually_mem hx))
    (fun x hx a _ => by
      simp only [Mfd.inChart_flat _ a]
      exact h.tends hx)

lemma exp (h : SmoothLimit l G g U) (hp : g.Lives U p 1) :
    (∀ᶠ z in l ×ˢ 𝓝 p, (G z.1).Lives U z.2 1) ∧
      TendsMCAt P M 4 l (fun i => (G i).exp U) (g.exp U) p := by
  obtain ⟨hl, ht⟩ := h.flow hp
  have ha : CdAt P (P ×ᵐ line) 4 (fun q => (q, 1)) p :=
    (reg_TM reg_flat reg_flat p).prodMk cdAt_const
  exact ⟨(tendsto_id.prodMap ha.continuousAt.tendsto).eventually hl,
    (ha.tendsMCAt.andThen ht).post (Tangent.cd_base _ reg_flat _)⟩

end SmoothLimit

structure NormalLimit (l : Filter ι) (G : ι → Lor M) (g : Lor M) (U : Set E) : Prop
    extends SmoothLimit l G g U where
  normal : g.Normal U
  eventually_normal : ∀ᶠ i in l, (G i).Normal U

section

variable {k : ℕ∞ω}

private lemma coord_eq (x : E) : Tangent.coord M ((flat 4).chart x) = Tangent.vec :=
  funext fun p => Tangent.coord_self p

lemma cdAt_vec (p : Tangent M) : CdAt P M k Tangent.vec p := by
  have h : CdAt P P k id p := reg_TM reg_flat reg_flat p
  have h := (cdAt_tangent_iff.mp h).2 p.base trivial
  rw [coord_eq] at h
  exact h

lemma cdAt_phase (q : E × E) : CdAt (M ×ᵐ M) P k (fun p => ⟨p.1, p.2⟩) q := by
  have h : CdAt (M ×ᵐ M) (M ×ᵐ M) k id q := reg_flat.prod reg_flat q
  refine cdAt_tangent_iff.mpr ⟨h.fst, fun p _ => ?_⟩
  rw [coord_eq]
  exact h.snd

lemma continuous_vec : Continuous (Tangent.vec : Tangent M → E) :=
  continuous_iff_continuousAt.mpr fun _ => (cdAt_vec (k := 0) _).continuousAt

lemma continuous_phase : Continuous (fun q : E × E => (⟨q.1, q.2⟩ : Tangent M)) :=
  continuous_iff_continuousAt.mpr fun _ => (cdAt_phase (k := 0) _).continuousAt

end

lemma SmoothLimit.exp_coord [GeoConvergenceAPI] (h : SmoothLimit l G g U)
    {v : E} (hp : g.Lives U ⟨x, v⟩ 1) :
    TendsCAt 4 l (fun i q => (G i).exp U ⟨q.1, q.2⟩) (fun q => g.exp U ⟨q.1, q.2⟩) (x, v) :=
  (tendsMCAt_iff_tendsCAt (M ×ᵐ M) M).mp ((cdAt_phase _).tendsMCAt.andThen (h.exp hp).2)

section Inversion

open Lor.NormalProof

variable [GeoConvergenceAPI]

private lemma ends_IFT [GeoCore] (h : SmoothLimit l G g U) (hn : g.Normal U)
    (hp : g.Lives U p 1) :
    TendsMCAt P (M ×ᵐ M) 4 l (fun i => ends (G i) U) (ends g U) p ∧
    (jac P (M ×ᵐ M) (ends g U) p).det ≠ 0 := by
  have ht : TendsMCAt P (M ×ᵐ M) 4 l (fun i => ends (G i) U) (ends g U) p :=
    (Tangent.cd_base reg_flat reg_flat _).tendsMCAt.prodMk (h.exp hp).2
  have hd : CdAt (M ×ᵐ M) P 1 (Function.uncurry (g.log U)) (ends g U p) :=
    hn.cdAt_log hp.base_mem hp.pos_mem
  refine ⟨ht, Matrix.det_ne_zero_of_left_inverse
    (jac_left_inv (ht.cdAt.of_le (by decide)) hd ?_)⟩
  exact (hp.eventually_phase hn.toRegular).mono fun _ hq => hn.log_exp hq

variable [GeoCore]

lemma NormalLimit.log (h : NormalLimit l G g U) (hx : x ∈ U) (hy : y ∈ U) :
    TendsMCAt (M ×ᵐ M) P 4 l (fun i => Function.uncurry ((G i).log U))
      (Function.uncurry (g.log U)) (x, y) := by
  have hp := h.normal.lives_log hx hy
  have he : ends g U (g.log U x y) = (x, y) := Prod.ext rfl (h.normal.exp_log hx hy)
  obtain ⟨ht, hd⟩ := ends_IFT h.toSmoothLimit h.normal hp
  rw [← he]
  apply ht.inverse (by decide) hd
  · filter_upwards [tendsto_fst.eventually h.eventually_normal, (h.exp hp).1] with z hn hl
    exact hn.log_exp hl
  · exact (hp.eventually_phase h.reg₂).mono fun _ hq => h.normal.log_exp hq

lemma NormalLimit.log_vec (h : NormalLimit l G g U) (hx : x ∈ U) (hy : y ∈ U) :
    TendsCAt 4 l (fun i z => ((G i).log U z.1 z.2).vec) (fun z => (g.log U z.1 z.2).vec) (x, y) :=
  (tendsMCAt_iff_tendsCAt (M ×ᵐ M) M).mp ((h.log hx hy).post (cdAt_vec _))

lemma NormalLimit.world (h : NormalLimit l G g U) (hx : x ∈ U) (hy : y ∈ U) :
    TendsCAt 4 l (fun i => Function.uncurry ((G i).world U)) (Function.uncurry (g.world U)) (x, y) :=
  (((h.tends hx).of_le (by decide)).fst'.prodMk (h.log_vec hx hy)).post
    (g := fun z : Mat 4 4 × E => bil z.1 z.2 z.2 / 2)
    ((contDiffAt_fst.bil contDiffAt_snd contDiffAt_snd).div_const 2)

end Inversion

lemma eventually_all_compact {α Y : Type*} {a : Filter α} [TopologicalSpace Y]
    {K : Set Y} (hc : IsCompact K) {R : α → Y → Prop}
    (h : ∀ y ∈ K, ∀ᶠ z in a ×ˢ 𝓝 y, R z.1 z.2) : ∀ᶠ x in a, ∀ y ∈ K, R x y := by
  obtain ⟨_, hx, _, hy, hxy⟩ := mem_prod_iff.mp (hc.mem_prod_nhdsSet_of_forall h)
  exact mem_of_superset hx fun x hx y hy' => @hxy (x, y) ⟨hx, subset_of_mem_nhdsSet hy hy'⟩

/-! ## Uniform barrier

In a common neighborhood we have convexity of small Euclidean balls
along geodesics, just as for a single metric.
-/

open Lor.NormalProof

private def acc (g : Lor M) (y v : E) : E := -Coord.christApply g.mat y v v

attribute [local irreducible] Coord.christApply
private lemma halfSec_nonneg (h : SmoothLimit l G g U) (hx : x ∈ U) :
    ∀ᶠ z in l ×ˢ 𝓝 x, ∀ v, 0 ≤ halfSec (acc (G z.1)) x z.2 v := by
  have hs : ∀ᶠ z in l ×ˢ 𝓝 x, ∀ v ∈ Metric.sphere (0 : E) 1,
      0 < halfSec (acc (G z.1)) x z.2 v := by
    apply eventually_all_compact (isCompact_sphere ..)
    intro v hv
    have ha := (h.tends hx).christApply (k := 0) (by decide)
      (h.reg.isMetricAt_flat hx).det_ne v v
    let a := (l ×ˢ 𝓝 x) ×ˢ 𝓝 v
    have hy : Tendsto (fun z => z.1.2) a (𝓝 x) := tendsto_snd.comp tendsto_fst
    have hw : Tendsto Prod.snd a (𝓝 v) := tendsto_snd
    have h1 : Tendsto (fun z => acc (G z.1.1) z.1.2 z.2) a (𝓝 (acc g x v)) := by
      unfold acc
      exact ha.tendsto.neg.comp ((tendsto_fst.comp tendsto_fst).prodMk
        (hy.prodMk_nhds (hw.prodMk_nhds hw)))
    have hl := L.continuous
    have h2 := (hl.tendsto _).comp hw
    have hlim : Tendsto (fun z => halfSec (acc (G z.1.1)) x z.1.2 z.2) a
        (𝓝 (halfSec (acc g) x x v)) := by
      unfold halfSec
      exact ((((hl.tendsto _).comp hy).sub tendsto_const_nhds).inner
        ((hl.tendsto _).comp h1)).add (h2.inner h2)
    have hp : 0 < halfSec (acc g) x x v := by
      rw [halfSec, sub_self, inner_zero_left, zero_add, real_inner_self_pos]
      rw [Ne, map_eq_zero_iff L L.injective]
      rintro rfl; simp at hv
    exact hlim.eventually (lt_mem_nhds hp)
  filter_upwards [hs] with z hz v
  have he (r : ℝ) :
      halfSec (acc (G z.1)) x z.2 (r • v) = r ^ 2 * halfSec (acc (G z.1)) x z.2 v := by
    simp only [halfSec, acc, Coord.christApply_smul_left, Coord.christApply_smul_right,
      ← smul_neg, map_smul, real_inner_smul_right, real_inner_smul_left]
    ring
  by_cases hv : v = 0
  · subst v; simpa using (he 0).ge
  have h := hz (‖v‖⁻¹ • v) (by simp [norm_smul, hv])
  rw [he] at h
  exact (pos_of_mul_pos_right h (sq_nonneg _)).le

private def round (x : E) (r : ℝ) : Set E := {y | radial x y < r}

private lemma round_open (x : E) (r : ℝ) : IsOpen (round x r) :=
  isOpen_lt ((L.continuous.sub continuous_const).norm.pow 2) continuous_const

private lemma round_small (hu : U ∈ 𝓝 x) : ∀ᶠ r in 𝓝[>] (0 : ℝ), round x r ⊆ U := by
  obtain ⟨s, hs, hs'⟩ := Metric.mem_nhds_iff.mp
    (L.toHomeomorph.isOpenMap.image_mem_nhds hu)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (pow_pos hs 2))] with r hr y hy
  change ‖L y - L x‖ ^ 2 < r at hy
  have hy' : L y ∈ Metric.ball (L x) s := by
    rw [Metric.mem_ball, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hs.le]
    exact hy.trans hr
  obtain ⟨z, hz, he⟩ := hs' hy'
  exact L.injective he ▸ hz

private lemma stays_round [GeoCore] (hg : g.Regular 2 U)
    (hn : ∀ y ∈ U, ∀ v, 0 ≤ halfSec (acc g) x y v)
    (r : ℝ) (hp : g.Lives U p 1)
    (he : ends g U p ∈ round x r ×ˢ round x r) :
    g.Lives (round x r) p 1 := by
  have hgeo := g.geoOn_flat_iff.mp ((hg.geoOn_flow p).mono hp.uIcc_subset)
  have hc := radial_convex (A := acc g) (b := x)
    (convex_uIcc ..) (fun t ht => (hgeo t ht).1) (fun t ht => (hgeo t ht).2)
    (fun t ht => hn _ (hp.of_mem ht).pos_mem _)
  have h0 : g.pos U p 0 ∈ round x r := by
    rw [pos_zero]; exact he.1
  exact hp.restrict hg fun t ht =>
    ((hc.convex_lt r).ordConnected.uIcc_subset
      ⟨left_mem_uIcc, h0⟩ ⟨right_mem_uIcc, he.2⟩ ht).2

private lemma normal_smaller [GeoCore] (hg : g.Regular 2 U)
    (ho : IsOpen Ω) (hs : Ω ⊆ U)
    (hb : ∀ p, g.Lives U p 1 → ends g U p ∈ Ω ×ˢ Ω → g.Lives Ω p 1)
    {O : Set (Tangent M)} (hO : IsOpen O) {f : E × E → Tangent M}
    (hl : ∀ p ∈ O, f (ends g U p) = p)
    (hr : ∀ z ∈ Ω ×ˢ Ω,
      (⟨z.1, 0⟩ : Tangent M) ∈ O ∧ CdAt (M ×ᵐ M) P 1 f z ∧
      f z ∈ O ∧ g.Lives U (f z) 1 ∧ ends g U (f z) = z) :
    g.Normal Ω := by
  have hg' := hg.mono ho hs
  have e (p) (hp : g.Lives Ω p 1) : ends g Ω p = ends g U p :=
    Prod.ext rfl (hp.pos_mono hg hs).symm
  refine normal_of_inverse hg' f ?_ ?_ (fun z hz => (hr z hz).2.1)
  · intro z hz
    obtain ⟨hl', he⟩ := (hr z hz).2.2.2
    have h := hb _ hl' (by rwa [he])
    exact ⟨h, (e _ h).trans he⟩
  · exact unique hg' hO (fun x hx => (hr (x, x) ⟨hx, hx⟩).1) f
      (fun _ hz => (hr _ hz).2.1.continuousAt.continuousWithinAt)
      (fun _ hz => (hr _ hz).2.2.1)
      (fun p hp hl' => (congrArg f (e p hl')).trans (hl p hp))

variable [GeoAPI] [GeoConvergenceAPI]

private lemma normal_round (h : SmoothLimit l G g U) (hx : x ∈ U) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ i in l, (G i).Normal (round x r) := by
  obtain ⟨_, hi, W, hw, hS⟩ := mem_prod_iff.mp (halfSec_nonneg h hx)
  obtain ⟨V, hn, hx, hv⟩ := h.reg₂.exists_normal hx hw
  have h := h.mono hn.isOpen (hv.trans inter_subset_left)
  let p : Tangent M := ⟨x, 0⟩
  have hp : g.Lives V p 1 := g.lives_zero_vec hx 1
  have he : ends g V p = (x, x) := Prod.ext rfl (h.reg₂.exp_zero hx)
  obtain ⟨ht, hd⟩ := ends_IFT h hn hp
  obtain ⟨f, F, hf, hl, h0, hr, -⟩ := (ht.of_le (r := 1) (by decide)).exists_inverse le_rfl hd
  have h0 := h0.self_of_nhds
  rw [he] at hf h0 hr
  have hf' : Tendsto (fun z => f z.1 z.2) (l ×ˢ 𝓝 (x, x)) (𝓝 p) := h0 ▸ hf.tendsto
  obtain ⟨_, hi', _, hs, hl⟩ := eventually_prod_iff.mp hl
  obtain ⟨O, hOs, hO, hpO⟩ := mem_nhds_iff.mp hs
  have hright : ∀ᶠ z in l ×ˢ 𝓝 (x, x),
      (⟨z.2.1, 0⟩ : Tangent M) ∈ O ∧ CdAt (M ×ᵐ M) P 1 (f z.1) z.2 ∧
      f z.1 z.2 ∈ O ∧ (G z.1).Lives V (f z.1 z.2) 1 ∧ ends (G z.1) V (f z.1 z.2) = z.2 := by
    have hph : Continuous (fun z : E × E => (⟨z.1, 0⟩ : Tangent M)) :=
      continuous_phase.comp (continuous_fst.prodMk continuous_const)
    have hm := hO.eventually_mem hpO
    exact .and (((hph.tendsto _).comp tendsto_snd).eventually hm) <|
      (hf.eventually_cdAt (Mfd.reg_one _) (Mfd.reg_one _) (by decide)).and <|
      (hf'.eventually hm).and <|
      ((tendsto_fst.prodMk hf').eventually (h.exp hp).1).and hr
  obtain ⟨_, hi'', _, hu, hr⟩ := eventually_prod_iff.mp hright
  obtain ⟨_, ha, _, hb, hab⟩ := mem_nhds_prod_iff.mp hu
  filter_upwards [round_small (hn.isOpen.mem_nhds hx), round_small ha, round_small hb]
    with r hrV hra hrb
  filter_upwards [h.eventually_reg, hi, hi', hi''] with i hg hi hi' hi''
  have hnn : ∀ y ∈ V, ∀ v, 0 ≤ halfSec (acc (G i)) x y v :=
    fun y hy => @hS (i, y) ⟨hi, (hv hy).2⟩
  exact normal_smaller hg (round_open ..) hrV (fun _ => stays_round hg hnn r) hO
    (f := f i) (fun _ hp => hl hi' (hOs hp))
    (fun _ hz => hr hi'' (hab ⟨hra hz.1, hrb hz.2⟩))

lemma SmoothLimit.exists_normal (h : SmoothLimit l G g U) (hx : x ∈ U) :
    ∃ Ω ⊆ U, NormalLimit l G g Ω ∧ x ∈ Ω := by
  have hc := normal_round (fixed (l := pure ()) h.reg) hx
  have hpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr, hs, hn, hN⟩ := (hpos.and ((round_small (h.reg.isOpen.mem_nhds hx)).and
    (hc.and (normal_round h hx)))).exists
  refine ⟨_, hs, ⟨h.mono (round_open ..) hs, eventually_pure.mp hn, hN⟩, ?_⟩
  simpa [round, radial]

end Common

/-! ## Directional derivatives -/

section

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : F → ℝ} {x : F} {k : ℕ∞ω}

def D (v : F) (f : F → ℝ) (x : F) : ℝ := fderiv ℝ f x v

lemma D_neg (f : F → ℝ) (u x : F) : D (-u) f x = -D u f x := map_neg _ u

lemma D_add (f : F → ℝ) (u v x : F) : D (u + v) f x = D u f x + D v f x :=
  map_add _ u v

lemma cd_D (hf : ContDiffAt ℝ (k + 1) f x) (v : F) : ContDiffAt ℝ k (D v f) x :=
  (hf.fderiv_right le_rfl).clm_apply contDiffAt_const

lemma DD (hf : ContDiffAt ℝ 2 f x) (u v : F) :
    D u (D v f) x = fderiv ℝ (fderiv ℝ f) x u v := by
  let L : (F →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have hg : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) le_rfl).differentiableAt_one
  change fderiv ℝ (L ∘ (fderiv ℝ f)) x u = _
  rw [(L.hasFDerivAt.comp x hg.hasFDerivAt).fderiv]
  rfl

lemma DD_comm (hf : ContDiffAt ℝ 2 f x) (u v : F) :
    D u (D v f) x = D v (D u f) x := by
  rw [DD hf, DD hf]
  exact hf.isSymmSndFDerivAt (by simp) u v

lemma DDD_turn (hf : ContDiffAt ℝ 3 f x) (u v w : F) :
    D u (D v (D w f)) x = D w (D v (D u f)) x := by
  rw [DD_comm (cd_D hf w) u, DD_comm (cd_D hf u) w]
  have he : D u (D w f) =ᶠ[𝓝 x] D w (D u f) :=
    (hf.eventually (by decide)).mono fun _ hy => DD_comm (hy.of_le (by decide)) u w
  rw [D, he.fderiv_eq]
  rfl

lemma second_path {γ γ' : ℝ → F} {a : F} {t : ℝ}
    (hf : ContDiffAt ℝ 2 f (γ t))
    (hγ : ∀ᶠ s in 𝓝 t, HasDerivAt γ (γ' s) s)
    (ha : HasDerivAt γ' a t) :
    HasDerivAt (deriv (f ∘ γ))
      (D (γ' t) (D (γ' t) f) (γ t) + D a f (γ t)) t := by
  rw [DD hf]
  have hd := hγ.self_of_nhds
  have he : deriv (f ∘ γ) =ᶠ[𝓝 t] fun s => fderiv ℝ f (γ s) (γ' s) := by
    filter_upwards [hd.continuousAt.eventually (hf.eventually (by decide)), hγ] with s hf hγ
    exact ((hf.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt _ hγ).deriv
  have hfd := (hf.fderiv_right (m := 1) le_rfl).differentiableAt_one.hasFDerivAt
  exact ((hfd.comp_hasDerivAt t hd).clm_apply ha).congr_of_eventuallyEq he

end

/-- Zero second derivative for locally affine functions. -/
lemma affine_second {t a b : ℝ} {f : ℝ → ℝ} (he : f =ᶠ[𝓝 t] fun s => b - s * a) :
    HasDerivAt (deriv f) 0 t := by
  apply (hasDerivAt_const t (-(1 * a))).congr_of_eventuallyEq
  filter_upwards [he.deriv] with s hs
  rw [hs]
  exact (((hasDerivAt_id' s).mul_const a).const_sub b).deriv

attribute [local irreducible] D

/-! ## First derivative of world function -/

variable {g : Lor M} {U : Set E} {p : Tangent M} {x y : E} {s t : ℝ}

lemma log_pos_pos [GeoCore] (hn : g.Normal U)
    (hs : g.Lives U p s) (ht : g.Lives U p t) :
    g.log U (g.pos U p s) (g.pos U p t) = (t - s) • g.flow U p s := by
  have h := hn.log_pos (hs.sub hn.toRegular ht)
  rw [pos, hs.flow_sub hn.toRegular ht] at h
  exact h

section
variable [NormalAPI]

lemma deriv_world_left (hn : g.Normal U) {γ : ℝ → E} {v : E}
    (hx : γ t ∈ U) (hy : y ∈ U) (hd : HasDerivAt γ v t) :
    HasDerivAt (fun s => g.world U (γ s) y)
      (-bil (g.mat (γ t)) (g.log U (γ t) y).vec v) t := by
  rw [← hn.world_jac hx hy]
  exact hasVelAt_line_iff.mp (((hn.world_cdAt hx hy).hasJacAt le_rfl).comp_hasVelAt _
    (hasVelAt_flat_iff.mpr hd))

lemma deriv_world_right (hn : g.Normal U) {γ : ℝ → E} {v : E}
    (hx : x ∈ U) (hy : γ t ∈ U) (hd : HasDerivAt γ v t) :
    HasDerivAt (fun s => g.world U x (γ s))
      (-bil (g.mat (γ t)) (g.log U (γ t) x).vec v) t :=
  (deriv_world_left hn hy hx hd).congr_of_eventuallyEq
    ((hd.continuousAt.eventually (hn.isOpen.eventually_mem hy)).mono
      fun _ h => hn.world_comm hx h)

end

lemma deriv_flow [GeoCore] (hg : g.Regular 2 U) (ht : g.Lives U p t) :
    HasDerivAt (g.pos U p) (g.flow U p t).vec t ∧
      HasDerivAt (fun s => (g.flow U p s).vec)
        (-Coord.christApply g.mat (g.pos U p t)
          (g.flow U p t).vec (g.flow U p t).vec) t := by
  have h := g.geoOn_flat_iff.mp (hg.geoOn_flow p) t ht
  have hm := (hg.isOpen_life p).mem_nhds ht
  exact ⟨h.1.hasDerivAt hm, h.2.hasDerivAt hm⟩

/-- Normal coordinate patch with C⁴ world function. -/
structure SyngePatch (g : Lor M) (U : Set E) : Prop extends g.Normal U where
  cd {x y : E} : x ∈ U → y ∈ U →
    ContDiffAt ℝ 4 (Function.uncurry (g.world U)) (x, y)

lemma NormalLimit.syngePatch [GeoCore] [GeoConvergenceAPI] {ι : Type} {l : Filter ι}
    {G : ι → Lor M} (h : NormalLimit l G g U) : SyngePatch g U :=
  ⟨h.normal, fun hx hy => (h.world hx hy).contDiffAt⟩

namespace SyngePatch

private abbrev W (g : Lor M) (U : Set E) : E × E → ℝ := Function.uncurry (g.world U)
private abbrev A (v : E) := D (F := E × E) (v, 0)
private abbrev B (v : E) := D (F := E × E) (0, v)

variable (h : SyngePatch g U)
include h

section
variable [NormalAPI]

private lemma AW (hx : x ∈ U) (hy : y ∈ U) (v : E) :
    A v (W g U) (x, y) = -bil (g.mat x) (g.log U x y).vec v := by
  let γ (s : ℝ) := x + s • v
  have e : γ 0 = x := by simp [γ]
  have d : HasDerivAt γ v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  rw [← e] at hx ⊢
  unfold A D
  have hder := (((h.cd hx hy).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (d.prodMk (hasDerivAt_const _ y)))
  exact hder.unique (deriv_world_left h.toNormal hx hy d)

private lemma BW (hx : x ∈ U) (hy : y ∈ U) (v : E) :
    B v (W g U) (x, y) = -bil (g.mat y) (g.log U y x).vec v := by
  let γ (s : ℝ) := y + s • v
  have e : γ 0 = y := by simp [γ]
  have d : HasDerivAt γ v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add y
  rw [← e] at hy ⊢
  unfold B D
  have hder := (((h.cd hx hy).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    ((hasDerivAt_const _ x).prodMk d))
  exact hder.unique (deriv_world_right h.toNormal hx hy d)

end

open Coord

/-! ## Christoffel symbols

Write `A`, `B` for directional differentiation in first/second slot.
On the diagonal we have

* `B b (A a W) = -g(a, b)`
* `B d (B b (A a W)) = -g(a, Γ(d, b))`.

Indeed, varying the second argument along a geodesic from the first,
`A a W` reduces to a linear function.
-/

section
variable [GeoCore] [NormalAPI]

private lemma third_ray (hx : x ∈ U) (a b : E) :
    B b (A a (W g U)) (x, x) = -bil (g.mat x) a b ∧
    B b (B b (A a (W g U))) (x, x) =
      B (christApply g.mat x b b) (A a (W g U)) (x, x) := by
  let f := A a (W g U)
  let p : Tangent M := ⟨x, b⟩
  let γ t := (x, g.pos U p t)
  let γ' t : E × E := (0, (g.flow U p t).vec)
  have hl : g.Lives U p 0 := h.toRegular.lives_zero hx
  have hl' := hl.eventually_time h.toRegular
  have he : f ∘ γ =ᶠ[𝓝 0] fun s => 0 - s * bil (g.mat x) a b := by
    filter_upwards [hl'] with s hs
    have e : g.log U x (g.pos U p s) = s • p := h.toNormal.log_pos hs
    refine (h.AW hx hs.pos_mem a).trans ?_
    rw [e, bil_comm (h.good _ hx).isSymm, zero_sub]
    exact congrArg Neg.neg (bil_smul_right ..)
  have hγ : ∀ᶠ t in 𝓝 0, HasDerivAt γ (γ' t) t :=
    hl'.mono fun t ht => (hasDerivAt_const _ x).prodMk (deriv_flow h.toRegular ht).1
  have ha : HasDerivAt γ' (-(0, christApply g.mat x b b)) 0 := by
    have h := (deriv_flow h.toRegular hl).2
    rw [pos_zero, flow_zero] at h
    rw [Prod.neg_mk, neg_zero]
    exact (hasDerivAt_const _ _).prodMk h
  have h0 : γ 0 = (x, x) := Prod.ext rfl (g.pos_zero U p)
  have h1 : γ' 0 = (0, b) := Prod.ext rfl (congrArg Tangent.vec (g.flow_zero U p))
  have hf : ContDiffAt ℝ 2 f (γ 0) :=
    h0.symm ▸ cd_D ((h.cd hx hx).of_le (by decide)) _
  constructor
  · have hd := (hf.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt 0 hγ.self_of_nhds
    rw [h0, h1] at hd
    unfold B D
    refine hd.unique (.congr_of_eventuallyEq ?_ he)
    simpa only [one_mul] using
      ((hasDerivAt_id' (0 : ℝ)).mul_const (bil (g.mat x) a b)).const_sub 0
  · have hd := (second_path hf hγ ha).unique (affine_second he)
    rw [h0, h1, D_neg, ← sub_eq_add_neg] at hd
    exact sub_eq_zero.mp hd

variable [CurvatureAPI]

private lemma lower (hx : x ∈ U) (a d b : E) :
    A a (B d (B b (W g U))) (x, x) = -bil (g.mat x) a (christApply g.mat x d b) := by
  have hc : ContDiffAt ℝ 3 (W g U) (x, x) := (h.cd hx hx).of_le (by decide)
  let S u v := B u (B v (A a (W g U))) (x, x)
  have hadd u v w : S (u + v) w = S u w + S v w := by
    unfold S B
    rw [show ((0 : E), u + v) = (0, u) + (0, v) from Prod.ext (zero_add _).symm rfl, D_add]
  have sym u v : S u v = S v u := DD_comm (cd_D hc _) _ _
  have diag u : S u u = -bil (g.mat x) a (christApply g.mat x u u) :=
    (h.third_ray hx a u).2.trans (h.third_ray hx a _).1
  have hsum := diag (d + b)
  rw [hadd, sym d, sym b (d+b), hadd, hadd, diag, diag, sym d b,
    christApply_add_left, christApply_add_right, christApply_add_right,
    ((h.toRegular.isMetricAt_flat hx).of_le (by decide)).christApply_symm b d] at hsum
  simp only [bil_add_right] at hsum
  refine Eq.trans (b := S b d) (DDD_turn hc _ _ _) ?_
  rarith [hsum]

end

/-! ## Mixed fourth derivatives

We use partial derivatives in the second argument; in the first, we
need covariant second derivatives since we will move along geodesics.
-/

omit h in
private def Q (g : Lor M) (U : Set E) (x c a d b : E) : ℝ :=
  A c (A a (B d (B b (W g U)))) (x, x) -
    A (christApply g.mat x c a) (B d (B b (W g U))) (x, x)

private lemma mixed_cd (hx : x ∈ U) (d b : E) :
    ContDiffAt ℝ 2 (B d (B b (W g U))) (x, x) :=
  cd_D (cd_D (h.cd hx hx) _) _

private lemma Q_deriv [GeoCore] (ht : g.Lives U p t) (d b : E) :
    HasDerivAt (deriv (fun s => B d (B b (W g U)) (g.pos U p s, g.pos U p t)))
      (Q g U (g.pos U p t) (g.flow U p t).vec (g.flow U p t).vec d b) t := by
  let x := g.pos U p t
  let v := (g.flow U p t).vec
  let γ (s) := (g.pos U p s, x)
  let v' (s) := ((g.flow U p s).vec, (0 : E))
  have hγ : ∀ᶠ s in 𝓝 t, HasDerivAt γ (v' s) s :=
    (ht.eventually_time h.toRegular).mono fun _ hs =>
      (deriv_flow h.toRegular hs).1.prodMk (hasDerivAt_const _ _)
  have ha : HasDerivAt v' (-(christApply g.mat x v v, 0)) t := by
    rw [Prod.neg_mk, neg_zero]
    exact (deriv_flow h.toRegular ht).2.prodMk (hasDerivAt_const _ _)
  have h := second_path (γ := γ) (h.mixed_cd ht.pos_mem d b) hγ ha
  rw [D_neg, ← sub_eq_add_neg] at h
  exact h

section
variable [GeoCore] [NormalAPI]

/-- Along a ray, second derivative in the endpoint with one slot tangent to the
ray is affine in the other endpoint, by differentiating the endpoint gradient. -/
private lemma Q_radial (hx : x ∈ U) (v b : E) : Q g U x v v v b = 0 := by
  let p : Tangent M := ⟨x, v⟩
  let f := B b (W g U)
  have h0 : g.Lives U p 0 := h.toRegular.lives_zero hx
  have hl := h0.eventually_time h.toRegular
  let j (s) := bil (g.mat (g.pos U p s)) (g.flow U p s).vec b
  have ⟨hd, ha⟩ := deriv_flow h.toRegular h0
  have hj : DifferentiableAt ℝ j 0 :=
    (((h.toRegular.contDiffAt h0.pos_mem).differentiableAt (by decide)).comp _
      hd.differentiableAt).bil ha.differentiableAt (differentiableAt_const _)
  have he : (fun t => B v f (g.pos U p t, x)) =ᶠ[𝓝 0] fun t => j 0 - t * deriv j 0 := by
    filter_upwards [hl] with t ht
    let y := g.pos U p t
    have eqn : (fun s => f (y, g.pos U p s)) =ᶠ[𝓝 0] fun s => -((t - s) * j s) := by
      filter_upwards [hl] with s hs
      refine (h.BW ht.pos_mem hs.pos_mem b).trans ?_
      rw [log_pos_pos h.toNormal hs ht]
      exact congrArg Neg.neg (bil_smul_left ..)
    have hf : ContDiffAt ℝ 3 f (y, g.pos U p 0) := cd_D (h.cd ht.pos_mem h0.pos_mem) _
    have hL := (hf.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_const 0 y).prodMk hd)
    rw [flow_zero, pos_zero] at hL
    have hR := (((hasDerivAt_id' 0).const_sub t).mul hj.hasDerivAt).neg.congr_of_eventuallyEq eqn
    unfold B D
    refine (hL.unique hR).trans ?_
    rarith
  have hd := h.Q_deriv h0 v b
  rw [flow_zero, pos_zero] at hd
  exact hd.unique (affine_second he)

end

omit h in
private lemma polar (T : E → E → E → ℝ)
    (sym : ∀ a b c, T a b c = T b a c)
    (add₁ : ∀ a b c d, T (a + b) c d = T a c d + T b c d)
    (add₃ : ∀ a b c d, T a b (c + d) = T a b c + T a b d)
    (diag : ∀ a, T a a a = 0) (v w : E) :
    T v v w + 2 * T w v v = 0 := by
  have add₂ a b c d : T a (b + c) d = T a b d + T a c d := by
    rw [sym, add₁, sym b, sym c]
  have h (a b) : T a a b + 2 * T b a a + T b b a + 2 * T a b b = 0 := by
    have hh := diag (a + b)
    simp only [add₁, add₂, add₃, diag] at hh
    rarith [hh, sym a b a, sym a b b]
  have hh := h v (w + w)
  simp only [add₁, add₂, add₃] at hh
  rarith [hh, h v w]

omit h in
private lemma A_add (a b : E) (f : E × E → ℝ) (q) :
    A (a + b) f q = A a f q + A b f q := by
  unfold A
  rw [show (a + b, (0 : E)) = (a, 0) + (b, 0) from Prod.ext rfl (zero_add _).symm, D_add]

variable [GeoCore] [NormalAPI] [CurvatureAPI]

private lemma Q_polar (hx : x ∈ U) (v w : E) :
    Q g U x v v w w + 2 * Q g U x w v v w = 0 := by
  apply polar (fun a b c => Q g U x a b c w) _ _ _ (fun a => h.Q_radial hx a w)
  · intro a b c
    unfold Q A
    rw [DD_comm (h.mixed_cd hx c w),
      ((h.toRegular.isMetricAt_flat hx).of_le (by decide)).christApply_symm]
  · intro a b c d
    unfold Q
    rw [christApply_add_left, A_add, A_add]
    rarith
  · intro a b c d
    let f := B w (W g U)
    have hf : ContDiffAt ℝ 3 f (x, x) := cd_D (h.cd hx hx) _
    have eqn (e : E) : Q g U x a b e w =
        B e (A b (A a f)) (x, x) - B e (A (christApply g.mat x a b) f) (x, x) :=
      congrArg₂ (· - ·) (DDD_turn hf ..) (DD_comm (hf.of_le (by decide)) ..)
    rw [eqn, eqn, eqn]
    unfold B
    rw [show ((0 : E), c + d) = (0, c) + (0, d) from Prod.ext (zero_add _).symm rfl, D_add, D_add]
    rarith

/-! ## Curvature identity

On an affine two-plane, differentiate the formula `lower` for covariant
derivatives of constant fields. The correction in `Q` corresponds to
the covariant derivative of the *lowering* vector, also constant. Then
antisymmetrize in the plane directions.
-/

variable [SecondAPI]

private lemma lower_pd {f : V 2 → E} (hf : ContDiffAt ℝ 1 f 0) (hx : f 0 ∈ U)
    (a b : E) {i j : Fin 2} {c d : E} (hi : pd i f 0 = c) (hj : ∀ z, pd j f z = d) :
    bil (g.mat (f 0)) a
        (along g.mat f (fun z => along g.mat f (fun _ => b) z j) 0 i) =
      -Q g U (f 0) c a d b - B c (A a (B d (B b (W g U)))) (f 0, f 0) := by
  let Vb z := christApply g.mat (f z) d b
  have he : (fun z => along g.mat f (fun _ => b) z j) = Vb :=
    funext fun z => by rw [along, pd_const, hj, zero_add]
  rw [he]
  let Tb := B d (B b (W g U))
  have hT : ContDiffAt ℝ 1 (A a Tb) (f 0, f 0) :=
    cd_D (h.mixed_cd hx d b) _
  have hm := h.toRegular.isMetricAt_flat hx
  have hv : ContDiffAt ℝ 1 Vb 0 :=
    hm.christApply_contDiffAt le_rfl hf contDiffAt_const contDiffAt_const
  have df := hf.differentiableAt_one
  have eqn : (A a Tb) ∘ (fun z => (f z, f z)) =ᶠ[𝓝 0]
      -(fun z => bil (g.mat (f z)) a (Vb z)) :=
    (df.continuousAt.eventually (h.isOpen.eventually_mem hx)).mono fun _ hz => h.lower hz a d b
  have hpd := eqn.pd_eq (i := i)
  have he' : along g.mat f (fun _ => a) 0 i = christApply g.mat (f 0) c a := by
    rw [along, pd_const, hi, zero_add]
  rw [pd_comp (f := fun z => (f z, f z)) hT.differentiableAt_one (df.prodMk df),
    pd_prodMk df df, hi, pd_neg,
    SecondAPI.pd_bil_along (hm.of_le (by decide)) df (differentiableAt_const a)
      hv.differentiableAt_one, he'] at hpd
  rw [← D, show (c, c) = (c, 0) + (0, c) from
    Prod.ext (add_zero _).symm (zero_add _).symm, D_add] at hpd
  rw [Q, h.lower hx (christApply _ _ _ _)]
  rarith [hpd]

private lemma curvature (hx : x ∈ U) (a b c d : E) :
    riemannApply g.mat x a b c d = Q g U x d a c b - Q g U x c a d b := by
  let f (z : V 2) := x + (z 0 • c + z 1 • d)
  have h0 : f 0 = x := by simp [f]
  have hf : ContDiffAt ℝ 2 f 0 := by unfold f; fun_prop
  have hpd (z : V 2) (i : Fin 2) : pd i f z = if i = 0 then c else d := by
    have hu (j : Fin 2) : DifferentiableAt ℝ (fun z => z j) z := differentiableAt_apply j _
    unfold f
    rw [pd_const_add, pd_fun_add ((hu 0).smul_const _) ((hu 1).smul_const _),
      pd_smul_const (hu _), pd_smul_const (hu _), pd_proj, pd_proj]
    fin_cases i <;> simp
  have hc (z) : pd 0 f z = c := hpd z 0
  have hd (z) : pd 1 f z = d := hpd z 1
  rw [← h0] at hx ⊢
  have hR := SecondAPI.along_comm (v := fun _ => b) (h.toRegular.isMetricAt_flat hx)
    hf contDiffAt_const 0 1
  rw [hc, hd] at hR
  have hf := hf.of_le (show 1 ≤ _ by decide)
  have hcd : ContDiffAt ℝ 3 (B b (W g U)) (f 0, f 0) := cd_D (h.cd hx hx) _
  rw [← bil_riemannOp, ← hR, bil_sub_right, h.lower_pd hf hx a b (hc 0) hd,
    h.lower_pd hf hx a b (hd 0) hc]
  unfold B A
  rw [DDD_turn hcd]
  rarith

private lemma factor (hx : x ∈ U) (v w : E) :
    Q g U x v v w w = -(2/3) * riemannApply g.mat x v w v w := by
  rw [h.curvature hx]
  rarith [h.Q_polar hx v w]

end SyngePatch

/-- Second derivative in second slot (straight-line perturbation). -/
def transverse (g : Lor M) (U : Set E) (x y w : E) : ℝ :=
  D (0, w) (D (0, w) (Function.uncurry (g.world U))) (x, y)

lemma SyngePatch.continuous_transverse (h : SyngePatch g U)
    (hx : x ∈ U) (hy : y ∈ U) (w : E) :
    ContinuousAt (fun z : E × E => transverse g U z.1 z.2 w) (x, y) :=
  (cd_D (k := 2) (cd_D (h.cd hx hy) (0, w)) (0, w)).continuousAt

theorem synge [GeoCore] [NormalAPI] [CurvatureAPI] [SecondAPI]
    (h : SyngePatch g U) (hs : g.Lives U p s) (w : E) :
    HasDerivAt (deriv (fun t => transverse g U (g.pos U p t) (g.pos U p s) w))
      (-(2/3) * Coord.riemannApply g.mat (g.pos U p s) (g.flow U p s).vec w
        (g.flow U p s).vec w) s := by
  rw [← h.factor hs.pos_mem]
  exact h.Q_deriv hs w w

end Geometry

/-! # II. Diamond comparison -/

def diamond (g : Lor M) (U : Set E) (x y : E) : Set E :=
  {z | g.Causal U x z ∧ g.Causal U z y}

def Trapped (g : Lor M) (U : Set E) (x y : E) : Prop :=
  ∃ K, diamond g U x y ⊆ K ∧ K ⊆ U ∧ IsCompact K

/-- An overlap of two domains (as in two charts into one Hausdorff
manifold, so with closed graph condition). -/
structure Overlap (g h : Lor M) (U B : Set E) (e : OpenPartialHomeomorph E E) : Prop where
  source : e.source ⊆ U
  target : e.target ⊆ B
  iso : g.LocalIso h 0 e.source e.target e
  compact : ∀ {K L}, K ⊆ U → L ⊆ B → IsCompact K → IsCompact L →
    IsCompact (e.source ∩ (K ∩ e ⁻¹' L))

section Single

variable {g h : Lor M} {U B W : Set E} {e : OpenPartialHomeomorph E E}
  {x y z : E}

lemma Overlap.symm (he : Overlap g h U B e) : Overlap h g B U e.symm where
  source := he.target
  target := he.source
  iso := he.iso.symm.toLocalIso
  compact {K L} k l hk hl := by
    have eq : e.symm.source ∩ (K ∩ e.symm ⁻¹' L) = e '' (e.source ∩ (L ∩ e ⁻¹' K)) := by
      ext p
      rw [e.image_source_inter_eq']
      apply and_congr_right
      intro hp
      simp only [mem_inter_iff, mem_preimage, e.right_inv hp, and_comm]
    rw [eq]
    exact (he.compact l k hl hk).image_of_continuousOn
      (e.continuousOn.mono inter_subset_left)

lemma Overlap.restr (he : Overlap g h U B e) (hs : W ⊆ U) (hw : IsOpen W) :
    Overlap g h W B (e.restr W) where
  source := by rw [e.restr_source' _ hw]; exact inter_subset_right
  target := by rw [e.restr_target]; exact inter_subset_left.trans he.target
  iso := he.iso.mono (e.restr _).open_source inter_subset_left (e.restr _).mapsTo
  compact {K L} k l hk hl := by
    rw [e.restr_source' _ hw, inter_assoc,
      inter_eq_self_of_subset_right (inter_subset_left.trans k)]
    exact he.compact (k.trans hs) l hk hl

lemma Overlap.trapped [PathCalc] (he : Overlap g h U B e)
    (h₁ : Trapped g U x y) (h₂ : Trapped h B (e x) (e y)) :
    Trapped g e.source x y := by
  obtain ⟨_, d, k, hk⟩ := h₁
  obtain ⟨_, d', l, hl⟩ := h₂
  refine ⟨_, ?_, inter_subset_left, he.compact k l hk hl⟩
  rintro z ⟨hz, hz'⟩
  exact ⟨hz.right_mem, d ⟨hz.mono he.source, hz'.mono he.source⟩,
    d' ⟨(he.iso.map_causal hz).mono he.target, (he.iso.map_causal hz').mono he.target⟩⟩

local notation "I" => (Icc (0:ℝ) 1)
lemma i0 : (0:ℝ) ∈ I := left_mem_Icc.mpr zero_le_one
lemma i1 : (1:ℝ) ∈ I := right_mem_Icc.mpr zero_le_one

private lemma all_paths {Y : Type} [TopologicalSpace Y] {S K : Set Y}
    (hS : IsOpen S) (hK : IsClosed K) (hk : K ⊆ S)
    (p : ℝ → ℝ → Y) (hp : ContinuousOn (Function.uncurry p) (I ×ˢ I))
    (trap : ∀ t ∈ I, MapsTo (p t) I S → MapsTo (p t) I K) :
    MapsTo (p 0) I S ↔ MapsTo (p 1) I S := by
  let f : C(I × I, Y) := ⟨_, hp.comp_continuous
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)) (fun x => ⟨x.1.2, x.2.2⟩)⟩
  let T (A : Set Y) := f.curry ⁻¹' {q | MapsTo q univ A}
  have test {A : Set Y} {x : I} : x ∈ T A ↔ MapsTo (p x) I A :=
    ⟨fun h t ht => h (mem_univ (⟨t, ht⟩ : I)), fun h t _ => h t.2⟩
  have eq : T S = T K := by
    ext t
    rw [test, test]
    exact ⟨trap _ t.2, fun h => h.mono_right hk⟩
  have o : IsOpen (T S) :=
    (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ hS).preimage f.curry.continuous
  have c : IsClosed (T S) := eq.symm ▸
    (ContinuousMap.isClosed_setOfPred_mapsTo hK _).preimage f.curry.continuous
  rw [← test (x := ⟨0, i0⟩), ← test (x := ⟨1, i1⟩)]
  rcases isClopen_iff.mp ⟨c, o⟩ with h|h <;> simp [h]

lemma causal_split {p : ℝ → E} (hp : g.CausalOn p I) (m : MapsTo p I U)
    (hx : p 0 = x) (hy : p 1 = y) : MapsTo p I (diamond g U x y) := by
  rintro t ⟨ht, ht'⟩
  rw [← hx, ← hy]
  exact ⟨hp.causal_of_le m ht (Icc_subset_Icc le_rfl ht'),
    hp.causal_of_le m ht' (Icc_subset_Icc ht le_rfl)⟩

/-- Deform a broken path to the single prefix ending at y. -/
lemma shortcut_iff (hw : IsOpen W) (h : Trapped g W x y)
    {p : ℝ → E} (hp : g.CausalOn p I) (p1 : p 1 = y)
    (f : ℝ → ℝ → E) (hf : ContinuousOn (Function.uncurry f) (I ×ˢ I))
    (hc : ∀ t ∈ I, g.CausalOn (f t) I ∧ f t 0 = x ∧ f t 1 = p t) :
    MapsTo (f 0) I W ∧ MapsTo p I W ↔ MapsTo (f 1) I W := by
  let q (t s : ℝ) := p (max t s)
  let F (t s : ℝ) := (f t s, q t s)
  have m {t s} (ht : t ∈ I) (hs : s ∈ I) : max t s ∈ I :=
    ⟨ht.1.trans (le_max_left ..), max_le ht.2 hs.2⟩
  have co : ContinuousOn (Function.uncurry F) (I ×ˢ I) :=
    hf.prodMk (hp.continuousOn.comp (continuous_fst.max continuous_snd).continuousOn
      (fun _ h => m h.1 h.2))
  obtain ⟨K, d, k, ck⟩ := h
  have trap t (ht : t ∈ I) (mt : MapsTo (F t) I (W ×ˢ W)) :
      MapsTo (F t) I (K ×ˢ K) := by
    have hq : g.CausalOn (q t) I :=
      hp.reparam (fun _ hs => m ht hs) (continuous_const.max continuous_id).continuousOn
        (fun _ _ _ _ h => max_le_max le_rfl h)
    obtain ⟨fc, f0, f1⟩ := hc _ ht
    intro s hs
    obtain ⟨l, r⟩ := causal_split fc (fun _ hs => (mt hs).1) f0 f1 hs
    obtain ⟨l', r'⟩ := causal_split hq (fun _ hs => (mt hs).2)
      (congrArg p (max_eq_left ht.1)) ((congrArg p (max_eq_right ht.2)).trans p1) hs
    exact ⟨d ⟨l, (r.trans l').trans r'⟩, d ⟨(l.trans r).trans l', r'⟩⟩
  refine Iff.trans ?_ ((all_paths (hw.prod hw) (ck.prod ck).isClosed
    (prod_mono k k) F co trap).trans ?_)
  · have e {s} (hs : s ∈ I) : (F 0 s).2 = p s := congrArg p (max_eq_right hs.1)
    exact ⟨fun h _ hs => ⟨h.1 hs, (e hs).symm ▸ h.2 hs⟩,
      fun h => ⟨fun _ hs => (h hs).1, fun _ hs => e hs ▸ (h hs).2⟩⟩
  · have e {s} (hs : s ∈ I) : (F 1 s).2 = f 1 1 :=
      (congrArg p (max_eq_left hs.2)).trans (hc _ i1).2.2.symm
    exact ⟨fun h _ hs => (h hs).1, fun h _ hs => ⟨h hs, (e hs).symm ▸ h i1⟩⟩

section Arc

def arc (g : Lor M) (U : Set E) (x y : E) : ℝ → E := g.pos U (g.log U x y)

lemma arc_zero : arc g U x y 0 = x := g.pos_zero ..

variable (hn : g.Normal U)
include hn

lemma arc_one (hx : x ∈ U) (hy : y ∈ U) : arc g U x y 1 = y := hn.exp_log hx hy

lemma arc_lives (hx : x ∈ U) (hy : y ∈ U) {t : ℝ} (ht : t ∈ I) :
    g.Lives U (g.log U x y) t :=
  (hn.lives_log hx hy).of_mem (mem_uIcc.mpr (.inl ht))

lemma arc_in (hx : x ∈ U) (hy : y ∈ U) : MapsTo (arc g U x y) I U :=
  fun _ ht => (arc_lives hn hx hy ht).pos_mem

lemma arc_self [GeoCore] (hx : x ∈ U) (t : ℝ) : arc g U x x t = x := by
  rw [arc, pos, hn.log_self hx, hn.flow_zero_vec hx]

variable [GeoAPI] [NormalAPI] [PathCalc]

lemma arc_causal (hc : g.Causal U x y) : g.CausalOn (arc g U x y) I :=
  (hn.causalOn_pos ((hn.causal_iff hc.left_mem hc.right_mem).mp hc)).mono
    (fun _ => arc_lives hn hc.left_mem hc.right_mem)

lemma arc_split (hc : g.Causal U x y) : MapsTo (arc g U x y) I (diamond g U x y) :=
  causal_split (arc_causal hn hc) (arc_in hn hc.left_mem hc.right_mem) arc_zero
    (arc_one hn hc.left_mem hc.right_mem)

lemma diamond_subset (hw : IsOpen W) (sub : W ⊆ U) (h : Trapped g W x y)
    (hc : g.Causal W x y) : diamond g U x y ⊆ W := by
  have xw := hc.left_mem
  have hx := sub xw
  have key {p : ℝ → E} {z} (hp : g.CausalOn p I) (hm : MapsTo p I U)
      (p0 : p 0 = z) (p1 : p 1 = y) (hz : g.Causal U x z) :
      MapsTo (arc g U x z) I W ∧ MapsTo p I W ↔ MapsTo (arc g U x y) I W := by
    rw [← p0, ← p1]
    refine shortcut_iff hw h hp p1 (fun t => arc g U x (p t)) ?_ ?_
    · intro t ht
      have tl := arc_lives hn hx (hm ht.1) ht.2
      have pc := hp.continuousOn.comp continuous_fst.continuousOn
        (fun _ ht => ht.1) _ ht
      have lc := (hn.continuousAt_log hx (hm ht.1)).tendsto.comp
        (tendsto_const_nhds.prodMk_nhds pc.tendsto)
      have snd : ContinuousWithinAt Prod.snd (I ×ˢ I) t :=
        continuous_snd.continuousWithinAt
      have concl := (tl.continuousAt_pos hn.toRegular).tendsto.comp
        (lc.prodMk_nhds snd.tendsto)
      exact concl
    · intro t ht
      exact ⟨arc_causal hn (hz.trans (causal_split hp hm p0 p1 ht).1), arc_zero,
        arc_one hn hx (hm ht)⟩
  have whole : MapsTo (arc g U x y) I W := by
    obtain ⟨p, hp, m, p0, p1⟩ := hc
    exact (key hp (m.mono_right sub) p0 p1 (.refl hx)).mp
      ⟨fun t _ => (arc_self hn hx t).symm ▸ xw, m⟩
  rintro z ⟨hz, p, hp, m, rfl, p1⟩
  exact ((key hp m rfl p1 hz).mpr whole).2 i0

end Arc

def box : Set E := Metric.ball 0 1

lemma box_open : IsOpen box := Metric.isOpen_ball
lemma box_zero : 0 ∈ box := Metric.mem_ball_self zero_lt_one
lemma box_convex : Convex ℝ box := convex_ball _ _

def BoxGood (h : Lor M) : Prop := ∀ p ∈ box, (h.cone p).Good

/-- Strong variant: displacement is causal for every cone of the box. -/
structure BoxCausal (h : Lor M) (x y : E) : Prop where
  left : x ∈ box
  right : y ∈ box
  cones : ∀ p ∈ box, h.causal p (y - x)

open AffineMap

namespace BoxCausal

lemma trans (h₁ : BoxCausal h x y) (h₂ : BoxCausal h y z) (hb : BoxGood h) :
    BoxCausal h x z :=
  ⟨h₁.left, h₂.right, fun p hp => by
    rw [← sub_add_sub_cancel z y x]
    exact (hb _ hp).causal_add (h₂.cones _ hp) (h₁.cones _ hp)⟩

lemma inside (hc : BoxCausal h x y) : MapsTo (lineMap x y) I box :=
  fun _ => box_convex.lineMap_mem hc.left hc.right

lemma split (hc : BoxCausal h x y) {t : ℝ} (ht : t ∈ I) :
    BoxCausal h x (lineMap x y t) ∧ BoxCausal h (lineMap x y t) y := by
  refine ⟨⟨hc.left, hc.inside ht, fun p hp => ?_⟩, ⟨hc.inside ht, hc.right, fun p hp => ?_⟩⟩
  · rw [lineMap_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_right]
    exact (hc.cones _ hp).smul ht.1
  · rw [show y - _ = (1-t) • (y-x) by rw [lineMap_apply_module]; module]
    exact (hc.cones _ hp).smul (sub_nonneg.mpr ht.2)

variable [PathCalc]

lemma path (hc : BoxCausal h x y) : h.CausalOn (lineMap x y) I := by
  refine .of_deriv (fun _ _ => hasDerivAt_lineMap.differentiableAt) fun t ht => ?_
  rw [hasDerivAt_lineMap.deriv]
  exact hc.cones _ (hc.inside ht)

lemma inside_of_trap (hw : IsOpen W) (hb : BoxGood h)
    (ht : Trapped h W x y) (hm : MapsTo (lineMap x y) I W)
    (hl : BoxCausal h x z) (hr : BoxCausal h z y) : z ∈ W := by
  have H := shortcut_iff hw ht hr.path (lineMap_apply_one ..)
    (fun t => lineMap x (lineMap z y t)) (by
      simp only [lineMap_apply_module]
      fun_prop) (fun t ht =>
      ⟨(hl.trans (hr.split ht).1 hb).path, lineMap_apply_zero .., lineMap_apply_one ..⟩)
  rw [lineMap_apply_one] at H
  rw [← lineMap_apply_zero (k := ℝ) z y]
  exact (H.mpr hm).2 i0

end BoxCausal

/-! ## Proper time inequalities -/

/-- Future and with squared speed (negative) at most a. -/
def Fast (g : Lor M) (p : ℝ → E) (a : ℝ) : Prop :=
  ∀ t ∈ I, ∃ v, HasDerivAt p v t ∧ g.time (p t) v ∧ bil (g.mat (p t)) v v ≤ a

variable {p : ℝ → E} {a : ℝ} {c d : Cone 4}

lemma Fast.map (hp : Fast g p a) {f : E → E}
    (hf : g.LocalIso h 0 U B f) (m : MapsTo p I U) :
    Fast h (f ∘ p) a := by
  intro t ht
  obtain ⟨v, hd, hv, hb⟩ := hp _ ht
  have hj := (hf.cdAt_one (m ht)).hasJacAt le_rfl
  exact ⟨_, hasVelAt_flat_iff.mp (hj.comp_hasVelAt _ (hasVelAt_flat_iff.mpr hd)),
    (hf.time_iff (m ht)).mpr hv, (hf.bil (m ht) _ _).trans_le hb⟩

structure Wider (c d : Cone 4) : Prop where
  causal : ∀ {v}, d.causal v → c.causal v
  time : ∀ {v}, d.time v → c.time v
  le : ∀ v, bil c.g v v ≤ bil d.g v v

lemma Fast.widen (hp : Fast g p a) (m : MapsTo p I U)
    (hw : ∀ x ∈ U, Wider (h.cone x) (g.cone x)) :
    Fast h p a := by
  intro t ht
  obtain ⟨v, hd, hv, hb⟩ := hp _ ht
  exact ⟨_, hd, (hw _ (m ht)).time hv, ((hw _ (m ht)).le v).trans hb⟩

lemma mvt {f : ℝ → ℝ} (P : ℝ → Prop) (hc : ContinuousOn f I)
    (h : ∀ t ∈ Ioo (0:ℝ) 1, ∃ r, HasDerivAt f r t ∧ P r) :
    P (f 1 - f 0) := by
  have hd : DifferentiableOn ℝ f (Ioo 0 1) := by
    intro t ht
    obtain ⟨_, hr, _⟩ := h t ht
    exact hr.differentiableAt.differentiableWithinAt
  obtain ⟨t, ht, he⟩ := exists_deriv_eq_slope f zero_lt_one hc hd
  obtain ⟨_, hr, hP⟩ := h t ht
  rw [hr.deriv, sub_zero, div_one] at he
  exact he ▸ hP

lemma Fast.continuousOn (hp : Fast g p a) : ContinuousOn p I := by
  intro t ht
  obtain ⟨_, hd, _⟩ := hp t ht
  exact hd.continuousAt.continuousWithinAt

lemma Fast.flat (hp : Fast ⟨fun _ => c⟩ p a) (hc : c.Good) :
    c.time (p 1 - p 0) ∧ bil c.g (p 1 - p 0) (p 1 - p 0) ≤ a := by
  have test u : ∃ v, c.time v ∧ bil c.g v v ≤ a ∧
      bil c.g u v = bil c.g u (p 1 - p 0) := by
    let l : E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      ⟨⟨bil c.g u, bil_add_right _ _⟩, bil_smul_right _ _⟩
    rw [bil_sub_right]
    refine mvt (fun r => ∃ v, c.time v ∧ bil c.g v v ≤ a ∧ l v = r)
      (l.continuous.comp_continuousOn hp.continuousOn) ?_
    intro t ht
    obtain ⟨v, hd, hv, hb⟩ := hp _ (Ioo_subset_Icc_self ht)
    exact ⟨_, l.hasFDerivAt.comp_hasDerivAt t hd, v, hv, hb, rfl⟩
  let w := p 1 - p 0
  have hw : c.time w := hc.time_iff_forall_causal.mpr fun u hu hn => by
    obtain ⟨v, hv, _, eq⟩ := test u
    exact eq.symm.trans_lt (hc.bil_causal_time hu hv hn)
  refine ⟨hw, ?_⟩
  obtain ⟨v, _, hb, eq : bil c.g w v = bil c.g w w⟩ := test w
  have hn := hc.perp_nonneg (w := v - w) (hc.neg hw) (by rw [bil_sub_right, eq, sub_self])
  rw [bil_sub_left, bil_sub_right _ w v w, bil_sub_right, hc.bil_comm v w,
    eq, sub_self, sub_zero] at hn
  exact (sub_nonneg.mp hn).trans hb

lemma twice_world : g.world U x y * 2 =
    bil (g.mat x) (g.log U x y).vec (g.log U x y).vec := div_mul_cancel₀ _ (by norm_num)

lemma twice_world_neg [NormalAPI] (hn : g.Normal U) (hc : g.Chron U x y) :
    g.world U x y * 2 < 0 := by
  rw [twice_world]
  exact (hn.good _ hc.left_mem).neg ((hn.chron_iff hc.left_mem hc.right_mem).mp hc)

lemma Fast.normal [NormalAPI] [PathCalc] (hp : Fast g p a) (hn : g.Normal U)
    (m : MapsTo p I U) (hc : g.TimelikeOn p I) :
    g.world U (p 0) (p 1) * 2 ≤ a := by
  let F (t : ℝ) := -√(-(g.world U (p t) (p 1) * 2))
  suffices √(-a) ≤ F 1 - F 0 by
    have k := twice_world_neg hn (hc.chron zero_lt_one m)
    have k' := this.trans (sub_le_sub (show F 1 ≤ 0 from
      neg_nonpos.mpr (Real.sqrt_nonneg _)) (le_refl _))
    rw [zero_sub] at k'
    dsimp only [F] at k'
    rw [neg_neg] at k'
    exact neg_le_neg_iff.mp ((Real.sqrt_le_sqrt_iff (neg_nonneg.mpr k.le)).mp k')
  refine mvt (fun r => √(-a) ≤ r) ?_ ?_
  · intro t ht
    have co := (hn.world_cdAt (m ht) (m i1)).continuousAt
    exact (((co.comp_continuousWithinAt (hp.continuousOn t ht)).mul_const 2).neg.sqrt).neg
  · intro t ht
    have tc := Ioo_subset_Icc_self ht
    have k := hc.chron_of_lt m ht.2 (Icc_subset_Icc tc.1 le_rfl)
    have hL := neg_pos.mpr (twice_world_neg hn k)
    obtain ⟨v, hd, hv, hb⟩ := hp _ tc
    refine ⟨_, ((((deriv_world_left hn (m tc) (m i1) hd).mul_const 2).neg.sqrt hL.ne').neg), ?_⟩
    rw [← neg_div, neg_neg]
    apply (le_div_iff₀ (mul_pos (by norm_num) (Real.sqrt_pos_of_pos hL))).mpr
    rw [twice_world]
    have good := hn.good _ (m tc)
    have ht' := (hn.chron_iff (m tc) (m i1)).mp k
    have r := good.sqrt_mul_le (good.causal_of_time ht') (good.causal_of_time hv)
    have r' := (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (neg_le_neg hb))
      (Real.sqrt_nonneg _)).trans r
    rarith [r']

lemma arc_fast [GeoAPI] [NormalAPI] (hn : g.Normal U) (hc : g.Chron U x y) :
    Fast g (arc g U x y) (g.world U x y * 2) := by
  rw [twice_world]
  intro t ht
  have hl := arc_lives hn hc.left_mem hc.right_mem ht
  have h := hn.toRegular
  exact ⟨_, hasVelAt_flat_iff.mp (hl.hasVelAt_pos h),
    hl.time h ((hn.chron_iff hc.left_mem hc.right_mem).mp hc), (hl.normSq_flow h).le⟩

structure Sandwich (h : Lor M) (c d : Cone 4) : Prop where
  good : BoxGood h
  outer_good : c.Good
  inner_good : d.Good
  outer : ∀ x ∈ box, Wider c (h.cone x)
  inner : ∀ x ∈ box, Wider (h.cone x) d

/-- Lifted line segment with especially timelike box direction. -/
structure Beam (e : OpenPartialHomeomorph E E) (d : Cone 4) (x y : E) : Prop where
  left : x ∈ e.source
  right : y ∈ e.source
  inside : MapsTo (lineMap (e x) (e y)) I e.target
  direction : d.time (e y - e x)

structure Trial (g h : Lor M) (U : Set E) (e : OpenPartialHomeomorph E E)
    (c d : Cone 4) (x y : E) : Prop
    extends Overlap g h U box e, Sandwich h c d, Beam e d x y where
  normal : g.Normal U
  trap : Trapped g U x y
  trap_box : Trapped h box (e x) (e y)

lemma Sandwich.step (hs : Sandwich h c d) (hx : x ∈ box) (hy : y ∈ box)
    (hd : d.causal (y - x)) : BoxCausal h x y :=
  ⟨hx, hy, fun _ hp => (hs.inner _ hp).causal hd⟩

section Beam
variable (he : Overlap g h U box e) (hs : Sandwich h c d) (hb : Beam e d x y)
include he hs hb

private lemma beam_speed : Fast h (lineMap (e x) (e y)) (bil d.g (e y - e x) (e y - e x)) :=
  fun _ ht => let w := hs.inner _ (he.target (hb.inside ht))
    ⟨_, hasDerivAt_lineMap, w.time hb.direction, w.le _⟩

variable [PathCalc]

lemma beam_time : h.TimelikeOn (lineMap (e x) (e y)) I := by
  refine .of_deriv (fun _ _ => (contDiff_lineMap ..).contDiffAt) ?_
  intro t ht
  rw [hasDerivAt_lineMap.deriv]
  exact (hs.inner _ (he.target (hb.inside ht))).time hb.direction

lemma beam_chron : g.Chron e.source x y := by
  have m := he.symm.iso
  simpa only [lineMap_apply_zero, lineMap_apply_one, e.left_inv hb.left, e.left_inv hb.right]
    using! m.map_chron ((beam_time he hs hb).chron zero_lt_one hb.inside)

lemma beam_world [NormalAPI] (hn : g.Normal U) :
    g.world U x y * 2 ≤ bil d.g (e y - e x) (e y - e x) := by
  have m := he.symm.iso
  have hf := (beam_speed he hs hb).map m hb.inside
  have ht := m.map_timelikeOn hb.inside (beam_time he hs hb)
  have hw := hf.normal hn ((m.mapsTo.comp hb.inside).mono_right he.source) ht
  simpa only [Function.comp_apply, lineMap_apply_zero, lineMap_apply_one,
    e.left_inv hb.left, e.left_inv hb.right] using hw

end Beam

namespace Trial
variable [PathCalc] (H : Trial g h U e c d x y)
include H

lemma chron : g.Chron U x y :=
  (beam_chron H.toOverlap H.toSandwich H.toBeam).mono H.source

lemma causal : g.Causal U x y := H.chron.causal H.normal.toGoodOn

lemma lift (hl : BoxCausal h (e x) z) (hr : BoxCausal h z (e y)) : z ∈ e.target := by
  have hs := H.toOverlap.symm.trapped H.trap_box (by
    rw [e.left_inv H.left, e.left_inv H.right]; exact H.trap)
  exact hl.inside_of_trap e.open_target H.good hs H.inside hr

lemma subbeam {p q : E} (hp : p ∈ e.source) (hq : q ∈ e.source)
    (hl : d.causal (e p - e x)) (hr : d.causal (e y - e q)) (ht : d.time (e q - e p)) :
    Beam e d p q := by
  have f {x} (hx : x ∈ e.source) := H.target (e.map_source hx)
  refine ⟨hp, hq, fun t tI => ?_, ht⟩
  obtain ⟨l, r⟩ := (H.step (f hp) (f hq) (H.inner_good.causal_of_time ht)).split tI
  exact H.lift ((H.step (f H.left) (f hp) hl).trans l H.good)
    (r.trans (H.step (f hq) (f H.right) hr) H.good)

variable [GeoAPI] [NormalAPI] {p q : E}

lemma contains : diamond g U x y ⊆ e.source := by
  have ht := H.trapped H.trap H.trap_box
  have ch := beam_chron H.toOverlap H.toSandwich H.toBeam
  exact diamond_subset H.normal e.open_source H.source ht
    (ch.causal' (fun _ hz => H.normal.good _ (H.source hz)))

lemma source_causal (hl : g.Causal U x p) (hr : g.Causal U q y) (hc : g.Causal U p q) :
    g.Causal e.source p q := by
  obtain ⟨_, hp, m, rfl, rfl⟩ := hc
  refine hp.causal zero_le_one (fun _ ht => H.contains ?_)
  obtain ⟨l, r⟩ := causal_split hp m rfl rfl ht
  exact ⟨hl.trans l, r.trans hr⟩

lemma maps : MapsTo e (diamond g U x y) (diamond h box (e x) (e y)) := by
  rintro z ⟨l, r⟩
  exact ⟨(H.iso.map_causal (H.source_causal (.refl l.left_mem) r l)).mono H.target,
    (H.iso.map_causal (H.source_causal l (.refl r.right_mem) r)).mono H.target⟩

lemma outer_world (hl : g.Causal U x p) (hr : g.Causal U q y) (hc : g.Chron U p q) :
    c.time (e q - e p) ∧ bil c.g (e q - e p) (e q - e p) ≤ g.world U p q * 2 := by
  have m : MapsTo (arc g U p q) I e.source := by
    intro t ht
    obtain ⟨l, r⟩ := arc_split H.normal (hc.causal H.normal.toGoodOn) ht
    exact H.contains ⟨hl.trans l, r.trans hr⟩
  have f := (arc_fast H.normal hc).map H.iso m
  have w := f.widen (h := ⟨fun _ => c⟩) ((e.mapsTo.comp m).mono_right H.target) H.outer
  simpa only [Function.comp_apply, arc_zero, arc_one H.normal hc.left_mem hc.right_mem]
    using w.flat H.outer_good

end Trial

/-! ## Diamond containment by speed bounds -/

def axis : E := Pi.single 0 1

def Speed (c : Cone 4) (K : ℝ) : Prop :=
  ∀ v, c.causal v → ‖v‖ ≤ K * v 0

def SpeedOn (g : Lor M) (U : Set E) (K : ℝ) : Prop :=
  ∀ x ∈ U, Speed (g.cone x) K

lemma speed_stable (ht : c.temporal axis) :
    ∃ K > 0, ∀ᶠ d in 𝓝 c, Speed d K := by
  obtain ⟨K, hK, h⟩ := ht.eventually_speed
  refine ⟨K, hK, ?_⟩
  filter_upwards [(tendsto_id.prodMk_nhds tendsto_const_nhds).eventually h] with d hd
  intro v hv
  simpa only [axis, single_dotProduct, one_mul] using hd _ hv

lemma causal_linear (h : g.Causal U x y) (l : E →L[ℝ] ℝ)
    (hl : ∀ z ∈ U, ∀ v, g.causal z v → 0 ≤ l v) : 0 ≤ l (y - x) := by
  rw [map_sub, sub_nonneg]
  refine h.test_le (f := l) fun z hz =>
    ⟨(cdAt_iff_contDiffAt M line).mpr l.contDiff.contDiffAt, fun v hv => ?_⟩
  rw [jac_eq_fderiv, linCL_symm_mulVec, l.fderiv]
  exact hl _ hz v hv

variable {K : ℝ}

lemma SpeedOn.causal (h : SpeedOn g U K) (hc : g.Causal U x y) :
    ‖y - x‖ ≤ K * (y 0 - x 0) := by
  let p (i) : E →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let l := K • p 0
  have hn : 0 ≤ K * (y 0 - x 0) :=
    causal_linear hc l fun _ hz _ hv => (norm_nonneg _).trans (h _ hz _ hv)
  apply (pi_norm_le_iff_of_nonneg hn).mpr
  intro i
  have le (v : E) : |p i v| ≤ ‖v‖ := norm_le_pi_norm v i
  rw [Real.norm_eq_abs, abs_le']
  constructor
  · apply sub_nonneg.mp
    exact causal_linear hc (l - p i) (fun _ hz _ hv =>
      sub_nonneg.mpr (((le_abs_self _).trans (le _)).trans (h _ hz _ hv)))
  · apply sub_nonneg.mp
    exact causal_linear hc (l - -p i) (fun _ hz _ hv =>
      sub_nonneg.mpr (((neg_le_abs _).trans (le _)).trans (h _ hz _ hv)))

lemma SpeedOn.diamond_bound (h : SpeedOn g U K) (hz : z ∈ diamond g U x y) :
    ‖z - x‖ ≤ K * (y 0 - x 0) := by
  rarith [h.causal hz.1, h.causal hz.2, norm_nonneg (y - z)]

lemma trapped_near (hz : U ∈ 𝓝 z) (K : ℝ) :
    ∀ᶠ p in 𝓝 (z, z), ∀ g, SpeedOn g U K → Trapped g U p.1 p.2 := by
  obtain ⟨r, hr, sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hz
  have h : Continuous (fun p : E × E => K * (p.2 0 - p.1 0) + dist p.1 z) := by fun_prop
  filter_upwards [h.continuousAt.eventually (gt_mem_nhds (by simpa using hr))] with p hp g hg
  refine ⟨_, ?_, sub, isCompact_closedBall ..⟩
  intro w hw
  exact (dist_triangle w p.1 z).trans ((add_le_add
    ((dist_eq_norm ..).trans_le (hg.diamond_bound hw)) le_rfl).trans hp.le)

lemma Sandwich.speed (hs : Sandwich h c d) (hc : Speed c K) :
    SpeedOn h box K :=
  fun _ hz _ hv => hc _ ((hs.outer _ hz).causal hv)

end Single

/-! ## Passing proper time comparisons to the limit

Take trials with the sandwich inner and outer flat cones tending to
Minkowski, displacement vectors asymptotically vertical upon magnification
by a second scale 1/s (as s tends to zero). `readout` and `reading`
are box displacements and patch world function, both scaled this way.

Between points strictly timelike inside the patch diamond at this shorter
scale, both the inner- and outer-cone proper time comparisons apply:
the outer comparison guarantees that the corresponding readouts have a
strictly timelike step in Minkowski, so the inner comparison applies
as well. We get an equality for limits.

In particular we get Minkowski interpolation of the limiting readings at
points of the patch geodesic (see `interpolate`).
-/

abbrev mink : Cone 4 := Cone.minkowski 4

lemma axis_zero : axis 0 = 1 := Pi.single_eq_same ..
lemma axis_unit : bil mink.g axis axis = -1 := by
  rw [Cone.minkowski_g, axis, bil_eta_single_zero, Pi.single_eq_same]
lemma mink_good : mink.Good := Cone.good_minkowski _
lemma mink_time : mink.time axis := Cone.minkowski_time_single_zero _
lemma mink_temporal : mink.temporal axis := (sliced_eta _).temporal

def readout (e : OpenPartialHomeomorph E E) (s : ℝ) (p q : E) : E :=
  s⁻¹ • (e q - e p)

def reading (g : Lor M) (U : Set E) (s : ℝ) (p q : E) : ℝ :=
  g.world U p q * 2 / s ^ 2

lemma bil_readout (c : Cone 4) (e : OpenPartialHomeomorph E E) (s : ℝ) (p q : E) :
    bil c.g (readout e s p q) (readout e s p q) =
      bil c.g (e q - e p) (e q - e p) / s ^ 2 := by
  rw [readout, bil_smul_left, bil_smul_right, div_eq_mul_inv, ← inv_pow]
  ring

variable {ι : Type}

structure TrialLimit (l : Ultrafilter ι) (G h : ι → Lor M) (U : Set E)
    (e : ι → OpenPartialHomeomorph E E) (c d : ι → Cone 4)
    (x y : ι → E) (s : ι → ℝ) : Prop where
  trials : ∀ᶠ i in l, Trial (G i) (h i) U (e i) (c i) (d i) (x i) (y i)
  pos : ∀ᶠ i in l, 0 < s i
  small : Tendsto s l (𝓝 0)
  outer : Tendsto c l (𝓝 mink)
  inner : Tendsto d l (𝓝 mink)
  vertical : Tendsto (fun i => readout (e i) (s i) (x i) (y i)) l (𝓝 axis)

/-- A strictly timelike step at the shorter scale, with limiting reading a. -/
structure Step (l : Ultrafilter ι) (G : ι → Lor M) (U : Set E) (s : ι → ℝ)
    (p q : ι → E) (a : ℝ) : Prop where
  chron : ∀ᶠ i in l, (G i).Chron U (p i) (q i)
  read : Tendsto (fun i => reading (G i) U (s i) (p i) (q i)) l (𝓝 a)
  neg : a < 0

variable {l : Ultrafilter ι} {G h : ι → Lor M} {U : Set E}
    {e : ι → OpenPartialHomeomorph E E} {c d : ι → Cone 4}
    {x y p q : ι → E} {s : ι → ℝ} {u v : E} {a b k : ℝ}

namespace TrialLimit

variable (H : TrialLimit l G h U e c d x y s)

structure Mark (_H : TrialLimit l G h U e c d x y s) (p : ι → E) (u : E) : Prop where
  inside : ∀ᶠ i in l, p i ∈ diamond (G i) U (x i) (y i)
  read : Tendsto (fun i => readout (e i) (s i) (x i) (p i)) l (𝓝 u)

structure Pin (_H : TrialLimit l G h U e c d x y s) (p : ι → E) (u : E) : Prop
    extends _H.Mark p u where
  left : ∀ᶠ i in l, (d i).causal (e i (p i) - e i (x i))
  right : ∀ᶠ i in l, (d i).causal (e i (y i) - e i (p i))

variable {H}

lemma Mark.displacement (P : H.Mark p u) (Q : H.Mark q v) :
    Tendsto (fun i => readout (e i) (s i) (p i) (q i)) l (𝓝 (v-u)) := by
  refine (Q.read.sub P.read).congr fun i => ?_
  simp only [readout, ← smul_sub, sub_sub_sub_cancel_right]

section
variable [PathCalc] (H)

lemma first : H.Pin x 0 where
  inside := H.trials.mono fun _ T => ⟨.refl T.causal.left_mem, T.causal⟩
  read := by simpa only [readout, sub_self, smul_zero] using tendsto_const_nhds
  left := Eventually.of_forall fun i => by rw [sub_self]; exact Cone.causal_zero _
  right := H.trials.mono fun _ T => T.inner_good.causal_of_time T.direction

lemma last : H.Pin y axis where
  inside := H.trials.mono fun _ T => ⟨T.causal, .refl T.causal.right_mem⟩
  read := H.vertical
  left := H.trials.mono fun _ T => T.inner_good.causal_of_time T.direction
  right := Eventually.of_forall fun i => by rw [sub_self]; exact Cone.causal_zero _

end

lemma ultralimit_exists {Y : Type*} [TopologicalSpace Y] {K : Set Y} (hk : IsCompact K)
    {f : ι → Y} (hf : ∀ᶠ i in l, f i ∈ K) : ∃ u ∈ K, Tendsto f l (𝓝 u) :=
  hk.ultrafilter_le_nhds (l.map f) (le_principal_iff.mpr hf)

variable [PathCalc] [GeoAPI] [NormalAPI]

lemma mark (H : TrialLimit l G h U e c d x y s)
    (hp : ∀ᶠ i in l, p i ∈ diamond (G i) U (x i) (y i)) : ∃ u, H.Mark p u := by
  obtain ⟨K, k0, hK⟩ := speed_stable mink_temporal
  have bd : ∀ᶠ i in l, readout (e i) (s i) (x i) (p i) ∈ Metric.closedBall 0 (K * 2) := by
    have tm := tendsto_pi_nhds.mp H.vertical 0
    filter_upwards [hp, H.trials, H.pos, H.outer.eventually hK,
      tm.eventually (gt_mem_nhds (show axis 0 < 2 by rw [axis_zero]; norm_num))]
      with i inside T pos speed lt
    have a := (T.speed speed).diamond_bound (T.maps inside)
    rw [Metric.mem_closedBall, dist_zero_right, readout, norm_smul, Real.norm_of_nonneg
      (inv_pos.mpr pos).le]
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left a (inv_pos.mpr pos).le
      _ ≤ _ := by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left lt.le k0.le
  obtain ⟨u, _, hu⟩ := ultralimit_exists (isCompact_closedBall ..) bd
  exact ⟨_, hp, hu⟩

lemma Mark.lower (P : H.Mark p u) (Q : H.Mark q v)
    (hc : ∀ᶠ i in l, (G i).Chron U (p i) (q i)) :
    ∀ᶠ i in l, let r := readout (e i) (s i) (p i) (q i)
      (c i).causal r ∧ bil (c i).g r r ≤ reading (G i) U (s i) (p i) (q i) := by
  filter_upwards [P.inside, Q.inside, H.trials, H.pos, hc] with i ip iq T pos ch
  obtain ⟨ht, le⟩ := T.outer_world ip.1 iq.2 ch
  dsimp only
  rw [bil_readout]
  exact ⟨(T.outer_good.causal_of_time ht).smul (inv_pos.mpr pos).le,
    div_le_div_of_nonneg_right le (sq_nonneg _)⟩

lemma Mark.inner_time (P : H.Mark p u) (Q : H.Mark q v)
    (S : Step l G U s p q a) :
    ∀ᶠ i in l, (d i).time (e i (q i) - e i (p i)) := by
  have lim := P.displacement Q
  have e := P.lower Q S.chron
  have hc := Cone.causal_of_tendsto H.outer lim (e.mono fun _ h => h.1)
  have b := le_of_tendsto_of_tendsto (H.outer.cone_g.bil lim lim) S.read
    (e.mono fun _ h => h.2)
  have ht := mink_good.time_of_causal hc (b.trans_lt S.neg)
  filter_upwards [H.inner.eventually_time lim mink_good ht, H.trials, H.pos] with i ti T pos
  exact (T.inner_good.time_smul_iff (inv_pos.mpr pos)).mp ti

lemma Pin.squeeze (P : H.Pin p u) (Q : H.Pin q v)
    (hc : ∀ᶠ i in l, (G i).Chron U (p i) (q i))
    (ht : ∀ᶠ i in l, (d i).time (e i (q i) - e i (p i))) :
    Tendsto (fun i => reading (G i) U (s i) (p i) (q i)) l
      (𝓝 (bil mink.g (v-u) (v-u))) := by
  have lim := P.displacement Q.toMark
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (H.outer.cone_g.bil lim lim)
    (H.inner.cone_g.bil lim lim) ((P.lower Q.toMark hc).mono fun _ h => h.2) ?_
  filter_upwards [P.inside, Q.inside, P.left, Q.right, H.trials, ht] with i ip iq L R T ti
  have beam := T.subbeam (T.contains ip) (T.contains iq) L R ti
  rw [bil_readout]
  exact div_le_div_of_nonneg_right (beam_world T.toOverlap T.toSandwich beam T.normal)
    (sq_nonneg _)

lemma Pin.eq (P : H.Pin p u) (Q : H.Pin q v) (S : Step l G U s p q a) :
    bil mink.g (v-u) (v-u) = a :=
  tendsto_nhds_unique (P.squeeze Q S.chron (P.inner_time Q.toMark S)) S.read

variable (H)
include H

lemma total : Step l G U s x y (-1) := by
  have hc := H.trials.mono fun _ T => T.chron
  refine ⟨hc, ?_, by norm_num⟩
  simpa only [sub_zero, axis_unit] using
    H.first.squeeze H.last hc (H.trials.mono fun _ T => T.direction)

lemma pin (S : Step l G U s x p a) (T : Step l G U s p y b) :
    ∃ u, H.Pin p u := by
  obtain ⟨u, P⟩ := H.mark (p := p) (by
    filter_upwards [S.chron, T.chron, H.trials] with i l r t
    exact ⟨l.causal t.normal.toGoodOn, r.causal t.normal.toGoodOn⟩)
  refine ⟨u, P, ?_, ?_⟩
  · filter_upwards [H.first.inner_time P S, H.trials] with i ti t
    exact t.inner_good.causal_of_time ti
  · filter_upwards [P.inner_time H.last.toMark T, H.trials] with i ti t
    exact t.inner_good.causal_of_time ti

variable {t : ℝ}

lemma pin_axis (S : Step l G U s x p (-(t^2)))
    (T : Step l G U s p y (-((1-t)^2))) : H.Pin p (t • axis) := by
  obtain ⟨u, P⟩ := H.pin S T
  have l := H.first.eq P S
  have r := P.eq H.last T
  rw [sub_zero] at l
  rw [bil_sub_left, bil_sub_right, bil_sub_right, mink_good.bil_comm u axis,
    axis_unit, l] at r
  have dot : bil mink.g axis u = -t := by rarith [r]
  suffices u = t • axis by rwa [← this]
  by_contra ne
  have orth : bil mink.g axis (u - t • axis) = 0 := by
    rw [bil_sub_right, bil_smul_right, axis_unit, dot]; ring
  have pos := mink_good.perp_pos (mink_good.neg mink_time) orth (sub_ne_zero.mpr ne)
  rw [bil_sub_left, bil_smul_left, orth, bil_sub_right, l, bil_smul_right,
    mink_good.bil_comm u axis, dot] at pos
  rarith [pos]

lemma vanishes : Tendsto (fun i => (G i).world U (x i) (y i)) l (𝓝 0) := by
  have lim := (H.total.read.mul (H.small.pow 2)).div_const 2
  norm_num only [zero_pow, OfNat.ofNat_ne_zero, mul_zero, zero_div] at lim
  refine lim.congr' ?_
  filter_upwards [H.pos] with i hp
  rw [reading, div_mul_cancel₀ _ (pow_ne_zero _ hp.ne'), mul_div_cancel_right₀ _ (by norm_num)]

end TrialLimit

lemma Step.congr (S : Step l G U s p q a) (hp : p =ᶠ[(l : Filter ι)] x)
    (hq : q =ᶠ[(l : Filter ι)] y) (ha : a = b) : Step l G U s x y b := by
  subst b
  refine ⟨?_, S.read.congr' ?_, S.neg⟩
  · filter_upwards [S.chron, hp, hq] with i h p q
    rwa [← p, ← q]
  · filter_upwards [hp, hq] with i p q
    rw [p, q]

def arcs (G : ι → Lor M) (U : Set E) (x y : ι → E) (t : ℝ) : ι → E :=
  fun i => arc (G i) U (x i) (y i) t

local notation "I" => (Icc (0:ℝ) 1)

lemma arc_reading [GeoAPI] {g : Lor M} {r t : ℝ} {z w : E}
    (hn : g.Normal U) (hz : z ∈ U) (hw : w ∈ U) (j : ℝ)
    (hr : r ∈ I) (ht : t ∈ I) :
    reading g U j (arc g U z w r) (arc g U z w t) =
      (t-r)^2 * reading g U j z w := by
  have rl := arc_lives hn hz hw hr
  rw [reading, reading, world, world, arc,
    log_pos_pos hn rl (arc_lives hn hz hw ht), ← rl.normSq_flow hn.toRegular]
  generalize g.flow U _ r = P
  change bil (g.mat P.base) ((t-r) • P.vec) ((t-r) • P.vec) / _ * _ / _ = _
  rw [bil_smul_left, bil_smul_right, normSq]
  ring

namespace TrialLimit

variable [GeoAPI] [NormalAPI] [PathCalc]
  (H : TrialLimit l G h U e c d x y s) {r t : ℝ}
include H

local notation "γ" => arcs G U x y

lemma arcs_read (hr : r ∈ I) (ht : t ∈ I) :
    Tendsto (fun i => reading (G i) U (s i) (γ r i) (γ t i)) l
      (𝓝 (-((t-r)^2))) := by
  rw [← mul_neg_one]
  refine (tendsto_const_nhds.mul H.total.read).congr' ?_
  filter_upwards [H.trials] with i T
  exact (arc_reading T.normal T.causal.left_mem T.causal.right_mem _ hr ht).symm

lemma arcs_step (hr : r ∈ I) (ht : t ∈ I) (hlt : r < t) :
    Step l G U s (γ r) (γ t) (-((t-r)^2)) where
  read := H.arcs_read hr ht
  neg := neg_neg_of_pos (pow_pos (sub_pos.mpr hlt) _)
  chron := by
    filter_upwards [H.trials] with i T
    have n := T.normal
    have X := T.chron.left_mem
    have Y := T.chron.right_mem
    exact n.chron_pos ((n.chron_iff X Y).mp T.chron)
      (arc_lives n X Y hr) (arc_lives n X Y ht) hlt

omit [GeoAPI] [NormalAPI] in
lemma arcs_last : γ 1 =ᶠ[(l : Filter ι)] y :=
  H.trials.mono fun _ T => arc_one T.normal T.chron.left_mem T.chron.right_mem

lemma arcs_pin (ht : t ∈ Ioo (0:ℝ) 1) : H.Pin (γ t) (t • axis) := by
  have tc := Ioo_subset_Icc_self ht
  exact H.pin_axis ((H.arcs_step i0 tc ht.1).congr
    (Eventually.of_forall fun _ => arc_zero) .rfl (by rw [sub_zero]))
    ((H.arcs_step tc i1 ht.2).congr .rfl H.arcs_last rfl)

/-- Flat interpolation tested on readings between the geodesic
and one other point p, using strictly timelike steps. -/
theorem interpolate (ht : t ∈ Ioo (0:ℝ) 1)
    (L : Step l G U s (γ 0) p a) (R : Step l G U s p (γ 1) b)
    (K : Step l G U s (γ t) p k) :
    k = (1-t)*a + t*b + t*(1-t) := by
  have L' := L.congr (x := x) (Eventually.of_forall fun _ => arc_zero) .rfl rfl
  have R' := R.congr .rfl H.arcs_last rfl
  obtain ⟨u, P⟩ := H.pin L' R'
  rw [← H.first.eq P L', ← P.eq H.last R', ← (H.arcs_pin ht).eq P K]
  simp only [sub_zero, bil_sub_left, bil_sub_right, bil_smul_left, bil_smul_right, axis_unit]
  ring

end TrialLimit

/-! ## Testing readings transversally -/

private lemma along_short {P : ι → ℝ → Prop}
    (hs : Tendsto s l (𝓝 0)) (h : ∀ᶠ z in (l : Filter ι) ×ˢ 𝓝 0, P z.1 z.2) :
    ∀ᶠ i in l, ∀ t ∈ Icc 0 (s i), P i t := by
  obtain ⟨_, hi, _, ht, h⟩ := eventually_prod_iff.mp h
  obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, sub⟩ := (nhds_basis_Ioo _).mem_iff.mp ht
  filter_upwards [hi, hs.eventually (gt_mem_nhds hb)] with i hi si t ht
  exact h hi (sub ⟨ha.trans_le ht.1, ht.2.trans_lt si⟩)

private lemma taylor {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ι → F → ℝ} {g : F → ℝ} {z V : ι → F} {X w : F}
    (h : TendsCAt 2 (l : Filter ι) f g X)
    (hz : Tendsto z l (𝓝 X)) (hv : Tendsto V l (𝓝 w))
    (hs : Tendsto s l (𝓝 0)) (hp : ∀ᶠ i in l, 0 < s i)
    (h0 : ∀ᶠ i in l, HasDerivAt (fun t : ℝ => f i (z i + t • V i)) 0 0) :
    Tendsto (fun i => (f i (z i + s i • V i) - f i (z i)) * 2 / s i ^ 2) l
      (𝓝 (D w (D w g) X)) := by
  let φ i (t : ℝ) := z i + t • V i
  have tφ : Tendsto (Function.uncurry φ) ((l : Filter ι) ×ˢ 𝓝 0) (𝓝 X) := by
    have t : Tendsto Prod.snd ((l : Filter ι) ×ˢ 𝓝 (0:ℝ)) (𝓝 0) := tendsto_snd
    simpa using! (hz.comp tendsto_fst).add (t.smul (hv.comp tendsto_fst))
  let d i := D (V i) (f i)
  have ev : ∀ᶠ i in l, ∀ t ∈ Icc 0 (s i),
      HasDerivAt (f i ∘ φ i) (d i (φ i t)) t := by
    apply along_short hs
    filter_upwards [(tendsto_fst.prodMk tφ).eventually
      (h.eventually_contDiffAt le_rfl (by simp))] with ⟨i, t⟩ hi
    have dp : HasDerivAt (φ i) (V i) t := by
      simpa only [one_smul] using! ((hasDerivAt_id' t).smul_const (V i)).const_add (z i)
    exact (hi.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt _ dp
  have mean : ∀ᶠ i in l, ∃ t ∈ Ioo 0 (s i),
      t⁻¹ • (d i (φ i t) - d i (z i)) = (f i (φ i (s i)) - f i (z i)) * 2 / s i ^ 2 := by
    filter_upwards [hp, h0, ev] with i pos zero deriv
    have sq (t : ℝ) : HasDerivAt (· ^ 2) (2*t) t := by simpa using hasDerivAt_pow 2 t
    obtain ⟨t, ht, eq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope _ (fun t => d i (φ i t)) pos
      (fun t ht => (deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht => deriv t (Ioo_subset_Icc_self ht))
      _ _ (fun t _ => (sq t).continuousAt.continuousWithinAt) (fun t _ => sq t)
    refine ⟨t, ht, ?_⟩
    have at0 := (deriv 0 ⟨le_rfl, pos.le⟩).unique zero
    have e0 : φ i 0 = z i := by simp [φ]
    rw [Function.comp_apply, Function.comp_apply, e0, zero_pow (by decide), sub_zero] at eq
    rw [e0] at at0
    rw [at0, sub_zero, smul_eq_mul, ← div_eq_inv_mul]
    apply (div_eq_div_iff ht.1.ne' (pow_ne_zero _ pos.ne')).mpr
    rarith [eq]
  obtain ⟨t, ht⟩ := mean.choice
  have lim : Tendsto t l (𝓝[≠] (0:ℝ)) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
      (ht.mono fun _ a => a.1.1.le) (ht.mono fun _ a => a.1.2.le),
      ht.mono fun _ a => a.1.1.ne'⟩
  have td : TendsCAt 1 (l : Filter ι) d (D w g) X :=
    (h.fderiv_right (by decide)).clm_apply (tendsCAt_const hv)
  exact (td.tendsto_slope hz hv lim).congr' (ht.mono fun _ a => a.2)

lemma log_ne_zero [GeoCore] {g : Lor M} (hn : g.Normal U)
    (hx : u ∈ U) (hy : v ∈ U) (hne : u ≠ v) : (g.log U u v).vec ≠ 0 := by
  intro eq
  have he : g.log U u v = ⟨u, 0⟩ := Tangent.ext rfl eq
  have k := hn.exp_log hx hy
  rw [he, hn.exp_zero hx] at k
  exact hne k

def ConeConv (l : Filter ι) (G : ι → Lor M) (g : Lor M) (U : Set E) : Prop :=
  ∀ u ∈ U, Tendsto (fun z => (G z.1).cone z.2) (l ×ˢ 𝓝 u) (𝓝 (g.cone u))

lemma ConeConv.lim {l : Filter ι} {g : Lor M} (hc : ConeConv l G g U)
    (hu : u ∈ U) (hp : Tendsto p l (𝓝 u)) :
    Tendsto (fun i => (G i).cone (p i)) l (𝓝 (g.cone u)) :=
  (hc _ hu).comp (tendsto_id.prodMk hp)

structure Experiment (l : Ultrafilter ι) (G h : ι → Lor M) (U : Set E)
    (e : ι → OpenPartialHomeomorph E E) (c d : ι → Cone 4)
    (x y : ι → E) (s : ι → ℝ) (g : Lor M) (X Y : E) : Prop
    extends TrialLimit l G h U e c d x y s, NormalLimit l G g U where
  cones : ConeConv l G g U
  left : X ∈ U
  right : Y ∈ U
  ne : X ≠ Y
  xlim : Tendsto x l (𝓝 X)
  ylim : Tendsto y l (𝓝 Y)

private lemma second_zero {r D₂ : ℝ} {f : ℝ → ℝ} (hr : 0 < r)
    (hf : ∀ t ∈ Ioo (0:ℝ) r, f t = (1-t) * f 0 + t * f 1)
    (hd : HasDerivAt (deriv f) D₂ r) : D₂ = 0 := by
  let k := (0-1) * f 0 + 1 * f 1
  have eq : deriv f =ᶠ[𝓝[<] r] fun _ => k := by
    filter_upwards [Ioo_mem_nhdsLT hr] with t ht
    have d := (((hasDerivAt_const t 1).sub (hasDerivAt_id' t)).mul_const (f 0)).add
      ((hasDerivAt_id' t).mul_const (f 1))
    have e : f =ᶠ[𝓝 t] fun s => (1-s) * f 0 + s * f 1 :=
      (isOpen_Ioo.eventually_mem ht).mono fun _ => hf _
    exact (d.congr_of_eventuallyEq e).deriv
  have eqr := tendsto_nhds_unique hd.continuousAt.continuousWithinAt
    (tendsto_const_nhds.congr' eq.symm)
  exact (uniqueDiffWithinAt_Iio r).eq_deriv _ hd.hasDerivWithinAt
    ((hasDerivWithinAt_const _ _ _).congr_of_eventuallyEq eq eqr)

namespace Experiment

variable {g : Lor M} {X Y : E} {t r : ℝ}
  (H : Experiment l G h U e c d x y s g X Y)

include H

local notation "P" => g.log U X Y
local notation "γ" => arc g U X Y
local notation "γs" => arcs G U x y

lemma lives (ht : t ∈ I) : g.Lives U P t := arc_lives H.normal H.left H.right ht

lemma arc_mem (ht : t ∈ I) : γ t ∈ U := (H.lives ht).pos_mem

section
variable [GeoCore]

lemma log_nonzero : (P).vec ≠ 0 := log_ne_zero H.normal H.left H.right H.ne

lemma arc_ne (ht : t ∈ I) (hr : r ∈ I) (hne : t ≠ r) : γ t ≠ γ r :=
  fun eq => hne (H.normal.injOn_pos H.log_nonzero (H.lives ht) (H.lives hr) eq)

variable [GeoConvergenceAPI]

lemma arc_flow_limit (ht : t ∈ I) :
    Tendsto (fun i => (G i).flow U ((G i).log U (x i) (y i)) t) l
      (𝓝 (g.flow U P t)) := by
  have lp := (H.log H.left H.right).tendsto.comp
    (tendsto_id.prodMk (H.xlim.prodMk_nhds H.ylim))
  have concl := (H.flow (H.lives ht)).2.tendsto.comp
    (tendsto_id.prodMk (lp.prodMk_nhds tendsto_const_nhds))
  exact concl

lemma arcs_lim (ht : t ∈ I) : Tendsto (γs t) l (𝓝 (γ t)) :=
  (Tangent.continuous_base.tendsto _).comp (H.arc_flow_limit ht)

end

variable [GeoAPI] [GeoConvergenceAPI] [NormalAPI] [PathCalc]

lemma world_zero : g.world U X Y = 0 :=
  tendsto_nhds_unique
    ((H.world H.left H.right).tendsto_apply (H.xlim.prodMk_nhds H.ylim)) H.vanishes

lemma causal_log : g.IsCausal P := by
  apply Cone.causal_of_tendsto (H.cones.lim H.left H.xlim)
    ((H.log_vec H.left H.right).tendsto_apply (H.xlim.prodMk_nhds H.ylim))
  filter_upwards [H.trials] with i T
  exact (T.normal.causal_iff T.causal.left_mem T.causal.right_mem).mp T.causal

lemma causal : g.Causal U X Y :=
  (H.normal.causal_iff H.left H.right).mpr H.causal_log

lemma arc_causal (ht : t ∈ I) (hr : r ∈ I) (htr : t < r) : g.Causal U (γ t) (γ r) :=
  H.reg₂.causal_pos H.causal_log (H.lives ht) (H.lives hr) htr.le

lemma step (ht : t ∈ I) (hr : r ∈ I) (htr : t < r)
    (hp : Tendsto p l (𝓝 (γ t))) (hq : Tendsto q l (𝓝 (γ r)))
    (ha : Tendsto (fun i => reading (G i) U (s i) (p i) (q i)) l (𝓝 a))
    (hn : a < 0) : Step l G U s p q a := by
  refine ⟨?_, ha, hn⟩
  have mt := H.arc_mem ht
  have mr := H.arc_mem hr
  have hc := (H.normal.causal_iff mt mr).mp (H.arc_causal ht hr htr)
  have ne := log_ne_zero H.normal mt mr (H.arc_ne ht hr htr.ne)
  have good := H.normal.good _ mt
  obtain ⟨u, hu⟩ := good.exists_time
  have lc := H.cones.lim mt hp
  have lv := (H.log_vec mt mr).tendsto_apply (hp.prodMk_nhds hq)
  have dot := lc.cone_g.bil (tendsto_const_nhds (x := u)) lv
  filter_upwards [H.trials, H.pos, hp.eventually (H.reg.isOpen.eventually_mem mt),
    hq.eventually (H.reg.isOpen.eventually_mem mr), ha.eventually (gt_mem_nhds hn),
    lc.eventually_time_const hu,
    dot.eventually (gt_mem_nhds (good.bil_time_causal hu hc ne))]
    with i T pos ip iq neg itu idot
  apply (T.normal.chron_iff ip iq).mpr
  apply ((T.normal.good _ ip).time_iff itu).mpr
  rw [reading, twice_world] at neg
  have z := (div_lt_iff₀ (pow_pos pos _)).mp neg
  rw [zero_mul] at z
  exact ⟨z, idot⟩

def arcsVel (G : ι → Lor M) (U : Set E) (x y : ι → E) (t : ℝ) (i : ι) : E :=
  ((G i).flow U ((G i).log U (x i) (y i)) t).vec

local notation "Vs" => arcsVel G U x y

variable {w : E} {W : ι → E}

lemma perpendicular (hr : r ∈ I)
    (hw : bil (g.mat (γ r)) (g.flow U P r).vec w = 0) :
    ∃ W, Tendsto W l (𝓝 w) ∧
      ∀ᶠ i in l, bil ((G i).mat (γs r i)) (Vs r i) (W i) = 0 := by
  have hl := H.lives hr
  have good := H.reg.good _ (H.arc_mem hr)
  obtain ⟨u, hu⟩ := good.exists_time
  have dot := good.bil_causal_time (hl.isCausal H.reg₂ H.causal_log) hu
    (hl.flow_vec_ne_zero H.reg₂ H.log_nonzero)
  have lc := H.cones.lim (H.arc_mem hr) (H.arcs_lim hr)
  have lv : Tendsto (Vs r) l (𝓝 (g.flow U P r).vec) :=
    (continuous_vec.tendsto _).comp (H.arc_flow_limit hr)
  let B z i := bil ((G i).mat (γs r i)) (Vs r i) z
  have lim z : Tendsto (B z) l (𝓝 (bil (g.mat (γ r)) (g.flow U P r).vec z)) :=
    lc.cone_g.bil lv tendsto_const_nhds
  refine ⟨(fun i => w - (B w i / B u i) • u), ?_, ?_⟩
  · have k := ((lim w).div (lim u) dot.ne).smul (tendsto_const_nhds (x := u))
    rw [hw, zero_div, zero_smul] at k
    simpa only [sub_zero] using! (tendsto_const_nhds (x := w)).sub k
  · filter_upwards [(lim u).eventually_ne dot.ne] with i ne
    rw [bil_sub_right, bil_smul_right, div_mul_cancel₀ _ ne]
    exact sub_self _

lemma transverse_read (ht : t ∈ I) (hr : r ∈ I)
    (hw : Tendsto W l (𝓝 w))
    (orth : ∀ᶠ i in l, bil ((G i).mat (γs r i)) (Vs r i) (W i) = 0)
    {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun i => reading (G i) U (s i) (γs t i)
      (γs r i + (ε * s i) • W i)) l
      (𝓝 (-((r-t)^2) + ε^2 * transverse g U (γ t) (γ r) w)) := by
  let wld i := Function.uncurry ((G i).world U)
  let z i := (γs t i, γs r i)
  let V₁ i : E × E := (0, W i)
  have zero : ∀ᶠ i in l, HasDerivAt (fun τ : ℝ => wld i (z i + τ • V₁ i)) 0 0 := by
    filter_upwards [H.trials, orth] with i T o
    have ti := arc_lives T.normal T.causal.left_mem T.causal.right_mem ht
    have ri := arc_lives T.normal T.causal.left_mem T.causal.right_mem hr
    have hd : HasDerivAt (fun τ : ℝ => γs r i + τ • W i) (W i) 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const (W i)).const_add (γs r i)
    have dw := deriv_world_right T.normal ti.pos_mem
      (by rw [zero_smul, add_zero]; exact ri.pos_mem) hd
    rw [zero_smul, add_zero] at dw
    rw [arcs, arc, log_pos_pos T.normal ri ti, Tangent.smul_vec, bil_smul_left] at dw
    dsimp only [arcs, arc, arcsVel] at o
    rw [o, mul_zero, neg_zero] at dw
    simpa only [wld, z, V₁, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero] using! dw
  have sm := H.small.const_mul ε
  rw [mul_zero] at sm
  have test := taylor ((H.world (H.arc_mem ht) (H.arc_mem hr)).of_le (by decide))
    ((H.arcs_lim ht).prodMk_nhds (H.arcs_lim hr))
    (tendsto_const_nhds.prodMk_nhds hw) sm (H.pos.mono fun _ => mul_pos he) zero
  have lim := (H.arcs_read ht hr).add (test.const_mul (ε^2))
  refine lim.congr fun i => ?_
  simp only [reading, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero,
    Function.uncurry, mul_pow]
  rw [mul_div_assoc', mul_div_mul_left _ _ (pow_ne_zero _ he.ne')]
  ring

lemma transverse_interp (hr : r ∈ Ioo (0:ℝ) 1)
    (hw : bil (g.mat (γ r)) (g.flow U P r).vec w = 0)
    (ht : t ∈ Ioo (0:ℝ) r) :
    transverse g U (γ t) (γ r) w =
      (1-t) * transverse g U (γ 0) (γ r) w + t * transverse g U (γ 1) (γ r) w := by
  have topt : t ∈ Ioo (0:ℝ) 1 := ⟨ht.1, ht.2.trans hr.2⟩
  have xt := Ioo_subset_Icc_self topt
  have xr := Ioo_subset_Icc_self hr
  let K u ε := -((r-u)^2) + ε^2 * transverse g U (γ u) (γ r) w
  have ev {u} (hu : r ≠ u) : ∀ᶠ ε in 𝓝[>] 0, K u ε < 0 := by
    have neg : K u 0 < 0 := by simpa [K] using sq_pos_of_ne_zero (sub_ne_zero.mpr hu)
    exact (show Continuous (K u) by unfold K; fun_prop).continuousWithinAt
      |>.eventually (gt_mem_nhds neg)
  obtain ⟨ε, h0, h1, hk, he⟩ := ((ev hr.1.ne').and ((ev hr.2.ne).and
    ((ev ht.2.ne').and self_mem_nhdsWithin))).exists
  obtain ⟨W, wlim, orth⟩ := H.perpendicular xr hw
  let z i := γs r i + (ε * s i) • W i
  have zlim : Tendsto z l (𝓝 (γ r)) := by
    simpa only [mul_zero, zero_smul, add_zero] using!
      (H.arcs_lim xr).add ((H.small.const_mul ε).smul wlim)
  have test {u} (hu : u ∈ I) := H.transverse_read hu xr wlim orth he
  have comm : Tendsto (fun i => reading (G i) U (s i) (z i) (γs 1 i)) l (𝓝 (K 1 ε)) := by
    refine (test i1).congr' ?_
    filter_upwards [H.trials, zlim.eventually (H.reg.isOpen.eventually_mem (H.arc_mem xr))]
      with i T iz
    have ia : γs 1 i ∈ U := arc_in T.normal T.causal.left_mem T.causal.right_mem i1
    rw [reading, reading, ← T.normal.world_comm ia iz]
  have eq := H.interpolate topt
    (H.step i0 xr hr.1 (H.arcs_lim i0) zlim (test i0) h0)
    (H.step xr i1 hr.2 zlim (H.arcs_lim i1) comm h1)
    (H.step xt xr ht.2 (H.arcs_lim xt) zlim (test xt) hk)
  unfold K at eq
  apply mul_left_cancel₀ (pow_pos (show 0 < ε from he) 2).ne'
  rarith [eq]

/-- The limiting null geodesic has zero transverse tidal curvature. -/
theorem tide [CurvatureAPI] [SecondAPI] (hr : r ∈ Ioo (0:ℝ) 1)
    (hw : bil (g.mat (γ r)) (g.flow U P r).vec w = 0) :
    Coord.riemannApply g.mat (γ r) (g.flow U P r).vec w (g.flow U P r).vec w = 0 := by
  have id := synge H.syngePatch (H.lives (Ioo_subset_Icc_self hr)) w
  exact (mul_eq_zero.mp
    (second_zero hr.1 (fun _ => H.transverse_interp hr hw) id)).resolve_left (by norm_num)

end Experiment

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Tip
