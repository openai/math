module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana.CorrectAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana.KernelAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana.BallOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana.BallCoord
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana.EffReal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana.Extension
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.AdjScale
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSignatureTopology
import Mathlib.Analysis.Matrix.PosDef

/-!
# Analytic correction

An ingredient for the analytic computable example (Zd4); see `CorrectAPI` for the
statement. We give a contraction producing exact solutions in Gaussian-weighted
holomorphic balls. We use the constant-principal-part formulation in cofactor
variables (as for nonanalytic correction), the analytic kernel, and the density
property of the linearized constraint at a base datum. Thus the finite-rank
correction idea throughout is closely related to the manuscript; here one
can further exploit smallness after dilation, and the explicit Gaussian kernel
preserves holomorphic data directly.

## Mechanism

The vacuum operator has the form

    phi u = L u + nl (jet u)

with L linear and nl pointwise. The kernel gives an inverse to L up to
a finite-rank error with moment functionals ℓ i and profiles b i. More
precisely Q applied to a source f yields the jet of a field whose image
under L is

    f - ∑ i, ℓ i f • b i.

This is for inputs Gaussian controlled on a tube and on the real slice with
derivatives. At a base v with linearized density, the b i also equal images
under the *full linearization*, approximately. We arrange fixed analytic
computable increments w i making

    L (w i) + lin (jet u) (jet (w i)) - b i

small; here lin is the derivative of nl, and u is an analytic computable
trial near v. For

    P f = Q f + ∑ i, ℓ i f • jet (w i)

the linearized image minus f is thus small: on Q f, use that the derivative
of nl is small if the data are sufficiently slowly varying (application:
dilation). Importantly, this bound on the derivative does not have to be
small relative to the size of w!

Look for a solution with jet

    jet u + P f.

Its residual is

    L u + f + defect f + nl (jet u + P f),

where

    defect f = ∑ i, ℓ i f • (L (w i) - b i).

Write the residual as f minus T f; we iterate T in a small ball, contracting
in the tube norm for sufficiently small differences. We also need estimates
in a real derivative norm insensitive
to possibly tiny tube width. For this it suffices to maintain invariance of
a small ball in the real norm, and the tube estimate can itself be used to
control the moments here. This avoids demanding precision to high derivative
order in the density argument. Both norms carry Gaussian weight of exponent 1.

## Order of choices

* Kernel bounds, then nonlinear estimates near almost constant data.
  Prescribe a small slope budget θ, then a threshold δ measuring allowed
  departure of the base jets from flat jets. See `Screen`.
* At a datum satisfying this threshold and density, tune the w i: first
  compact smooth by density, then approximate, with linearized error small
  **on the real slice** at exponent 2.
* This gives some cost A on the fixed increments. Choose the ball radii
  for iteration: b (real derivative control), then a (typically much
  smaller; tube control). See `Radii`.
* Now choose trial precision (also controlling linearized error despite A)
  and u. Shrink the tube: transfer real estimates on the residual and
  linearized errors to the tube using three-lines (`TBound.thin`), going
  from exponent 2 to 1. See `Workshop`. Tube *width* is thus locked in last.
* Picard: `Setup`, `TubePicard.fixedPoint`.

Computability only requires that actual choices u and w be computable
on the real slice. Then iterate: T is effective on the invariant set (kernel
and lower terms, also derivatives of trial data computable thanks to tube bounds).
Convergence has a geometric estimate. No computable threshold for the base,
algorithmic selection of approximants, or uniformity among data is required.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana.Correction

set_option autoImplicit false

noncomputable section

open Filter Set Metric
open scoped Topology ContDiff Matrix.Norms.Elementwise

section
open scoped VacuumCollapse.Extensions.Matrix EffTactic

open scoped FastInstances FastInstances.Normed FastC
open scoped FastInstances.Elementwise FastC.Elementwise
sb_fix_matrix

open Constraint Constraint.Change

abbrev Jets := V 3 → Jet

variable {k : ℕ} {Z : Jets} {δ θ D : ℝ} {u v : Pair}

section
open SmoothBranching.Extensions
/-! ## Nonlinear estimates -/

abbrev dn (x : Jet) := fderiv ℝ (lower 0) x

def nl (y : Jets) : Source := lower 0 ∘ y

def lin (y : Jets) : Jets →ₗ[ℝ] Source where
  toFun h x := dn (y x) (h x)
  map_add' a b := funext fun x => map_add (dn _) (a x) (b x)
  map_smul' c a := funext fun x => map_smul (dn _) c (a x)

abbrev Near (k : ℕ) (Z : Jets) (δ : ℝ) (y : Jets) : Prop :=
  CBall 0 k (y - Z) (3*δ)

/-- Nonlinear estimates on a fixed tube at a fixed near-flat jet. -/
structure Tubular (k : ℕ) (Z : Jets) (δ θ D : ℝ) (y : Jets) (r : ℝ) : Prop where
  linear : ∀ {h a}, TBall embJet 1 r h a → TBall embSrc 1 r (lin y h) (θ*a)
  remainder : ∀ {g h a b},
    TBall embJet 1 r g a → TBall embJet 1 r h b → b ≤ a → 2*a ≤ δ →
    Near k Z δ (y+g) → Near k Z δ (y+(g+h)) →
    TBall embSrc 1 r (nl (y+(g+h)) - nl (y+g) - lin y h) (D*(2*a)*b)

/-- Uniform estimates near a flat jet Z.

The slope budget θ may be prescribed as small as desired. -/
structure Screen (k : ℕ) (Z : Jets) (δ θ D : ℝ) : Prop where
  pos : 0 < δ
  slope : 0 < θ
  loss : 0 ≤ D
  det : ∀ {y}, Near k Z δ y → ∀ x, 0 < (y x).1.1.det
  positive : ∀ {y}, Near k Z δ y → ∀ x, (y x).1.1.IsSymm → (y x).1.1.PosDef
  op : ∀ {y}, Near k Z δ y → ∀ x, ‖dn (y x)‖ ≤ θ
  osc : ∀ {y y'}, Near k Z δ y → Near k Z δ y' →
    ∀ x, ‖dn (y x) - dn (y' x)‖ ≤ D * ‖y x - y' x‖
  difference : ∀ {y y' q a}, Near k Z δ y → Near k Z δ y' →
    CBall q k (y - y') a → CBall q k (nl y - nl y') (θ*a)
  nl_tBound : ∀ {y}, Near k Z δ y → TBound embJet 0 y → TBound embSrc 0 (nl y)
  tubular : ∀ {y}, Near k Z δ y → TBound embJet 0 y →
    ∀ᶠ r in 𝓝[>] (0 : ℝ), Tubular k Z δ θ D y r

def baseJet (x : Mat 3 3) : Jet := ((x,0),0)

lemma dn_baseJet (x) : dn (baseJet x) = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  let w : Jet := (((3:ℝ)⁻¹ • v.1.1, (2:ℝ)⁻¹ • v.1.2), (2:ℝ)⁻¹ • v.2)
  have hs := lower_fderiv_scale 0 (show (2:ℝ) ≠ 0 by norm_num) (baseJet x) w
  have he : jetScale 2 (baseJet x) = baseJet x := by
    simp only [jetScale, baseJet, smul_zero]
  rw [he, mul_zero] at hs
  have he' : v = (2:ℝ)^2 • w - jetScale 2 w := by
    refine Prod.ext (Prod.ext ?_ ?_) ?_ <;>
      simp only [jetScale, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, w] <;> module
  unfold dn
  rw [he', map_sub, map_smul, hs, sub_self]
  rfl

def domain : Set Jet := {x | 0 < x.1.1.det}

lemma open_domain : IsOpen domain :=
  isOpen_lt continuous_const continuous_fst.fst.matrix_det

def complexLower := lower_ext.choose

lemma agrees {x} (hx : x ∈ domain) :
    complexLower (embJet.coe x) = embSrc.coe (lower 0 x) :=
  (lower_ext.choose_spec x hx).1

lemma analytic {x} (hx : x ∈ domain) : AnalyticAt ℂ complexLower (embJet.coe x) :=
  (lower_ext.choose_spec x hx).2

lemma real_analytic : AnalyticOnNhd ℝ (lower 0) domain :=
  fun _ hx => Emb.analyticAt_of_ext _ _ (analytic hx)
    (eventually_of_mem (open_domain.mem_nhds hx) fun _ => agrees)

def dg := fderiv ℂ complexLower

lemma agrees_dn {x} (hx : x ∈ domain) (v) :
    dg (embJet.coe x) (embJet.coe v) = embSrc.coe (dn x v) :=
  Emb.fderiv_ext _ _ (analytic hx).differentiableAt (real_analytic _ hx).differentiableAt
    (eventually_of_mem (open_domain.mem_nhds hx) fun _ => agrees) v

lemma reim (v : JetC) : ∃ x y, v = embJet.coe x + Complex.I • embJet.coe y := by
  let im (m : MatC) := Matrix.of fun i j => (m i j).im
  refine ⟨embJet.re v, ((im v.1.1, im v.1.2), fun i => im (v.2 i)), ?_⟩
  have h (z : ℂ) : z = z.re + Complex.I * z.im := by rw [mul_comm, Complex.re_add_im]
  ext <;> exact h _

lemma dg_baseJet {x} (hx : baseJet x ∈ domain) :
    dg (embJet.coe (baseJet x)) = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨a,b,rfl⟩ := reim v
  rw [map_add, map_smul, agrees_dn hx, agrees_dn hx, dn_baseJet]
  simp only [zero_apply, map_zero, smul_zero, add_zero]

/-- A compact real zone and a slightly larger complex zone where the complex
derivative is controlled. -/
structure Buffer (K : Set Jet) (W : Set JetC) (ρ θ D : ℝ) : Prop where
  compact : IsCompact K
  sub : K ⊆ domain
  positive : ∀ x ∈ K, x.1.1.IsSymm → x.1.1.PosDef
  margin : 0 < ρ
  buffer : ∀ x ∈ K, closedBall (embJet.coe x) ρ ⊆ W
  holo : AnalyticOnNhd ℂ complexLower W
  small : ∀ x ∈ W, ‖dg x‖ ≤ θ
  slope : 0 < θ
  lip : ∀ x ∈ W, ∀ y ∈ W, ‖dg x - dg y‖ ≤ D * ‖x-y‖
  loss : 0 ≤ D

lemma buffer {S : Set (Mat 3 3)} (hs : IsCompact S)
    (hpos : ∀ x ∈ S, x.PosDef) (hθ : 0 < θ) :
    ∃ t > 0, ∃ W ρ D, Buffer (cthickening t (baseJet '' S)) W ρ θ D := by
  let G := {x | AnalyticAt ℂ complexLower x ∧ ‖dg x‖ < θ}
  have hopen : IsOpen G := by
    refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
    exact hx.1.eventually_analyticAt.and
      (hx.1.fderiv.continuousAt.norm.eventually (gt_mem_nhds hx.2))
  have hc := hs.image (show Continuous baseJet by unfold baseJet; fun_prop)
  let U := domain ∩ {x | x.1.1.IsSymm → x.1.1.PosDef} ∩ embJet.coe ⁻¹' G
  have hu : IsOpen U :=
    (open_domain.inter (isOpen_posDef.preimage continuous_fst.fst)).inter
      (hopen.preimage embJet.coe.continuous)
  have hsub : baseJet '' S ⊆ U := image_subset_iff.mpr fun x hx => by
    have hd : baseJet x ∈ domain := (hpos x hx).det_pos
    exact ⟨⟨hd, fun _ => hpos x hx⟩, analytic hd, by rwa [dg_baseJet hd, norm_zero]⟩
  obtain ⟨t, ht, hK⟩ := hc.exists_cthickening_subset_open hu hsub
  let K := cthickening t (baseJet '' S)
  have hk : IsCompact K := hc.cthickening
  have hk' := hk.image embJet.coe.continuous
  obtain ⟨ρ, hρ, hW⟩ := hk'.exists_cthickening_subset_open hopen
    (image_subset_iff.mpr fun _ hx => (hK hx).2)
  let W := cthickening ρ (embJet.coe '' K)
  have hl : LocallyLipschitzOn W dg := by
    intro x hx
    obtain ⟨D, s, h, hl⟩ := (hW hx).1.fderiv.hasStrictFDerivAt.exists_lipschitzOnWith
    exact ⟨D, s, mem_nhdsWithin_of_mem_nhds h, hl⟩
  obtain ⟨D, hD⟩ := hl.exists_lipschitzOnWith_of_compact hk'.cthickening
  refine ⟨t, ht, W, ρ, D, hk, fun _ hx => (hK hx).1.1, fun _ hx => (hK hx).1.2,
    hρ, ?_, fun _ hx => (hW hx).1, fun _ hx => (hW hx).2.le, hθ,
    fun _ hx _ hy => hD.norm_sub_le hx hy, D.coe_nonneg⟩
  intro x hx y hy
  exact mem_cthickening_of_dist_le _ _ _ _ ⟨_, hx, rfl⟩ hy

namespace Buffer

variable {K : Set Jet} {W : Set JetC} {ρ : ℝ} (h : Buffer K W ρ θ D)

include h

lemma mem {x} (hx : x ∈ K) : embJet.coe x ∈ W :=
  h.buffer x hx (mem_closedBall_self h.margin.le)

lemma op {x} (hx : x ∈ K) : ‖dn x‖ ≤ θ := by
  refine ContinuousLinearMap.opNorm_le_bound _ h.slope.le fun v => ?_
  rw [← embSrc.norm_coe, ← agrees_dn (h.sub hx)]
  convert ContinuousLinearMap.le_of_opNorm_le _ (h.small _ (h.mem hx)) _ using 1
  rw [Emb.norm_coe]

lemma osc {x y} (hx : x ∈ K) (hy : y ∈ K) :
    ‖dn x - dn y‖ ≤ D * ‖x-y‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg h.loss (norm_nonneg _))
  intro v
  have hv := ContinuousLinearMap.le_of_opNorm_le _ (h.lip _ (h.mem hx) _ (h.mem hy))
    (embJet.coe v)
  rwa [sub_apply, agrees_dn (h.sub hx), agrees_dn (h.sub hy),
    ← map_sub, ← map_sub, Emb.norm_coe, Emb.norm_coe, Emb.norm_coe] at hv

variable {y : Jets} {r : ℝ} {Y : Vc → JetC}

lemma rem_bound (x p q : JetC) {a : ℝ} (hp : ‖p‖ ≤ a) (hq : ‖p + q‖ ≤ a)
    (hs : closedBall x a ⊆ W) :
    ‖complexLower (x+(p+q)) - complexLower (x+p) - dg x q‖ ≤ D*a*‖q‖ := by
  have hx : x ∈ W := hs (mem_closedBall_self ((norm_nonneg _).trans hp))
  have h₁ : x+p ∈ closedBall x a := by rwa [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
  have h₂ : x+(p+q) ∈ closedBall x a := by
    rwa [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
  have hb : ∀ z ∈ closedBall x a, ‖fderiv ℂ complexLower z - dg x‖ ≤ D*a := fun z hz =>
    (h.lip _ (hs hz) _ hx).trans (mul_le_mul_of_nonneg_left (by rwa [← dist_eq_norm]) h.loss)
  have hb' := (convex_closedBall x a).norm_image_sub_le_of_norm_fderiv_le'
    (fun _ hz => (h.holo _ (hs hz)).differentiableAt) hb h₁ h₂
  rwa [show x+(p+q)-(x+p) = q by abel] at hb'

lemma tubular_of_ext (hδ : 0 < δ)
    (hk : ∀ {y}, Near k Z δ y → ∀ x, y x ∈ K)
    (hy : Near k Z δ y) (he : ExtendsTube embJet r y Y)
    (hs : ∀ z ∈ tube r, closedBall (Y z) δ ⊆ W) : Tubular k Z δ θ D y r := by
  have hm : MapsTo Y (tube r) W := fun _ hz => hs _ hz (mem_closedBall_self hδ.le)
  have hd : DifferentiableOn ℂ (dg ∘ Y) (tube r) :=
    h.holo.fderiv.differentiableOn.comp he.diff hm
  have hlin {x} := agrees_dn (h.sub (hk hy x))
  constructor
  · intro p a hp
    obtain ⟨P, hP, hb⟩ := hp.ext
    refine ⟨hp.pos, fun z => dg (Y z) (P z), ⟨?_, hd.clm_apply hP.diff⟩, ?_⟩
    · intro x
      rw [he.eq, hP.eq, hlin]
      rfl
    · intro z hz
      refine (mul_le_mul_of_nonneg_left
        (ContinuousLinearMap.le_of_opNorm_le _ (h.small _ (hm hz)) _) (wt_nonneg _ _)).trans ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hb _ hz) h.slope.le
  · intro p q a b hp hq hba ha h₁ h₂
    obtain ⟨P, hP, hbP⟩ := hp.ext
    obtain ⟨Q, hQ, hbQ⟩ := hq.ext
    have bp : ∀ z ∈ tube r, ‖P z‖ ≤ a := fun z hz =>
      (le_mul_of_one_le_left (norm_nonneg _) (one_le_wt zero_le_one _)).trans (hbP _ hz)
    have bp' : ∀ z ∈ tube r, ‖P z‖ ≤ 2*a :=
      fun z hz => (bp _ hz).trans (by linarith only [hp.nonneg])
    have bq : ∀ z ∈ tube r, ‖P z + Q z‖ ≤ 2*a := by
      intro z hz
      rw [two_mul]
      refine (norm_add_le ..).trans (add_le_add (bp _ hz) (le_trans ?_ hba))
      exact (le_mul_of_one_le_left (norm_nonneg _) (one_le_wt zero_le_one _)).trans (hbQ _ hz)
    refine ⟨hp.pos, fun z => complexLower (Y z+(P z+Q z)) - complexLower (Y z+P z) -
      dg (Y z) (Q z), ⟨?_, ?_⟩, ?_⟩
    · intro x
      rw [he.eq, hP.eq, hQ.eq, hlin, ← map_add, ← map_add, ← map_add,
        ← Pi.add_apply, ← Pi.add_apply, ← Pi.add_apply,
        agrees (h.sub (hk h₂ x)), agrees (h.sub (hk h₁ x)), ← map_sub, ← map_sub]
      rfl
    · have hm' (z) (hz : z ∈ tube r) (v) (hv : ‖v‖ ≤ 2*a) : Y z + v ∈ W := by
        apply hs z hz
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
        exact hv.trans ha
      exact ((h.holo.differentiableOn.comp (he.diff.add (hP.diff.add hQ.diff))
        (fun z hz => hm' z hz _ (bq _ hz))).sub
        (h.holo.differentiableOn.comp (he.diff.add hP.diff)
          (fun z hz => hm' z hz _ (bp' _ hz)))).sub (hd.clm_apply hQ.diff)
    · intro z hz
      refine (mul_le_mul_of_nonneg_left
        (h.rem_bound _ _ _ (bp' _ hz) (bq _ hz)
          ((closedBall_subset_closedBall ha).trans (hs _ hz))) (wt_nonneg _ _)).trans ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hbQ _ hz)
        (mul_nonneg h.loss (mul_nonneg (by norm_num) hp.nonneg))

lemma tubular (hδ : 0 < δ) (hm : δ ≤ ρ/2)
    (hk : ∀ {y}, Near k Z δ y → ∀ x, y x ∈ K)
    (hy : Near k Z δ y) (ht : TBound embJet 0 y) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), Tubular k Z δ θ D y r := by
  filter_upwards [ht.ext_close (half_pos h.margin)] with r hr
  obtain ⟨Y, he, hb⟩ := hr
  refine h.tubular_of_ext hδ hk hy he fun z hz _ hx => h.buffer _ (hk hy (real z)) ?_
  exact (dist_triangle ..).trans
    ((add_le_add (le_trans hx hm) (hb z hz).le).trans_eq (add_halves _))

end Buffer

lemma tiny (c : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ), c*x ≤ a :=
  have ht : Tendsto (fun x => c*x) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero] using
      (show Tendsto (fun x => x) (𝓝 (0:ℝ)) (𝓝 0) from tendsto_id).const_mul c
  (tendsto_nhdsWithin_of_tendsto_nhds ht).eventually (ge_mem_nhds ha)

lemma screens {S : Set (Mat 3 3)} (hs : IsCompact S)
    (hpos : ∀ x ∈ S, x.PosDef) (k : ℕ) (M : ℝ) (hθ : 0 < θ) :
    ∃ δ > 0, ∃ D, ∀ H, (∀ x, H x ∈ S) → CBall 0 k H M →
      Screen k (baseJet ∘ H) δ θ D := by
  obtain ⟨t, ht, W, ρ, D, h⟩ := buffer hs hpos hθ
  obtain ⟨C, -, hrem⟩ :=
    comp_rem_estimate h.compact open_domain h.sub
      (real_analytic.contDiffOn open_domain.uniqueDiffOn) k (t+M)
  obtain ⟨δ, ⟨hδ, hm⟩, hb, hc⟩ :=
    ((eventually_mem_set.mpr (Ioc_mem_nhdsGT (half_pos h.margin))).and
      ((tiny 3 ht).and (tiny (C*3) hθ))).exists
  refine ⟨δ, hδ, D, fun H hS hH => ?_⟩
  let Z := baseJet ∘ H
  let K := cthickening t (baseJet '' S)
  have hz : CBall 0 k Z M :=
    (hH.prod (CBall.zero.mono hH.nonneg)).prod (CBall.zero.mono hH.nonneg)
  have hk {y} (hy : Near k Z δ y) (x) : y x ∈ K := by
    refine mem_cthickening_of_dist_le _ _ _ _ ⟨_, hS x, rfl⟩ ?_
    rw [dist_eq_norm]
    exact (hy.value₀ x).trans hb
  have hn {y} (hy : Near k Z δ y) : CBall 0 k y (t+M) := by
    simpa only [sub_add_cancel] using (hy.mono hb).add hz
  refine ⟨hδ, hθ, h.loss, fun hy x => h.sub (hk hy x), fun hy x => h.positive _ (hk hy x),
    fun hy x => h.op (hk hy x), fun hy hy' x => h.osc (hk hy x) (hk hy' x), ?_, ?_,
    h.tubular hδ hm hk⟩
  · intro y y' q a hy hy' ha
    have hz' : Near k Z δ Z := by
      unfold Near
      rw [sub_self]
      exact CBall.zero.mono (by positivity)
    have he (x) : fderiv ℝ (lower 0) (Z x) = 0 := dn_baseJet _
    have hf := hrem (hk hy) (hk hy') (hk hz') (hn hy) (hn hy') (hn hz') hy hy' ha
    simp only [he, zero_apply, sub_zero, zero_add] at hf
    rw [mul_assoc] at hc
    exact hf.mono (mul_le_mul_of_nonneg_right hc ha.nonneg)
  · intro y hy ht
    exact ht.comp h.compact (hk hy) fun _ hx => ⟨agrees (h.sub hx), analytic (h.sub hx)⟩

/-! ## Linear calculus -/

lemma pd_plus {f g : V 3 → Mat 3 3} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i) :
    pd i (f+g) = pd i f + pd i g :=
  funext fun x => pd_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)

lemma jet_add (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    jet (u+v) = jet u + jet v := by
  have h : ∀ i, pd i (fst u + fst v) = pd i (fst u) + pd i (fst v) := pd_plus hu.fst hv.fst
  funext x
  simp only [jet, Pi.add_apply, fst_add, h]
  rfl

lemma L_add (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    L (u+v) = L u + L v := by
  have h : ∀ i, pd i (snd u + snd v) = pd i (snd u) + pd i (snd v) := pd_plus hu.snd hv.snd
  have h' : ∀ i, pd i (fst u + fst v) = pd i (fst u) + pd i (fst v) := pd_plus hu.fst hv.fst
  have h'' (j i) : pd i (pd j (fst u) + pd j (fst v)) =
      pd i (pd j (fst u)) + pd i (pd j (fst v)) :=
    pd_plus (hu.fst.pd _ (by simp)) (hv.fst.pd _ (by simp)) _
  funext x
  simp only [L, fst_add, snd_add, h, h', h'', Pi.add_apply, Matrix.add_apply,
    Finset.sum_add_distrib]
  rfl

lemma jet_smul (c : ℝ) (u : Pair) : jet (c • u) = c • jet u := by
  funext x
  simp only [jet, Pi.smul_apply, fst_smul, pd_const_smul]
  rfl

lemma L_smul (c : ℝ) (u : Pair) : L (c • u) = c • L u := by
  have h (i) : pd i (c • fst u) = c • pd i (fst u) := funext fun _ => pd_const_smul _
  funext x
  simp only [L, Pi.smul_apply, fst_smul, snd_smul, h, pd_const_smul, Matrix.smul_apply,
    ← Finset.smul_sum]
  rfl

def pair (y : Jets) : Pair := fun x => (y x).1

/-- Relation bundling jet consistency, symmetry, and action of L. -/
structure Output (y : Jets) (s : Source) : Prop where
  smooth : ContDiff ℝ ∞ (pair y)
  symm : IsSymm (pair y)
  is_jet : jet (pair y) = y
  principal : L (pair y) = s

namespace Output

variable {y z : Jets} {s t : Source}

lemma add (h : Output y s) (g : Output z t) : Output (y+z) (s+t) :=
  ⟨h.smooth.add g.smooth, h.symm.add g.symm,
    (jet_add h.smooth g.smooth).trans (congrArg₂ _ h.is_jet g.is_jet),
    (L_add h.smooth g.smooth).trans (congrArg₂ _ h.principal g.principal)⟩

lemma smul (h : Output y s) (c : ℝ) : Output (c • y) (c • s) :=
  ⟨h.smooth.const_smul c, h.symm.smul c,
    (jet_smul c _).trans (congrArg _ h.is_jet), (L_smul c _).trans (congrArg _ h.principal)⟩

lemma zero : Output 0 0 :=
  ⟨contDiff_const, IsSymm.zero,
    by change jet 0 = _; simpa only [zero_smul] using jet_smul 0 0,
    by change L 0 = _; simpa only [zero_smul] using L_smul 0 0⟩

lemma sum (a : Finset Slot) {f : Slot → Jets} {g : Slot → Source}
    (h : ∀ i, Output (f i) (g i)) : Output (∑ i ∈ a, f i) (∑ i ∈ a, g i) := by
  induction a using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero
  | @insert i a hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi]; exact (h i).add ih

end Output

variable {q a b : ℝ}

lemma jet_C (hu : CBall q (k+2) u a) : CBall q k (jet u) a :=
  (hu.shrink (by omega)).prod (CBall.pi fun i => (hu.fst.pd i).shrink (by omega))

lemma sum3 {f : Fin 3 → V 3 → ℝ} (h : ∀ i, CBall q k (f i) a) :
    CBall q k (fun x => ∑ i, f i x) (3*a) := by
  simpa [← Finset.sum_apply] using CBall.sum Finset.univ (fun i _ => h i)

lemma L_C (hu : CBall q (k+2) u a) : CBall q k (L u) (9*a) := by
  refine CBall.prod ?_ (CBall.pi fun i => ?_)
  · rw [show 9*a = 3*(3*a) by ring]
    exact sum3 fun i => sum3 fun j => ((hu.fst.pd j).pd i).entry i j
  · exact (sum3 fun j => (((hu.snd.pd j).entry i j).shrink (by omega))).mono
      (by linarith only [hu.nonneg])

lemma linear_sub_C (hu : CBall q (k+2) (u-v) a) (hv : ContDiff ℝ ∞ v) :
    CBall q k (jet u - jet v) a ∧ CBall q k (L u - L v) (9*a) := by
  have hJ := jet_add hu.smooth hv
  have hL := L_add hu.smooth hv
  rw [sub_add_cancel] at hJ hL
  rw [hJ, hL, add_sub_cancel_right, add_sub_cancel_right]
  exact ⟨jet_C hu, L_C hu⟩

lemma jet_T (hu : TBound embPair 0 u) : TBound embJet 0 (jet u) :=
  hu.prod (TBound.pi fun i => hu.fst.pd i)

lemma sum3_T {f : Fin 3 → V 3 → ℝ} (h : ∀ i, TBound embR 0 (f i)) :
    TBound embR 0 (fun x => ∑ i, f i x) := by
  simpa only [← Finset.sum_apply] using TBound.sum Finset.univ (fun i _ => h i)

lemma L_T (hu : TBound embPair 0 u) : TBound embSrc 0 (L u) :=
  (sum3_T fun i => sum3_T fun j => ((hu.fst.pd j).pd i).entry i j).prod
    (TBound.pi fun i => sum3_T fun j => (hu.snd.pd j).entry i j)

/-! ## Workshop -/

def phi (u : Pair) := L u + nl (jet u)

/-- An analytic-computable approximation or increment. -/
structure Usable (w : Pair) : Prop where
  tube : TBound embPair 0 w
  symm : IsSymm w
  eff : Eff w

lemma Usable.output (h : Usable u) : Output (jet u) (L u) :=
  ⟨h.tube.smooth, h.symm, rfl, rfl⟩

def linerr (K : Kernel) (i : Slot) (u w : Pair) : Source :=
  (L w - K.b i) + lin (jet u) (jet w)

/-- Ingredients for solving the constraints by a small correction near `u`:
analytic-computable trial approximation `u` and increments `w i` satisfying
the obstruction conditions to accuracy θ. The `Workshop` lemma below is
careful about the order of choices. -/
structure Workshop (K : Kernel) (k : ℕ) (Z : Jets) (δ θ D A : ℝ)
    (u : Pair) (w : Slot → Pair) (a r : ℝ) : Prop where
  screen : Screen k Z δ θ D
  width : r ≤ 1
  trial : Usable u
  close : CBall 0 k (jet u - Z) (2*δ)
  tubular : Tubular k Z δ θ D (jet u) r
  residual : TCBall embSrc 1 r k (a/2) (a/2) (phi u)
  inc : ∀ i, Usable (w i)
  incJ : ∀ i, TCBall embJet 1 r k A A (jet (w i))
  incL : ∀ i, CBall 1 k (L (w i) - K.b i) A
  err : ∀ i, TBall embSrc 1 r (linerr K i u (w i)) θ

variable {K : Kernel} {i : Slot} {A : ℝ}

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]

lemma thin {e : Emb E F} {f} (h : TBound e 0 f) (hf : ∀ x, wt 2 x * ‖f x‖ ≤ a)
    (hab : a < b) : ∀ᶠ r in 𝓝[>] (0 : ℝ), TBall e 1 r f b := by
  obtain ⟨r, hr⟩ := h.thin hf zero_le_one (by norm_num) hab
  filter_upwards [Ioc_mem_nhdsGT hr.pos] with t ht
  exact hr.shrink ht.1 ht.2

omit [NormedSpace ℝ E] in
lemma plus {x : V 3} {y z : E} (h : wt 2 x * ‖y‖ ≤ a) (g : wt 2 x * ‖z‖ ≤ b) :
    wt 2 x * ‖y+z‖ ≤ a+b := by
  refine (mul_le_mul_of_nonneg_left (norm_add_le ..) (wt_nonneg _ _)).trans ?_
  rw [mul_add]
  exact add_le_add h g

omit [NormedSpace ℂ F] in
lemma op_le {x : V 3} {f : E →L[ℝ] F} {y} (h : ‖f‖ ≤ a) (g : wt 2 x * ‖y‖ ≤ b) :
    wt 2 x * ‖f y‖ ≤ a*b := by
  refine (mul_le_mul_of_nonneg_left (f.le_of_opNorm_le h y) (wt_nonneg _ _)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left g ((norm_nonneg _).trans h)

end

structure Tuned (K : Kernel) (k : ℕ) (θ : ℝ) (i : Slot) (v w : Pair) (A : ℝ) : Prop where
  adm : Usable w
  jet_C : CBall 2 k (jet w) A
  jet_thin : ∀ᶠ r in 𝓝[>] (0 : ℝ), TBall embJet 1 r (jet w) A
  principal : CBall 1 k (L w - K.b i) A
  error : ∀ x, wt 2 x * ‖linerr K i v w x‖ ≤ θ/4

variable {w : Pair}

lemma Tuned.mono (h : Tuned K k θ i v w a) (hab : a ≤ b) : Tuned K k θ i v w b :=
  ⟨h.adm, h.jet_C.mono hab, h.jet_thin.mono (fun _ hr => hr.mono hab),
    h.principal.mono hab, h.error⟩

lemma exists_tuned (K : Kernel) (i : Slot) (s : Screen k Z δ θ D)
    (hv : Near k Z δ (jet v)) (hd : LinDense v) (hc : CompactApprox) :
    ∃ w A, Tuned K k θ i v w A := by
  have hp := s.slope
  obtain ⟨b, hb⟩ := (K.b_tBall i).toTBound.cBall (show (3:ℝ) < 4 by norm_num) k
  obtain ⟨p, hs, hcp, he, herr⟩ :=
    hd _ (hb.shrink k.zero_le) (θ/8) (by positivity)
  obtain ⟨a, ha⟩ := CBall.of_compactSupport hs hcp 2 (k+2)
  obtain ⟨η, hη, hsmall⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and
    (tiny (9+θ) (show 0 < θ/8 by positivity))).exists
  obtain ⟨w, hw, hdiff, ht, hf⟩ := hc k p hs hcp he η hη
  have hbnd := hdiff.add ha
  rw [sub_add_cancel] at hbnd
  let A := max (η+a+1) (9*(η+a)+b)
  have hA : η+a < A := (lt_add_one _).trans_le (le_max_left ..)
  have hj := jet_C hbnd
  refine ⟨w, A, ⟨ht, hw, hf⟩, hj.mono hA.le, thin (jet_T ht) hj.value hA,
    (((L_C hbnd).lower (by norm_num)).sub (hb.lower (by norm_num))).mono (le_max_right ..),
    fun x => ?_⟩
  have hid : linerr K i v w =
      (L p + DN 0 v p - K.b i) +
      ((L w - L p) + lin (jet v) (jet w - jet p)) := by
    unfold linerr
    rw [map_sub, show DN 0 v p = lin (jet v) (jet p) from rfl]
    abel
  obtain ⟨hJ, hL⟩ := linear_sub_C hdiff hs
  rw [hid, Pi.add_apply, Pi.add_apply]
  exact (plus (herr x) (plus (hL.value x) (op_le (s.op hv x) (hJ.value x)))).trans
    (by linarith only [hsmall])

lemma Tuned.error_trial (h : Tuned K k θ i v w A) (s : Screen k Z δ θ D)
    (hv : Near k Z δ (jet v)) (hu : Near k Z δ (jet u))
    {η} (hJ : CBall 0 k (jet u - jet v) η) (hsmall : D*A*η ≤ θ/4)
    (ht : TBound embJet 0 (jet u)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), TBall embSrc 1 r (linerr K i u w) θ := by
  -- Both jets are tube-bounded, so the linearization is too
  -- (we even have the weighted bounds).
  obtain ⟨r, hr, hthin⟩ := ((s.tubular hu ht).and h.jet_thin).exists
  have hb : TBound embSrc 0 (linerr K i u w) :=
    ((L_T h.adm.tube).sub ((K.b_tBall i).toTBound.lower (by norm_num))).add
      ((hr.linear hthin).toTBound.lower zero_le_one)
  refine thin hb (fun x => ?_) (half_lt_self s.slope)
  have he : linerr K i u w x = linerr K i v w x +
      (dn (jet u x) - dn (jet v x)) (jet w x) := by
    rw [sub_apply]
    exact (show ∀ a b c : ℝ × V 3, a + b = a + c + (b-c) by intros; abel)
      _ (dn (jet u x) (jet w x)) (dn (jet v x) (jet w x))
  have hosc := (s.osc hu hv x).trans (mul_le_mul_of_nonneg_left (hJ.value₀ x) s.loss)
  rw [he]
  exact (plus (h.error x) (op_le hosc (h.jet_C.value x))).trans (by linarith only [hsmall])

lemma workshop (K : Kernel) (s : Screen k Z δ θ D)
    (hs : ContDiff ℝ ∞ v) (hv : CBall 0 k (jet v - Z) δ) (hv0 : phi v = 0)
    (hd : LinDense v) (hc : CompactApprox) (ht : Trial k v) :
    ∃ A > 0, ∃ w, ∀ a > 0, ∀ ε > 0, ∃ u r, Workshop K k Z δ θ D A u w a r ∧
      CBall 1 k (u-v) ε := by
  have hv' : Near k Z δ (jet v) := hv.mono (by linarith only [s.pos])
  choose w B hwB using fun i => exists_tuned K i s hv' hd hc
  let A := max 1 (Finset.univ.sup' Finset.univ_nonempty B)
  have hw (i) : Tuned K k θ i v (w i) A :=
    (hwB i).mono ((Finset.le_sup' B (Finset.mem_univ i)).trans (le_max_right ..))
  refine ⟨A, by positivity, w, fun a ha ε hε => ?_⟩
  obtain ⟨η, ⟨hη, hδ⟩, heps, hsmall, herr⟩ :=
    ((eventually_mem_set.mpr (Ioc_mem_nhdsGT s.pos)).and
      ((show ∀ᶠ x in 𝓝[>] (0 : ℝ), x ≤ ε from mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hε)).and
        ((tiny (9+θ) (div_pos ha (show (0:ℝ) < 4 by norm_num))).and
          (tiny (D*A) (div_pos s.slope (show (0:ℝ) < 4 by norm_num)))))).exists
  obtain ⟨u, hu, hdif, ht, hf⟩ := ht η hη
  obtain ⟨hJ, hL⟩ := linear_sub_C hdif hs
  have hJ0 := hJ.lower (show (0:ℝ) ≤ 2 by norm_num)
  have hclose : CBall 0 k (jet u - Z) (2*δ) := by
    simpa only [sub_add_sub_cancel, two_mul] using (hJ0.mono hδ).add hv
  have hn : Near k Z δ (jet u) := hclose.mono (by linarith only [s.pos])
  have hjet := jet_T ht
  have hb : CBall 2 k (phi u) (a/4) := by
    have h := hL.add (s.difference hn hv' hJ)
    rw [sub_add_sub_comm, ← add_mul] at h
    change CBall _ _ (phi u - phi v) _ at h
    rw [hv0, sub_zero] at h
    exact h.mono hsmall
  have htφ : TBound embSrc 0 (phi u) := (L_T ht).add (s.nl_tBound hn hjet)
  have haa : a/4 < a/2 := by linarith only [ha]
  have hwk : ∀ᶠ r in 𝓝[>] (0 : ℝ), Workshop K k Z δ θ D A u w a r := by
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one, s.tubular hn hjet, thin htφ hb.value haa,
        eventually_all.mpr (fun i => (hw i).jet_thin),
        eventually_all.mpr (fun i => (hw i).error_trial s hv' hn hJ0 herr hjet)]
      with r hr htub hres hinc herr
    exact ⟨s, hr.2, ⟨ht, hu, hf⟩, hclose, htub, ⟨hres, (hb.lower (by norm_num)).mono haa.le⟩,
      fun i => (hw i).adm, fun i => ⟨hinc i, (hw i).jet_C.lower (by norm_num)⟩,
      fun i => (hw i).principal, herr⟩
  obtain ⟨r, hr⟩ := hwk.exists
  exact ⟨u, r, hr, ((hdif.lower (by norm_num)).shrink (by omega)).mono heps⟩

end

variable {a b r : ℝ}

/-! ## Effective differentiation

Augment a pair with two parameters: a tube width and a bound on that tube.
Then differentiation (including updating both parameters) is effective:
use finite differences with explicit error by Cauchy. Iterate. -/

lemma pd_approx (hu : TBall embPair 0 r u a) (x i) {t : ℝ} (ht : 0 < t) :
    dist (pd i u x) (t⁻¹ • (u (x + t • Pi.single i 1) - u x)) ≤
      ((4/r)^2*a)*t := by
  let M := (4/r)^2*a
  have hb (y) : ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ M := by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    convert hu.cauchy₀ (1+1) y using 1
    norm_num [M]
  have hd := hu.smooth
  have hd' : ContDiff ℝ ∞ (fderiv ℝ u) := hd.fderiv_right (by simp)
  have hosc (y) (hy : y ∈ closedBall x t) : ‖fderiv ℝ u y - fderiv ℝ u x‖ ≤ M*t :=
    (convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hd'.differentiable (by simp) z) (fun z _ => hb z) trivial trivial).trans
        (mul_le_mul_of_nonneg_left (by rwa [← dist_eq_norm]) (mul_nonneg (sq_nonneg _) hu.nonneg))
  have he : ‖(x + t • Pi.single i 1)-x‖ = t := by
    rw [add_sub_cancel_left, norm_smul, Pi.norm_single, norm_one, mul_one,
      Real.norm_of_nonneg ht.le]
  have hm := (convex_closedBall x t).norm_image_sub_le_of_norm_fderiv_le'
    (fun y _ => hd.differentiable (by simp) y) hosc (mem_closedBall_self ht.le)
    (ys := by rw [mem_closedBall, dist_eq_norm]; exact he.le)
  rw [he, add_sub_cancel_left, map_smul] at hm
  rw [dist_comm, dist_eq_norm, ← mul_le_mul_iff_left₀ ht, mul_comm _ t]
  nth_rw 1 [← Real.norm_of_nonneg ht.le]
  rw [← norm_smul, smul_sub, smul_inv_smul₀ ht.ne']
  exact hm

abbrev Augmented := {x : Pair × ℝ × ℝ // TBall embPair 0 x.2.1 x.1 x.2.2}

lemma small (c ε : ℝ) (hε : 0 < ε) : ∃ n : ℕ, c * (1/2)^n < ε := by
  have ht : Tendsto (fun n : ℕ => c * (1/2)^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (1:ℝ)/2 by norm_num)
        (by norm_num)).const_mul c
  exact (ht.eventually_lt_const hε).exists

lemma pd_eff (i) : Eff (fun p : Augmented => pd i p.val.1) := by
  apply Eff.curry
  let e : V 3 := Pi.single i 1
  have he : Eff e := by unfold e; effective
  refine Eff.approx
    (fun p (n : ℕ) => ((1/2:ℝ)^n)⁻¹ •
      (p.1.val.1 (p.2 + ((1/2:ℝ)^n) • e) - p.1.val.1 p.2))
    (fun p n => ((4/p.1.val.2.1)^2 * p.1.val.2.2)*(1/2)^n) ?_ ?_
    (fun p _ => pd_approx p.1.property _ _ (by positivity)) (fun _ => small _)
  · effective <;> intro <;> positivity
  · effective
    · exact fun x => x.1.1.property.pos.ne'
    · intro; positivity

def step (i : Fin 3) (p : Augmented) : Augmented :=
  ⟨(pd i p.val.1, p.val.2.1/2, 2*p.val.2.2/(p.val.2.1/2)), p.property.pd i⟩

lemma step_eff : Eff step := by
  apply Eff.pointwise
  intro i
  unfold step
  have := pd_eff i
  effective
  · intro; positivity
  · exact fun x => (half_pos x.property.pos).ne'

lemma eff_pds (hv : TBound embPair 0 v) (he : Eff v) : Eff (fun l => pds l v) := by
  obtain ⟨r, a, hr⟩ := hv
  obtain ⟨t, ht, ht'⟩ := exists_rat_btwn hr.pos
  obtain ⟨n, hn⟩ := exists_nat_gt a
  let base : Augmented := ⟨(v, t, n), (hr.shrink ht ht'.le).mono hn.le⟩
  have hb : Eff base := by unfold base; effective
  have heq : (fun l => pds l v) = fun l => (l.foldr step base).val.1 := by
    funext l
    induction l with
    | nil => rfl
    | cons i l ih => rw [pds_cons, ih]; rfl
  have := step_eff
  rw [heq]
  effective

lemma fst_pd (hv : TBound embPair 0 v) (i) :
    pd i (fst v) = fun x => (pd i v x).1 :=
  funext fun x => pd_fst (hv.smooth.differentiable (by simp) x)

lemma Usable.eff_J (h : Usable v) : Eff (jet v) := by
  have h0 := h.eff
  have h1 := eff_pds h.tube h0
  unfold jet
  simp only [fst_pd h.tube]
  change Eff (fun x => (v x, fun i => (pds [i] v x).1))
  effective

lemma Usable.eff_L (h : Usable v) : Eff (L v) := by
  have h1 := eff_pds h.tube h.eff
  have hs (i) : pd i (snd v) = fun x => (pds [i] v x).2 :=
    funext fun x => pd_snd (h.tube.smooth.differentiable (by simp) x)
  have hf (i j) : pd i (pd j (fst v)) = fun x => (pds [i,j] v x).1 := by
    rw [fst_pd h.tube j]
    exact fst_pd (h.tube.pd j) i
  unfold L
  simp only [hf, hs]
  effective

/-- Computable Picard iteration in a tube ball with additional real bounds.
We work with source fields throughout. -/
lemma picard_eff {T : Source → Source} (h : TubePicard embSrc 1 r k a b T)
    (he : Eff (fun f : {f // TCBall embSrc 1 r k a b f} => T f.val)) :
    ∃ f, TCBall embSrc 1 r k a b f ∧ T f = f ∧ Eff f := by
  let E := {f // TCBall embSrc 1 r k a b f}
  let e : E := ⟨0, h.zero⟩
  let step (f : E) : E := ⟨T f.val, h.maps f.property⟩
  have hs : Eff step := Eff.subtype_mk he
  have he : Eff e := by unfold e; effective
  have hi (n : ℕ) : (step^[n] e).val = T^[n] 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
  obtain ⟨f, hf, hfp, hest⟩ := h.fixedPoint
  obtain ⟨m, hm⟩ := exists_nat_gt a
  refine ⟨f, hf, hfp, Eff.approx (fun x n => (step^[n] e).val x)
    (fun _ n => (m:ℝ)*(1/2)^n) ?_ ?_ ?_ (fun _ => small _)⟩
  · effective
  · effective
    intro; positivity
  · intro x n
    rw [hi, dist_eq_norm]
    exact ((hest n).unweighted zero_le_one x).trans
      (mul_le_mul_of_nonneg_right hm.le (by positivity))

/-! ## Iteration operator -/

section

variable (K : Kernel) (w : Slot → Pair)

def mix {E : Type} [AddCommMonoid E] [SMul ℝ E] (f : Source) (g : Slot → E) : E :=
  ∑ i, K.ℓ i f • g i

/-- Approximate inverse to the linearized constraint, producing a jet. -/
def P (f : Source) : Jets :=
  K.Q f + mix K f (fun i => jet (w i))

/-- Defect for the principal part. -/
def defect (f : Source) : Source :=
  mix K f (fun i => L (w i) - K.b i)

/-- Add `P f` to the trial jet. Solving the constraints amounts to a fixed point
equation in source space. -/
def T (u : Pair) (f : Source) : Source :=
  -L u - defect K w f - nl (jet u + P K w f)

def m : ℝ := Fintype.card Slot * K.c

lemma mpos : 0 < m K := mul_pos (by positivity) K.cpos

def cost (A : ℝ) := K.c + m K * A

end

variable {K : Kernel} {w : Slot → Pair} {f g : Source} {A : ℝ}

section

variable (K) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma mix_C (hf : TBall embSrc 1 r f a)
    {p : Slot → V 3 → E} (hp : ∀ i, CBall 1 k (p i) b) :
    CBall 1 k (mix K f p) (m K * b * a) := by
  rw [show m K * b * a = ∑ _ : Slot, K.c * a * b by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, m]; ring]
  exact CBall.sum _ fun i _ => ((hp i).smul _).mono
    (mul_le_mul_of_nonneg_right (K.ℓ_bound i hf) (hp i).nonneg)

lemma mix_T {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    {e : Emb E F} (hf : TBall embSrc 1 r f a)
    {p : Slot → V 3 → E} (hp : ∀ i, TBall e 1 r (p i) b) :
    TBall e 1 r (mix K f p) (m K * b * a) := by
  rw [show m K * b * a = ∑ _ : Slot, K.c * a * b by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, m]; ring]
  exact TBall.sum hf.pos _ fun i _ => ((hp i).smul _).mono
    (mul_le_mul_of_nonneg_right (K.ℓ_bound i hf) (hp i).nonneg)

end

lemma mix_sub {E : Type} [AddCommGroup E] [Module ℝ E]
    (hf : TBound embSrc 1 f) (hg : TBound embSrc 1 g) (p : Slot → E) :
    mix K (f-g) p = mix K f p - mix K g p := by
  simp only [mix, K.ℓ_sub _ hf hg, sub_smul, Finset.sum_sub_distrib]

lemma defect_sub (hf : TBound embSrc 1 f) (hg : TBound embSrc 1 g) :
    defect K w (f-g) = defect K w f - defect K w g := mix_sub hf hg _

lemma P_sub (hf : TBound embSrc 1 f) (hg : TBound embSrc 1 g) :
    P K w (f-g) = P K w f - P K w g := by
  unfold P
  rw [K.Q_sub hf hg, mix_sub hf hg, sub_add_sub_comm]

lemma T_zero : T K w u 0 = -phi u := by
  have h : TBound embSrc 1 0 := TBound.zero
  have hd : defect K w 0 = 0 := by
    simpa only [sub_self] using defect_sub (K := K) (w := w) h h
  have hp : P K w 0 = 0 := by simpa only [sub_self] using P_sub (K := K) (w := w) h h
  rw [T, hd, hp, add_zero, phi]
  abel

lemma cancellation : defect K w f + lin (jet u) (P K w f) =
    lin (jet u) (K.Q f) + mix K f (fun i => linerr K i u (w i)) := by
  simp only [P, defect, mix, map_add, map_sum, map_smul, linerr, smul_add, Finset.sum_add_distrib]
  exact add_left_comm ..

/-! ## Contraction argument -/

structure Rate (K : Kernel) (k : ℕ) (θ : ℝ) : Prop where
  pos : 0 < θ
  tube : (K.c + m K)*θ ≤ 1/4
  real : (K.cj k + 1)*θ ≤ 1/4

lemma rate (K : Kernel) (k : ℕ) : ∃ θ, Rate K k θ := by
  have hp : (0:ℝ) < 1/4 := by norm_num
  obtain ⟨θ, hpos, ht, hr⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and
    ((tiny (K.c + m K) hp).and (tiny (K.cj k + 1) hp))).exists
  exact ⟨θ, hpos, ht, hr⟩

/-- `a` is the (small) tube ball radius, `b` the (larger) real C^k ball radius. -/
structure Radii (K : Kernel) (k : ℕ) (δ D A a b : ℝ) : Prop where
  apos : 0 < a
  le : a ≤ b
  cost_pos : 0 < cost K A
  finite_rank : m K * A * a ≤ b/4
  real : (K.cj k + 1)*b ≤ δ
  tube : 2*(cost K A * a) ≤ δ
  remainder : D*(2*(cost K A * a))*cost K A ≤ 1/4

lemma radii (K : Kernel) (k : ℕ) (hδ : 0 < δ) (D : ℝ) (hA : 0 < A) {ε : ℝ} (hε : 0 < ε) :
    ∃ a b, Radii K k δ D A a b ∧ (K.cj k + 1)*b ≤ ε := by
  obtain ⟨b, hb, hr⟩ := ((show ∀ᶠ b in 𝓝[>] (0:ℝ), 0 < b from self_mem_nhdsWithin).and
    (tiny (K.cj k + 1) (lt_min hδ hε))).exists
  obtain ⟨a, ⟨ha, hab⟩, hf, ht, hrem⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT hb)).and
    ((tiny (m K * A) (show 0 < b/4 by positivity)).and
      ((tiny (2*cost K A) hδ).and
        (tiny (D*2*cost K A*cost K A) (show (0:ℝ) < 1/4 by norm_num))))).exists
  rw [mul_assoc] at ht
  obtain ⟨hr, he⟩ := le_min_iff.mp hr
  exact ⟨a, b, ⟨ha, hab, add_pos K.cpos (mul_pos (mpos K) hA), hf, hr, ht, by
    linarith only [hrem]⟩, he⟩

structure Setup (K : Kernel) (k : ℕ) (Z : Jets) (δ θ D A : ℝ)
    (u : Pair) (w : Slot → Pair) (a b r : ℝ) : Prop
    extends Workshop K k Z δ θ D A u w a r where
  rate : Rate K k θ
  rad : Radii K k δ D A a b
  order : 1 ≤ k

namespace Setup

variable (s : Setup K k Z δ θ D A u w a b r)
include s

lemma bpos : 0 < b := s.rad.apos.trans_le s.rad.le

lemma P_T {d} (hf : TBall embSrc 1 r f d) :
    TBall embJet 1 r (P K w f) (cost K A * d) := by
  rw [cost, add_mul]
  exact (K.Q_tBall s.width hf).add (mix_T K hf (fun i => (s.incJ i).1))

lemma P_C (hf : TCBall embSrc 1 r k a b f) :
    CBall 1 k (P K w f) ((K.cj k + 1)*b) :=
  ((K.Q_cBall hf.1.toTBound hf.2).add (mix_C K hf.1 (fun i => (s.incJ i).2))).mono
    (by linarith only [s.bpos, s.rad.finite_rank])

lemma near (hf : TCBall embSrc 1 r k a b f) : Near k Z δ (jet u + P K w f) := by
  have h := s.close.add (((s.P_C hf).lower zero_le_one).mono s.rad.real)
  rw [sub_add_eq_add_sub, show 2*δ + δ = 3*δ by ring] at h
  exact h

lemma invariant (hf : TCBall embSrc 1 r k a b f) :
    CBall 1 k (T K w u f) b := by
  have hn : Near k Z δ (jet u) := s.close.mono (by linarith only [s.screen.pos])
  have hd := s.screen.difference (s.near hf) hn (by rw [add_sub_cancel_left]; exact s.P_C hf)
  have he : CBall 1 k (defect K w f) (b/4) := (mix_C K hf.1 s.incL).mono s.rad.finite_rank
  rw [show T K w u f = -phi u - defect K w f - (nl (jet u + P K w f) - nl (jet u))
    by unfold T phi; abel]
  exact ((s.residual.2.neg.sub he).sub hd).mono (by
    linarith only [s.rad.le, mul_le_mul_of_nonneg_right s.rate.real s.bpos.le])

lemma linear_error {d} (hf : TBall embSrc 1 r f d) :
    TBall embSrc 1 r (defect K w f + lin (jet u) (P K w f)) (d/4) := by
  rw [cancellation]
  exact ((s.tubular.linear (K.Q_tBall s.width hf)).add (mix_T K hf s.err)).mono (by
    linarith only [mul_le_mul_of_nonneg_right s.rate.tube hf.nonneg])

lemma contraction (hf : TCBall embSrc 1 r k a b f) (hg : TCBall embSrc 1 r k a b g)
    {d} (h : TBall embSrc 1 r (f-g) d) (hd : d ≤ a) :
    TBall embSrc 1 r (T K w u f - T K w u g) (d/2) := by
  have he : P K w g + P K w (f-g) = P K w f := by
    rw [P_sub hf.1.toTBound hg.1.toTBound, add_sub_cancel]
  have hr := s.tubular.remainder (s.P_T hg.1) (s.P_T h)
    (mul_le_mul_of_nonneg_left hd s.rad.cost_pos.le) s.rad.tube
    (s.near hg) (by rw [he]; exact s.near hf)
  rw [he] at hr
  rw [show T K w u f - T K w u g =
      -(defect K w (f-g) + lin (jet u) (P K w (f-g))) -
      (nl (jet u + P K w f) - nl (jet u + P K w g) - lin (jet u) (P K w (f-g))) by
    rw [defect_sub hf.1.toTBound hg.1.toTBound, T, T]
    abel]
  exact ((s.linear_error h).neg.sub hr).mono (by
    linarith only [mul_le_mul_of_nonneg_right s.rad.remainder h.nonneg])

lemma picard : TubePicard embSrc 1 r k a b (T K w u) where
  weight := zero_le_one
  radius := s.bpos.le
  small := by rw [T_zero]; exact s.residual.1.neg
  contraction := fun hf hg => s.contraction hf hg
  invariant := s.invariant

lemma output (hf : TCBall embSrc 1 r k a b f) :
    Output (jet u + P K w f) (L u + (f + defect K w f)) := by
  have hb := hf.1.toTBound
  have hc := hf.2.shrink s.order
  refine s.trial.output.add ?_
  have hq : Output (K.Q f) (f - ∑ i, K.ℓ i f • K.b i) :=
    ⟨(K.Q_cBall hb hc).fst.smooth, K.Q_symm _, K.Q_jet hb hc, K.Q_inverse hb hc⟩
  have h := hq.add (Output.sum Finset.univ fun i => (s.inc i).output.smul (K.ℓ i f))
  rw [defect, mix]
  simp only [smul_sub, Finset.sum_sub_distrib, ← add_sub_assoc]
  rwa [sub_add_eq_add_sub] at h

local notation "F" => {f // TCBall embSrc 1 r k a b f}

omit s in
lemma eff_mix {E : Type} [Rep E] [AddCommMonoid E] [SMul ℝ E]
    (h0 : Eff (0:E)) (hadd : Eff ((· + ·) : E → E → E))
    (hmul : Eff ((· • ·) : ℝ → E → E)) {p : Slot → E} (hp : ∀ i, Eff (p i)) :
    Eff (fun f : F => mix K f.val p) := by
  unfold mix
  generalize (Finset.univ : Finset Slot) = t
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; effective
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    have hm : Eff (fun f : F => K.ℓ i f.val) :=
      (K.ℓ_eff i r a).comp (Eff.subtype_mk (h := fun f : F => f.property.1) Eff.subtype_val)
    have hi := hp i
    effective

lemma eff_trial :
    Eff (fun f : F => jet u + P K w f.val) := by
  have hj := s.trial.eff_J
  have hq : Eff (fun f : F => K.Q f.val) :=
    (K.Q_eff r a).comp (Eff.subtype_mk (h := fun f : F => f.property.1) Eff.subtype_val)
  unfold P
  have hi : Eff (fun f : F => mix K f.val (fun i => jet (w i))) :=
    eff_mix (p := fun i => jet (w i)) (by effective) (by effective) (by effective)
      (fun i => (s.inc i).eff_J)
  effective

variable [LowerEff]

lemma eff_T : Eff (fun f : F => T K w u f.val) := by
  have hL := s.trial.eff_L
  have ht := s.eff_trial
  have hd : Eff (fun f : F => defect K w f.val) := by
    apply eff_mix (p := fun i => L (w i) - K.b i) (by effective) (by effective) (by effective)
    intro i
    have hl := (s.inc i).eff_L
    have hb := K.b_eff i
    effective
  have hn : Eff (fun f : F => nl (jet u + P K w f.val)) := by
    apply Eff.curry
    have hl : Eff (fun t : F × V 3 =>
        (⟨(jet u + P K w t.1.val) t.2, s.screen.det (s.near t.1.property) t.2⟩ :
          {x : Jet // 0 < x.1.1.det})) := Eff.subtype_mk (by effective)
    unfold nl
    simp only [Function.comp_apply]
    have hl' := LowerEff.eff.comp hl
    exact hl'
  unfold T
  effective

lemma solve : ∃ v, Valid v ∧ L v + N 0 v = 0 ∧ CBall 1 k (v-u) ((K.cj k + 1)*b) ∧
    TBound embPair 0 v ∧ Eff v := by
  obtain ⟨f, hf, he, heff⟩ := picard_eff s.picard s.eff_T
  have out := s.output hf
  let v := pair (jet u + P K w f)
  have hid : v = u + pair (P K w f) := rfl
  refine ⟨v, ⟨out.symm, fun x => s.screen.positive (s.near hf) x (out.symm x).1⟩,
    ?_, ?_, ?_, ?_⟩
  · change L (pair _) + nl (jet (pair _)) = 0
    rw [out.principal, out.is_jet]
    exact (show ∀ x y z f : Source, -x-y-z = f → x+(f+y)+z = 0 from
      fun x y z f h => by rw [← h]; abel) _ _ _ _ he
  · rw [hid, add_sub_cancel_left]
    exact (s.P_C hf).fst
  · exact s.trial.tube.add ((s.P_T hf.1).fst.toTBound.lower zero_le_one)
  · have hx : Eff (⟨f,hf⟩ : F) := by effective
    have ht : Eff (jet u + P K w f) := s.eff_trial.app hx
    unfold v pair
    effective

end Setup

public theorem correctAPI [LowerEff] [KernelAPI] : CorrectAPI where
  eff_pds := eff_pds
  correct k hk M _ S hs hpos := by
    obtain ⟨K⟩ := KernelAPI.exists_kernel
    obtain ⟨θ, hr⟩ := rate K k
    obtain ⟨δ, hδ, D, hs⟩ := screens hs hpos k M hr.pos
    refine ⟨δ, hδ, fun v hS hf hv hv0 hd hc ht ε hε => ?_⟩
    have smooth : ContDiff ℝ ∞ v := hf.smooth.prodMk hv.fst.smooth
    have hJ : CBall 0 k (jet v - baseJet ∘ fst v) δ := by
      rw [show jet v - baseJet ∘ fst v = fun x => ((0,snd v x), (jet v x).2) by
        funext x
        exact Prod.ext (Prod.ext (sub_self _) (sub_zero _)) (sub_zero _)]
      exact ((CBall.zero.mono hδ.le).prod hv.fst).prod hv.snd
    obtain ⟨A,hA,w,hw⟩ := workshop K (hs _ hS hf) smooth hJ hv0 hd hc ht
    obtain ⟨a,b,hrad,hb⟩ := radii K k hδ D hA (half_pos hε)
    obtain ⟨u,r,hu,hu'⟩ := hw a hrad.apos _ (half_pos hε)
    obtain ⟨v', hok,h0,h',ht',he'⟩ := Setup.solve ⟨hu,hr,hrad,hk⟩
    refine ⟨v',hok,h0,?_,ht',he'⟩
    simpa only [sub_add_sub_cancel, add_halves] using (h'.mono hb).add hu'

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Ana.Correction.correctAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana.Correction
