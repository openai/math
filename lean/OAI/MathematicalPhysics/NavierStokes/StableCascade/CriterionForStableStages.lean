module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.RegularStages.Arrow.Rising
public import OAI.Analysis.Analytic.BanachSpace.Holo.HolomorphicFamilies
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.SDK.Tests
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Space
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.SmoothPayloads
import Mathlib.Analysis.Normed.Module.HahnBanach
import OAI.Analysis.AsymptoticField.DescendJet

/-!
# A criterion for stable stages from line tests

With a raw map in hand, use `Arrow.rising` as candidate stage. Then verify
`Lined` at the desired exponent `a`. This criterion asks for:

* safety (admissibility of small perturbations of admissible inputs), and
* one **lens** along each sufficiently small raw direction through
  any such inputs, for each choice of representative.

This approach allows us to use **incomplete** raw spaces, e.g., the
strong proxy history space: our model estimates (including push) use
the same raw norm and representatives as we needed already for
undifferentiated simulation. We can match literal equalities at pairs
of inputs, without taking any limits or even completions at the
single-chamber level. In particular the model derivative formula here
uses raw **secants**, with *any* rapid nonzero step, not raw derivatives.
-/

open OAI.Analysis Analytic.BanachSpace Calculus.JetBounds
open VectorCalculus OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

public noncomputable section

open scoped NormEstimates.FastNormed

namespace StableCascade.Armor

open AsymptoticField RegularStages
open scoped FastCol

/-- Bounds we want from an analytic disk with sup norm `S`. -/
structure Lens {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (S : ℝ) (f : ℝ → E) : Prop where
  value {t} : |t| < 1 → ‖f t‖ ≤ S
  lip {t} : |t| < 1 → ‖f t - f 0‖ ≤ 2 * S * |t|
  bend {t r} : |t| < 1 → |r| ≤ 1 →
    ‖f (r * t) - f 0 - r • (f t - f 0)‖ ≤ 8 * S * |r| * t ^ 2

variable [Scale] (A B : VS)
  [∀ i, SeminormedAddCommGroup (A.raw i)] [∀ i, NormedSpace ℝ (A.raw i)]
  [∀ i, SeminormedAddCommGroup (B.raw i)] [∀ i, NormedSpace ℝ (B.raw i)]

/-- Lens criterion for a stage. The exponents are:

* `a`: coarse final exponent for the Reg law (both cost and safety),
* `b`: helper for testing lines (cost and inverse radius).

No conditions away from `Ok`. -/
structure Lined (Ok : A.X → Prop) (f : ∀ i, A.raw i → B.raw i) (a b : ℝ) : Prop where
  nonneg : 0 ≤ b
  margin : 2 * b < a
  safe {x y} : Ok x → ‖y - x‖ ≤ (Real.exp a)⁻¹ → Ok y
  lens {x X} : Ok x → Represents X x → (V : ∀ i, A.raw i) → (Ev i, ‖V i‖ ≤ scalePower (-b) i) →
    Ev i, Lens (scalePower b i) (fun t => f i (X i + t • V i))

end StableCascade.Armor

/-! ## Obtaining lenses by holomorphic tests -/

namespace StableCascade.Armor.Lens

open Metric

variable {S : ℝ}

section
variable {E G : Type*}
  [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup G] [NormedSpace ℝ G]
  {f : ℝ → E}

theorem nonneg (h : Lens S f) : 0 ≤ S :=
  (norm_nonneg _).trans (h.value (show |(0 : ℝ)| < 1 by simp))

theorem weaken {S' : ℝ} (h : Lens S f) (hle : S ≤ S') : Lens S' f where
  value ht := (h.value ht).trans hle
  lip ht := (h.lip ht).trans (by gcongr)
  bend ht hr := (h.bend ht hr).trans (by gcongr)

private lemma mul_lt {r t : ℝ} (ht : |t| < 1) (hr : |r| ≤ 1) : |r * t| < 1 := by
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hr).trans_lt ht

theorem congr {g} (h : Lens S f) (e : ∀ t : ℝ, |t| < 1 → g t = f t) : Lens S g where
  value ht := by rw [e _ ht]; exact h.value ht
  lip ht := by rw [e _ ht, e 0 (by simp)]; exact h.lip ht
  bend ht hr := by
    rw [e _ (mul_lt ht hr), e _ ht, e 0 (by simp)]
    exact h.bend ht hr

theorem sec (h : Lens S f) {t} (ht : |t| < 1) : ‖t⁻¹ • (f t - f 0)‖ ≤ 2 * S := by
  by_cases h0 : t = 0
  · have := h.nonneg
    rw [h0, inv_zero, zero_smul, norm_zero]
    positivity
  rw [norm_smul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr h0), mul_comm ‖t‖]
  exact h.lip ht

theorem prod {g : ℝ → G} (h : Lens S f) (hg : Lens S g) :
    Lens S (fun t => (f t, g t)) where
  value ht := max_le (h.value ht) (hg.value ht)
  lip ht := max_le (h.lip ht) (hg.lip ht)
  bend ht hr := max_le (h.bend ht hr) (hg.bend ht hr)

theorem of_isometry (L : E →ₗᵢ[ℝ] G) (h : Lens S (fun t => L (f t))) :
    Lens S f where
  value ht := by rw [← L.norm_map]; exact h.value ht
  lip ht := by rw [← L.norm_map, L.map_sub]; exact h.lip ht
  bend ht hr := by
    rw [← L.norm_map, L.map_sub, L.map_sub, map_smul, L.map_sub]
    exact h.bend ht hr

end

theorem pi {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {f : ℝ → (i : ι) → E i} (hS : 0 ≤ S) (h : ∀ i, Lens S (fun t => f t i)) : Lens S f where
  value ht := (pi_norm_le_iff_of_nonneg hS).mpr fun i => (h i).value ht
  lip ht := (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => (h i).lip ht
  bend ht hr := (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => (h i).bend ht hr

theorem hol {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [CompleteSpace E] {F : ℂ → E}
    (h : DifferentiableOn ℂ F (ball 0 1)) (hb : ∀ z ∈ ball (0 : ℂ) 1, ‖F z‖ ≤ S) :
    Lens S (fun t => F t) := by
  have mem {t : ℝ} (ht : |t| < 1) : (t : ℂ) ∈ ball (0 : ℂ) 1 := by simpa
  refine ⟨fun ht => hb _ (mem ht), fun ht => ?_, ?_⟩
  · simpa [← dist_eq_norm] using Holo.dist_le one_pos h hb (mem ht)
  intro t r ht hr
  have hs (u : ℝ) : u • dslope F 0 u = F u - F (0 : ℝ) := by
    rw [← IsScalarTower.algebraMap_smul ℂ u]
    simpa only [sub_zero, Complex.ofReal_zero] using! sub_smul_dslope F (0 : ℂ) (u : ℂ)
  have h0 := hb _ (mem_ball_self one_pos)
  have hS := (norm_nonneg _).trans h0
  have hd {u : ℝ} (hu : |u| < 1) :
      dist (dslope F 0 u) (dslope F 0 0) ≤ 2 * (2 * S) * |u| := by
    simpa using Holo.dist_dslope_le one_pos h hb (mem hu)
  have hv : dist (dslope F 0 (↑(r * t))) (dslope F 0 t) ≤ 8 * S * |t| := by
    apply (dist_triangle_right ..).trans
    apply (add_le_add (hd (mul_lt ht hr)) (hd ht)).trans
    calc
      _ ≤ 2 * (2 * S) * |t| + 2 * (2 * S) * |t| := by
        rw [abs_mul]
        gcongr
        exact mul_le_of_le_one_left (abs_nonneg _) hr
      _ = _ := by ring
  rw [← hs, ← hs t, smul_smul, ← smul_sub, norm_smul, ← dist_eq_norm]
  refine (mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans_eq ?_
  rw [Real.norm_eq_abs, abs_mul, ← sq_abs t]
  ring

end StableCascade.Armor.Lens

/-! ## Stage stability by lenses

Zoom from unit-interval lenses to the chord criterion.
Identify push by comparison of a microscopic secant with
every ordinary (model-scale) secant.
-/

namespace StableCascade.Armor

open Filter AsymptoticField RegularStages
open scoped Topology FastCol

section Raw

variable {E F : Type*}
  [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]

private structure Chord (L : ℝ) (f : E → F) (x y : E) : Prop where
  lip : ‖f y - f x‖ ≤ L * ‖y - x‖
  bend {r : ℝ} : |r| ≤ 1 →
    ‖f (x + r • (y - x)) - f x - r • (f y - f x)‖ ≤ L ^ 2 * |r| * ‖y - x‖ ^ 2

private theorem zoom {S L : ℝ} {f : E → F} {x y : E} (hS : 1 ≤ S) (hL : 8 * S ^ 2 ≤ L)
    (h : ∀ v, ‖v‖ ≤ S⁻¹ → Lens S (fun t => f (x + t • v)))
    (hy : ‖y - x‖ < S⁻¹) :
    Chord L f x y := by
  have hs : 0 < S := by positivity
  let l := 𝓝[>] (S * ‖y - x‖)
  have hm : S * ‖y - x‖ < 1 := (lt_div_iff₀' hs).mp (by simpa using hy)
  have lim : Tendsto (fun t => t) l _ := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have ev : ∀ᶠ t in l, 0 < t ∧ |t| < 1 ∧
      Lens S (fun r => f (x + r • t⁻¹ • (y - x))) := by
    filter_upwards [self_mem_nhdsWithin, lim.eventually (gt_mem_nhds hm)] with t ht ht'
    change S * ‖y - x‖ < t at ht
    have hp : 0 < t := lt_of_le_of_lt (by positivity) ht
    refine ⟨hp, by rwa [abs_of_pos hp], h _ ?_⟩
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp
    linarith only [ht]
  constructor
  · calc
      _ ≤ 2 * S * (S * ‖y - x‖) := by
        apply ge_of_tendsto (lim.const_mul _)
        filter_upwards [ev] with t ht
        simpa [smul_inv_smul₀ ht.1.ne', abs_of_pos ht.1] using ht.2.2.lip ht.2.1
      _ = 2 * S ^ 2 * ‖y - x‖ := by ring
      _ ≤ _ := by gcongr; linarith only [hL, sq_nonneg S]
  · intro r hr
    calc
      _ ≤ 8 * S * |r| * (S * ‖y - x‖) ^ 2 := by
        apply ge_of_tendsto ((lim.pow 2).const_mul _)
        filter_upwards [ev] with t ht
        simpa [mul_smul, smul_inv_smul₀ ht.1.ne'] using ht.2.2.bend ht.2.1 hr
      _ = (8 * S ^ 2) * S * |r| * ‖y - x‖ ^ 2 := by ring
      _ ≤ _ := by
        rw [sq L]
        have : S ≤ L := by nlinarith only [hL, hS]
        gcongr; exact hs.le.trans this

-- Comparing rapid and ordinary secants.
private theorem Chord.compare {t s L : ℝ} {f : E → F} {x v : E}
    (h : Chord L f x (x + s • v)) (ht : t ≠ 0) (hle : |t| ≤ s) :
    ‖f (x + s • v) - f x - s • t⁻¹ • (f (x + t • v) - f x)‖ ≤ L ^ 2 * ‖s • v‖ ^ 2 := by
  have hp : 0 < s := (abs_pos.mpr ht).trans_le hle
  have hr : |t / s| ≤ 1 := by rwa [abs_div, abs_of_pos hp, div_le_one hp]
  have r0 : t / s ≠ 0 := div_ne_zero ht hp.ne'
  have hb := h.bend hr
  rw [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hp.ne'] at hb
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr r0)
  rw [← norm_smul, smul_sub, smul_smul (t / s), div_mul_cancel₀ _ hp.ne',
    smul_inv_smul₀ ht, norm_sub_rev]
  exact hb.trans_eq (by rw [Real.norm_eq_abs]; ring)

end Raw

namespace Lined

variable [Scale] {A B : VS}
  [∀ i, SeminormedAddCommGroup (A.raw i)] [∀ i, NormedSpace ℝ (A.raw i)]
  [∀ i, SeminormedAddCommGroup (B.raw i)] [∀ i, NormedSpace ℝ (B.raw i)]
  {Ok : A.X → Prop} {f : ∀ i, A.raw i → B.raw i} {a b : ℝ}

variable (h : Lined A B Ok f a b)
include h

private theorem lt : b < a :=
  (show b ≤ 2 * b by linarith [h.nonneg]).trans_lt h.margin

variable {x : A.X} {X : ∀ i, A.raw i}

theorem uniform (ho : Ok x) (hx : Represents X x) :
    Ev i, ∀ v, ‖v‖ ≤ scalePower (-b) i →
      Lens (scalePower b i) (fun t => f i (X i + t • v)) :=
  holds_all_dep.mpr (fun V => holds_imp.mpr (h.lens ho hx V))

private theorem cost (ho : Ok x) (hx : Represents X x) : (fun i => f i (X i)) ≼ scalePower b := by
  apply Growth.of_le_scalePower
  filter_upwards [h.uniform ho hx] with i hi
  simpa using (hi 0 (by simpa using (scalePower_pos (-b) i).le)).value (t := 0) (by simp)

variable [ModelNorm A.X A.raw]

private theorem chords (ho : Ok x) (hx : Represents X x)
    {y Y} (hy : ‖y - x‖ ≤ (Real.exp a)⁻¹) (hy' : Represents Y y) :
    Ev i, Chord (scalePower a i) (f i) (X i) (Y i) := by
  rw [← Real.exp_neg] at hy
  have ne := (hy'.sub hx).eventually_lt (hy.trans_lt (Real.exp_lt_exp.mpr (neg_lt_neg h.lt)))
  filter_upwards [ne, h.uniform ho hx, holds_mul_scalePower_le h.margin 8] with i hi hl he
  rw [scalePower_neg] at hi hl
  apply zoom (one_le_scalePower h.nonneg i) _ hl hi
  simpa only [sq, ← scalePower_add_apply, ← two_mul] using he

theorem chord : Arrow.ChordOK A B Ok f a where
  nonneg := h.nonneg.trans h.lt.le
  safe := h.safe
  poly ho hx := (h.cost ho hx).polyGrowth
  chord ho hy hx hy' := by
    filter_upwards [h.chords ho hx hy hy'] with i hi
    refine ⟨hi.lip, fun t ht => ?_⟩
    have hb := hi.bend (r := t) (by rw [abs_of_nonneg ht.1]; exact ht.2)
    rwa [abs_of_nonneg ht.1] at hb

variable [ModelNorm B.X B.raw]

theorem reg : (Arrow.rising A B Ok f).Reg (Real.exp a) :=
  h.chord.reg

theorem rep (ho : Ok x) (hx : Represents X x) :
    Represents (fun i => f i (X i)) ((Arrow.rising A B Ok f).out x) :=
  h.chord.rep ho hx

theorem price (ho : Ok x) : ‖(Arrow.rising A B Ok f).out x‖ ≤ Real.exp b :=
  (h.rep ho (represents_reprSeq x)).norm_le_exp_iff.mpr (h.cost ho (represents_reprSeq x))

theorem bound (ho : Ok x) : ‖(Arrow.rising A B Ok f).out x‖ ≤ Real.exp a :=
  (h.price ho).trans (Real.exp_le_exp.mpr h.lt.le)

omit [ModelNorm B.X B.raw] in
private theorem poly (ho : Ok x) (hx : Represents X x) {v : A.X} {V} (hv : Represents V v)
    {t : RepresentativeSequence ℝ} (ht : Rapid t) (h0 : Ev i, t i ≠ 0) :
    PolyGrowth (fun i => (t i)⁻¹ • (f i (X i + t i • V i) - f i (X i))) := by
  have rt : Represents t (0 : 𝓡) := Represents.zero.congr_rapid
    (by change Rapid (t - 0); rwa [sub_zero])
  have hc := h.chords ho hx (by simp; positivity) (hx.add (rt.smul hv))
  refine ((polyGrowth_scalePower a).mul hv.poly.mag).mono ?_
  filter_upwards [hc, h0] with i hi hn
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hn)
  rw [← norm_smul, smul_inv_smul₀ hn]
  apply hi.lip.trans
  rw [add_sub_cancel_left, norm_smul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (le_abs_self _) (norm_nonneg _)

/-- The model tangent is represented by raw secants — in the raw norm,
before any completion that an honest derivative might require. -/
theorem represents_push (ho : Ok x) (hx : Represents X x) {v : A.X} {V} (hv : Represents V v)
    {t : RepresentativeSequence ℝ} (ht : Rapid t) (h0 : Ev i, t i ≠ 0) :
    Represents (fun i => (t i)⁻¹ • (f i (X i + t i • V i) - f i (X i)))
      ((Arrow.rising A B Ok f).push x v) := by
  obtain ⟨w, hw⟩ := (poly_iff_represents (X := B.X)).mp (h.poly ho hx hv ht h0)
  obtain ⟨D, hD, -⟩ := h.reg.slope ho
  rw [hD]
  suffices hn : ‖D v - w‖ ≤ 0 by rwa [sub_eq_zero.mp (norm_le_zero_iff.mp hn)]
  have lim : Tendsto (fun c => 2 * Real.exp a ^ 2 * Real.exp c * ‖v‖ ^ 2) atBot (𝓝 0) := by
    simpa using ((Real.tendsto_exp_atBot.const_mul (2 * Real.exp a ^ 2)).mul_const (‖v‖ ^ 2))
  apply ge_of_tendsto lim
  filter_upwards [(Real.tendsto_exp_atBot.mul_const ‖v‖).eventually
    (ge_mem_nhds (show 0 * ‖v‖ < (Real.exp a)⁻¹ by rw [zero_mul]; positivity))] with c hc
  let y := x + cpowN c • v
  have d : y - x = cpowN c • v := add_sub_cancel_left ..
  have near : ‖y - x‖ ≤ (Real.exp a)⁻¹ := by rwa [d, norm_smul, norm_cpowN]
  let z := (Arrow.rising A B Ok f).out y - (Arrow.rising A B Ok f).out x
  have hz : ‖z - cpowN c • w‖ ≤ Real.exp a ^ 2 * ‖cpowN c • v‖ ^ 2 := by
    have ry := hx.add ((represents_cpowN c).smul hv)
    have rz := (h.rep (h.safe ho near) ry).sub (h.rep ho hx)
    have rc := ((represents_cpowN a).pow 2).mul (((represents_cpowN c).smul hv).cmag.pow 2)
    apply le_trans ((rz.sub ((represents_cpowN c).smul hw)).norm_le_of_ev rc ?_)
    · simp
    filter_upwards [h.chords ho hx near ry, h0, rapid_iff_le_scalePower.mp ht c] with i hi hn he
    exact hi.compare hn he
  have hy := h.reg.taylor ho near
  rw [d, hD, map_smul, norm_sub_rev] at hy
  apply le_of_mul_le_mul_left _ (Real.exp_pos c)
  calc
    Real.exp c * ‖D v - w‖ = ‖cpowN c • D v - cpowN c • w‖ := by
      rw [← smul_sub, norm_smul, norm_cpowN]
    _ ≤ ‖cpowN c • D v - z‖ + ‖z - cpowN c • w‖ := norm_sub_le_norm_sub_add_norm_sub ..
    _ ≤ _ := (add_le_add hy hz).trans_eq (by rw [norm_smul, norm_cpowN]; ring)

end Lined

end StableCascade.Armor

/-! ## Holomorphy after differentiating in space

In a disk test we know pointwise holomorphy and uniform prices on
a real-spatial jet. Each derivative evaluation (even at the highest
order billed) is also holomorphic, by the normal family argument
applied to spatial difference quotients.
-/

namespace StableCascade.Holo

open Set Filter Metric
open scoped Topology

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
variable [NormedSpace ℝ F]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {D : Set ℂ}

private theorem fderiv_fiber {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : ℂ → E → G} {S : ℝ}
    (hD : IsOpen D) (A : G →L[ℝ] F)
    (hf : ∀ z ∈ D, Differentiable ℝ (f z))
    (hb : ∀ z ∈ D, ∀ x, ‖fderiv ℝ (f z) x‖ ≤ S)
    (hh : ∀ y, DifferentiableOn ℂ (fun z => A (f z y)) D)
    (x v : E) :
    DifferentiableOn ℂ (fun z => A (fderiv ℝ (f z) x v)) D := by
  refine Holo.differentiableOn_of_tendsto (l := 𝓝[≠] (0 : ℝ)) (M := ‖A‖ * (S * ‖v‖))
    (f := fun t z => A (t⁻¹ • (f z (x + t • v) - f z x))) hD ?_ ?_ ?_
  · exact Eventually.of_forall fun t => by
      simp only [map_smul, map_sub]
      exact ((hh _).sub (hh x)).const_smul _
  · filter_upwards [self_mem_nhdsWithin] with t ht z hz
    refine (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [norm_smul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr ht)]
    refine (convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun y _ => hf z hz y)
        (fun y _ => hb z hz y) (mem_univ x) (mem_univ _)).trans_eq ?_
    rw [add_sub_cancel_left, norm_smul, mul_left_comm]
  · exact fun z hz => A.continuous.continuousAt.tendsto.comp
      ((hf z hz x).hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero

theorem iterated_fiber {f : ℂ → E → F} {m : ℕ} {S : ℕ → ℝ}
    (hD : IsOpen D)
    (hf : ∀ z ∈ D, ContDiff ℝ m (f z))
    (hb : ∀ z ∈ D, ∀ k ≤ m, ∀ x, ‖iteratedFDeriv ℝ k (f z) x‖ ≤ S k)
    (hh : ∀ x, DifferentiableOn ℂ (fun z => f z x) D)
    {k : ℕ} (hk : k ≤ m) (x : E) (v : Fin k → E) :
    DifferentiableOn ℂ (fun z => iteratedFDeriv ℝ k (f z) x v) D := by
  induction k generalizing x with
  | zero => simpa using hh x
  | succ k ih =>
    simp only [iteratedFDeriv_succ_apply_left]
    refine fderiv_fiber hD (ContinuousMultilinearMap.apply ℝ _ F (Fin.tail v))
      (fun z hz => (hf z hz).differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_of_succ_le hk))
      (S := S (k + 1)) ?_ (fun y => ih (Nat.le_of_succ_le hk) y (Fin.tail v)) _ _
    intro z hz y
    have h := hb z hz (k + 1) hk y
    rwa [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply,
      LinearIsometryEquiv.norm_map] at h

end StableCascade.Holo

/-! ## Lenses via vector-field invoices

The SDK only tests holomorphy pointwise, whereas we bill the
actual sum jet norm. Every spatial jet evaluation is holomorphic.
Test each sum jet by a norming functional, hence apply Cauchy
directly to the actual bill.
-/

namespace StableCascade.Armor

open LocalizedVorticity SDK Metric Set
open scoped FastVector

variable {m : ℕ} {S R : ℝ}

namespace Probe

private structure Reader where
  x : R3
  v (k : ℕ) : Fin k → R3
  bound (k) : ‖v k‖ ≤ 1
  p (k : ℕ) : C3 →L[ℂ] ℂ
  unit (k) : ‖p k‖ ≤ 1

private theorem attains {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : E [×m]→L[ℝ] G) :
    ∃ v, ‖v‖ ≤ 1 ∧ ‖L v‖ = ‖L‖ := by
  obtain ⟨v, hv, h⟩ := (isCompact_closedBall (0 : Fin m → E) 1).exists_isMaxOn
    ⟨0, mem_closedBall_self zero_le_one⟩ L.cont.norm.continuousOn
  rw [mem_closedBall_zero_iff] at hv
  refine ⟨v, hv, le_antisymm (L.unit_le_opNorm hv)
    (AsymptoticField.opNorm_le_on_ball one_pos (norm_nonneg _) ?_)⟩
  intro u hu
  rw [one_pow, mul_one]
  exact h (mem_closedBall_zero_iff.mpr ((pi_norm_le_iff_of_nonneg zero_le_one).mpr hu))

private def read (r : Reader) : Sm m →ₗ[ℝ] ℂ where
  toFun f := ∑ k ∈ Finset.range (m + 1), jetWeight 1 1 k • r.p k (ofRealVec ℂ
    (iteratedFDeriv ℝ k f r.x (r.v k)))
  map_add' f g := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    have he : ⇑(f + g) = ⇑f + ⇑g := rfl
    rw [he, iteratedFDeriv_add_apply (f.bc k).contDiff.contDiffAt
      (g.bc k).contDiff.contDiffAt, add_apply, map_add, map_add,
      smul_add]
  map_smul' a f := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro k _
    have he : ⇑(a • f) = (fun x => a • f x) := rfl
    rw [he, iteratedFDeriv_const_smul_apply' (f.bc k).contDiff.contDiffAt,
      smul_apply, map_smul, (r.p k).map_smul_of_tower,
      smul_comm]
    rfl

private theorem detect {f : Sm m} (h : ∀ r, ‖read r f‖ ≤ S) : ‖f‖ ≤ S := by
  refine (f.norm_le_iff).mpr fun x _ => ⟨(f.bc m).contDiff.contDiffAt, ?_⟩
  let D k := iteratedFDeriv ℝ k f x
  choose v hv he using fun k => attains (D k)
  choose p hp hs using fun k => exists_dual_vector'' ℂ (ofRealVec ℂ (D k (v k)))
  have hr : read ⟨x, v, hv, p, hp⟩ f = (jetNorm m 1 1 f x : ℂ) := by
    change (∑ k ∈ Finset.range (m + 1), jetWeight 1 1 k • p k (ofRealVec ℂ (D k (v k)))) = _
    rw [jetNorm, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [hs, norm_ofRealVec, he, Complex.real_smul, Complex.ofReal_mul]
    rfl
  exact le_trans (le_abs_self _) (by rw [← Real.norm_eq_abs, ← Complex.norm_real, ← hr]; apply h)

private theorem one {F : ℂ → VF} {f : ℝ → Sm m} (r : Reader) (h : TestVF .hol F)
    (hb : ∀ z ∈ disk, JetBoundOn m 1 1 (F z) univ S)
    (he : ∀ t : ℝ, |t| < 1 → ∀ x, F t x = ofRealVec ℂ (f t x)) :
    Lens S (fun t => read r (f t)) := by
  let D k z := iteratedFDeriv ℝ k (F z) r.x (r.v k)
  let φ z := ∑ k ∈ Finset.range (m + 1), jetWeight 1 1 k • r.p k (D k z)
  have hh : DifferentiableOn ℂ φ disk := by
    refine DifferentiableOn.fun_sum fun k hk =>
      ((r.p k).differentiable.comp_differentiableOn
        (show DifferentiableOn ℂ (D k) disk from ?_)).const_smul (jetWeight 1 1 k)
    apply Holo.iterated_fiber (S := fun j => S * j.factorial)
      isOpen_ball _ _ (TestVF.hol_iff.mp h) (Finset.mem_range_succ_iff.mp hk)
    · exact fun z hz => (hb z hz).contDiff
    · intro z hz j hj x
      simpa using (hb z hz x trivial).iter_le one_pos hj
  have hn : ∀ z ∈ disk, ‖φ z‖ ≤ S := by
    intro z hz
    refine (norm_sum_le ..).trans (le_trans (Finset.sum_le_sum ?_)
      (hb z hz r.x trivial).le)
    intro k _
    rw [norm_smul, Real.norm_of_nonneg (jetWeight_nonneg ..)]
    apply mul_le_mul_of_nonneg_left _ (jetWeight_nonneg ..)
    refine ((r.p k).le_of_opNorm_le (r.unit k) _).trans ?_
    rw [one_mul]
    exact ContinuousMultilinearMap.unit_le_opNorm _ (r.bound k)
  refine (Lens.hol hh hn).congr fun t ht => ?_
  have hf : F t = ofRealVec ℂ ∘ (f t) := funext (he t ht)
  unfold φ D
  change (∑ k ∈ Finset.range (m + 1), jetWeight 1 1 k • r.p k (ofRealVec ℂ
    (iteratedFDeriv ℝ k (f t) r.x (r.v k)))) = _
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [hf, (ofRealVec ℂ).iteratedFDeriv_comp_left ((f t).bc k).contDiff.contDiffAt le_rfl]
  rfl

end Probe

namespace Lens

theorem sm {F : ℂ → VF} {f : ℝ → Sm m} (h : TestVF .hol F)
    (hb : ∀ z ∈ disk, JetBoundOn m 1 1 (F z) univ S)
    (he : ∀ t : ℝ, |t| < 1 → ∀ x, F t x = ofRealVec ℂ (f t x)) :
    Lens S f where
  value ht := Probe.detect (fun r => (Probe.one r h hb he).value ht)
  lip ht := Probe.detect fun r => by rw [map_sub]; exact (Probe.one r h hb he).lip ht
  bend ht hr := Probe.detect fun r => by
    rw [map_sub, map_sub, map_smul, map_sub]
    exact (Probe.one r h hb he).bend ht hr

theorem pkt {F : ℂ → VF} {f : ℝ → Pkt m R} (h : TestVF .hol F)
    (hb : ∀ z ∈ disk, JetBoundOn m 1 1 (F z) univ S)
    (he : ∀ t : ℝ, |t| < 1 → ∀ x, F t x = ofRealVec ℂ (f t x)) : Lens S f :=
  of_isometry Sm.incl (sm h hb he)

theorem sol {F : ℂ → VF} {f : ℝ → Sol m R} (h : TestVF .hol F)
    (hb : ∀ z ∈ disk, JetBoundOn m 1 1 (F z) univ S)
    (he : ∀ t : ℝ, |t| < 1 → ∀ x, F t x = ofRealVec ℂ (f t x)) : Lens S f :=
  let L : Sol m R →ₗᵢ[ℝ] Sm m := {
    toFun v := Sm.mk v v.bc
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
    norm_map' v := v.norm_eq.symm }
  of_isometry L (sm h hb he)

theorem smTime {f : ℝ → SmTime m R} (h : ∀ t, Lens S (fun s => f s t)) : Lens S f where
  value ht := SmTime.norm_le_iff.mpr fun t => (h t).value ht
  lip ht := SmTime.norm_le_iff.mpr fun t => (h t).lip ht
  bend ht hr := SmTime.norm_le_iff.mpr fun t => (h t).bend ht hr

end Lens

end StableCascade.Armor

end

end OAI.MathematicalPhysics.NavierStokes
