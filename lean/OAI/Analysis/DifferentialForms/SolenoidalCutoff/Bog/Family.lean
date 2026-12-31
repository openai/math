module

public import OAI.Analysis.DifferentialForms.SolenoidalCutoff.RadialHomotopy
public import OAI.Analysis.Calculus.JetBounds.Derivative
public import OAI.Analysis.Calculus.JetBounds.Integral
import Mathlib.Analysis.Normed.Operator.Prod

/-!
# Operator estimates for compact integrals

`Family` is a parametrized version of `On`, suitable for iterated integration.
Families can be built from sampling, then pointwise multiplication, with compact
parameter integrals at any stage.

This file also gives elementary operations on `On`.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.Analysis.DifferentialForms

@[expose] public noncomputable section

open Set Filter Metric _root_.MeasureTheory
open scoped ContDiff Topology

namespace SolenoidalCutoff.Bog
open scoped FastNormed FastVector

variable (𝕜 : Type) [RCLike 𝕜]
  {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F]
  {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace 𝕜 G]

/-- Apply an operator fiberwise, continuously parametrized by the extra variables
on the left. Useful in joint space-time estimates. -/
def param {P E F : Type} (L : (R3 → E) → R3 → F) (f : P × R3 → E) (y : P × R3) : F :=
  L (fun x => f (y.1, x)) y.2

/-- Convenience shorthand, with `At` regularity (not `WithinAt`).
No analyticity intended; smoothness propagation is for orders up to `∞`. -/
abbrev C {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (n : ℕ∞ω) (f : E → F) (s : Set E) : Prop :=
  ∀ x ∈ s, ContDiffAt ℝ n f x

/-- Domain-local operator estimates. -/
structure On (L : (R3 → E) → R3 → F) (s t : Set R3) (A width : ℝ) : Prop where
  congr {f g} : s.EqOn f g → t.EqOn (L f) (L g)
  add {f g} : ContinuousOn f s → ContinuousOn g s → t.EqOn (L (f + g)) (L f + L g)
  smul {f} (c : 𝕜) : ContinuousOn f s → t.EqOn (L (c • f)) (c • L f)
  cont {f} : ContinuousOn f s → ContinuousOn (L f) t
  norm_le {f b} : ContinuousOn f s → (∀ x ∈ s, ‖f x‖ ≤ b) → ∀ x ∈ t, ‖L f x‖ ≤ A * b
  smooth_param {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {d : Set P} {n f} :
    n ≤ ∞ → C n f (d ×ˢ s) → C n (param L f) (d ×ˢ t)
  jetOn_param {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {d : Set P} {k σ h f b} :
    2 ≤ σ → 0 ≤ h → h ≤ width →
    JetBoundOn k σ h f (d ×ˢ s) b → JetBoundOn k σ h (param L f) (d ×ˢ t) (A * b)

/-- Operator estimates with parameter in Q. We estimate the jet norm with respect
to non-parameter variables only; for smoothness and continuity we include Q.
The output domain u need not be product-shaped. As in `On`, the input may be
parametrized separately (by P). -/
structure Family (K : Q → (R3 → E) → R3 → F) (s : Set R3)
    (u : Set (Q × R3)) (A w : ℝ) : Prop where
  nonneg : 0 ≤ A
  width : 0 ≤ w
  congr {f g} : EqOn f g s → ∀ {q x}, (q, x) ∈ u → K q f x = K q g x
  add {f g} : ContinuousOn f s → ContinuousOn g s →
    ∀ {q x}, (q, x) ∈ u → K q (f + g) x = K q f x + K q g x
  smul {f} (c : 𝕜) : ContinuousOn f s →
    ∀ {q x}, (q, x) ∈ u → K q (c • f) x = c • K q f x
  cont {f} : ContinuousOn f s → ContinuousOn (fun z => K z.1 f z.2) u
  norm_le {f b} : 0 ≤ b → ContinuousOn f s → (∀ x ∈ s, ‖f x‖ ≤ b) →
    ∀ {q x}, (q, x) ∈ u → ‖K q f x‖ ≤ A * b
  smooth {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {n f} {p : P} :
    n ≤ ∞ → (∀ x ∈ s, ContDiffAt ℝ n f (p, x)) →
    ∀ {q x}, (q, x) ∈ u → ContDiffAt ℝ n (fun z => param (K z.1) f z.2) (q, p, x)
  jetAt {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {k σ h f b} {p : P} :
    2 ≤ σ → 0 ≤ h → h ≤ w → 0 ≤ b → (∀ x ∈ s, JetBoundAt k σ h f (p, x) b) →
    ∀ {q x}, (q, x) ∈ u → JetBoundAt k σ h (param (K q) f) (p, x) (A * b)

variable {𝕜}
variable {A B w σ h : ℝ} {k : ℕ}
  {K : Q → (R3 → E) → R3 → F} {s t : Set R3} {u : Set (Q × R3)}

theorem jetNorm_snd {f : Q → E} {p : P} {x}
    (hf : JetBoundAt k σ h f x A) (hh : 0 ≤ h) : JetBoundAt k σ h (fun y => f y.2) (p, x) A :=
  hf.precomp (ContinuousLinearMap.snd ℝ P Q)
    (mul_le_of_le_one_left hh (ContinuousLinearMap.norm_snd_le ..))

theorem Family.fixed (hK : Family 𝕜 K s u A w)
    (hs : s.Nonempty) (q : Q) (ht : ∀ x ∈ t, (q, x) ∈ u) :
    On 𝕜 (K q) s t A w where
  congr h _ hx := hK.congr h (ht _ hx)
  add hf hg _ hx := hK.add hf hg (ht _ hx)
  smul c hf _ hx := hK.smul c hf (ht _ hx)
  cont hf := (hK.cont hf).comp (continuousOn_const.prodMk continuousOn_id) ht
  norm_le hf hb x hx := hK.norm_le
    ((norm_nonneg _).trans (hb _ hs.choose_spec)) hf hb (ht x hx)
  smooth_param hn hf _ hx :=
    (hK.smooth hn (fun _ hy => hf _ ⟨hx.1, hy⟩) (ht _ hx.2)).comp _
      (contDiffAt_const.prodMk contDiffAt_id)
  jetOn_param hσ hh hw hf x hx :=
    hK.jetAt hσ hh hw (hf (x.1, hs.choose) ⟨hx.1, hs.choose_spec⟩).nonneg
      (fun _ hy => hf _ ⟨hx.1, hy⟩) (ht _ hx.2)

theorem Family.pull (hw : 0 ≤ w) (φ : Q → R3 → R3)
    (hc : ContDiff ℝ ∞ (Function.uncurry φ))
    (hm : MapsTo (Function.uncurry φ) u s)
    (ha : ∀ q x, (q, x) ∈ u → ∃ a : R3, ∃ r : ℝ, ‖r‖ ≤ 1 ∧ ∀ y, φ q y = a + r • y) :
    Family 𝕜 (fun q (f : R3 → E) x => f (φ q x)) s u 1 w where
  nonneg := zero_le_one
  width := hw
  congr h _ _ hx := h (hm hx)
  add _ _ _ _ _ := rfl
  smul _ _ _ _ _ := rfl
  cont hf := hf.comp hc.continuous.continuousOn hm
  norm_le _ _ h _ _ hx := (h _ (hm hx)).trans_eq (one_mul _).symm
  smooth {P _ _ n f p} hn hf q x hx := by
    exact (hf _ (hm hx)).comp (f := fun z : Q × P × R3 => (z.2.1, φ z.1 z.2.2)) (q, p, x)
      (contDiffAt_id.snd.fst.prodMk
        ((hc.of_le hn).contDiffAt.comp _ (contDiffAt_id.fst.prodMk contDiffAt_id.snd.snd)))
  jetAt {P _ _ k σ h f b p} _ hh _ _ hf q x hx := by
    obtain ⟨a, r, hr, hφ⟩ := ha q x hx
    let L := (ContinuousLinearMap.id ℝ P).prodMap (r • ContinuousLinearMap.id ℝ R3)
    have hL : ‖L‖ ≤ 1 := by
      apply L.opNorm_le_bound zero_le_one
      intro y
      rw [one_mul]
      exact max_le (le_max_left ..)
        (((norm_smul_le r y.2).trans (mul_le_of_le_one_left (norm_nonneg _) hr)).trans
          (le_max_right ..))
    have he (y : P × R3) : (0, a) + L y = (y.1, φ q y.2) := by
      rw [hφ]
      exact Prod.ext (zero_add _) rfl
    rw [one_mul]
    change JetBoundAt _ _ _ (fun y : P × R3 => f (y.1, φ q y.2)) _ _
    simp_rw [← he]
    exact JetBoundAt.pull L (by rw [he]; exact hf _ (hm hx)) (mul_le_of_le_one_left hh hL)

variable (𝕜 X F G) in
/-- Contracting bilinear map that also respects the scalar field in its right slot. -/
structure Bil where
  map : X →L[ℝ] F →L[ℝ] G
  norm_le : ‖map‖ ≤ 1
  smul (c : 𝕜) (x y) : map x (c • y) = c • map x y

/-- Bounds for the coefficient to multiply a family by. -/
structure Coeff (m : Q → R3 → X) (v : Set (Q × R3)) (A w : ℝ) : Prop where
  nonneg : 0 ≤ A
  smooth : ContDiff ℝ ∞ (Function.uncurry m)
  jetAt {k : ℕ} {σ h : ℝ} : 2 ≤ σ → 0 ≤ h → h ≤ w →
    ∀ {q x}, (q, x) ∈ v → JetBoundAt k σ h (m q) x A

variable {v : Set (Q × R3)} {m : Q → R3 → X}

/-- Multiply a family by a coefficient; we can extend the output domain into
regions where the coefficient is identically zero. -/
theorem Family.mask (hK : Family 𝕜 K s u B w) (L : Bil 𝕜 X F G)
    (hm : Coeff m v A w)
    (hs : ∀ q x, (q, x) ∈ v → u ∈ 𝓝[v] (q, x) ∨ ∀ᶠ z in 𝓝 (q, x), m z.1 z.2 = 0) :
    Family 𝕜 (fun q f x => L.map (m q x) (K q f x)) s v (A * B) w := by
  have hp : ∀ q x, (q, x) ∈ v → (q, x) ∈ u ∨ m q x = 0 := by
    intro q x hx
    rcases hs q x hx with hu | he
    · exact .inl (mem_of_mem_nhdsWithin hx hu)
    · exact .inr he.self_of_nhds
  refine ⟨mul_nonneg hm.nonneg hK.nonneg, hK.width, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f g h q x hx
    rcases hp q x hx with hu | he
    · rw [hK.congr h hu]
    · simp [he]
  · intro f g hf hg q x hx
    rcases hp q x hx with hu | he
    · rw [hK.add hf hg hu, map_add]
    · simp [he]
  · intro f c hf q x hx
    rcases hp q x hx with hu | he
    · rw [hK.smul c hf hu, L.smul]
    · simp [he]
  · rintro f hf ⟨q, x⟩ hx
    rcases hs q x hx with hu | he
    · have hxf := hK.cont hf (q, x) (mem_of_mem_nhdsWithin hx hu)
      exact ((L.map.continuous.comp hm.smooth.continuous).continuousWithinAt).clm_apply
        (hxf.mono_of_mem_nhdsWithin hu)
    · apply ContinuousAt.continuousWithinAt
      refine (continuousAt_const (y := 0)).congr ?_
      filter_upwards [he] with z hz
      simp [hz]
  · intro f b hb hf h q x hx
    rcases hp q x hx with hu | he
    · refine (L.map.le_opNorm₂ _ _).trans ?_
      have hm' := (hm.jetAt (k := 0) le_rfl le_rfl hK.width hx).norm_le
      rw [mul_assoc A]
      exact mul_le_mul ((mul_le_of_le_one_left (norm_nonneg _) L.norm_le).trans hm')
        (hK.norm_le hb hf h hu) (norm_nonneg _) hm.nonneg
    · simpa [he] using mul_nonneg (mul_nonneg hm.nonneg hK.nonneg) hb
  · intro P _ _ n f p hn hf q x hx
    rcases hs q x hx with hu | he
    · exact ((L.map.contDiff.comp (hm.smooth.of_le hn)).contDiffAt.comp _
        (contDiffAt_id.fst.prodMk contDiffAt_id.snd.snd)).clm_apply
        (hK.smooth hn hf (mem_of_mem_nhdsWithin hx hu))
    · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
      have ht : Tendsto (fun z : Q × P × R3 => (z.1, z.2.2)) (𝓝 (q, p, x)) (𝓝 (q, x)) :=
        (continuous_fst.prodMk continuous_snd.snd).continuousAt
      filter_upwards [ht.eventually he] with z hz
      simp [param, hz]
  · intro P _ _ k σ h f b p hσ hh hw hb hf q x hx
    rcases hs q x hx with hu | he
    · rw [mul_assoc]
      exact JetBoundAt.bilin_one L.map L.norm_le (jetNorm_snd (hm.jetAt hσ hh hw hx) hh)
        (hK.jetAt hσ hh hw hb hf (mem_of_mem_nhdsWithin hx hu))
    · refine (JetBoundAt.zero.weaken (mul_nonneg (mul_nonneg hm.nonneg hK.nonneg) hb)).congr ?_
      have ht : Tendsto (fun z : P × R3 => (q, z.2)) (𝓝 (p, x)) (𝓝 (q, x)) :=
        (continuous_const.prodMk continuous_snd).continuousAt
      filter_upwards [ht.eventually he] with z hz
      simp [param, hz]

theorem Family.mult (hK : Family 𝕜 K s u B w) (L : Bil 𝕜 X F G)
    (hm : Coeff m u A w) :
    Family 𝕜 (fun q f x => L.map (m q x) (K q f x)) s u (A * B) w :=
  hK.mask L hm (fun _ _ _ => .inl self_mem_nhdsWithin)

/-- Integrate out a subset of parameters (or along a smooth map). -/
theorem Family.integral
    [MeasurableSpace X] [OpensMeasurableSpace X] {v : Set (P × R3)} {D : Set X}
    (hK : Family 𝕜 K s u A w)
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ] (hD : IsCompact D)
    (g : X → P → Q) (hg : ContDiff ℝ ∞ (Function.uncurry g))
    (hu : ∀ {q x}, (q, x) ∈ v → ∀ {t}, t ∈ D → (g t q, x) ∈ u) :
    Family 𝕜 (fun q f x => ∫ t in D, K (g t q) f x ∂μ) s v (μ.real D * A) w := by
  have hi : ∀ {f}, ContinuousOn f s → ∀ {q x}, (q, x) ∈ v →
      IntegrableOn (fun t => K (g t q) f x) D μ := by
    intro f hf q x hx
    refine ContinuousOn.integrableOn_compact hD ?_
    exact (hK.cont hf).comp ((hg.continuous.comp
      (continuous_id.prodMk continuous_const)).continuousOn.prodMk continuousOn_const)
        (fun _ => hu hx)
  refine ⟨mul_nonneg measureReal_nonneg hK.nonneg, hK.width, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f f' h q x hx
    exact setIntegral_congr_fun hD.measurableSet (fun _ ht => hK.congr h (hu hx ht))
  · intro f f' hf hf' q x hx
    rw [← integral_add (hi hf hx) (hi hf' hx)]
    exact setIntegral_congr_fun hD.measurableSet (fun _ ht => hK.add hf hf' (hu hx ht))
  · intro f c hf q x hx
    rw [← integral_smul]
    exact setIntegral_congr_fun hD.measurableSet (fun _ ht => hK.smul c hf (hu hx ht))
  · intro f hf
    refine continuousOn_compact_integral (g := fun t (z : P × R3) => K (g t z.1) f z.2) hD ?_
    exact (hK.cont hf).comp ((hg.continuous.comp
      (continuous_fst.prodMk continuous_snd.fst)).continuousOn.prodMk continuousOn_snd.snd)
      (fun _ h => hu h.2 h.1)
  · intro f b hb hf h q x hx
    rw [mul_assoc, mul_comm]
    exact norm_setIntegral_le_of_norm_le_const hD.measure_lt_top
      (fun _ ht => hK.norm_le hb hf h (hu hx ht))
  · intro P' _ _ n f p hn hf q x hx
    refine JointC.integral_contDiffAt
      (f := fun t (z : P × P' × R3) => param (K (g t z.1)) f z.2) μ ?_ hD hn
    intro t ht
    exact (hK.smooth hn hf (hu hx ht)).comp
      (f := fun z : X × P × P' × R3 => (g z.1 z.2.1, z.2.2)) (t, q, p, x)
      (((hg.of_le hn).contDiffAt.comp _
        (contDiffAt_id.fst.prodMk contDiffAt_id.snd.fst)).prodMk contDiffAt_id.snd.snd)
  · intro P' _ _ k σ h f b p hσ hh hw hb hf q x hx
    rw [mul_assoc]
    refine JointC.integral_jetAt_const (f := fun t => param (K (g t q)) f) μ ?_ hD
      (fun _ ht => hK.jetAt hσ hh hw hb hf (hu hx ht))
    intro t ht
    exact (hK.smooth (nat_le_infty k) (fun y hy => (hf y hy).smooth) (hu hx ht)).comp
      (f := fun z : X × P' × R3 => (g z.1 q, z.2)) (t, p, x)
      (((hg.of_le (nat_le_infty k)).contDiffAt.comp _
        (contDiffAt_id.fst.prodMk contDiffAt_const)).prodMk contDiffAt_id.snd)

theorem Family.unitIntegral {K : ℝ → (R3 → E) → R3 → F}
    (hK : Family 𝕜 K s (unitInterval ×ˢ t) A w) (hs : s.Nonempty) :
    On 𝕜 (fun f x => ∫ r in unitInterval, K r f x) s t A w := by
  have h := hK.integral (v := (univ : Set ℝ) ×ˢ t) volume (D := unitInterval) isCompact_Icc
    (fun r _ => r) contDiff_fst (fun hx _ hr => ⟨hr, hx.2⟩)
  have one : volume.real unitInterval = 1 := by simp [unitInterval]
  rw [one, one_mul] at h
  exact h.fixed hs 0 (fun _ hx => ⟨mem_univ _, hx⟩)

/-- Pointwise multiplication as an operator. -/
theorem on_mult (hw : 0 ≤ w) (hs : s.Nonempty) (L : Bil 𝕜 X E F)
    (m : R3 → X) (hA : 0 ≤ A) (hm : ContDiff ℝ ∞ m)
    (hj : ∀ {k : ℕ} {σ h : ℝ}, 2 ≤ σ → 0 ≤ h → h ≤ w → JetBoundOn k σ h m t A)
    (ht : ∀ x ∈ t, s ∈ 𝓝[t] x ∨ ∀ᶠ y in 𝓝 x, m y = 0) :
    On 𝕜 (fun f x => L.map (m x) (f x)) s t A w := by
  have h : Family 𝕜 (fun (_ : ℝ) (f : R3 → E) => f) s (univ ×ˢ s) 1 w :=
    Family.pull hw _ contDiff_snd (fun _ hx => hx.2)
      (fun _ _ _ => ⟨0, 1, by simp, fun _ => by simp⟩)
  have hc : Coeff (fun _ : ℝ => m) (univ ×ˢ t) A w :=
    ⟨hA, hm.comp contDiff_snd, fun hσ hh hw _ _ hx => hj hσ hh hw _ hx.2⟩
  rw [← mul_one A]
  refine (h.mask L hc ?_).fixed hs 0 (fun _ hx => ⟨mem_univ _, hx⟩)
  intro q x hx
  rcases ht x hx.2 with h | h
  · left
    rw [nhdsWithin_prod_eq]
    exact prod_mem_prod univ_mem h
  · right
    exact (continuous_snd.tendsto (q, x)).eventually h

variable {L M : (R3 → E) → R3 → F}

theorem On.smooth (hL : On 𝕜 L s t A w) {n f} (hn : n ≤ ∞) (hf : C n f s) :
    C n (L f) t := by
  intro x hx
  have h := hL.smooth_param (f := fun z => f z.2) hn
    (fun z hz => (hf _ hz.2).comp _ contDiffAt_id.snd) ((0 : ℝ), x) ⟨mem_univ _, hx⟩
  exact h.comp x (contDiffAt_const.prodMk contDiffAt_id)

theorem On.jetOn (hL : On 𝕜 L s t A w) {k σ h f b}
    (hσ : 2 ≤ σ) (hh : 0 ≤ h) (hw : h ≤ w) (hf : JetBoundOn k σ h f s b) :
    JetBoundOn k σ h (L f) t (A * b) := by
  intro x hx
  have h := hL.jetOn_param (f := fun z => f z.2) hσ hh hw
    (fun z hz => jetNorm_snd (hf _ hz.2) hh) ((0 : ℝ), x) ⟨mem_univ _, hx⟩
  exact h.precomp (ContinuousLinearMap.inr ℝ ℝ R3)
    (mul_le_of_le_one_left hh (ContinuousLinearMap.norm_inr_le_one ..))

theorem On.contDiff {f} {n : ℕ∞ω} (hL : On 𝕜 L s univ A w)
    (hn : n ≤ ∞) (hf : C n f s) :
    ContDiff ℝ n (L f) :=
  contDiff_iff_contDiffAt.mpr fun x => hL.smooth hn hf x trivial

theorem On.global {f} {n : ℕ∞ω} (hL : On 𝕜 L s univ A w)
    (hn : n ≤ ∞) (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (L f) :=
  hL.contDiff hn fun _ _ => hf.contDiffAt

theorem On.eq_zero {f} (hL : On 𝕜 L s t A w) (hf : s.EqOn f 0) :
    t.EqOn (L f) 0 :=
  (hL.congr hf).trans (by simpa using hL.smul (f := 0) 0 continuousOn_const)

theorem On.comp {z : Set R3} {M : (R3 → F) → R3 → G}
    (hM : On 𝕜 M t z A w) (hL : On 𝕜 L s t B w) :
    On 𝕜 (fun f => M (L f)) s z (A * B) w where
  congr h := hM.congr (hL.congr h)
  add hf hg := (hM.congr (hL.add hf hg)).trans (hM.add (hL.cont hf) (hL.cont hg))
  smul c hf := (hM.congr (hL.smul c hf)).trans (hM.smul c (hL.cont hf))
  cont hf := hM.cont (hL.cont hf)
  norm_le hf hb := by
    rw [mul_assoc]
    exact hM.norm_le (hL.cont hf) (hL.norm_le hf hb)
  smooth_param hn hf := hM.smooth_param hn (hL.smooth_param hn hf)
  jetOn_param hσ hh hw hf := by
    rw [mul_assoc]
    exact hM.jetOn_param hσ hh hw (hL.jetOn_param hσ hh hw hf)

theorem On.plus (hL : On 𝕜 L s t A w) (hM : On 𝕜 M s t B w) :
    On 𝕜 (fun f x => L f x + M f x) s t (A + B) w where
  congr h _ hx := congrArg₂ _ (hL.congr h hx) (hM.congr h hx)
  add hf hg _ hx := (congrArg₂ _ (hL.add hf hg hx) (hM.add hf hg hx)).trans
    (add_add_add_comm ..)
  smul {f} c hf x hx := (congrArg₂ _ (hL.smul c hf hx) (hM.smul c hf hx)).trans
    (smul_add c (L f x) (M f x)).symm
  cont hf := (hL.cont hf).add (hM.cont hf)
  norm_le hf hb x hx := by
    rw [add_mul]
    exact (norm_add_le ..).trans (add_le_add (hL.norm_le hf hb x hx) (hM.norm_le hf hb x hx))
  smooth_param hn hf x hx := (hL.smooth_param hn hf x hx).add (hM.smooth_param hn hf x hx)
  jetOn_param hσ hh hw hf := by
    rw [add_mul]
    exact (hL.jetOn_param hσ hh hw hf).add (hM.jetOn_param hσ hh hw hf)

theorem On.restrict {z : Set R3} (hL : On 𝕜 L s t A w) (hz : z ⊆ t) : On 𝕜 L s z A w where
  congr h _ hx := hL.congr h (hz hx)
  add hf hg _ hx := hL.add hf hg (hz hx)
  smul c hf _ hx := hL.smul c hf (hz hx)
  cont hf := (hL.cont hf).mono hz
  norm_le hf hb x hx := hL.norm_le hf hb x (hz hx)
  smooth_param hn hf x hx := hL.smooth_param hn hf x ⟨hx.1, hz hx.2⟩
  jetOn_param hσ hh hw hf x hx := hL.jetOn_param hσ hh hw hf x ⟨hx.1, hz hx.2⟩

theorem On.shrink (hL : On 𝕜 L s t A w) (hw : h ≤ w) : On 𝕜 L s t A h :=
  { hL with
    jetOn_param := fun hσ hh h' => hL.jetOn_param hσ hh (h'.trans hw) }

theorem On.weaken (hL : On 𝕜 L s t A w) (hs : s.Nonempty) (h : A ≤ B) :
    On 𝕜 L s t B w :=
  { hL with
    norm_le := fun hf hb x hx => (hL.norm_le hf hb x hx).trans (mul_le_mul_of_nonneg_right h
      ((norm_nonneg _).trans (hb _ hs.choose_spec)))
    jetOn_param := fun hσ hh hw hf x hx =>
      (hL.jetOn_param hσ hh hw hf x hx).weaken
        (mul_le_mul_of_nonneg_right h (hf (x.1, hs.choose) ⟨hx.1, hs.choose_spec⟩).nonneg) }

variable (𝕜 F) in
def scalar : Bil 𝕜 ℝ F F where
  map := ContinuousLinearMap.lsmul ℝ ℝ
  norm_le := ContinuousLinearMap.opNorm_lsmul_le
  smul c x y := smul_comm x c y

end SolenoidalCutoff.Bog

end

end OAI.Analysis.DifferentialForms
