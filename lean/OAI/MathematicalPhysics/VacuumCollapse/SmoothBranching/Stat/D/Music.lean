module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.MusicAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.WickWickAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Wave.Polar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Music.MusicTests
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StatCNice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Thin
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Mass.Sail
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.DRowFacts
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Packing
import Mathlib.Analysis.Convex.Cone.Extension
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow

/-!
# Realization of short segment tests (V.D)

The input used here is deterministic covariance information (`Pulse`):
row costs, decorrelation along a segment, stability of covariance.

For a single segment in a suitable mesh, the mean column row is
small in ℓ²: expand the square, using decorrelation away from a small
interval around the diagonal parameter. Likewise the mean tensor
square row. Thus Wick realization in the Gaussian filter on nets gives
small means of the realized readings (for products, after subtracting
the mean covariance on that segment). Stability and perturbation
control give `Music`; we unwind dyadic rescaling using repeatability of
the *realization* (no periodization property needed for the columns).
`draw` is the realization result.

In the second part of this file, we derive the covariance properties,
integrating plane modes, and complete `MusicAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Music

set_option autoImplicit false

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix FilterAll Ultra.Grow

section

open Ultra Cyl Render Filter Set MeasureTheory
open Freq (N)
open scoped FastInstances
sb_fix_matrix

/-! ## A mean

Since we don't even require regularity of individual columns,
use here a positive extension of integration.
-/

local notation "J" => Icc (0 : ℝ) 1
local notation "ν" => volume.restrict (Ioc (0 : ℝ) 1)

theorem exists_mean :
    ∃ M : (ℝ → ℝ) →ₗ[ℝ] ℝ,
      (∀ f, Integrable f ν → M f = ∫ t, f t ∂ν) ∧
      (∀ f g, Integrable g ν → (∀ t ∈ J, |f t| ≤ g t) → |M f| ≤ ∫ t, g t ∂ν) := by
  let B : Submodule ℝ (ℝ → ℝ) :=
    { carrier := {f | ∃ g, Integrable g ν ∧ ∀ t ∈ J, |f t| ≤ g t}
      zero_mem' := ⟨0, integrable_zero .., fun _ _ => by simp⟩
      add_mem' := by
        rintro f f' ⟨g, hg, h⟩ ⟨g', hg', h'⟩
        exact ⟨_, hg.add hg', fun t ht => (abs_add_le ..).trans (add_le_add (h t ht) (h' t ht))⟩
      smul_mem' := by
        rintro a f ⟨g, hg, h⟩
        exact ⟨_, hg.const_mul |a|, fun t ht => by
          rw [Pi.smul_apply, smul_eq_mul, abs_mul]
          exact mul_le_mul_of_nonneg_left (h t ht) (abs_nonneg _)⟩ }
  have mem {g} (hg : Integrable g ν) : g ∈ B :=
    ⟨_, hg.norm, fun _ _ => le_rfl⟩
  let cone : PointedCone ℝ B :=
    { carrier := {f | ∀ t ∈ J, 0 ≤ f.val t}
      zero_mem' := fun _ _ => le_rfl
      add_mem' := fun h h' t ht => add_nonneg (h t ht) (h' t ht)
      smul_mem' := fun a _ h t ht => mul_nonneg a.property (h t ht) }
  let p : B →ₗ.[ℝ] ℝ :=
    ⟨ { carrier := {f | Integrable f.val ν}
        zero_mem' := integrable_zero ..
        add_mem' := fun h h' => Integrable.add h h'
        smul_mem' := fun a _ h => Integrable.smul a h },
      { toFun := fun f => ∫ t, f.val.val t ∂ν
        map_add' := fun f g => integral_add f.property g.property
        map_smul' := fun a f => integral_smul a f.val.val } ⟩
  have pos (f : p.domain) (h : f.val ∈ cone) : 0 ≤ p f := by
    exact integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Ioc).mono fun t ht =>
      h t ⟨ht.1.le, ht.2⟩)
  have dense (y : B) : ∃ x : p.domain, x.val + y ∈ cone := by
    obtain ⟨g, hg, h⟩ := y.property
    exact ⟨⟨⟨g, mem hg⟩, hg⟩, fun t ht => neg_le_iff_add_nonneg'.mp (abs_le.mp (h t ht)).1⟩
  obtain ⟨m, e, r⟩ := riesz_extension cone p pos dense
  obtain ⟨M, rfl⟩ := m.exists_extend
  have exact' f (hf : Integrable f ν) : M f = ∫ t, f t ∂ν := e ⟨⟨f, mem hf⟩, hf⟩
  refine ⟨M, exact', fun f g hg h => ?_⟩
  have hf : f ∈ B := ⟨g, hg, h⟩
  have p₁ : 0 ≤ M (g - f) :=
    r ⟨_, B.sub_mem (mem hg) hf⟩ fun t ht => sub_nonneg.mpr (abs_le.mp (h t ht)).2
  have p₂ : 0 ≤ M (g + f) :=
    r ⟨_, B.add_mem (mem hg) hf⟩ fun t ht => neg_le_iff_add_nonneg'.mp (abs_le.mp (h t ht)).1
  rw [map_sub] at p₁
  rw [map_add] at p₂
  rw [← exact' g hg]
  exact abs_le.mpr ⟨neg_le_iff_add_nonneg'.mpr p₂, sub_nonneg.mp p₁⟩

def listen := exists_mean.choose

theorem listen_eq {f} (h : ContinuousOn f J) :
    listen f = ∫ t, f t ∂ν :=
  exists_mean.choose_spec.1 _ (h.integrableOn_Icc.mono_set Ioc_subset_Icc_self)

theorem local_bound (f : ℝ → ℝ) {C ε s d : ℝ} (hc : 0 < C) (he : 0 < ε) (hd : 0 ≤ d)
    (h : ∀ t ∈ J, |f t| ≤ C)
    (g : ∀ t, t ∈ J ∧ d ≤ |t - s| → |f t| ≤ ε) :
    |listen f| ≤ ε + 2 * d * C := by
  let S := Icc (s-d) (s+d)
  have i := (integrable_const (μ := ν) C).indicator (s := S) measurableSet_Icc
  refine (exists_mean.choose_spec.2 f _
    ((integrable_const ε).add i) ?_).trans ?_
  · intro t ht
    rw [Pi.add_apply]
    by_cases ht' : t ∈ S
    · rw [indicator_of_mem ht']
      exact (h t ht).trans (le_add_of_nonneg_left he.le)
    · rw [indicator_of_notMem ht', add_zero]
      refine g t ⟨ht, le_of_not_ge fun bad => ht' ?_⟩
      exact ⟨by linarith only [(abs_le.mp bad).1], by linarith only [(abs_le.mp bad).2]⟩
  · simp only [Pi.add_apply]
    rw [integral_add (integrable_const _) i, integral_indicator measurableSet_Icc, setIntegral_const C]
    have vol : (ν).real S ≤ 2 * d := by
      rw [Measure.real, Measure.restrict_apply measurableSet_Icc]
      refine (measureReal_mono (μ := volume) inter_subset_left isCompact_Icc.measure_lt_top.ne).trans ?_
      rw [Real.volume_real_Icc_of_le (by linarith)]
      linarith
    exact add_le_add (by simp) (mul_le_mul_of_nonneg_right vol hc.le)

variable [Freq]

theorem listen_small_near {f : Hy (ℝ → ℝ)} (s d : Hy ℝ)
    (hd : Ev (0 ≤ d)) (sd : d ≺ₛ 1)
    (h : ∀ t : Hy ℝ, Ev (t ∈ J) → f t ≲ₛ 1)
    (g : ∀ t : Hy ℝ, Ev (t ∈ J) → Ev (d ≤ |t - s|) → f t ≺ₛ 1) :
    listen f ≺ₛ 1 := by
  obtain ⟨C, b, p, e⟩ := subpow.uniform (· ∈ J) f (fun _ => 1) h
  obtain ⟨r, l, q, a⟩ := subpow.uniform_little (fun t => t ∈ J ∧ d ≤ |t - s|) f (fun _ => 1)
    (fun t m => Or.inr (g t (ev_and.mp m).1 (ev_and.mp m).2))
  simp only [abs_one, mul_one] at e a
  have v : Ev (|listen f| ≤ r + 2 * d * C) :=
    filter_all _i => local_bound _ ¡p ¡q ¡hd ¡e ¡a
  fgrow [v, l, sd, subpow.bound_one.mpr b]

theorem listen_small {f : Hy (ℝ → ℝ)}
    (h : ∀ t : Hy ℝ, Ev (t ∈ J) → f t ≺ₛ 1) : listen f ≺ₛ 1 :=
  listen_small_near 0 0 (.of_forall le_rfl) (by fgrow []) (fun t m => by fgrow [h t m])
    (fun t m _ => h t m)

def row {I : Type} (f : ℝ → I → ℝ) : I → ℝ :=
  fun i => listen (fun t => f t i)

omit [Freq] in
theorem dot_row {I : Type} [Fintype I] (x : I → ℝ) (f : ℝ → I → ℝ) :
    x ⬝ᵥ row f = listen (fun t => x ⬝ᵥ f t) := by
  have : (fun t => x ⬝ᵥ f t) = ∑ i, x i • (fun t => f t i) := by
    funext t
    rw [Finset.sum_apply]
    rfl
  rw [this, map_sum]
  simp only [map_smul]
  rfl

structure Beats {I : Hy Type} [∀ [UIdx], Fintype I]
    (δ : Hy ℝ) (f : Family (ℝ → I → ℝ)) : Prop where
  low : Ev (0 ≤ δ)
  small : δ ≺ₛ 1
  bound {s t : Hy ℝ} : Ev (s ∈ J) → Ev (t ∈ J) → f s ⬝ᵥ f t ≲ₛ 1
  decay {s t : Hy ℝ} : Ev (s ∈ J) → Ev (t ∈ J) → Ev (δ ≤ |t - s|) → f s ⬝ᵥ f t ≺ₛ 1

def duet {I : Type} (x y : I → ℝ) : I × I → ℝ := fun p => x p.1 * y p.2

omit [Freq] in
theorem duet_dot {I : Type} [Fintype I] (x y z w : I → ℝ) :
    duet x y ⬝ᵥ duet z w = (x ⬝ᵥ z) * (y ⬝ᵥ w) := by
  simp only [dotProduct, duet, Fintype.sum_prod_type, Finset.sum_mul]
  simp only [Finset.mul_sum]
  simp only [mul_mul_mul_comm]

section

variable {I : Hy Type} [∀ [UIdx], Fintype I]
    {f g : Family (ℝ → I → ℝ)} {δ δ' : Hy ℝ}

theorem Beats.times (h : Beats δ f) (h' : Beats δ' g) :
    Beats δ (fun t => duet (f t) (g t)) where
  low := h.low
  small := h.small
  bound hs ht := by simp only [duet_dot]; fgrow [h.bound hs ht, h'.bound hs ht]
  decay hs ht d := by simp only [duet_dot]; fgrow [h.decay hs ht d, h'.bound hs ht]

theorem Beats.cost (h : Beats δ f) : row f ⬝ᵥ row f ≺ₛ 1 := by
  conv_lhs =>
    ext
    rw [dot_row]
  refine listen_small fun s hs => ?_
  conv_lhs =>
    ext
    rw [dotProduct_comm, dot_row]
  exact listen_small_near s δ h.low h.small (fun _ => h.bound hs) (fun _ => h.decay hs)

end

/-! ## Wick testing the mean -/

omit [Freq] in
theorem listen_eval {I K : Type} [Fintype I] [Fintype K] {d : ℕ}
    (e : I ≃ (Fin d → K)) (g : K → ℝ) (f : ℝ → I → ℝ) :
    listen (fun t => wickEval e g (f t)) = wickEval e g (row f) := by
  have r : (fun t => wickEval e g (f t)) = wickEval e g (fun i t => f t i) :=
    funext fun _ => (wickEval_pi _ _ (fun i t => f t i) _).symm
  rw [r, map_wickEval]
  rfl

omit [Freq] in
theorem dot_ball {I : Type} [Fintype I] (x : I → ℝ) :
    Micro.Ball 1 (fun i => (x i : ℂ)) (Real.sqrt (x ⬝ᵥ x)) := by
  refine ⟨Real.sqrt_nonneg _, fun s => ?_⟩
  rw [Real.sq_sqrt (show 0 ≤ x ⬝ᵥ x from Finset.sum_nonneg fun _ _ => mul_self_nonneg _)]
  apply (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun _ _ _ => sq_nonneg _)).trans
  simp [dotProduct, ← pow_two]

section

open Micro

variable [MaskTheory] [WickTheory]

theorem listen_hp {K I P : Hy Type} [∀ [UIdx], Fintype K] [∀ [UIdx], Fintype I]
    {d : ℕ} (e : Family (I ≃ (Fin d → K))) (x : Family (P → ℝ → I → ℝ))
    {D : Hy ℝ} (hd : D ≲ₛ 1) :
    ∀ᶠ z in gaussNet K D P, ∀ δ, Beats δ (x z.1) →
      listen (fun t => wickEval e z.2 (x z.1 t)) ≺ₛ 1 := by
  simp only [listen_eval]
  filter_upwards [gaussNet.of_bound D (fun p g => wickEval e g (row (x p)))] with z hz δ beat
  let v : Family (I → ℝ) := row (x z.1)
  let A : Hy ℝ := Real.sqrt (v ⬝ᵥ v)
  have h : Open subpow (mask false) (fun _ : Unit => fun i => (v i : ℂ)) A :=
    (MaskOBd.single_iff.mpr (RBall.of_ball (.of_forall (dot_ball _)))).const
  have b : wickEval e z.2 v ≲ₛ A * Real.sqrt (max 1 D)^d := by
    refine hz ?_
    filter_upwards [h.wickEval e (D := D)] with g hg
    have eq : Ev (‖wickEval e g (fun i => (v i : ℂ))‖ = |wickEval e g v|) :=
      filter_all _i => by
        rw [← Real.norm_eq_abs, ← Complex.norm_real]
        exact congrArg norm (map_wickEval Complex.ofRealCLM.toLinearMap e g v).symm
    fgrow [hg (), eq]
  have c : v ⬝ᵥ v ≺ₛ 1 := beat.cost
  change wickEval e z.2 v ≺ₛ 1
  unfold A at b
  have t : Real.sqrt (max 1 D)^d ≲ₛ 1 := by
    have m : Ev (1 ≤ max 1 D ∧ max 1 D ≤ 1 + |D|) :=
      .of_forall ⟨le_max_left .., max_le (le_add_of_nonneg_right (abs_nonneg _))
        ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one))⟩
    simpa using (show Real.sqrt (max 1 D) ≲ₛ 1 by
      fgrow [hd, (ev_and.mp m).1, (ev_and.mp m).2]).pow d
  fgrow [b, c, t]

end

/-! ## Covariance condition -/

local notation "X" => V 4
local notation "K" => NoiseSlot
local notation "W" => N ^ (-0.9999 : ℝ)
local notation "Z" => N ^ (-0.08 : ℝ)

open Mass (sample combo)

section

def gram {Ω : Type} [Fintype Ω] (n : ℝ) (A : Ω → Tensor)
    (i j : JetIx) (x b : X) : ℝ :=
  sample n A x i ⬝ᵥ sample n A (x+b) j

/-- The covariance properties we will use. -/
structure Pulse (A : Family (K → Tensor)) : Prop where
  bound (i j : JetIx) {x b : Hy X} : Ev (x ≠ 0) → ‖b‖ ≲ₛ ‖x‖ * W →
    gram N A i j x b ≲ₛ 1
  fade (i j : JetIx) {x b : Hy X} : Ev (x ≠ 0) → ‖b‖ ≲ₛ ‖x‖ * W →
    ‖x‖ / N ≺ₛ ‖b‖ → gram N A i j x b ≺ₛ 1
  hold (i j : JetIx) {x y b : Hy X} : Ev (x ≠ 0) → ‖b‖ ≲ₛ ‖x‖ * W →
    ‖y - x‖ ≲ₛ ‖x‖ * Z →
    gram N A i j x b - gram N A i j y b ≺ₛ 1

end

/-! ## Decorrelation along a segment -/

theorem pace : Ev (0 < N) ∧ 1 ≺ₛ N := ⟨Freq.huge.pos, Freq.large⟩

structure Track (r : Hy ℝ) (x v : Hy X) : Prop where
  pos : Ev (0 < r)
  base : ‖x‖ ≐ₛ r
  step : ‖v‖ ≲ₛ r * W
  length : r / N ≺ₛ ‖v‖

variable {x y v b : Hy X} {r s t : Hy ℝ}
variable {A : Family (K → Tensor)}

theorem Track.ne (h : Track r x v) : Ev (x ≠ 0) := by
  have p : Ev (0 < ‖x‖) := by vgrow [h.pos, h.base]
  exact p.mono fun e => norm_pos_iff.mp e

theorem Track.near (h : Track r x v) (hy : ‖y - x‖ ≺ₛ r) : Track r y v :=
  { h with base := by vgrow! [hy, h.base] }

theorem Track.here (h : Track r x v) (ht : Ev (t ∈ J)) : Track r (x + t • v) v :=
  h.near (by simp only [mem_Icc] at ht; simp only [add_sub_cancel_left]; vgrow [pace, h.pos, ht, h.step])

theorem Track.offset (h : Track r x v) (hb : ‖b‖ ≲ₛ r * W) :
    Track r (x+b) v :=
  h.near (by simp only [add_sub_cancel_left]; vgrow [pace, h.pos, hb])

def key (r : ℝ) (n : ℝ) (v : X) := Real.sqrt (r / n / ‖v‖)

theorem Pulse.beats (h : Pulse A) (p : Track r x v) (i : JetIx) :
    Beats (key r N v) (fun t => sample N A (x + t • v) i) := by
  have eq (n : ℝ) {Ω : Type} [Fintype Ω] (A : Ω → Tensor) (x v : X) (s t : ℝ) :
      sample n A (x+s • v) i ⬝ᵥ sample n A (x+t • v) i =
      gram n A i i (x+s • v) ((t-s) • v) := by
    rw [gram, add_assoc, ← add_smul, add_sub_cancel]
  have b {s t : Hy ℝ} (hs : Ev (s ∈ J)) (ht : Ev (t ∈ J)) :
      ‖(t-s) • v‖ ≲ₛ ‖x+s • v‖ * W := by
    have at_s := (p.here hs).base
    simp only [mem_Icc] at hs ht
    vgrow [hs, ht, p.step, at_s]
  constructor
  · exact .of_forall (Real.sqrt_nonneg _)
  · unfold key; vgrow [p.length]
  · intro s t hs ht
    simp only [eq]
    exact h.bound i i (p.here hs).ne (b hs ht)
  · intro s t hs ht d
    simp only [eq]
    refine h.fade i i (p.here hs).ne (b hs ht) ?_
    unfold key at d
    vgrow [d, p.length, (p.here hs).base, p.pos, pace]

/-! ## Wick realization on segment nets -/

def one (n : ℝ) (a : Tensor) (i : JetIx) (x v : X) :=
  listen (fun t => read n a i (x+t • v))

def two (n : ℝ) (a : Tensor) (i j : JetIx) (x v b : X) :=
  listen (fun t => read n a i (x+t • v) * read n a j (x+t • v+b))

def center {Ω : Type} [Fintype Ω] (n : ℝ) (A : Ω → Tensor) (i j : JetIx) (x v b : X) :=
  listen (fun t => gram n A i j (x+t • v) b)

/-- Desired estimates at one mesh segment, centered. -/
def Spot (A : Family (K → Tensor)) (a : Hy Tensor) (x v b : Hy X) :=
  ∀ r : Hy ℝ, Track r x v → ‖b‖ ≲ₛ r * W →
    (∀ i : JetIx, one N a i x v ≺ₛ 1) ∧
    (∀ i j : JetIx, two N a i j x v b - center N A i j x v b ≺ₛ 1)

section

variable [WickTheory]

omit [Freq] in
theorem read_combo {Ω : Type} [Fintype Ω] (n : ℝ) (A : Ω → Tensor)
    (g : Ω → ℝ) (i : JetIx) (x : X) :
    read n (combo A g) i x = wick1 g (sample n A x i) := by
  let L : Tensor →ₗ[ℝ] ℝ :=
    { toFun := fun a => read n a i x
      map_add' := by simp [read, Mass.jetS, jPhys_add, Jets.scale_add, mul_add]
      map_smul' := by simp [read, Mass.jetS, jPhys_smul, Jets.scale_smul, mul_left_comm] }
  rw [combo, ← wick1_apply]
  exact map_wickEval L slots1 g A

omit [Freq] in
theorem two_center {Ω : Type} [Fintype Ω] (n : ℝ) (A : Ω → Tensor)
    (g : Ω → ℝ) (i j : JetIx) (x v b : X) :
    two n (combo A g) i j x v b - center n A i j x v b =
      listen (fun t => wick2 g (duet
        (sample n A (x+t • v) i) (sample n A (x+t • v+b) j))) := by
  rw [two, center, ← map_sub]
  refine congrArg listen (funext fun t => ?_)
  rw [Pi.sub_apply, sub_eq_iff_eq_add, read_combo, read_combo]
  exact wick_mul11 (LinearMap.mul ℝ ℝ) _ _ _

theorem hp [MaskTheory] {D : Hy ℝ} (hd : D ≲ₛ 1) :
    ∀ᶠ z in gaussNet K D ((K → Tensor) × X × X × X),
      Pulse z.1.1 → Spot z.1.1 (combo z.1.1 z.2) z.1.2.1 z.1.2.2.1 z.1.2.2.2 := by
  let f (i : JetIx) : Family (((K → Tensor) × X × X × X) → ℝ → K → ℝ) :=
    fun z t => sample N z.1 (z.2.1 + t • z.2.2.1) i
  let g (i j : JetIx) : Family (((K → Tensor) × X × X × X) → ℝ → K × K → ℝ) :=
    fun z t => duet (f i z t) (sample N z.1 (z.2.1 + t • z.2.2.1 + z.2.2.2) j)
  filter_upwards [
    eventually_all.mpr (fun i => listen_hp slots1 (f i) hd),
    eventually_all.mpr (fun i => eventually_all.mpr fun j => listen_hp slots2 (g i j) hd)]
    with z h k pulse r p b
  constructor
  · intro i
    simp only [one, read_combo]
    exact h i _ (pulse.beats p i)
  · intro i j
    simp only [two_center]
    refine k i j _ ((pulse.beats p i).times (δ' := key r N z.1.2.2.1) ?_)
    simpa only [add_right_comm] using pulse.beats (p.offset b) j

end

/-! ## Stability under mesh perturbation -/

theorem tiny_move {f : Hy (X → ℝ)} (hf : CNice subpow N 1 f) (p : Track r x v)
    (hy : ‖y-x‖ ≺ₛ r / N) : f y - f x ≺ₛ 1 := by
  have at_t (t : Hy ℝ) (ht : Ev (t ∈ J)) : Track r (x+t • (y-x)) v :=
    p.near (by simp only [mem_Icc] at ht; simp; vgrow [ht, hy, pace])
  have d : Ev (∀ t ∈ J, HasDerivAt (fun s => f (x+s • (y-x)))
      (fderiv ℝ f (x+t • (y-x)) (y-x)) t) := by
    refine ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_
    filter_upwards [(at_t t ht).ne, hf.cd (by fgrow [pace]) 1] with _ hne hc
    exact ((hc.contDiffAt hne).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (by
      simpa using ((hasDerivAt_id' t).smul_const (y-x)).const_add x)
  obtain ⟨t, h⟩ := ev_exists.mp (d.mono fun d => exists_hasDerivAt_eq_slope _ _ zero_lt_one
    (fun s hs => (d s hs).continuousAt.continuousWithinAt)
    (fun s hs => d s (Ioo_subset_Icc_self hs)))
  let z : Hy X := x+t • (y-x)
  obtain ⟨ht, e⟩ := ev_and.mp h
  have q : Track r z v := at_t _ (ht.mono fun h => Ioo_subset_Icc_self h)
  have m : rad z ≐ₛ r := by vgrow [Pay.rad_same (b := subpow) z, q.base]
  have cost := ((hf.niceAt q.ne).fderiv (by vgrow [m, p.pos, pace])).val
  simp [-map_sub] at e
  change Ev (fderiv ℝ f z (y-x) = f y - f x) at e
  have b : Ev (|f y - f x| ≤ ‖fderiv ℝ f z‖ * ‖y-x‖) :=
    filter_all _i => by rw [← ¡e]; exact (fderiv ℝ f z).le_opNorm _
  vgrow [hy, m, p.pos, pace, b, cost]

variable {a : Hy Tensor}

theorem read_nice (ha : CNice subpow N N⁻¹ a) (i : JetIx) :
    CNice subpow N 1 (read N a i) :=
  ((((ha.phys_gen (ε := N⁻¹) Freq.large.bound (.refl _)
    (by fgrow [pace]) (by fgrow [pace])).apply i).const_smul (.refl N)).mono (by fgrow [pace]))

theorem little_trans {a b c : Hy ℝ} (h : a - b ≺ₛ 1) (k : b - c ≺ₛ 1) : a - c ≺ₛ 1 := by
  have e : (a-b) + (b-c) ≺ₛ 1 := by fgrow [h, k]
  simpa only [sub_add_sub_cancel] using e

theorem little_symm {a b : Hy ℝ} (h : a - b ≺ₛ 1) : b - a ≺ₛ 1 := by
  simpa only [neg_sub] using (show -(a-b) ≺ₛ 1 by fgrow [h])

/-- On-mesh estimates applied just off-mesh: keep the center from on mesh. -/
theorem Spot.extend {x' v' b' : Hy X} (spot : Spot A a x' v' b')
    (ha : CNice subpow N N⁻¹ a) (p : Track r x v) (hb : ‖b‖ ≲ₛ r * W)
    (dx : ‖x'-x‖ ≺ₛ r/N) (dv : ‖v'-v‖ ≺ₛ r/N) (db : ‖b'-b‖ ≺ₛ r/N) :
    Track r x' v' ∧ ‖b'‖ ≲ₛ r * W ∧
    (∀ i : JetIx, one N a i x v ≺ₛ 1) ∧
    (∀ i j : JetIx, two N a i j x v b - center N A i j x' v' b' ≺ₛ 1) := by
  have p' : Track r x' v' :=
    ⟨p.pos, (p.near (by vgrow [dx, pace])).base, by vgrow! [p.step, dv, p.pos, pace],
      by vgrow! [p.length, dv]⟩
  have hb' : ‖b'‖ ≲ₛ r * W := by vgrow! [db, hb, p.pos, pace]
  have move (t : Hy ℝ) (ht : Ev (t ∈ J)) : ‖x'+t • v' - (x+t • v)‖ ≺ₛ r/N := by
    simp only [mem_Icc] at ht
    simp only [add_sub_add_comm, ← smul_sub]
    vgrow [dx, dv, ht]
  obtain ⟨s₁, s₂⟩ := spot r p' hb'
  refine ⟨p', hb', ?_, ?_⟩
  · intro i
    have h : one N a i x' v' - one N a i x v ≺ₛ 1 := by
      simp only [one, ← map_sub]
      exact listen_small fun t ht => tiny_move (read_nice ha i) (p.here ht) (move t ht)
    vgrow! [h, s₁ i]
  · intro i j
    have h : two N a i j x' v' b' - two N a i j x v b ≺ₛ 1 := by
      simp only [two, ← map_sub]
      refine listen_small fun t ht => ?_
      have move₂ : ‖x'+t • v'+b' - (x+t • v+b)‖ ≺ₛ r/N := by
        conv_lhs =>
          ext
          rw [add_sub_add_comm]
        vgrow [db, move t ht]
      have hi := read_nice ha i
      have hj := read_nice ha j
      have eq (a b c d : ℝ) : a*b-c*d = a*(b-d)+(a-c)*d := by ring
      simp only [Pi.sub_apply, eq]
      vgrow [tiny_move hi (p.here ht) (move t ht), tiny_move hj ((p.here ht).offset hb) move₂,
        hi.val (x'+t • v'), hj.val (x+t • v+b)]
    exact little_trans (little_symm h) (s₂ i j)

theorem Pulse.center (h : Pulse A) (p : Track r x v) (hb : ‖b‖ ≲ₛ r * W)
    (d : ‖y-x‖ ≲ₛ r * Z) (i j : JetIx) :
    center N A i j x v b - center N A i j y v b ≺ₛ 1 := by
  simp only [Music.center, ← map_sub]
  refine listen_small fun t ht => ?_
  have q := p.here ht
  exact h.hold i j q.ne (by vgrow [hb, q.base])
    (by simp only [add_sub_add_right_eq_sub]; vgrow [d, q.base])

/-! ## On one shell -/

def Suite (a : Hy Tensor) (r : Hy ℝ) :=
  ∀ x y v b : Hy X, Track r x v → ‖b‖ ≲ₛ r * W → ‖y-x‖ ≲ₛ r * Z →
    (∀ i : JetIx, one N a i x v ≺ₛ 1) ∧
    ∀ i j : JetIx, two N a i j x v b - two N a i j y v b ≺ₛ 1

theorem shell (h : Pulse A) (ha : CNice subpow N N⁻¹ a)
    (S : Hy X → Prop) -- predicate on external mesh points
    (cov : ∀ x : Hy X, ‖x‖ ≲ₛ r → ∃ z : Hy X, S z ∧ ‖z-x‖ ≺ₛ r/N)
    (spot : ∀ x v b : Hy X, S x → S v → S b → Spot A a x v b) :
    Suite a r := by
  intro x y v b p hb d
  have q : Track r y v := p.near (by vgrow [d, p.pos, pace])
  obtain ⟨x', sx, dx⟩ := cov x p.base.1
  obtain ⟨y', sy, dy⟩ := cov y q.base.1
  obtain ⟨v', sv, dv⟩ := cov v (by vgrow [p.step, pace])
  obtain ⟨b', sb, db⟩ := cov b (by vgrow [hb, pace])
  obtain ⟨p', hb', h₁, hx⟩ := (spot _ _ _ sx sv sb).extend ha p hb dx dv db
  have hy := ((spot _ _ _ sy sv sb).extend ha q hb dy dv db).2.2.2
  have d' : ‖y'-x'‖ ≲ₛ r * Z := by
    have e : Ev (y'-x' = (y'-y)+(y-x)-(x'-x)) := filter_all _i => by abel
    vgrow [e, dx, dy, d, pace]
  exact ⟨h₁, fun i j => little_trans (hx i j)
    (little_trans (h.center p' hb' d' i j) (little_symm (hy i j)))⟩

theorem mesh :
    ∃ S : Hy (Finset X), ↑S.card ≲[poly] 1 ∧
      ∀ r : Hy ℝ, Ev (0 < r) → ∀ x : Hy X, ‖x‖ ≲ₛ r →
        ∃ z : Hy X, Ev (z ∈ S) ∧ ‖r • z - x‖ ≺ₛ r/N := by
  obtain ⟨S, h⟩ := ev_exists.mp (pace.1.mono fun p =>
    Packing.exists_mesh (x := 0) («K» := Metric.closedBall (0 : X) N)
      (inv_pos.mpr (sq_pos_of_pos p)) p.le (fun _ d => d))
  refine ⟨S, ?_, fun r hr x hx => ?_⟩
  · have b : Ev (↑S.card ≤ (1 + 2 * N / (N^2)⁻¹) ^ 4) :=
      filter_all _i => by
        simpa [V] using (¡h).card_le (x := 0) (¡pace.1).le (fun _ d => d)
    refine Budget.Bound.trans (.of_le (.of_forall (Nat.cast_nonneg _)) b) ?_
    vgrow [Freq.tame.1]
  · have b : Ev (‖r⁻¹ • x‖ ≤ N) := by vgrow [hx, pace, hr]
    have cov : Ev (∃ z ∈ S, ‖r • z - x‖ ≤ r * (N^2)⁻¹) := by
      filter_upwards [b, h, hr] with _ b h hr
      obtain ⟨z, hz, d⟩ := h.cover (r⁻¹ • x) (by simpa using b)
      refine ⟨z, hz, ?_⟩
      rw [dist_comm, dist_eq_norm] at d
      simpa only [← norm_smul_of_nonneg hr.le, smul_sub, smul_inv_smul₀ hr.ne'] using
        mul_le_mul_of_nonneg_left d.le hr.le
    obtain ⟨z, hz⟩ := ev_exists.mp cov
    exact ⟨z, (ev_and.mp hz).1, by vgrow [(ev_and.mp hz).2, pace, hr]⟩

section

variable [WickTheory] [MaskTheory] {D : Hy ℝ}

/-- Simultaneous realization through a range of dyadic shells. -/
theorem shells_nat (hd : D ≲ₛ 1) (hl : Real.log N ≲ max 1 D)
    (m : ℕ) :
    ∀ᶠ z in gaussNet K D (K → Tensor), Pulse z.1 →
      CNice subpow N N⁻¹ (combo z.1 z.2) →
      ∀ k : Hy ℕ, Ev ((k:ℝ) ≤ N^m) → Suite (combo z.1 z.2) ((2 : ℝ)^k) := by
  obtain ⟨S, hS, cov⟩ := mesh
  have size := NetSize.of_poly hl hS
  let T := (Finset.range (⌊N ^ m⌋₊ + 1) : Hy (Finset ℕ))
  have ht : NetSize D T := NetSize.of_poly hl (by
    have b : Ev (↑T.card ≤ N^m + 1) := filter_all _i => by
      simpa [T] using Nat.floor_le (pow_nonneg (¡pace.1).le m)
    refine Budget.Bound.trans (.of_le (.of_forall (Nat.cast_nonneg _)) b) ?_
    simpa using (show N^m ≲[poly] 1 by simpa using Freq.tame.1.pow m).add (.refl _))
  let map : Family ((K → Tensor) → (ℕ × X × X × X) → ((K → Tensor) × X × X × X)) :=
    fun A z => (A, ((2:ℝ)^z.1) • z.2)
  filter_upwards [gaussNet.pull_more (ht.product (size.product (size.product size))) map
    (hp hd)] with z spot pulse ha k hk
  refine shell pulse ha (fun x => ∃ w : Hy X, Ev (w ∈ S) ∧ @x = ((2:ℝ)^k • w : Hy X)) ?_ ?_
  · intro x hx
    obtain ⟨w, hw, d⟩ := cov _ (.of_forall (by intro; positivity)) x hx
    exact ⟨_, ⟨w, hw, rfl⟩, d⟩
  · rintro _ _ _ ⟨x, hx, r₁⟩ ⟨v, hv, r₂⟩ ⟨b, hb, r₃⟩
    rw [r₁, r₂, r₃]
    refine spot (k, x, v, b) ?_ pulse
    filter_upwards [hk, hx, hv, hb] with _ hk hx hv hb
    simp [T, Nat.le_floor hk, hx, hv, hb]

theorem shells (hd : D ≲ₛ 1) :
    ∀ᶠ z in gaussNet K D (K → Tensor), Pulse z.1 →
      CNice subpow N N⁻¹ (combo z.1 z.2) →
      ∀ k : Hy ℕ, ↑k ≲[poly] 1 → Suite (combo z.1 z.2) ((2 : ℝ)^k) := by
  let E : Hy ℝ := |Real.log N| + |D|
  have he : E ≲ₛ 1 := Freq.huge.log_subpow.abs.add hd.abs
  have hl : Real.log N ≲ max 1 E := Bound.of_abs_le (.of_forall
    (((le_add_of_nonneg_right (abs_nonneg _)).trans (le_max_right ..)).trans (le_abs_self _)))
  have le : max 1 D ≲ max 1 E := Bound.of_le (.of_forall (zero_le_one.trans (le_max_left ..)))
    (.of_forall (max_le_max le_rfl ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))))
  have h : gaussNet K D (K → Tensor) ≤ gaussNet K E (K → Tensor) :=
    fun _ h s hs => gauss_le le (h s (hs.bound.trans le))
  refine h ?_
  filter_upwards [eventually_countable_forall.mpr (shells_nat he hl)] with z h p a k hk
  obtain ⟨m, b⟩ := bound_poly_iff.mp hk
  exact h m p a k (by simpa using b)

end

/-! ## Repeats and return to integration -/

omit [Freq] in
theorem return_shell {p : ℕ} (hp : 0 < p) {a : Tensor} (he : Echo p a)
    {r : ℝ} (hr : 0 < r) :
    ∃ (k : ℕ) (c : ℝ), k ≤ p ∧ 0 < c ∧ (∀ z, a (c • z) = a z) ∧
      2^k ≤ c*r ∧ c*r ≤ 2^k * 2 := by
  obtain ⟨j, l, u⟩ := exists_mem_Ico_zpow hr (show (1:ℝ) < 2 by norm_num)
  let q := -(j / p)
  let k := (j % p).toNat
  have hp' : 0 < (p:ℤ) := by exact_mod_cast hp
  have pos := Int.emod_nonneg j hp'.ne'
  have lt := Int.emod_lt_of_pos j hp'
  have e : (k:ℤ) = q*p+j := by
    simp [k, q, Int.toNat_of_nonneg pos]
    linarith only [Int.emod_add_mul_ediv j p]
  let c := (2:ℝ)^(q*(p:ℤ))
  have hc : 0 < c := by positivity
  have pow : (2:ℝ)^k = c * 2^j := by rw [← zpow_natCast, e, zpow_add₀ (by norm_num)]
  refine ⟨k, c, by omega, hc, he.int_mul q, ?_⟩
  rw [pow, mul_assoc]
  rw [zpow_add₀ (by norm_num), zpow_one] at u
  exact ⟨mul_le_mul_of_nonneg_left l hc.le, mul_le_mul_of_nonneg_left u.le hc.le⟩

omit [Freq] in
theorem echo {c : ℝ} {a : Tensor} (hc : 0 < c) (he : ∀ z, a (c • z) = a z)
    (n : ℝ) (i j : JetIx) (x v b : X) :
    one n a i (c • x) (c • v) = one n a i x v ∧
    two n a i j (c • x) (c • v) (c • b) = two n a i j x v b := by
  have e (i : JetIx) (z : X) : read n a i (c • z) = read n a i z := by
    simp only [read, Mass.jetS, ← jPhys_dilate _ hc, he]
  simp only [one, two, smul_comm _ c, ← smul_add, e, and_self]

theorem return_all (ha : Repeats a)
    (g : ∀ k : Hy ℕ, ↑k ≲[poly] 1 → Suite a ((2 : ℝ)^k)) : Suite a r := by
  intro x y v b p hb d
  obtain ⟨P, cost, lp⟩ := ha
  obtain ⟨k, e⟩ := ev_exists.mp (filter_all _i => return_shell (¡lp).1 (¡lp).2.echo ¡p.pos)
  obtain ⟨c, e⟩ := ev_exists.mp e
  have bk : ↑k ≲[poly] 1 :=
    Budget.Bound.trans (.of_le (.of_forall (Nat.cast_nonneg _))
      (e.mono fun h => Nat.cast_le.mpr h.1)) cost
  have hc := e.mono fun h => h.2.1
  have eq : (2:ℝ)^k ≐ₛ c*r := by vgrow [e.mono fun h => h.2.2.2, p.pos, hc]
  have p' : Track ((2:ℝ)^k) (c • x) (c • v) :=
    ⟨.of_forall (by intro; positivity), by vgrow [eq, p.base], by vgrow [eq, p.step],
      by vgrow [eq, p.length, hc]⟩
  obtain ⟨ox, t⟩ := g k bk _ (c • y) _ (c • b) p'
    (by vgrow [eq, hb]) (by simp only [← smul_sub]; vgrow [eq, d])
  have echo' (i j : JetIx) (x : Hy X) := e.mono fun h => echo h.2.1 h.2.2.1 N i j x v b
  refine ⟨fun i => ?_, fun i j => ?_⟩
  · fgrow [ox i, echo' i i x]
  · have h : Ev _ := filter_all _i =>
      congrArg₂ (· - ·) (¡(echo' i j x)).2 (¡(echo' i j y)).2
    fgrow [t i j, h]

theorem read_cont (ha : CNice subpow N N⁻¹ a) (p : Track r x v) (i : JetIx) :
    Ev (ContinuousOn (fun t => read N a i (x+t • v)) J) := by
  simp only [ContinuousOn]
  refine ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_
  filter_upwards [(p.here ht).ne, (read_nice ha i).cd (by fgrow [pace]) 1] with _ hne hc
  exact ((hc.contDiffAt hne).continuousAt.comp
    (f := fun s => x+s • v) (by fun_prop)).continuousWithinAt

theorem two_pair (ha : CNice subpow N N⁻¹ a) (p : Track r x v)
    (hb : ‖b‖ ≲ₛ r * W) (i j : JetIx) :
    Ev (two N a i j x v b = pair N a i j b v x) := by
  filter_upwards [read_cont ha p i, read_cont ha (p.offset hb) j] with _ hi hj
  exact listen_eq (hi.mul (by simpa only [add_right_comm] using hj))

theorem track (h : Segment x v) : Track ‖x‖ x v := by
  have e := Pay.rad_same (b := subpow) x
  have s := h.short
  unfold gap at s
  exact ⟨h.ne.mono fun h => norm_pos_iff.mpr h, by fgrow [],
    by fgrow [s, pace, e], by fgrow [h.long, e]⟩

theorem realize_all (ha : CNice subpow N N⁻¹ a) (g : ∀ r : Hy ℝ, Suite a r) :
    Music a where
  nice := ha
  cancel i {x v} h := by
    have p := track h
    have u := (g _ x x v 0 p (by simp only [norm_zero]; fgrow [])
      (by simp only [sub_self, norm_zero]; fgrow [])).1 i
    have e : Ev (one N a i x v = line (read N a i) v x) :=
      (read_cont ha p i).mono listen_eq
    fgrow [u, e]
  stable i j {x v y b} h d hb := by
    have p := track h
    have e := Pay.rad_same (b := subpow) x
    have d' : ‖y-x‖ ≲ₛ ‖x‖ * Z := by
      simp only [dist_eq_norm] at d
      conv_lhs => ext; rw [norm_sub_rev]
      vgrow [d, e]
    have hb' : ‖b‖ ≲ₛ ‖x‖ * W := by unfold gap at hb; vgrow [hb, e, pace]
    have q : Track ‖x‖ y v := p.near (by vgrow [d', pace, p.pos])
    have eq : Ev _ := filter_all _idx =>
      congrArg₂ (· - ·) ¡(two_pair ha p hb' i j) ¡(two_pair ha q hb' i j)
    fgrow [(g _ x y v b p hb' d').2 i j, eq]

theorem draw [MaskTheory] [WickTheory] {D : Hy ℝ} (hd : D ≲ₛ 1) :
    ∀ᶠ z in gaussNet K D (K → Tensor),
      Pulse z.1 → Repeats (combo z.1 z.2) →
      CNice subpow N N⁻¹ (combo z.1 z.2) →
      Music (combo z.1 z.2) := by
  filter_upwards [shells hd] with z h p r a using realize_all a (fun _ => return_all r (h p a))

end

/-!
# Decay of the benchmark covariance

The spectral input of V.D8 models column correlations at short lag
by oscillatory integrals, with plane frequencies on the cone. We
verify that

* at lags covering many wavelengths the integral is small, and
* correlations are stable under small displacements of the base.

This yields all conditions to apply the high probability
realization lemma, and completes `MusicAPI`.
-/

open SmoothBranching.Extensions

open Ultra Micro Cyl Thin EAlg Mass Render
open _root_.Filter MeasureTheory
open scoped _root_.Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

local notation "X" => V 4
local notation "P" => V 3
local notation "N" => Freq.N

/-! ## Dispersion relation -/

namespace Cone

open Bichar

local notation "t₀" => (Pi.single 0 1 : X)
local notation "M" => Mat 4 4

def e : P →ₗ[ℝ] X where
  toFun := tx 0
  map_add' x y := by simpa using tx_add 0 0 x y
  map_smul' r x := tx_zero_smul x r

def c (g : M) (v : X) : ℝ := -(v 0) / bil g⁻¹ t₀ t₀

def L (g : M) (v : X) : P →ₗ[ℝ] ℝ where
  toFun x := v ⬝ᵥ e x + c g v * bil g⁻¹ (e x) t₀
  map_add' x y := by rw [map_add, dotProduct_add, bil_add_left]; ring
  map_smul' r x := by
    rw [map_smul, dotProduct_smul, bil_smul_left, smul_eq_mul, smul_eq_mul, RingHom.id_apply]; ring

def B (g : M) : P →ₗ[ℝ] P →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y =>
    bil g⁻¹ (e x) t₀ * bil g⁻¹ (e y) t₀ - bil g⁻¹ t₀ t₀ * bil g⁻¹ (e x) (e y))
    (by intros; rw [map_add, bil_add_left, bil_add_left]; ring)
    (by intros; rw [map_smul, bil_smul_left, bil_smul_left, smul_eq_mul]; ring)
    (by intros; rw [map_add, bil_add_left, bil_add_right]; ring)
    (by intros; rw [map_smul, bil_smul_left, bil_smul_right, smul_eq_mul]; ring)

lemma diag (g : M) (x : P) : B g x x = speedDisc g t₀ (e x) := by
  rw [speedDisc, sq]
  rfl

lemma formula (g : M) (v : X) (x : P) :
    wav g x ⬝ᵥ v = L g v x + c g v * Real.sqrt (B g x x) := by
  rw [dotProduct_comm, diag]
  change v ⬝ᵥ tx (-ham g x) x =
    v ⬝ᵥ tx 0 x + c g v * bil g⁻¹ (tx 0 x) t₀ + c g v * Real.sqrt (speedDisc g t₀ (tx 0 x))
  rw [dot_tx, dot_tx, ham, minSpeed, speedDisc, c]
  ring

variable [Freq] [Later] {g : Hy M} {v : Hy X}

lemma halo_sig {r : Hy ℝ} (h : Halo 2 {x | x ≠ 0} r) : r ≐ₛ 1 := by
  have a := (h.map (f := (·⁻¹)) (fun _ hn => continuousAt_inv₀ hn) (Set.mapsTo_univ ..)).bound
  fgrow [a.mono sharp_le, h.bound.mono sharp_le, show Ev (r ≠ 0) from h.mem isOpen_ne]

abbrev Ω := {G : M | Sliced G}

lemma invHalo (hg : Halo 2 Ω g) : ‖g⁻¹‖ ≲ₛ 1 :=
  (hg.map (f := (·⁻¹))
    (fun _ (h : Sliced _) => tendsto_id.matrix_inv h.det_ne) (Set.mapsTo_univ ..)).bound.mono sharp_le

lemma time (hg : Halo 2 Ω g) : bil g⁻¹ t₀ t₀ ≐ₛ 1 := by
  refine halo_sig (hg.map (f := fun G => bil G⁻¹ t₀ t₀) ?_ ?_)
  · exact fun _ (h : Sliced _) =>
      (tendsto_id.matrix_inv h.det_ne).bil tendsto_const_nhds tendsto_const_nhds
  · exact fun _ (h : Sliced _) => h.speedMetric.neg.ne

lemma elliptic (hg : Halo 2 Ω g) (x : Hy P) : ‖x‖ ^ 2 ≲ₛ B g x x := by
  by_cases h : Ev (x = 0)
  · vgrow [h]
  let y : Hy P := ‖x‖⁻¹ • x
  have hy : Halo 2 (Metric.sphere 0 1) y :=
    .of_isCompact (isCompact_sphere ..) ((ev_not.mpr h).mono fun h => by
      simp [y, norm_smul, h])
  have hd : speedDisc g t₀ (e y) ≐ₛ 1 := by
    have hp := hg.prod hy
    apply halo_sig
    refine hp.map (f := fun z : M × P => speedDisc z.1 t₀ (e z.2)) ?_ ?_
    · rintro ⟨G, z⟩ ⟨h : Sliced G, _⟩
      exact (continuous_fst.tendsto _).speedDisc tendsto_const_nhds
        ((e.continuous_of_finiteDimensional.tendsto _).comp (continuous_snd.tendsto _)) h.det_ne
    · rintro ⟨G, z⟩ ⟨h : Sliced G, hz : z ∈ Metric.sphere 0 1⟩
      have hn : z ≠ 0 := by rintro rfl; simp at hz
      exact (h.speedData_tx 0 hn).disc_pos.ne'
  simp only [← diag] at hd
  simp only [y, map_smul, LinearMap.smul_apply, smul_eq_mul] at hd
  fgrow [hd]

lemma form (hg : Halo 2 Ω g) (x y : Hy X) :
    bil g⁻¹ x y ≲ₛ ‖x‖ * ‖y‖ :=
  form_bound (invHalo hg) x y

omit [Later] in
lemma incl (x : Hy P) : ‖e x‖ ≲ₛ ‖x‖ := by
  change ‖tx 0 x‖ ≲ₛ ‖x‖
  simp only [norm_tx, norm_zero, max_eq_right (norm_nonneg _)]
  exact .refl _

lemma active (hg : Halo 2 Ω g) (hv : ‖v‖ ≐ₛ 1) :
    1 ≲ₛ ‖(c g v : ℂ)‖ ∨ ∃ x : Hy P, ‖x‖ ≲ₛ 1 ∧ 1 ≲ₛ L g v x := by
  refine significant hv.2 (by unfold c; vgrow [time hg]) ?_
  intro x
  change v ⬝ᵥ tx 0 x + c g v * bil g⁻¹ (e x) t₀ - sp v ⬝ᵥ x ≲ₛ _
  simp only [dot_tx, mul_zero, zero_add, add_sub_cancel_left]
  vgrow [incl x, form hg (e x) (fun [UIdx] => t₀)]

lemma disperse (hg : Halo 2 Ω g) (hs : Ev (Sliced g)) (hv : ‖v‖ ≐ₛ 1) :
    Dispersive (fun x => (wav g x ⬝ᵥ v : ℝ)) := by
  have hc : c g v ≲ₛ 1 := by unfold c; vgrow [hv, time hg]
  have ht (x : Hy P) : bil g⁻¹ (e x) t₀ ≲ₛ ‖x‖ := by
    vgrow [incl x, form hg (e x) (fun [UIdx] => t₀)]
  refine ⟨L g v, B g, c g v, ?_, ?_, ?_, ?_, elliptic hg, by vgrow [hc], active hg hv⟩
  · exact .of_forall (fun [UIdx] x _ => by simp only [formula, Complex.ofReal_add, Complex.ofReal_mul])
  · exact hs.mono fun h x => by rw [diag]; exact h.speedMetric.disc_nonneg _
  · intro x
    change v ⬝ᵥ e x + c g v * bil g⁻¹ (e x) t₀ ≲ₛ ‖x‖
    vgrow [dot v (e x), hv, incl x, ht x, hc]
  · intro x y
    change bil g⁻¹ (e x) t₀ * bil g⁻¹ (e y) t₀ - bil g⁻¹ t₀ t₀ * bil g⁻¹ (e x) (e y)
        ≲ₛ ‖x‖ * ‖y‖
    fgrow [ht x, ht y, incl x, incl y, form hg (e x) (e y), time hg]

lemma background {d : Hy Core} (hd : Background d) {x : Hy X} (hx : Ev (x ≠ 0))
    (hv : ‖v‖ ≐ₛ 1) :
    Dispersive (fun p => (wav (met d.g x) p ⬝ᵥ v : ℝ)) := by
  refine disperse ((hd.metric hx).map
    (fun _ _ => EAlg.mat.continuous.continuousAt) (fun _ h => h)) ?_ hv
  filter_upwards [hd.good, hx] with _ h hx using h x hx

end Cone

/-! ## Gentle amplitudes -/

variable [Freq] {x y : Hy X} {p q : Hy P}

omit [Freq] in
lemma radpos (hx : Ev (x ≠ 0)) : Ev (0 < rad x) :=
  hx.mono fun h => rad_pos_iff.mpr h

lemma radius (x : Hy X) : rad x ≐ₛ ‖x‖ := Pay.rad_same x

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Bounds on phase space with spatial frequencies in a soft annulus. -/
def Gentle (f : Hy (X → P → E)) : Prop :=
  ∀ ⦃x : Hy X⦄ ⦃p : Hy P⦄, Ev (x ≠ 0) → ‖p‖ ≐ₛ 1 →
    AllJetAt subpow 1 (probe f x p) 0

namespace Gentle

variable {f : Hy (X → P → E)}

lemma bound (h : Gentle f) (hx : Ev (x ≠ 0)) (hp : ‖p‖ ≐ₛ 1) : ‖f x p‖ ≲ₛ 1 := by
  simpa [probe] using (h hx hp).val

lemma continuous (h : Gentle f) (hx : Ev (x ≠ 0)) (hp : ‖p‖ ≐ₛ 1) :
    Ev (ContinuousAt (f x) p) := by
  filter_upwards [(h hx hp 0).1] with _ hc
  have a : ContinuousAt (probe f x p) ((0 : X), p - p) := by
    rw [sub_self]; exact hc.continuousAt
  simpa [probe, Function.comp_def] using
    a.comp (f := fun q => (0, q-p)) (by fun_prop)

lemma near (h : Gentle f) (hx : Ev (x ≠ 0)) (hp : ‖p‖ ≐ₛ 1)
    {z : Hy (X × P)} (hz : ‖z‖ ≺ₛ 1) :
    AllJetAt subpow 1 (probe f x p) z := by
  let y : Hy X := x + rad x • z.1
  have hr : rad y ≐ₛ rad x := by
    apply Pay.rad_same_of_near
    simp only [y, add_sub_cancel_left]
    vgrow [hz, radpos hx]
  have hy : Ev (y ≠ 0) := by
    have : Ev (0 < ‖y‖) := by vgrow [radius y, hr, radpos hx]
    exact this.mono fun hi => norm_pos_iff.mp hi
  have hq : ‖p + z.2‖ ≐ₛ 1 := by vgrow! [hp, hz]
  have hw : AllJetAt subpow 1 (fun w => w - z) z :=
    .sub (.id hz.bound) (.const hz.bound)
  have ht : AllJetAt subpow 1
      (fun w => ((rad x / rad y) • (w-z).1, (w-z).2)) z := by
    refine .prodMk ?_ hw.snd
    have hc : rad x / rad y ≲ₛ 1 := by fgrow [hr]
    simpa only [one_mul] using hw.fst.const_smul hc
  refine (ht.comp_left ((h hy hq).congr_point (.of_forall (by intro; simp; rfl)))).congr ?_
  filter_upwards [radpos hy] with _ hy
  refine Eventually.of_forall (fun w => ?_)
  simp only [probe, smul_smul, mul_div_cancel₀ _ hy.ne', Prod.fst_sub, Prod.snd_sub]
  simp [y, smul_sub]

lemma move (h : Gentle f) (hx : Ev (x ≠ 0)) (hp : ‖p‖ ≐ₛ 1)
    {D : Hy ℝ} (hd : D ≺ₛ 1) (hy : ‖y-x‖ ≲ₛ ‖x‖ * D) (hq : ‖q-p‖ ≲ₛ D) :
    ‖f y q - f x p‖ ≲ₛ D := by
  let z : Hy (X × P) := ((rad x)⁻¹ • (y-x), q-p)
  have hz : ‖z‖ ≲ₛ D := by unfold z; vgrow [hy, hq, radius x]
  have hl := lip (x := 0) (fun w hw => h.near hx hp (by simpa using hw) 1)
    (y := z) (by simp only [sub_zero]; fgrow [hz, hd])
  simp only [sub_zero, one_mul] at hl
  refine .trans (subpow.of_bound (.of_ev_eq ?_)) (hl.trans hz)
  filter_upwards [radpos hx] with _ hx
  simp [probe, z, hx.ne']

end Gentle

/-! ## One oscillatory integral -/

local notation "J" => Jets ℂ
local notation "Z" => N ^ (-0.08 : ℝ)
local notation "H" => N ^ (0.001 : ℝ)

structure Sound (k : Hy (X → P → X)) (u : Hy (X → P → J)) : Prop where
  freq : Gentle k
  gentle : Gentle u
  support {x : Hy X} {p : Hy P} : Ev (x ≠ 0) → Ev (p ∈ tsupport (u x)) → ‖p‖ ≐ₛ 1
  hom {x : Hy X} : Ev (x ≠ 0) → Ev (∀ r : ℝ, 0 < r → ∀ p, k x (r • p) = r • k x p)
  thin {x v : Hy X} : Ev (x ≠ 0) → ‖v‖ ≐ₛ 1 →
    Dispersive (fun p => (k x p ⬝ᵥ v : ℝ))

def sound (k : X → P → X) (u : X → P → J) (x b : X) (p : P) : J :=
  cis (k x p ⬝ᵥ b) • u x p

def play (k : X → P → X) (u : X → P → J) (x b : X) : J :=
  ∫ p, sound k u x b p

variable {k : Hy (X → P → X)} {u : Hy (X → P → J)} {b c : Hy X}

namespace Sound

variable (h : Sound k u)
include h

lemma off (hx : Ev (x ≠ 0)) (hp : ¬ ‖p‖ ≐ₛ 1) :
    Ev (∀ᶠ q in nhds p, u x q = 0) := by
  have : Ev (p ∉ tsupport (u x)) := ev_not.mpr fun h' => hp (h.support hx h')
  exact this.mono fun h => notMem_tsupport_iff_eventuallyEq.mp h

lemma zero (hx : Ev (x ≠ 0)) (hp : ¬ ‖p‖ ≐ₛ 1) :
    Ev (sound k u x b p = 0) :=
  (h.off hx hp).mono fun h => by rw [sound, h.self_of_nhds, smul_zero]

lemma supp (hx : Ev (x ≠ 0)) (hp : Ev (sound k u x b p ≠ 0)) :
    ‖p‖ ≲ₛ 1 := by
  have e : ‖p‖ ≐ₛ 1 := by_contra fun hn => ev_not.mp hp (h.zero hx hn)
  exact e.1

lemma size (hx : Ev (x ≠ 0)) (p : Hy P) : ‖u x p‖ ≲ₛ 1 := by
  by_cases hp : ‖p‖ ≐ₛ 1
  · exact h.gentle.bound hx hp
  · vgrow [(h.off hx hp).mono fun h => h.self_of_nhds]

lemma integrable (hx : Ev (x ≠ 0)) (b : Hy X) : Ev (Integrable (sound k u x b)) := by
  have hc : Ev (Continuous (sound k u x b)) := by
    simp only [continuous_iff_continuousAt]
    refine ev_forall.mpr fun p => ?_
    by_cases hp : ‖p‖ ≐ₛ 1
    · filter_upwards [h.freq.continuous hx hp, h.gentle.continuous hx hp] with _ hk hu
      exact ContinuousAt.smul ((continuous_cis.continuousAt).comp
        (hk.dotProduct continuousAt_const)) hu
    · filter_upwards [h.off hx hp] with _ h
      exact continuousAt_const (y := (0 : J)) |>.congr
        (h.mono fun q h => by rw [sound, h, smul_zero])
  obtain ⟨r, -, -, hs⟩ := GRel.uniform (fun p => sound k u x b p ≠ 0)
    (fun p => ‖p‖) (fun _ => 1) (fun _ => h.supp hx)
  simp only [abs_norm, abs_one, mul_one] at hs
  filter_upwards [hc, hs] with _ hc hs
  refine hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : P) r) ?_)
  exact fun p hp => by rw [Metric.mem_closedBall, dist_zero_right]; exact hs p hp

lemma bound (hx : Ev (x ≠ 0)) (b : Hy X) : ‖play k u x b‖ ≲ₛ 1 := by
  refine integral_bound (fun _ => h.supp hx) (fun p => ?_)
  simpa only [sound, norm_smul, norm_cis, one_mul] using h.size hx p

lemma stable (hx : Ev (x ≠ 0)) (hy : Ev (y ≠ 0)) (d : ‖y-x‖ ≲ₛ ‖x‖ * Z)
    (hb : ‖b‖ ≲ₛ H) (hc : ‖c-b‖ ≺ₛ 1) :
    ‖play k u y c - play k u x b‖ ≺ₛ 1 := by
  have e : Ev (play k u y c - play k u x b =
      ∫ p, sound k u y c p - sound k u x b p) :=
    ((h.integrable hy c).and (h.integrable hx b)).mono fun h => (integral_sub h.1 h.2).symm
  suffices ‖∫ p, sound k u y c p - sound k u x b p‖ ≺₀[subpow] 1 by vgrow [e, this]
  have zero (p : Hy P) (hp : ¬ ‖p‖ ≐ₛ 1) : Ev (sound k u y c p - sound k u x b p = 0) :=
    ((h.zero (b := c) hy hp).and (h.zero (b := b) hx hp)).mono fun h => by rw [h.1, h.2, sub_self]
  refine integral_bound ?_ (fun p => ?_)
  · intro p hp
    have hs : ‖p‖ ≐ₛ 1 := by_contra fun hn => ev_not.mp hp (zero p hn)
    exact hs.1
  by_cases hp : ‖p‖ ≐ₛ 1
  swap
  · vgrow [zero p hp]
  let a : Hy ℝ := k y p ⬝ᵥ c
  let l : Hy ℝ := k x p ⬝ᵥ b
  have sm : Z ≺ₛ 1 := by fgrow [Freq.large, Freq.huge.pos]
  have same : ‖p-p‖ ≲ₛ Z := by simp only [sub_self]; vgrow []
  have hd : ‖cis a - cis l‖ ≺ₛ 1 := by
    have he : Ev (a-l = k y p ⬝ᵥ (c-b) + (k y p - k x p) ⬝ᵥ b) :=
      .of_forall (by intro; rw [dotProduct_sub, sub_dotProduct, sub_add_sub_cancel])
    fgrow [he, dot (k y p) (c-b), dot (k y p - k x p) b,
      h.freq.move hx hp sm d same, h.freq.bound hy hp,
      hb, hc, Freq.large, Freq.huge.pos, Ev.of_forall (norm_cis_sub_le a l)]
  have he : Ev (sound k u y c p - sound k u x b p =
      cis a • (u y p - u x p) + (cis a - cis l) • u x p) :=
    .of_forall (by intro; rw [smul_sub, sub_smul, sub_add_sub_cancel]; rfl)
  vgrow [he, hd, h.gentle.move hx hp sm d same, h.size hx p, sm, Ev.of_forall (norm_cis a)]

lemma decay (hx : Ev (x ≠ 0)) (hb : 1 ≺ₛ ‖b‖) :
    ‖play k u x b‖ ≺ₛ 1 := by
  let v : Hy X := ‖b‖⁻¹ • b
  have ht : Ev (0 < ‖b‖) := by vgrow [hb]
  have hv : ‖v‖ ≐ₛ 1 := by unfold v; vgrow [hb]
  have e : Ev (play k u x b = ∫ p, cis (‖b‖ * (k x p ⬝ᵥ v)) • u x p) := by
    filter_upwards [ht] with _ ht
    simp only [play, sound, v, dotProduct_smul, smul_eq_mul, mul_inv_cancel_left₀ ht.ne']
  suffices ‖∫ p, cis (‖b‖ * (k x p ⬝ᵥ v)) • u x p‖ ≺ₛ 1 by vgrow [this, e]
  refine Dispersive.decay (h.thin hx hv) ?_ ht hb ?_ (h.size hx) ?_
  · filter_upwards [h.hom hx] with _ h
    intro r hr p
    simp only [h r hr, smul_dotProduct, smul_eq_mul]
  · intro p hp
    have hs := h.support hx (hp.mono fun h => subset_tsupport _ h)
    have hn : Ev (0 < ‖p‖) := by vgrow [hs]
    exact ⟨hn.mono (fun hi => norm_pos_iff.mp hi), hs.1⟩
  · intro p _ _ δ hd
    by_cases hp : ‖p‖ ≐ₛ 1
    · have hb := h.gentle.move hx hp hd (y := x) (by simp only [sub_self]; vgrow [])
        (q := (1+δ) • p) (by
          simp only [add_smul, one_smul, add_sub_cancel_left]
          vgrow [hp])
      vgrow [hb, hd]
    · have hq : ¬ ‖(1+δ) • p‖ ≐ₛ 1 := by vgrow [hp, hd]
      vgrow [(h.off hx hp).mono fun h => h.self_of_nhds,
        (h.off hx hq).mono fun h => h.self_of_nhds]

end Sound

/-! ## Sum of polarization contributions -/

def pitch (d : Core) (m : Mark) (x : X) (p : P) :=
  (baseTone d x p m).k

def gain (d : Core) (s : X → P → ℝ) (i : JetIx) (m : Mark) (x : X) (p : P) :=
  (pt d s x i p m).jet

structure AlbumSound (d : Hy Core) (s : Hy (X → P → ℝ)) : Prop where
  bg : Background d
  rapid : Rapid s
  pitch (m : Mark) : Gentle (pitch d m)
  jet (m : Mark) : Gentle (fun x p => (baseTone d x p m).jet)

variable [Later] {d : Hy Core} {s : Hy (X → P → ℝ)}

theorem voice (h : AlbumSound d s) (i : JetIx) (m : Mark) :
    Sound (pitch d m) (gain d s i m) := by
  refine ⟨h.pitch m, ?_, ?_, ?_, ?_⟩
  · intro x p hx hp
    have hs := (h.rapid.jets p hx 0).mono_budget sharp_le
    have hu := h.jet m hx hp
    have hv := jets_csmul ((hu.apply i).map Complex.conjCLE.toContinuousLinearMap) hu
    have hb := jets_csmul (hs.map Complex.ofRealCLM) hv
    unfold probe gain pt Tone.pair
    simp only [Tone.jet_scale]
    simp only [pow_zero, mul_one] at hb
    exact hb
  · intro x p hx hp
    refine h.rapid.supp hx ?_
    filter_upwards [hp] with _ hp
    by_contra hn
    have hz : ∀ᶠ q in nhds p, s x q = 0 :=
      (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
        (notMem_tsupport_iff_eventuallyEq.mp hn)
    refine (notMem_tsupport_iff_eventuallyEq.mpr ?_) hp
    filter_upwards [hz] with q hq
    simp [gain, pt, Tone.jet_scale, hq]
  · intro x _
    exact .of_forall (by
      intro _ r hr p
      simp only [pitch, baseTone, asTone, Bichar.wav_smul _ _ hr.le]
      split <;> simp)
  · intro x v hx hv
    by_cases hm : m.1
    · simp only [pitch, baseTone, asTone, ite_eq_left hm]
      exact Cone.background h.bg hx hv
    · simp only [pitch, baseTone, asTone, ite_eq_right hm, neg_dotProduct, ← dotProduct_neg]
      exact Cone.background h.bg hx (by simpa using hv)

lemma album_eq (h : AlbumSound d s) (hx : Ev (x ≠ 0)) (i : JetIx) (b : Hy X) :
    Ev (benchmark d s x i b = ∑ m, play (pitch d m) (gain d s i m) x b) := by
  have hi : Ev (∀ m, Integrable (sound (pitch d m) (gain d s i m) x b)) :=
    eventually_all.mpr (fun m => (voice h i m).integrable hx b)
  filter_upwards [hi] with _ hi
  rw [benchmark]
  exact integral_finsetSum _ (fun m _ => hi m)

lemma album_bound (h : AlbumSound d s) (hx : Ev (x ≠ 0)) (i : JetIx) (b : Hy X) :
    ‖benchmark d s x i b‖ ≲ₛ 1 :=
  add_all (album_eq h hx i b) (fun m => (voice h i m).bound hx b)

lemma album_decay (h : AlbumSound d s) (hx : Ev (x ≠ 0)) (i : JetIx)
    (hb : 1 ≺ₛ ‖b‖) :
    ‖benchmark d s x i b‖ ≺ₛ 1 := by
  suffices ‖benchmark d s x i b‖ ≺₀[subpow] 1 by fgrow [this]
  exact add_all (album_eq h hx i b) (fun m => .inr ((voice h i m).decay hx hb))

lemma album_stable (h : AlbumSound d s) (hx : Ev (x ≠ 0)) (hy : Ev (y ≠ 0))
    (hn : ‖y-x‖ ≲ₛ ‖x‖ * Z) (i : JetIx)
    (hb : ‖b‖ ≲ₛ H) (hc : ‖c-b‖ ≺ₛ 1) :
    ‖benchmark d s y i c - benchmark d s x i b‖ ≺ₛ 1 := by
  suffices ‖benchmark d s y i c - benchmark d s x i b‖ ≺₀[subpow] 1 by fgrow [this]
  have e := ((album_eq h hy i c).and (album_eq h hx i b)).mono fun h =>
    congrArg₂ (· - ·) h.1 h.2
  simp only [← Finset.sum_sub_distrib] at e
  exact add_all e (fun m => .inr ((voice h i m).stable hx hy hn hb hc))

/-! ## Passing to column correlations -/

def lag (n : ℝ) (x b : X) := (n / rad x) • b

local notation "W" => N ^ (-0.9999 : ℝ)

section

omit [Later]

lemma lag_short (hx : Ev (x ≠ 0)) (hb : ‖b‖ ≲ₛ ‖x‖ * W) : Mass.Short (lag N x b) := by
  unfold Mass.Short lag
  vgrow [Freq.large, Freq.huge.pos, radius x, hb, radpos hx]

lemma lag_near (hx : Ev (x ≠ 0)) (hb : ‖b‖ ≲ₛ ‖x‖ * W)
    (hn : ‖y-x‖ ≲ₛ ‖x‖ * Z) :
    Ev (y ≠ 0) ∧ ‖b‖ ≲ₛ ‖y‖ * W ∧ ‖lag N y b - lag N x b‖ ≺ₛ 1 := by
  have pace := And.intro Freq.large Freq.huge.pos
  have ry : ‖y‖ ≐ₛ ‖x‖ := by vgrow! [hn, pace]
  have hy : Ev (y ≠ 0) := by
    have : Ev (0 < ‖y‖) := by vgrow [ry, hx]
    exact this.mono fun h => norm_pos_iff.mp h
  refine ⟨hy, by fgrow [hb, ry], ?_⟩
  have hr : rad y - rad x ≲ₛ ‖x‖ * Z := by
    fgrow [Ev.of_forall (abs_rad_sub_rad_le y x), radius (y-x), hn]
  have e : Ev (N / rad y - N / rad x =
      -(rad y - rad x) * N / (rad x * rad y)) := by
    filter_upwards [radpos hx, radpos hy] with _ hx hy
    field_simp
    ring
  simp only [lag, ← sub_smul]
  vgrow [e, hr, hb, ry, radius x, radius y, pace]

def chords {Ω : Type} [Fintype Ω] (n : ℝ) (A : Ω → Tensor)
    (i : JetIx) (x b : X) : J :=
  fun j => gram n A i j x b

omit [Freq] in
lemma chords_eq {Ω : Type} [Fintype Ω] {n : ℝ} (A : Ω → Tensor)
    (i : JetIx) {x : X} (hn : 0 < n) (hx : 0 < rad x) (b : X) :
    injectVec ℂ (∑ t, sample n A x i t • (n • jetS n (A t)
      (Mass.shift n x (lag n x b)))) = chords n A i x b := by
  have e : Mass.shift n x (lag n x b) = x+b := by
    rw [Mass.shift, lag, smul_smul, show rad x / n * (n / rad x) = 1 by field_simp, one_smul]
  funext j
  rw [injectVec_apply, Finset.sum_apply]
  simp only [e]
  rfl

end

variable {A : Family (NoiseSlot → Tensor)}

omit [Later] in
lemma tune (hp : Pair A (benchmark d s)) (i : JetIx) (hx : Ev (x ≠ 0))
    (hb : ‖b‖ ≲ₛ ‖x‖ * W) :
    ‖chords N A i x b - benchmark d s x i (lag N x b)‖ ≺ₛ 1 := by
  have h := hp hx i (lag_short hx hb)
  have e : Ev _ := filter_all _idx => congrArg (· - benchmark d s x i (lag N x b))
    (chords_eq A i ¡(Freq.huge.pos) ¡(radpos hx) b)
  vgrow [e, h, Freq.large, Freq.huge.pos]

lemma pulsing (h : AlbumSound d s) (hp : Pair A (benchmark d s)) :
    Pulse A := by
  constructor
  · intro i j x b hx hb
    have c : ‖(gram N A i j x b : ℂ)‖ ≲ₛ ‖chords N A i x b‖ :=
      subpow.of_bound (.of_le (.of_forall (norm_nonneg _))
        (.of_forall (norm_le_pi_norm (chords N A i x b) j)))
    vgrow! [c, tune hp i hx hb, album_bound h hx i (lag N x b)]
  · intro i j x b hx hb hl
    have c : ‖(gram N A i j x b : ℂ)‖ ≲ₛ ‖chords N A i x b‖ :=
      subpow.of_bound (.of_le (.of_forall (norm_nonneg _))
        (.of_forall (norm_le_pi_norm (chords N A i x b) j)))
    have ht : 1 ≺ₛ ‖lag N x b‖ := by
      unfold lag
      vgrow [hl, radius x, hx, Freq.large]
    vgrow! [c, tune hp i hx hb, album_decay h hx i ht]
  · intro i j x y b hx hb hn
    obtain ⟨hy, hb', hc⟩ := lag_near hx hb hn
    have hs : ‖lag N x b‖ ≲ₛ H :=
      subpow.of_bound (.of_le (.of_forall (norm_nonneg _)) (lag_short hx hb))
    have e : Ev (chords N A i x b - chords N A i y b =
        (chords N A i x b - benchmark d s x i (lag N x b)) -
        (chords N A i y b - benchmark d s y i (lag N y b)) -
        (benchmark d s y i (lag N y b) - benchmark d s x i (lag N x b))) :=
      .of_forall (by intro; abel)
    have c : Ev (‖((gram N A i j x b - gram N A i j y b : ℝ) : ℂ)‖ ≤
        ‖chords N A i x b - chords N A i y b‖) :=
      .of_forall (by
        intro
        rw [Complex.ofReal_sub]
        exact norm_le_pi_norm (chords N A i x b - chords N A i y b) j)
    vgrow [e, c, tune hp i hx hb, tune hp i hy hb', album_stable h hx hy hn i hs hc]

/-! ## Polarization bounds and conclusion -/

lemma album [Wave.PolarBase] (hd : Background d) (hs : Rapid s) :
    AlbumSound d s := by
  have key (m : Mark) (x : Hy X) (p : Hy P) (hx : Ev (x ≠ 0)) (hp : ‖p‖ ≐ₛ 1) :
      Runs subpow 1 1
        (fun z : X × P => baseTone d (x + rad x • z.1) (p + z.2) m) := by
    have hi : AllJetAt subpow 1 (fun z : X × P => z) 0 := .id (by vgrow [])
    have h : Mass.Path subpow (fun z : X × P => x + rad x • z.1) := by
      refine ⟨by simpa, ?_, sharp_le⟩
      simp only [Prod.fst_zero, smul_zero, add_zero]
      apply (AllJetAt.const (radius x).2).add
      simpa only [mul_one] using hi.fst.const_smul (.refl (rad x))
    have hp' : Ev (p ≠ 0) := by
      have h : Ev (0 < ‖p‖) := by vgrow [hp]
      exact h.mono fun hi => norm_pos_iff.mp hi
    have t : Sail subpow (fun z : X × P => p + z.2) := by
      refine ⟨by simpa, ?_⟩
      simp only [Prod.snd_zero, add_zero]
      exact (AllJetAt.const (.refl _)).add (hi.snd.mono hp.2)
    exact (h.medium hd).source_runs t (weight_small (by simpa)) m
  refine ⟨hd, hs, fun m x p hx hp => (key m x p hx hp).k, fun m x p hx hp => ?_⟩
  exact ((key m x p hx hp).jet (.refl _)).mono (by fgrow [])

omit [Freq] [Later] in
public theorem established [GeometryAPI] [CurvatureAPI] [Wave.PolarBase]
    [MaskTheory] [WickTheory] : MusicAPI where
  fade := fade
  tests := tests
  realize hd := by
    refine (draw hd).mono fun z h => ?_
    rintro ⟨d, s, hb, hs, hp⟩
    exact h (pulsing (album hb hs) hp)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stat.D.Music.established

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Music
