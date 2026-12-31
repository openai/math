module

public import OAI.Analysis.Calculus.JetBounds.Definition
public import OAI.Analysis.VectorCalculus.Matrix
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.TierBudgets
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import OAI.Analysis.Calculus.JetBounds.CompositionDifference
import OAI.Analysis.Calculus.JetBounds.Special
import OAI.Analysis.VectorCalculus.Basic

/-!
# Gevrey envelopes in the design

Here we develop the calculus used to build full-strength evolution
of single frequency packets, in reference coordinates. Enlargements
of support and losses of Gevrey radius are coupled, so a single slot
index counts both. This gives operator estimates (`Near`) with a
finite lifespan, which is enough for the many-step inversion used to
program the data bank.

* `Cloth`: envelope bound.
* `stripeMark`: concrete profile with a primitive (also used in Area).
* `Scale` / `Swatch`: scale of spaces.
* `Gear` / `Near`: calculus on envelopes.
* `Sampler.conv`: applying it to weighted translations.
-/

open OAI.Analysis.AsymptoticField OAI.Analysis.Calculus.JetBounds OAI.Analysis.NormEstimates
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.LayerGeneration.Purify.Weave

open Set Metric
open scoped FastNormed FastVector ContDiff

/-- Global Gevrey-2 bound at radius `r`, to every order. -/
def Cloth {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (r : ℝ) (f : E → F) (A : ℝ) : Prop :=
  ∀ (k : ℕ) (x : E), JetBoundAt k 2 r f x A

namespace Cloth

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {r A B : ℝ} {f g : E → F}

lemma value (hf : Cloth r f A) (x) : ‖f x‖ ≤ A := (hf 0 x).norm_le

lemma nn (hf : Cloth r f A) : 0 ≤ A := (norm_nonneg _).trans (hf.value 0)

lemma smooth (hf : Cloth r f A) : ContDiff ℝ ∞ f :=
  contDiff_infty.mpr fun k => contDiff_iff_contDiffAt.mpr fun x => (hf k x).smooth

lemma cont (hf : Cloth r f A) : Continuous f := hf.smooth.continuous

lemma diff (hf : Cloth r f A) : Differentiable ℝ f := hf.smooth.differentiable (by simp)

lemma relax (hf : Cloth r f A) (h : A ≤ B) : Cloth r f B := fun k x => (hf k x).weaken h

lemma shrink (hf : Cloth r f A) {s} (h : s ≤ r) : Cloth s f A := fun k x => (hf k x).shrink h

lemma const (c : F) : Cloth r (fun _ : E => c) ‖c‖ := fun _ _ => JetBoundAt.const _

lemma zero : Cloth r (0 : E → F) 0 := (const 0).relax (norm_zero.le)

lemma add (hf : Cloth r f A) (hg : Cloth r g B) : Cloth r (f + g) (A + B) :=
  fun k x => (hf k x).add (hg k x)

lemma map (hf : Cloth r f A) (L : F →L[ℝ] G) : Cloth r (L ∘ f) (‖L‖ * A) :=
  fun k x => (hf k x).map _

lemma post [NormedSpace ℂ F] [NormedSpace ℂ G] (hf : Cloth r f A) (L : F →L[ℂ] G) :
    Cloth r (L ∘ f) (‖L‖ * A) := hf.map (L.restrictScalars ℝ)

lemma smul {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] {u : E → 𝕜}
    (hu : Cloth r u A) (hf : Cloth r f B) : Cloth r (fun x => u x • f x) (A * B) :=
  fun k x => (hu k x).smul (hf k x)

lemma pull (hf : Cloth r f A) (a : E) (L : G →L[ℝ] E) {s : ℝ} (h : ‖L‖ * s ≤ r) :
    Cloth s (fun x => f (a + L x)) A := fun k _ => (hf k _).pull _ h

lemma variation {s : ℝ} (hf : Cloth r f A) (hd : Cloth s (fderiv ℝ f) B) (hs : 0 ≤ s) (a : E) :
    Cloth s (fun x => f (x + a) - f x) (B * ‖a‖) := by
  simp_rw [add_comm _ a]
  intro k x
  apply jetAt_comp_sub_of_deriv (g := f) (s := s) (b := fun y => a + y) contDiffAt_id
    (contDiffAt_const.add contDiffAt_id)
    (jetSeminorm_id.trans (max_eq_right hs).le)
    ((jetSeminorm_shift (f := fun y => y)).le.trans (jetSeminorm_id.trans (max_eq_right hs).le))
    (fun _ _ => (hf _ _).smooth) (fun _ _ => hd _ _)
  simp

lemma fderiv_small (hf : Cloth r f A) (hr : 0 < r) :
    Cloth (r / 4) (fderiv ℝ f) (4 * A / r) := fun n x => (hf (n + 1) x).fderiv_quarter hr

end Cloth

lemma Cloth.deriv_small {r A} {f : ℝ → ℝ} (hf : Cloth r f A) (hr : 0 < r) :
    Cloth (r / 4) (deriv f) (4 * A / r) := by
  intro n x
  exact ((hf.fderiv_small hr n x).clm_apply (JetBoundAt.const 1)).weaken (by simp)

section Stripe

/-! ## A row primitive and the resulting stripe mark -/

open Filter Real

lemma transition_cloth : Cloth (1 / 2048) smoothTransition 36 :=
  fun _ x => jetAt_smoothTransition x

def tooth (t : ℝ) := smoothTransition (0.5 + 100 * t) - t

lemma tooth_low {t} (h : t ≤ -0.005) : tooth t = 0 - t := by
  rw [tooth, smoothTransition.zero_of_nonpos (by linear_combination 100 * h)]

lemma tooth_high {t} (h : 0.005 ≤ t) : tooth t = 1 - t := by
  rw [tooth, smoothTransition.one_of_one_le (by linear_combination 100 * h)]

/-- Smooth sawtooth: bounded, slope -1 away from small intervals
around the integers. -/
def saw (t : ℝ) := tooth (-↑(round t) + t)

private lemma seam {t : ℝ} {j k : ℤ}
    (hj : |-(j : ℝ) + t| ≤ 0.6) (hk : |-(k : ℝ) + t| ≤ 0.6) (h : j < k) :
    tooth (-↑j + t) = tooth (-↑k + t) := by
  rw [abs_le] at hj hk
  have h₁ : k < j + 2 := by
    exact_mod_cast (show (k : ℝ) < j + 2 by linear_combination hk.1 + hj.2)
  have h₂ : (k : ℝ) = j + 1 := by exact_mod_cast (show k = j + 1 by omega)
  rw [tooth_high (by linear_combination hk.1 - h₂),
    tooth_low (by linear_combination hj.2 - h₂), h₂]
  abel

lemma center_bound (t : ℝ) : |-↑(round t) + t| ≤ 0.5 := by
  rw [← sub_eq_neg_add]
  exact (abs_sub_round t).trans (by norm_num)

lemma saw_eq {t : ℝ} {j : ℤ} (hj : |-(j : ℝ) + t| ≤ 0.6) :
    saw t = tooth (-↑j + t) := by
  have hk := (center_bound t).trans (by norm_num : (0.5 : ℝ) ≤ 0.6)
  rcases lt_trichotomy (round t) j with h | h | h
  · exact seam hk hj h
  · subst j; rfl
  exact (seam hj hk h).symm

lemma saw_local {t : ℝ} {j : ℤ} (hj : |-(j : ℝ) + t| ≤ 0.5) :
    saw =ᶠ[nhds t] fun u => tooth (-↑j + u) := by
  have hc : Continuous (fun u : ℝ => |-(j : ℝ) + u|) := by fun_prop
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds
    (hj.trans_lt (by norm_num : (0.5 : ℝ) < 0.6)))] with u hu
  exact saw_eq (le_of_lt hu)

lemma saw_cloth : Cloth 1e-6 saw 40 := by
  intro n t
  have hj := center_bound t
  refine JetBoundAt.congr ?_ (saw_local hj)
  refine JetBoundAt.pull (L := (1 : ℝ →L[ℝ] ℝ)) (s := 1e-6) (f := tooth)
    ?_ (by rw [norm_one, one_mul])
  let L := (100 : ℝ) • (1 : ℝ →L[ℝ] ℝ)
  have hs : ‖L‖ * 1e-6 ≤ 1 / 2048 := by unfold L; rw [norm_smul]; norm_num
  apply ((transition_cloth.pull 0.5 L hs n _).sub JetBoundAt.id).weaken
  rw [one_apply_eq_self, Real.norm_eq_abs, max_eq_right (by norm_num)]
  linear_combination hj

/-- Stripe profile localized near integers; deviation from 1
has the bounded primitive `saw`. -/
def stripeMark (t : ℝ) := deriv saw t + 1

lemma mark_cloth : Cloth (1e-6 / 4) stripeMark 1e9 :=
  ((saw_cloth.deriv_small (by norm_num)).add (Cloth.const 1)).relax (by norm_num)

lemma mark_loc {t} (hne : stripeMark t ≠ 0) : ∃ j : ℤ, |-(j : ℝ) + t| ≤ 0.006 := by
  let j := round t
  use j
  rw [abs_le]
  have h c (hh : (fun u : ℝ => tooth (-↑j + u)) =ᶠ[nhds t] fun u => c - (-↑j + u)) : False := by
    apply hne
    rw [stripeMark, ((saw_local (center_bound t)).trans hh).deriv_eq,
      (((hasDerivAt_id' t).const_add _).const_sub c).deriv, neg_add_cancel]
  have hc : Continuous (fun u : ℝ => -(j : ℝ) + u) := by fun_prop
  constructor
  · by_contra! g
    apply h 0
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds g)] with u hu
    exact tooth_low ((le_of_lt hu).trans (by norm_num))
  by_contra! g
  apply h 1
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds g)] with u hu
  exact tooth_high ((le_of_lt hu).trans' (by norm_num))

end Stripe

section
/-! ## Scale of Gevrey spaces

A small radius-loss scale, indexed by slots. As the slot number increases,
the allowed support grows along with the loss in radius. -/

structure Scale (p : TierBudgets) where
  length : ℝ
  min : p.κ ^ (-0.9812 : ℝ) ≤ length

variable {p : TierBudgets}

def Scale.rad (s : Scale p) (n : ℝ) := (1 - n * p.κ ^ (-0.00001 : ℝ)) * s.length

def Scale.price (s : Scale p) := p.κ ^ (0.00003 : ℝ) / s.length

def halo (p : TierBudgets) (n : ℝ) := n * p.κ ^ (-0.9818 : ℝ)

abbrev limit (p : TierBudgets) := p.tierBudget 100

attribute [scoped trop_rule] Scale.price.eq_1 halo.eq_1

lemma Scale.minimum (s : Scale p) :
    Tropical.Trop.Trigger s.length (p.κ ^ (-0.9812 : ℝ) ≤ s.length) := s.min

attribute [scoped trop_rule] Scale.minimum

lemma Scale.pos (s : Scale p) : 0 < s.length := by payfund []

lemma Scale.anti (s : Scale p) : Antitone s.rad := fun _ _ h =>
  mul_le_mul_of_nonneg_right
    (sub_le_sub_left (mul_le_mul_of_nonneg_right h (by payfund [])) _) s.pos.le

lemma Scale.rad_zero (s : Scale p) : s.rad 0 = s.length := by simp [rad]

lemma Scale.rad_min (s : Scale p) {n} (h : n ≤ limit p) : s.length / 2 ≤ s.rad n := by
  refine le_trans ?_ (s.anti h)
  rw [rad, div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_right _ s.pos.le
  rw [le_sub_comm]
  exact le_trans (by payfund []) (show (1 : ℝ) / 2 ≤ _ by norm_num)

lemma Scale.rad_pos (s : Scale p) {n} (h : n ≤ limit p) : 0 < s.rad n :=
  (half_pos s.pos).trans_le (s.rad_min h)

lemma halo_mono (p : TierBudgets) : Monotone (halo p) := fun _ _ h =>
  mul_le_mul_of_nonneg_right h (by payfund [])

lemma halo_succ (p : TierBudgets) (n : ℝ) :
    halo p (n + 1) = halo p n + p.κ ^ (-0.9818 : ℝ) := by
  rw [halo, add_mul, one_mul, ← halo]

private lemma Scale.radius_fee (s : Scale p) {n} (h : 0 ≤ n) (hu : n ≤ limit p) :
    s.rad (n + 1) ≤ (1 - p.κ ^ (-0.00001 : ℝ) / 4) ^ 2 * s.rad n := by
  let t := p.κ ^ (-0.00001 : ℝ)
  have lin : s.rad (n + 1) + t * s.length = s.rad n := by
    rw [rad, rad]; unfold t; ring
  have h₁ : 0 ≤ t := by payfund []
  have h₂ : s.rad n ≤ s.length := (s.anti h).trans_eq s.rad_zero
  calc
    _ ≤ (1 - t) * s.rad n := by
      linarith only [lin, mul_le_mul_of_nonneg_left h₂ h₁]
    _ ≤ (1 - t / 4) ^ 2 * s.rad n :=
      mul_le_mul_of_nonneg_right (by linarith only [h₁, sq_nonneg t]) (s.rad_pos hu).le

lemma Cloth.step {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {s : Scale p} {n A} {f : E → F}
    (hf : Cloth (s.rad n) f A) (hn : 0 ≤ n) (hu : n ≤ limit p) :
    Cloth (s.rad (n + 1)) (fderiv ℝ f) (s.price * A) := by
  intro k x
  have h := (hf (k + 1) x).fderiv_shrink (t := p.κ ^ (-0.00001 : ℝ) / 4)
    (s.rad_pos hu) (by payfund []) (by payfund [])
  rw [max_eq_right (by norm_num), Real.rpow_two, Real.rpow_two] at h
  exact (h.shrink (s.radius_fee hn hu)).weaken (by payfund [s.rad_min hu, hf.nn])

/-- Gevrey envelope information with support localization. -/
structure Swatch {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Scale p) (K : Set R3) (n : ℝ) (f : R3 → E) (A : ℝ) : Prop where
  cloth : Cloth (s.rad n) f A
  loc : ∀ x, f x ≠ 0 → ∃ y ∈ K, dist x y ≤ halo p n

namespace Swatch

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {s : Scale p} {K : Set R3} {n m A B : ℝ} {f g : R3 → E}

lemma nn (hf : Swatch s K n f A) : 0 ≤ A := hf.cloth.nn

lemma relax (hf : Swatch s K n f A) (h : A ≤ B) : Swatch s K n f B :=
  ⟨hf.cloth.relax h, hf.loc⟩

lemma pad (hf : Swatch s K n f A) (h : n ≤ m) : Swatch s K m f A := by
  refine ⟨hf.cloth.shrink (s.anti h), fun x hx => ?_⟩
  obtain ⟨y, hy, g⟩ := hf.loc x hx
  exact ⟨y, hy, g.trans (halo_mono p h)⟩

lemma space (hn : 0 ≤ n) (hf : Cloth (s.rad n) f A) :
    Swatch s univ n f A :=
  ⟨hf, fun x _ => ⟨x, trivial, (dist_self _).trans_le (by payfund [hn])⟩⟩

lemma zero : Swatch s K n (0 : R3 → E) 0 := ⟨Cloth.zero, fun _ h => (h rfl).elim⟩

lemma add (hf : Swatch s K n f A) (hg : Swatch s K n g B) :
    Swatch s K n (f + g) (A + B) := by
  refine ⟨hf.cloth.add hg.cloth, fun x hx => ?_⟩
  by_cases h : f x = 0
  · rw [Pi.add_apply, h, zero_add] at hx; exact hg.loc x hx
  exact hf.loc x h

lemma map (hf : Swatch s K n f A) (L : E →L[ℝ] G) :
    Swatch s K n (L ∘ f) (‖L‖ * A) :=
  ⟨hf.cloth.map _, fun x hx => hf.loc x (fun h => hx (by simp [h]))⟩

lemma post [NormedSpace ℂ E] [NormedSpace ℂ G]
    (hf : Swatch s K n f A) (L : E →L[ℂ] G) :
    Swatch s K n (L ∘ f) (‖L‖ * A) :=
  hf.map (L.restrictScalars ℝ)

lemma silent (hf : Swatch s K n f A) (x : R3)
    (hx : ¬∃ y ∈ K, dist x y ≤ halo p (n + 1)) (z)
    (hz : dist x z ≤ p.κ ^ (-0.9818 : ℝ)) : f z = 0 := by
  by_contra ne
  obtain ⟨y, hy, hd⟩ := hf.loc _ ne
  refine hx ⟨y, hy, (dist_triangle x z y).trans ?_⟩
  rw [halo_succ, add_comm]
  exact add_le_add hd hz

lemma step (hf : Swatch s K n f A) (hn : 0 ≤ n) (hu : n ≤ limit p) :
    Swatch s K (n + 1) (fderiv ℝ f) (s.price * A) := by
  refine ⟨hf.cloth.step hn hu, fun x hx => ?_⟩
  by_contra h
  have he : f =ᶠ[nhds x] fun _ => 0 :=
    Filter.eventuallyEq_of_mem
      (closedBall_mem_nhds x (by payfund [] : 0 < p.κ ^ (-0.9818 : ℝ))) (fun z hz =>
      hf.silent x h z ((dist_comm ..).trans_le hz))
  apply hx
  rw [he.fderiv_eq, fderiv_const_apply]

end Swatch

/-! ## Gears

Pieces of a carrier trajectory, as linear operators on the envelope.
Each gear declares a matrix: action on exact constant fields.
Matrices will be used for the slow pilots as well.

Operators are total and linear even on non-smooth inputs; beyond the
natural domains we extend arbitrarily.
-/

abbrev Field := R3 → C3

abbrev Matrix3 := Mat 3 3 ℂ

structure Gear where
  run : Field →ₗ[ℝ] Field
  matrix : Matrix3

def Gear.comp (U T : Gear) : Gear :=
  ⟨U.run.comp T.run, U.matrix * T.matrix⟩

def Gear.byMatrix (M : Matrix3) : Gear where
  run := (M.restrictScalars ℝ).toLinearMap.compLeft R3
  matrix := M

def Transverse (F : Field) : Prop := ∀ x, F x 0 = 0

variable {T U : Gear} {s : Scale p} {K : Set R3} {n t u A ε δ : ℝ} {F : Field}

/-- Gear close to a given matrix. The key `advance` says that, as
an operator from functions at one slot to functions a certain number
`t` of slots later, it's close to pointwise application of `M`. Test
on constants: if `t ≤ limit p`, `T.matrix` is then also close to `M`.

We can track an extra polarization property: when `low` (crucial
on the zero carrier), the gear also preserves `Transverse` on this domain.
-/
structure Near (s : Scale p) (low : Prop) (T : Gear) (t : ℝ)
    (M : Matrix3) (ε : ℝ) : Prop where
  time : 0 ≤ t
  err : 0 ≤ ε
  constant v : T.run (fun _ => v) = fun _ => T.matrix v
  advance {K : Set R3} {n : ℝ} {F : Field} {A : ℝ} : Swatch s K n F A → 0 ≤ n → n + t ≤ limit p →
    Swatch s K (n + t) (T.run F - M ∘ F) (ε * A) ∧
    (low → Transverse F → Transverse (T.run F))

namespace Near

variable {M N : Matrix3} {low : Prop}

lemma run (h : Near s low T t M ε)
    (hF : Swatch s K n F A) (hn : 0 ≤ n) (hu : n + t ≤ limit p) :
    Swatch s K (n + t) (T.run F) ((ε + ‖M‖) * A) := by
  have h₁ := (h.advance hF hn hu).1.add
    ((hF.post M).pad (le_add_of_nonneg_right h.time))
  rwa [sub_add_cancel, ← add_mul] at h₁

lemma relax (h : Near s low T t M ε) (he : ε ≤ δ) : Near s low T t M δ where
  time := h.time
  err := h.err.trans he
  constant := h.constant
  advance hF hn hu :=
    (h.advance hF hn hu).imp_left fun hw => hw.relax
      (mul_le_mul_of_nonneg_right he hF.nn)

lemma pad (h : Near s low T t M ε) (ht : t ≤ u) : Near s low T u M ε where
  time := h.time.trans ht
  err := h.err
  constant := h.constant
  advance hF hn hu :=
    (h.advance hF hn ((add_le_add_right ht _).trans hu)).imp_left fun hw =>
      hw.pad (add_le_add_right ht _)

lemma switch (h : Near s low T t M ε) (N : Matrix3) :
    Near s low T t N (ε + ‖M - N‖) where
  time := h.time
  err := add_nonneg h.err (norm_nonneg _)
  constant := h.constant
  advance {K n F A} hF hn hu := by
    refine (h.advance hF hn hu).imp_left fun hw => ?_
    rw [add_mul, ← sub_add_sub_cancel (T.run F) (M ∘ F) (N ∘ F)]
    exact hw.add ((hF.post (M - N)).pad (le_add_of_nonneg_right h.time))

lemma matrix (h : Near s low T t M ε) (ht : t ≤ limit p) :
    ‖T.matrix - M‖ ≤ ε := by
  apply ContinuousLinearMap.opNorm_le_bound _ h.err
  intro v
  have hw := (h.advance (Swatch.space le_rfl (Cloth.const v)) le_rfl
    ((zero_add _).trans_le ht)).1
  rw [h.constant] at hw
  exact hw.cloth.value 0

lemma comp (hU : Near s low U u N δ) (hT : Near s low T t M ε) :
    Near s low (U.comp T) (t + u) (N * M) (δ * (ε + ‖M‖) + ‖N‖ * ε) where
  time := add_nonneg hT.time hU.time
  err := by pay [hT.err, hU.err]
  constant v := by
    change U.run (T.run _) = _
    rw [hT.constant, hU.constant]; rfl
  advance {K n F A} hF hn hu := by
    rw [← add_assoc] at hu ⊢
    have ht := (le_add_of_nonneg_right hU.time).trans hu
    have g := hT.advance hF hn ht
    have h := hU.advance (hT.run hF hn ht) (add_nonneg hn hT.time) hu
    refine ⟨?_, fun l a => h.2 l (g.2 l a)⟩
    have eq : (U.comp T).run F - ⇑(N * M) ∘ F =
        (U.run (T.run F) - N ∘ T.run F) + N ∘ (T.run F - M ∘ F) := by
      funext x
      simp only [Pi.add_apply, Function.comp_apply, Pi.sub_apply, map_sub]
      exact (sub_add_sub_cancel ..).symm
    rw [eq, add_mul, mul_assoc, mul_assoc]
    exact h.1.add ((g.1.post N).pad (le_add_of_nonneg_right hU.time))

lemma byMatrix (M : Matrix3) (ht : low → ∀ v : C3, v 0 = 0 → M v 0 = 0) :
    Near s low (Gear.byMatrix M) 0 M 0 where
  time := le_rfl
  err := le_rfl
  constant _ := rfl
  advance {K n F A} _ _ _ := by
    refine ⟨?_, fun h hF x => ht h _ (hF x)⟩
    change Swatch _ _ _ (M ∘ F - M ∘ F) _
    rw [sub_self, zero_mul]
    exact .zero

end Near

/-! ### Conjugate pairs -/

abbrev bar : C3 →L[ℝ] C3 := conjVec

@[scoped simp] lemma bar_smul (z : ℂ) (v : C3) :
    bar (z • v) = (starRingEnd ℂ) z • bar v := by ext; simp

structure Mirrors (T U : Gear) : Prop where
  run (F : Field) : U.run (bar ∘ F) = bar ∘ T.run F
  matrix (v : C3) : U.matrix (bar v) = bar (T.matrix v)

lemma Mirrors.comp {T' U' : Gear} (hU : Mirrors U U') (hT : Mirrors T T') :
    Mirrors (U.comp T) (U'.comp T') where
  run F := by
    change U'.run (T'.run _) = _
    rw [hT.run, hU.run]; rfl
  matrix v := by
    change U'.matrix (T'.matrix _) = _
    rw [hT.matrix, hU.matrix]; rfl

lemma Mirrors.byMatrix {M N : Matrix3} (h : ∀ v, N (bar v) = bar (M v)) :
    Mirrors (Gear.byMatrix M) (Gear.byMatrix N) :=
  ⟨fun _ => funext fun _ => h _, h⟩

end

/-! ## Averaging compact translations

A common building block for diffuser and amplifier dynamics.
-/

open _root_.MeasureTheory

private lemma splits {E : Type*} [AddCommGroup E] [Module ℝ E] (V : Submodule ℝ E)
    (L : E →ₗ[ℝ] E) (invol : ∀ x, L (L x) = x) (stable : ∀ x ∈ V, L x ∈ V) :
    ∃ P : E →ₗ[ℝ] E, ∀ x, P x ∈ V ∧ (x ∈ V → P x = x) ∧ P (L x) = L (P x) := by
  obtain ⟨g, hg⟩ := LinearMap.exists_extend (LinearMap.id : V →ₗ[ℝ] V)
  let R := V.subtype.comp g
  have h x (hx : x ∈ V) : R x = x :=
    congrArg Subtype.val (DFunLike.congr_fun hg (⟨x, hx⟩ : V))
  let P := (2 : ℝ)⁻¹ • (R + L ∘ₗ R ∘ₗ L)
  refine ⟨P, fun x => ?_⟩
  have e y : P y = (2 : ℝ)⁻¹ • (R y + L (R (L y))) := rfl
  rw [e, e]
  refine ⟨V.smul_mem _ (V.add_mem (g x).property (stable _ (g (L x)).property)), ?_, ?_⟩
  · intro hx
    rw [h x hx, h _ (stable _ hx), invol, ← two_smul ℝ,
      inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]
  rw [invol, map_smul, map_add, invol, add_comm]

theorem polish_exists :
    ∃ P : Field →ₗ[ℝ] Field, ∀ F, Differentiable ℝ (P F) ∧
      (Differentiable ℝ F → P F = F) ∧ P (bar ∘ F) = bar ∘ P F := by
  let V : Submodule ℝ Field := {
    carrier := {F | Differentiable ℝ F}
    add_mem' := fun h g => Differentiable.add h g
    zero_mem' := differentiable_const _
    smul_mem' := fun _ _ h => Differentiable.const_smul h _
  }
  let L := bar.toLinearMap.compLeft R3
  exact splits V L (fun _ => funext fun _ => conjVec_conjVec _)
    (fun _ h => bar.differentiable.comp h)

/-- Nonconstructive projection onto differentiable functions, for extending
our gears to arbitrary functions. -/
def polish := polish_exists.choose

lemma polish_diff (F) : Differentiable ℝ (polish F) := (polish_exists.choose_spec F).1

lemma polish_eq {F} (h : Differentiable ℝ F) : polish F = F :=
  (polish_exists.choose_spec F).2.1 h

lemma polish_bar (F) : polish (bar ∘ F) = bar ∘ polish F :=
  (polish_exists.choose_spec F).2.2

/-! ### Averaging -/

structure Sampler (Z : Type) [MeasurableSpace Z] where
  law : Measure Z
  wt : Z → ℝ

namespace Sampler
variable {Z : Type} [MeasurableSpace Z] {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

def mean (S : Sampler Z) (f : Z → E) : E := ∫ z, S.wt z • f z ∂S.law

variable [TopologicalSpace Z]

structure Good (S : Sampler Z) : Prop where
  pos (z) : 0 ≤ S.wt z
  mass : ∫ z, S.wt z ∂S.law = 1
  integ {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] {f : Z → B} :
    Continuous f → Integrable (fun z => S.wt z • f z) S.law

variable {S : Sampler Z} {f g : Z → E}

omit [TopologicalSpace Z] in
lemma congr (h : ∀ z, S.wt z ≠ 0 → f z = g z) : S.mean f = S.mean g := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  dsimp only
  by_cases hz : S.wt z = 0
  · rw [hz, zero_smul, zero_smul]
  rw [h z hz]

namespace Good
variable (h : S.Good)
include h

lemma const [CompleteSpace E] (v : E) : S.mean (fun _ => v) = v := by
  rw [mean, integral_smul_const, h.mass, one_smul]

lemma add (hf : Continuous f) (hg : Continuous g) :
    S.mean (fun z => f z + g z) = S.mean f + S.mean g := by
  simp_rw [mean, smul_add]
  exact integral_add (h.integ hf) (h.integ hg)

lemma sub (hf : Continuous f) (hg : Continuous g) :
    S.mean (fun z => f z - g z) = S.mean f - S.mean g := by
  simp_rw [mean, smul_sub]
  exact integral_sub (h.integ hf) (h.integ hg)

lemma map [CompleteSpace E] [CompleteSpace F] (L : E →L[ℝ] F) (hf : Continuous f) :
    S.mean (fun z => L (f z)) = L (S.mean f) := by
  simp_rw [mean, ← L.map_smul]
  exact L.integral_comp_comm (h.integ hf)

lemma norm {B : ℝ} (hf : ∀ z, S.wt z ≠ 0 → ‖f z‖ ≤ B) : ‖S.mean f‖ ≤ B := by
  rw [← h.const B]
  apply norm_integral_le_of_norm_le (h.integ continuous_const)
  apply Filter.Eventually.of_forall
  intro z
  rw [norm_smul, Real.norm_of_nonneg (h.pos z), smul_eq_mul]
  by_cases hz : S.wt z = 0
  · rw [hz, zero_mul, zero_mul]
  exact mul_le_mul_of_nonneg_left (hf z hz) (h.pos z)

lemma cloth [FiniteDimensional ℝ E] [CompleteSpace F]
    {m : Z → E → F} {r B : ℝ} (hr : 0 < r)
    (hc : ∀ x, Continuous (fun z => m z x))
    (hm : ∀ z, S.wt z ≠ 0 → Cloth r (m z) B) :
    Cloth r (fun x => S.mean (fun z => m z x)) B := by
  intro k x
  rw [← h.const B]
  exact jetOn_integral isOpen_univ hr
    (h.integ continuous_const)
    (Filter.Eventually.of_forall fun z x _ => by
      by_cases hz : S.wt z = 0
      · simpa [hz] using (JetBoundAt.const (k := k) (σ := 2) (r := r) (x := x) (0 : F))
      simpa [Real.norm_of_nonneg (h.pos z)] using (hm z hz k x).const_smul (S.wt z))
    (fun x _ => (h.integ (hc x)).aestronglyMeasurable) x trivial

lemma apply {M : Z → Matrix3} (hM : Continuous M) (v : C3) :
    S.mean (fun z => M z v) = (S.mean M) v :=
  h.map ((ContinuousLinearMap.apply ℂ C3 v).restrictScalars ℝ) hM

end Good

omit [TopologicalSpace Z] in
lemma smul {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E] (a : 𝕜) :
    S.mean (fun z => a • f z) = a • S.mean f := by
  simp_rw [mean, smul_comm _ a]
  exact integral_smul ..

end Sampler

/-! ### A convolution gear -/

namespace Sampler

variable {Z : Type} [MeasurableSpace Z] [TopologicalSpace Z]

open Classical in
/-- (For good data) mean of matrix-weighted translations on a field. -/
def conv (S : Sampler Z) (M : Z → Matrix3) (d : Z → R3) : Gear where
  matrix := S.mean M
  run := if h : S.Good ∧ Continuous M ∧ Continuous d then {
    toFun := fun F x => S.mean (fun z => M z (polish F (x + d z)))
    map_add' := by
      intro F G
      rw [map_add]
      funext x
      simp_rw [Pi.add_apply, map_add]
      have hc := continuous_const (y := x) |>.add h.2.2
      exact h.1.add
        (h.2.1.clm_apply ((polish_diff F).continuous.comp hc))
        (h.2.1.clm_apply ((polish_diff G).continuous.comp hc))
    map_smul' := by
      intro t F
      rw [map_smul]
      funext x
      have eq (z) (v : C3) : M z (t • v) = t • M z v :=
        ((M z).restrictScalars ℝ).map_smul _ _
      simp_rw [Pi.smul_apply, eq]
      exact smul _
  } else 0

namespace Good
variable {S : Sampler Z} (h : S.Good)
  {M : Z → Matrix3} {d : Z → R3} (hM : Continuous M) (hd : Continuous d)
include h hM hd

lemma run_conv (F : Field) (x : R3) :
    (S.conv M d).run F x = S.mean (fun z => M z (polish F (x + d z))) := by
  simp only [conv, dite_eq_left (And.intro h (And.intro hM hd))]
  rfl

lemma conv_actual {F : Field} (hf : Differentiable ℝ F) (x : R3) :
    (S.conv M d).run F x = S.mean (fun z => M z (F (x + d z))) := by
  rw [h.run_conv hM hd, polish_eq hf]

lemma mirrors {N : Z → Matrix3} (hN : Continuous N)
    (he : ∀ z v, N z (bar v) = bar (M z v)) : Mirrors (S.conv M d) (S.conv N d) where
  run F := by
    funext x
    rw [Function.comp_apply, h.run_conv hM hd, h.run_conv hN hd, polish_bar]
    simp_rw [Function.comp_apply, he]
    exact h.map _ (hM.clm_apply ((polish_diff F).continuous.comp (continuous_const.add hd)))
  matrix v := by
    change S.mean N (bar v) = bar (S.mean M v)
    rw [← h.apply hN, ← h.apply hM]
    simp_rw [he]
    exact h.map _ (hM.clm_apply continuous_const)

lemma near {p : TierBudgets} (s : Scale p) {low : Prop}
    (hlow : low → ∀ z (v : C3), v 0 = 0 → M z v 0 = 0)
    (hshift : ∀ z, S.wt z ≠ 0 → ‖d z‖ ≤ p.κ ^ (-0.9818 : ℝ))
    {B : ℝ} (hB : 0 ≤ B) (hcost : ∀ z, S.wt z ≠ 0 → ‖M z‖ * ‖d z‖ ≤ B) :
    let T := S.conv M d
    Near s low T 1 T.matrix (B * s.price) := by
  intro T
  refine ⟨zero_le_one, by payfund [hB], ?_, ?_⟩
  · intro v
    funext x
    exact (h.conv_actual hM hd (differentiable_const _) x).trans (h.apply hM v)
  intro K n F A hF hn hcap
  have act x : T.run F x = _ := h.conv_actual hM hd hF.cloth.diff x
  have c x : Continuous (fun z => M z (F (x + d z))) :=
    hM.clm_apply (hF.cloth.cont.comp (continuous_const (y := x) |>.add hd))
  constructor
  · let err (z : Z) (x : R3) := M z (F (x + d z) - F x)
    have eq : T.run F - T.matrix ∘ F = fun x => S.mean (fun z => err z x) := by
      funext x
      change T.run F x - S.mean M (F x) = _
      rw [act, ← h.apply hM, ← h.sub (c x) (hM.clm_apply continuous_const)]
      simp only [err, map_sub]
    rw [eq]
    constructor
    · have df := hF.cloth.step hn (le_trans (le_add_of_nonneg_right zero_le_one) hcap)
      apply h.cloth (s.rad_pos hcap)
      · intro x
        simp only [err, map_sub]
        exact (c x).sub (hM.clm_apply continuous_const)
      · intro z hz
        exact ((hF.cloth.variation df (s.rad_pos hcap).le (d z)).post (M z)).relax
          (by payfund [hcost z hz, hF.nn])
    · intro x hx; by_contra a
      refine hx (Eq.trans (congr ?_) (h.const 0))
      intro z hz
      unfold err
      rw [hF.silent x a x ((dist_self x).trans_le (by payfund [])),
        hF.silent x a (x + d z) (by simpa using hshift z hz), sub_zero, map_zero]
  · intro l tr x
    let L : C3 →L[ℝ] ℂ := (EuclideanSpace.proj 0).restrictScalars ℝ
    change L (T.run F x) = 0
    rw [act, ← h.map L (c x)]
    exact Eq.trans (congr (fun z _ => hlow l z _ (tr _))) (h.const 0)

end Good
end Sampler

end VorticityPreparation.LayerGeneration.Purify.Weave

end

end OAI.MathematicalPhysics.NavierStokes
