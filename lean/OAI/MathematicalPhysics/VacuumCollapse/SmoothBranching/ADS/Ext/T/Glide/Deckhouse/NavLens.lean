module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Board
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIFT
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Straightening the meridian annulus

An elementary lens to straighten the roll positions in `Quay`. The role
of the prescription outside the annulus is to ensure that small changes
in annulus data give small changes in function values, and to provide
Lipschitz control.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Deckhouse

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Set Filter Function
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

sb_fix_matrix

local notation "X" => V 4
local notation "Z" => V 2
local notation "M" => Mat 4 4

local notation "S" => ℝ × ℝ
local notation "π" => Real.pi

def wheel (s : ℝ) : Z := vec2 s.cos s.sin
def spoke (r s : ℝ) : Z := (1+r) • wheel s
def radius (z : Z) : ℝ := √(z ⬝ᵥ z)

def sz (z : Z) : ℂ := ⟨z 0, z 1⟩

lemma val_smaller (z : Z) (i) : |z i| ≤ ‖z‖ := norm_le_pi_norm z i

lemma radius_eq (z : Z) : radius z = ‖sz z‖ := by
  rw [radius, ← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq]
  simp [dotProduct, Fin.sum_univ_two, sz, Complex.normSq_apply]

lemma radius_le (z : Z) : radius z ≤ 2*‖z‖ := by
  rw [radius_eq, two_mul]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add (val_smaller z _) (val_smaller z _))

lemma norm_le_radius (z : Z) : ‖z‖ ≤ radius z := by
  rw [radius_eq, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  fin_cases i
  · exact Complex.abs_re_le_norm (sz z)
  exact Complex.abs_im_le_norm (sz z)

lemma radius_lip (z w : Z) : |radius z - radius w| ≤ 2*‖z-w‖ := by
  rw [radius_eq, radius_eq]
  apply (abs_norm_sub_norm_le ..).trans
  rw [show sz z - sz w = sz (z-w) by apply Complex.ext <;> simp [sz]]
  simpa only [radius_eq] using radius_le (z-w)

lemma spoke_exists (z : Z) : ∃ s, |s| ≤ π ∧ spoke (radius z - 1) s = z := by
  rw [radius_eq]
  refine ⟨(sz z).arg, Complex.abs_arg_le_pi _, ?_⟩
  rw [spoke, add_sub_cancel]
  ext i; fin_cases i
  · exact Complex.norm_mul_cos_arg (sz z)
  exact Complex.norm_mul_sin_arg (sz z)

lemma wheel_le (s : ℝ) : ‖wheel s‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i; fin_cases i
  · exact Real.abs_cos_le_one _
  exact Real.abs_sin_le_one _

lemma chord {s t : ℝ} (h : |s-t| ≤ π) : |s-t| ≤ 4*‖wheel s - wheel t‖ := by
  have e : radius (wheel s - wheel t) = 2*|Real.sin ((s-t)/2)| := by
    rw [radius, dotProduct, Fin.sum_univ_two, Real.sqrt_eq_iff_mul_self_eq
      (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (by positivity)]
    simp only [Pi.sub_apply, wheel, vec2_zero, vec2_one]
    have q := Real.sin_sq_eq_half_sub ((s-t)/2)
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), Real.cos_sub, ← sq_abs (Real.sin _)] at q
    linear_combination -4*q + Real.sin_sq_add_cos_sq s + Real.sin_sq_add_cos_sq t
  have k : |(s-t)/2| ≤ π/2 := by rw [abs_div, abs_of_pos (by norm_num : 0 < (2:ℝ))]; gcongr
  have q : 1/2*|(s-t)/2| ≤ _ := le_trans (by
      gcongr ?_ * _
      rw [le_div_iff₀ Real.pi_pos]
      linarith only [Real.pi_le_four]) (Real.mul_abs_le_abs_sin k)
  rw [abs_div, abs_of_pos (by norm_num : 0 < (2:ℝ))] at q
  linarith only [q, e, radius_le (wheel s-wheel t)]

lemma radius_spoke {r : ℝ} (hr : 0 ≤ 1+r) (s : ℝ) : radius (spoke r s) = 1+r := by
  rw [radius, spoke, dotProduct, Fin.sum_univ_two, Real.sqrt_eq_iff_mul_self_eq
    (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) hr]
  simp only [Pi.smul_apply, wheel, vec2_zero, vec2_one, smul_eq_mul]
  linear_combination (1+r)^2 * Real.sin_sq_add_cos_sq s

lemma spoke_inverse {r q s t : ℝ} (hr : 0.9 ≤ 1+r) (hq : 0.9 ≤ 1+q) (h : |s-t| ≤ π) :
    |r-q| + |s-t| ≤ 18 * ‖spoke r s - spoke q t‖ := by
  have u := radius_lip (spoke r s) (spoke q t)
  rw [radius_spoke (by linarith), radius_spoke (by linarith), add_sub_add_left_eq_sub] at u
  have v : ‖spoke q t - spoke r t‖ ≤ |r-q| := by
    rw [norm_sub_rev, spoke, spoke, ← sub_smul, norm_smul, Real.norm_eq_abs, add_sub_add_left_eq_sub]
    exact mul_le_of_le_one_right (abs_nonneg _) (wheel_le _)
  have j : 0.9 * ‖wheel s-wheel t‖ ≤ ‖spoke r s - spoke r t‖ := by
    rw [spoke, spoke, ← smul_sub, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hr.trans (le_abs_self _)) (norm_nonneg _)
  linarith only [u, v, j, chord h, norm_nonneg (spoke r s-spoke q t),
    norm_sub_le_norm_sub_add_norm_sub (spoke r s) (spoke q t) (spoke r t)]

lemma spoke_per (r) : Periodic (spoke r) (2*π) := fun s => by simp [spoke, wheel]

def revZ {R : Type} [Neg R] (z : Fin 2 → R) := vec2 (z 0) (-z 1)

lemma spoke_neg (r s) : spoke r (-s) = revZ (spoke r s) := by
  ext i; fin_cases i <;> simp [spoke, wheel, revZ]

@[simp] lemma revZrevZ {R : Type} [AddGroup R] (z : Fin 2 → R) : revZ (revZ z) = z := by
  ext i; fin_cases i <;> simp [revZ]

lemma revZ_sub {R : Type} [AddCommGroup R] (z w : Fin 2 → R) :
    revZ (z-w) = revZ z - revZ w := by
  ext i; fin_cases i <;> simp [revZ]
  abel

lemma revZ_le (z : Z) : ‖revZ z‖ ≤ ‖z‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i; fin_cases i
  · exact val_smaller z _
  change ‖-z 1‖ ≤ _; rw [norm_neg]; exact val_smaller z _

namespace Lens
open SmoothBranching.Extensions

local notation "ε" => (1/1000000 : ℝ)
local notation "η" => (1/50000 : ℝ)

variable (σ : ℝ) (y : S → Z)

def err (x : S) : Z := spoke x.1 x.2 - y x

structure Fit : Prop where
  tiny : 0 ≤ σ ∧ σ ≤ 1/10^6
  small {x} : |x.1| ≤ σ → ‖err y x‖ ≤ ε
  lip {x w} : |x.1| ≤ σ → |w.1| ≤ σ → ‖err y x - err y w‖ ≤ ε * (|x.1-w.1| + |x.2-w.2|)
  per {r} : |r| ≤ σ → Periodic (fun t => y (r, t)) (2*π)
  rev {r} : |r| ≤ σ → ∀ t, y (r, -t) = revZ (y (r, t))

def point (z : Z) (i : Fin 2) (x : S) : ℝ := err y x i + η * ‖z - y x‖

def cone (z : Z) (i : Fin 2) : Set ℝ := insert ε (point y z i '' {x | |x.1| ≤ σ})

def extension (z : Z) (i : Fin 2) : ℝ := sInf (cone σ y z i)

def change (z : Z) : Z := (1/2:ℝ) • (extension σ y z + revZ (extension σ y (revZ z)))

def map (z : Z) := z + change σ y z

variable {σ y}

lemma map_rev (z : Z) : map σ y (revZ z) = revZ (map σ y z) := by
  unfold map change
  rw [revZrevZ]
  ext i; fin_cases i <;> simp [revZ] <;> ring

namespace Fit

variable (h : Fit σ y) {x w : S}
include h

lemma lower {z i} : -ε ∈ lowerBounds (cone σ y z i) := by
  rintro _ (rfl|⟨x, hx, rfl⟩)
  · norm_num
  exact le_add_of_le_of_nonneg (abs_le.mp ((val_smaller _ i).trans (h.small hx))).1 (by positivity)

lemma to_le {z i v} (hv : v ∈ cone σ y z i) : extension σ y z i ≤ v :=
  csInf_le ⟨_, h.lower⟩ hv

lemma bound_extension (z) : ‖extension σ y z‖ ≤ ε :=
  (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun _ =>
    abs_le.mpr ⟨le_csInf ⟨_, .inl rfl⟩ h.lower, h.to_le (.inl rfl)⟩

lemma padding {r : ℝ} (hr : |r| ≤ σ) : 0.9 ≤ 1+r := by
  linarith only [(abs_le.mp hr).1, h.tiny.2]

lemma inverse (hx : |x.1| ≤ σ) (hw : |w.1| ≤ σ) (hs : |x.2 - w.2| ≤ π) :
    |x.1-w.1| + |x.2-w.2| ≤ 20 * ‖y x - y w‖ := by
  have d := spoke_inverse (h.padding hx) (h.padding hw) hs
  rw [show spoke x.1 x.2 - spoke w.1 w.2 = err y x - err y w + (y x - y w) by
    unfold err; abel] at d
  linarith only [d, norm_add_le (err y x - err y w) (y x - y w), h.lip hx hw, norm_nonneg (y x-y w)]

lemma spatial (hx : |x.1| ≤ σ) (hw : |w.1| ≤ σ) :
    ‖err y x - err y w‖ ≤ η * ‖y x - y w‖ := by
  obtain ⟨n, hn⟩ := (existsUnique_add_zsmul_mem_Ico Real.two_pi_pos w.2 (x.2 - π)).exists
  let v : S := (w.1, w.2+n • (2*π))
  have hs : |x.2 - v.2| ≤ π := by
    dsimp only [v]; rw [abs_le]; constructor <;> linarith only [hn.1, hn.2]
  have hv : |v.1| ≤ σ := hw
  have e : y v = y w := (h.per hw).zsmul n _
  have f : err y v = err y w := congrArg₂ (· - ·) ((spoke_per w.1).zsmul n _) e
  rw [← f, ← e]
  linarith only [h.lip hx hv, h.inverse hx hv hs]

lemma at_image (hx : |x.1| ≤ σ) : extension σ y (y x) = err y x := by
  ext i
  apply le_antisymm
  · simpa [point] using h.to_le (z := y x) (i := i) (.inr ⟨x, hx, rfl⟩)
  apply le_csInf ⟨_, .inl rfl⟩
  rintro _ (rfl | ⟨w, hw, rfl⟩)
  · exact le_trans (le_abs_self _) ((val_smaller _ i).trans (h.small hx))
  exact sub_le_iff_le_add'.mp (abs_le.mp ((val_smaller _ i).trans (h.spatial hx hw))).2

lemma maps_to (hx : |x.1| ≤ σ) : map σ y (y x) = spoke x.1 x.2 := by
  rw [map, change, h.at_image hx, ← h.rev hx, h.at_image (x := (x.1, -x.2)) hx, err, err]
  simp only [spoke_neg, h.rev hx, Prod.mk.eta, ← revZ_sub, revZrevZ]
  module

variable {y' : S → Z} {u : ℝ}

lemma compare₁ (hu : 0 ≤ u) (hy : ∀ x, |x.1| ≤ σ → ‖y x - y' x‖ ≤ u) (z v i) :
    extension σ y z i - extension σ y' v i ≤ 2*u + η*‖z-v‖ := by
  rw [sub_le_comm]
  apply le_csInf ⟨_, .inl rfl⟩
  rintro _ (rfl | ⟨x, hx, rfl⟩)
  · exact sub_le_iff_le_add.mpr (le_add_of_le_of_nonneg (h.to_le (.inl rfl)) (by positivity))
  apply le_trans (sub_le_sub_right (h.to_le (.inr ⟨x, hx, rfl⟩)) _)
  have g := (abs_le.mp ((val_smaller _ i).trans (hy x hx))).1
  simp only [point, err, Pi.sub_apply] at g ⊢
  linarith only [g, norm_sub_le_norm_sub_add_norm_sub z v (y x),
    norm_sub_le_norm_sub_add_norm_sub v (y' x) (y x), norm_sub_rev (y' x) (y x), hy x hx, hu]

lemma compare₂ (h' : Fit σ y') (hu : 0 ≤ u) (hy : ∀ x, |x.1| ≤ σ → ‖y x - y' x‖ ≤ u) (z v) :
    ‖extension σ y z - extension σ y' v‖ ≤ 2*u + η*‖z-v‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  refine abs_le.mpr ⟨?_, h.compare₁ hu hy z v i⟩
  rw [Pi.sub_apply, neg_le, neg_sub, norm_sub_rev]
  apply h'.compare₁ hu
  intro x hx; rw [norm_sub_rev]; exact hy x hx

omit h in
lemma avg {a b : Z} {c : ℝ} (ha : ‖a‖ ≤ c) (hb : ‖b‖ ≤ c) :
    ‖(1/2:ℝ) • (a + revZ b)‖ ≤ c := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  linarith only [ha, (revZ_le _).trans hb, norm_add_le a (revZ b)]

lemma change_le (z) : ‖change σ y z‖ ≤ ε :=
  avg (h.bound_extension _) (h.bound_extension _)

lemma compare (h' : Fit σ y') (hu : 0 ≤ u) (hy : ∀ x, |x.1| ≤ σ → ‖y x - y' x‖ ≤ u) (z v) :
    ‖change σ y z - change σ y' v‖ ≤ 2*u + η*‖z-v‖ := by
  rw [change, change, ← smul_sub, add_sub_add_comm, ← revZ_sub]
  apply avg (h.compare₂ h' hu hy ..)
  apply (h.compare₂ h' hu hy ..).trans
  rw [← revZ_sub]; gcongr; exact revZ_le _

lemma drift (z v) : ‖change σ y z - change σ y v‖ ≤ η*‖z-v‖ := by
  simpa using h.compare h (le_refl 0) (by simp) z v

lemma one_one : Injective (map σ y) := by
  intro z v e
  have q := h.drift z v
  rw [show change σ y z - change σ y v = v-z from by unfold map at e; linear_combination (norm:=abel) e,
    norm_sub_rev] at q
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith only [q]))

lemma backward {z : Z} (hx : |x.1| ≤ σ) (hz : map σ y z = spoke x.1 x.2) : y x = z :=
  h.one_one ((h.maps_to hx).trans hz.symm)

lemma continuous : Continuous (map σ y) := by
  have : LipschitzWith ⟨η, by positivity⟩ (change σ y) := LipschitzWith.of_dist_le_mul fun z v => by
    rw [dist_eq_norm, dist_eq_norm]; exact h.drift z v
  exact continuous_id'.add this.continuous

lemma inside {z : Z} {r} (hz : radius (map σ y z) = 1+r) (hr : |r| ≤ σ) :
    ∃ s, |s| ≤ π ∧ y (r, s) = z := by
  obtain ⟨s, hs, e⟩ := spoke_exists (map σ y z)
  rw [hz, add_sub_cancel_left] at e
  exact ⟨s, hs, h.backward hr e.symm⟩

lemma short {z : Z} (hz : radius (map σ y z) ≤ 1+σ) (i) : |z i| < 2 := by
  have := (norm_le_radius _).trans hz
  rw [map] at this
  apply (val_smaller z i).trans_lt
  have u := norm_le_norm_sub_add z (-change σ y z)
  rw [sub_neg_eq_add, norm_neg] at u
  linarith only [this, u, h.change_le z, h.tiny.2]

lemma around : Continuous (fun z => radius (map σ y z)) := by
  apply Continuous.comp (g:=radius) _ h.continuous
  unfold radius dotProduct; fun_prop

lemma horizontal {z : Z} (hz : radius (map σ y z) ≤ 1+σ) :
    ∃ s t, |s| ≤ π ∧ |t| ≤ π ∧ y (σ, s) 0 ≤ z 0 ∧ z 0 ≤ y (σ, t) 0 := by
  let f := fun u => radius (map σ y (vec2 u (z 1)))
  have c : Continuous f := h.around.comp' (by
    rw [continuous_pi_iff]; intro i; fin_cases i
    · exact continuous_id'
    exact continuous_const)
  have a := abs_lt.mp (h.short hz 0)
  have b : f (z 0) ≤ 1+σ := by
    dsimp only [f]; rwa [show vec2 (z 0) (z 1) = z by ext i; fin_cases i <;> rfl]
  have q : ∀ u, |u| = 2 → 1+σ ≤ f u := by
    intro u e; by_contra! bad
    have : |u| < 2 := h.short bad.le 0
    exact this.ne e
  obtain ⟨u, hu, eu⟩ := intermediate_value_Icc' a.1.le c.continuousOn ⟨b, q _ (by norm_num)⟩
  obtain ⟨v, hv, ev⟩ := intermediate_value_Icc a.2.le c.continuousOn ⟨b, q _ (by norm_num)⟩
  have sig := (abs_of_nonneg h.tiny.1).le
  obtain ⟨s, hs, es⟩ := h.inside eu sig
  obtain ⟨t, ht, et⟩ := h.inside ev sig
  exact ⟨s, t, hs, ht, es.symm ▸ (show vec2 u (z 1) 0 ≤ _ from hu.2),
    et.symm ▸ (show _ ≤ vec2 v (z 1) 0 from hv.1)⟩

end Fit

def Round (σ : ℝ) (y : S → Z) : Prop :=
  ∀ r, |r| ≤ σ →
    let f := fun s => y (r, s) 0
    Continuous f ∧ Differentiable ℝ (deriv f) ∧ ∀ s, |deriv (deriv f) s + s.cos| ≤ ε

namespace Fit

variable (h : Fit σ y) (hrd : Round σ y) {r : ℝ}
include h hrd

lemma decreasing (hr : |r| ≤ σ) : StrictAntiOn (fun s => y (r, s) 0) (Icc 0 π) := by
  let f := fun s => y (r, s) 0
  obtain ⟨hc, hd, hb⟩ := hrd _ hr
  apply strictAntiOn_of_deriv_neg (convex_Icc ..) hc.continuousOn
  rw [interior_Icc]
  intro s hs
  change deriv f s < 0
  have even : ∀ s, f (-s) = f s := fun s => by unfold f; rw [h.rev hr]; rfl
  let g := fun t => deriv f t + Real.sin t
  have h0 : g 0 = 0 := by
    have e := deriv_comp_neg f 0
    rw [neg_zero, funext even] at e
    unfold g; rw [Real.sin_zero]; linarith only [e]
  have hp : g π = 0 := by
    have symm : ∀ s, f (2*π - s) = f s := fun s => by
      rw [show 2*π-s = -s+2*π by ring, ← even s]
      exact congrFun (h.per hr (-s)) 0
    have e := deriv_comp_const_sub f (2*π) π
    rw [show 2*π-π = π by ring, funext symm] at e
    unfold g; rw [Real.sin_pi]; linarith only [e]
  have lip (u t) : ‖g u - g t‖ ≤ ε * ‖u - t‖ := by
    apply convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun x _ => (hd x).add (Real.differentiableAt_sin)) _ trivial trivial
    intro x _
    rw [deriv_add (hd _) (Real.differentiableAt_sin), Real.deriv_sin]
    exact hb x
  have sine {t} (ht : 0 < t) (ht' : t ≤ π/2) : ε*t < Real.sin t :=
    (mul_lt_mul_of_pos_right (show ε < 2/π from (lt_div_iff₀ Real.pi_pos).mpr (by
        linarith only [Real.pi_le_four])) ht).trans_le (Real.mul_le_sin ht.le ht')
  have : g s < Real.sin s := by
    rcases le_total s (π/2) with l|l
    · have a := lip s 0
      rw [h0, sub_zero, sub_zero, Real.norm_of_nonneg hs.1.le] at a
      exact lt_of_le_of_lt (le_trans (le_abs_self _) a) (sine hs.1 l)
    have hp' := sub_pos.mpr hs.2
    have a := lip s π
    rw [hp, sub_zero, norm_sub_rev, Real.norm_of_nonneg hp'.le] at a
    rw [← Real.sin_pi_sub s]
    exact lt_of_le_of_lt (le_trans (le_abs_self _) a) (sine hp' (by linarith only [l]))
  unfold g at this; linarith only [this]

lemma vertical_unique (hr : |r| ≤ σ) {z v}
    (hz : radius (map σ y z) = 1+r) (hv : radius (map σ y v) = 1+r)
    (e : z 0 = v 0) : |z 1| = |v 1| := by
  have rep {w} (hw : radius (map σ y w) = 1+r) :
      ∃ s ∈ Icc 0 π, y (r, s) 0 = w 0 ∧ |y (r, s) 1| = |w 1| := by
    obtain ⟨s, hs, rfl⟩ := h.inside hw hr
    rcases le_total 0 s with h'|h'
    · exact ⟨s, ⟨h', (abs_le.mp hs).2⟩, rfl, rfl⟩
    refine ⟨-s, ⟨neg_nonneg.mpr h', neg_le.mp (abs_le.mp hs).1⟩, ?_⟩
    rw [h.rev hr]
    exact ⟨rfl, abs_neg _⟩
  obtain ⟨s, hs, es, es'⟩ := rep hz
  obtain ⟨t, ht, et, et'⟩ := rep hv
  rw [←es', ←et', (h.decreasing hrd hr).injOn hs ht (es.trans <| e.trans et.symm)]

omit h hrd in
lemma radius_rev (z : Z) : radius (revZ z) = radius z := by simp [radius, dotProduct, Fin.sum_univ_two, revZ]

/-- A vertical ray cannot go from outside to inside a level. -/
lemma vertical (hr : |r| ≤ σ) {z v : Z}
    (e : z 0 = v 0) (hz : |z 1| ≤ |v 1|) (hv : radius (map σ y v) < 1+r) :
    radius (map σ y z) ≤ 1+r := by
  by_contra! bad
  let f := fun t => radius (map σ y (vec2 (z 0) t))
  have c : Continuous f := h.around.comp' (by
    rw [continuous_pi_iff]; intro i; fin_cases i
    · exact continuous_const
    exact continuous_id')
  have eq (w : Z) (he : z 0 = w 0) : f |w 1| = radius (map σ y w) := by
    unfold f; rw [he]
    rcases le_total 0 (w 1) with l|l
    · rw [abs_of_nonneg l, show vec2 _ _ = w by ext i; fin_cases i <;> rfl]
    rw [abs_of_nonpos l, ← revZ, map_rev, radius_rev]
  rw [← eq z rfl] at bad
  have add := add_le_add_right (abs_le.mp hr).2 1
  have h2 := h.short (hv.le.trans (show 1+r ≤ 1+σ from by linarith only [add])) 1
  rw [← eq v e] at hv
  have high : 1+r ≤ f 2 := by
    by_contra! low
    have : |(2:ℝ)| < 2 := h.short (low.le.trans (by linarith only [add])) 1
    norm_num at this
  obtain ⟨s, hs, es⟩ := intermediate_value_Icc' hz c.continuousOn ⟨hv.le, bad.le⟩
  obtain ⟨t, ht, et⟩ := intermediate_value_Icc h2.le c.continuousOn ⟨hv.le, high⟩
  have eq' : |s| = |t| := h.vertical_unique hrd hr es et rfl
  rw [abs_of_nonneg ((abs_nonneg _).trans hs.1), abs_of_nonneg ((abs_nonneg _).trans ht.1)] at eq'
  subst t
  rw [hs.2.antisymm ht.1] at es
  exact hv.ne es

end Fit

/-- Solve for both annulus coordinates at once. -/
def residual (y : ℝ × S → Z) (q : (ℝ × Z) × S) : Z := y (q.1.1, q.2) - q.1.2

def partialD (y : ℝ × S → Z) (a : ℝ × Z) (x : S) :=
  fderiv ℝ (residual y) (a, x) ∘L .inr ℝ _ _

structure Family (σ : ℝ) (y : ℝ × S → Z) : Prop where
  fit {p} : |p| ≤ σ → Fit σ (fun x => y (p, x))
  cd {p x} : |p| ≤ σ → |x.1| ≤ σ → ContDiffAt ℝ 1 y (p, x)
  varies {p q x} : |p| ≤ σ → |q| ≤ σ → |x.1| ≤ σ →
    ‖y (p, x)-y (q, x)‖ ≤ ε * |p-q|

def straighten (σ : ℝ) (y : ℝ × S → Z) (a : ℝ × Z) :=
  map σ (fun x => y (a.1, x)) a.2

structure Branch (σ : ℝ) (y : ℝ × S → Z) (a : ℝ × Z) (g : ℝ × Z → S) : Prop where
  r : |(g a).1| < σ
  s : |(g a).2| ≤ π
  pivot : (partialD y a (g a)).IsInvertible
  norm : ‖(partialD y a (g a)).inverse‖ ≤ 20
  cont : ContinuousAt g a
  solves : ∀ᶠ b in 𝓝 a, residual y (b, g b) = 0
  eqn : straighten σ y =ᶠ[𝓝 a] uncurry spoke ∘ g

private lemma pivot {f : S → Z} {x} (hd : DifferentiableAt ℝ f x)
    (hf : ∀ᶠ t in 𝓝 x, ‖t-x‖ ≤ 20 * ‖f t - f x‖) :
    (fderiv ℝ f x).IsInvertible ∧ ‖(fderiv ℝ f x).inverse‖ ≤ 20 := by
  let L := fderiv ℝ f x
  have h (v : S) : ‖v‖ ≤ 20 * ‖L v‖ := by
    let g (t : ℝ) := x + t • v
    have e : g 0 = x := by simp [g]
    have hg : HasDerivAt g v 0 := by simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
    have hc := (show HasFDerivAt f L (g 0) from e.symm ▸ hd.hasFDerivAt).comp_hasDerivAt _ hg
    apply le_of_tendsto_of_tendsto hg.tendsto_slope.norm (hc.tendsto_slope.norm.const_mul _)
    rw [← e] at hf
    filter_upwards [hg.continuousAt.continuousWithinAt.tendsto.eventually hf] with t ht
    rw [slope_def_module, slope_def_module, norm_smul, norm_smul, mul_left_comm (20:ℝ)]
    exact mul_le_mul_of_nonneg_left ht (norm_nonneg _)
  have i : Injective L.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    change L v = 0 at hv
    simpa [hv] using h v
  have hi : L.IsInvertible := by
    have n : Module.finrank ℝ (S) = Module.finrank ℝ (Z) := by
      simp [V]
    exact ⟨(LinearEquiv.ofBijective L.toLinearMap ⟨i,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank n).mp i⟩).toContinuousLinearEquiv, rfl⟩
  exact ⟨hi, L.inverse.opNorm_le_bound (by norm_num) fun u => by
    simpa only [hi.self_apply_inverse] using h (L.inverse u)⟩

lemma Family.branch {y : ℝ × S → Z} (h : Family σ y) {a : ℝ × Z}
    (hp : |a.1| < σ) (hr : |radius (straighten σ y a)-1| < σ) : ∃ g, Branch σ y a g := by
  have fit := h.fit hp.le
  obtain ⟨s, hs, e⟩ := fit.inside (z := a.2) (by rw [add_sub_cancel]; rfl) hr.le
  let x := (radius (straighten σ y a)-1, s)
  have hx : |x.1| < σ := hr
  have cd : ContDiffAt ℝ 1 (residual y) (a, x) :=
    ((h.cd hp.le hx.le).comp (a, x) (contDiffAt_fst.fst.prodMk contDiffAt_snd)).sub contDiffAt_fst.snd
  have d := cd.differentiableAt (by decide)
  have ds := d.comp x ((differentiableAt_const a).prodMk differentiableAt_id)
  change DifferentiableAt ℝ (fun t => residual y (a, t)) x at ds
  have ri : ∀ᶠ t in 𝓝 x, |t.1| < σ := continuous_fst.abs.continuousAt.eventually (gt_mem_nhds hx)
  have pv := pivot ds (by
    have si : ∀ᶠ t in 𝓝 x, |t.2-x.2| < π :=
      (continuous_snd.sub continuous_const).abs.continuousAt.eventually
        (gt_mem_nhds (by simpa using Real.pi_pos))
    filter_upwards [ri, si] with t ht st
    simp only [residual, sub_sub_sub_cancel_right]
    apply le_trans _ (fit.inverse ht.le hx.le st.le)
    exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _)))
  obtain ⟨_, g, c, eg, -, sol, -⟩ := (cd.tendsCAt (l := pure ())).exists_implicit le_rfl
    (sub_eq_zero.mpr e) pv.1
  have con := c.contDiffAt.continuousAt
  rw [show fderiv ℝ (fun t => residual y (a, t)) x = partialD y a x from fderiv_slice2 d, ← eg] at pv
  rw [← eg] at ri hx
  refine ⟨g, hx, by rw [eg]; exact hs, pv.1, pv.2, con, sol, ?_⟩
  have pi : ∀ᶠ b in 𝓝 a, |b.1| < σ := continuous_fst.abs.continuousAt.eventually (gt_mem_nhds hp)
  filter_upwards [pi, con.eventually ri, sol] with b pb rb sb
  have e := (h.fit pb.le).maps_to rb.le
  rwa [show y (b.1, g b) = b.2 from sub_eq_zero.mp sb] at e

lemma wheel_lip (s t) : ‖wheel s - wheel t‖ ≤ |s-t| := by
  rw [pi_norm_le_iff_of_nonneg (abs_nonneg _)]
  intro i; fin_cases i
  · exact Real.abs_cos_sub_cos_le ..
  exact Real.abs_sin_sub_sin_le ..

lemma Fit.bound (h : Fit σ y) {x v : S} (hx : |x.1| ≤ σ) (hv : |v.1| ≤ σ) :
    ‖y x - y v‖ ≤ 4*‖x-v‖ := by
  have a : ‖spoke x.1 x.2 - spoke v.1 v.2‖ ≤ 2*|x.2-v.2| + |x.1-v.1| := by
    apply (norm_sub_le_norm_sub_add_norm_sub _ (spoke x.1 v.2) _).trans
    simp only [spoke, ← smul_sub, ← sub_smul, norm_smul, Real.norm_eq_abs, add_sub_add_left_eq_sub]
    apply add_le_add (mul_le_mul _ (wheel_lip ..) (norm_nonneg _) (by norm_num))
      (mul_le_of_le_one_right (abs_nonneg _) (wheel_le _))
    rw [abs_le] at hx ⊢; constructor <;> linarith only [hx, h.tiny.2]
  rw [show y x - y v = spoke x.1 x.2 - spoke v.1 v.2 - (err y x - err y v) by unfold err; abel]
  apply (norm_sub_le ..).trans
  have b : |x.1-v.1| ≤ ‖x-v‖ := le_max_left ..
  have c : |x.2-v.2| ≤ ‖x-v‖ := le_max_right ..
  linarith only [a, b, c, h.lip hx hv, norm_nonneg (x-v)]

lemma Family.derivative {y : ℝ × S → Z} (h : Family σ y) {x : ℝ × S}
    (hp : |x.1| < σ) (hr : |x.2.1| < σ) :
    ‖fderiv ℝ y x‖ ≤ 5 := by
  have mem : {z | |z.1| ≤ σ ∧ |z.2.1| ≤ σ} ∈ 𝓝 x :=
    (continuous_fst.abs.continuousAt.eventually (ge_mem_nhds hp)).and
      (continuous_snd.fst.abs.continuousAt.eventually (ge_mem_nhds hr))
  refine norm_fderiv_le_of_lipschitzOn _ (C:=⟨5, by norm_num⟩) mem
    (.of_dist_le_mul fun u hu v hv => ?_)
  rw [dist_eq_norm, dist_eq_norm]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (y (v.1, u.2)) _).trans
  apply (add_le_add (h.varies hu.1 hv.1 hu.2) ((h.fit hv.1).bound hu.2 hv.2)).trans
  change _ ≤ 5*_
  have a : |u.1-v.1| ≤ ‖u-v‖ := le_max_left ..
  have b : ‖u.2-v.2‖ ≤ ‖u-v‖ := le_max_right ..
  linarith only [a, b, norm_nonneg (u-v)]

end Lens

/-! ## The two meridian coordinate systems -/

inductive Way | plain | normal

section
variable {R : Type} [Field R]

def depth (P o p n : R) : R := o * (n-(p-P))

def station (P o : R) : Way → R → R → R
  | .plain => fun _ r => P-o*r
  | .normal => fun q _ => P+q

def height (o : R) : Way → R → R → R
  | .plain => fun _ _ => 0
  | .normal => fun q r => q+o*r

lemma depth_station {P o : R} (ho : o = 1 ∨ o = -1) (i : Way) (q r) :
    depth P o (station P o i q r) (height o i q r) = r := by
  rcases ho with rfl|rfl <;> cases i <;> simp [depth, station, height]

def line (P o : R) (d : Roll R) (i : Way) (x : R × R × R) :=
  d.z (station P o i x.1 x.2.1) (height o i x.1 x.2.1) x.2.2
end

def rim (u : Quay.Pin) := 10*u.W

def edge (s : ℝ) : Z := vec2 (-s.sin) s.cos

lemma edge_bound (s) : ‖edge s‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i; fin_cases i
  · change |-s.sin| ≤ _; rw [abs_neg]; exact Real.abs_sin_le_one _
  exact Real.abs_cos_le_one _

lemma wheel_der (s) : HasDerivAt wheel (edge s) s := by
  rw [hasDerivAt_pi]
  intro i; fin_cases i
  · exact Real.hasDerivAt_cos _
  exact Real.hasDerivAt_sin _

local notation "δ" => ((2 : ℝ) / 10^7)
local notation "ε" => ((1 : ℝ) / 1000000)

def zAll {R : Type} (d : Roll R) (x : R × R × R) := d.z x.1 x.2.1 x.2.2

structure Clear (o : ℝ) (d : Roll ℝ) (p n s : ℝ) : Prop where
  cd : ContDiffAt ℝ 2 (zAll d) (p, n, s)
  pos : ‖d.z p n s - wheel s‖ ≤ δ
  posP : ‖deriv (d.z · n s) p + o • wheel s‖ ≤ δ
  posN : ‖deriv (d.z p · s) n - o • wheel s‖ ≤ δ
  posT : ‖deriv (d.z p n) s - edge s‖ ≤ δ

def Convexity (d : Roll ℝ) (p s : ℝ) : Prop := ‖deriv (deriv (d.z p 0)) s + wheel s‖ ≤ δ

structure Fine (u : Quay.Pin) (o : ℝ) (d : Roll ℝ) : Prop where
  tiny : 0 < u.W ∧ u.W < 1/10^10
  sign : o = 1 ∨ o = -1
  loop {p n} : u.RoomR p n → Periodic (d.z p n) (2*π)
  rev {p n} : u.RoomR p n → ∀ s, d.z p n (-s) = revZ (d.z p n s)
  clear {p n s} : |p-u.P| ≤ 2*rim u → |n| ≤ 2*rim u → |s| ≤ π → Clear o d p n s

variable {u : Quay.Pin} {o : ℝ} {d : Roll ℝ} {p n s : ℝ}

lemma Clear.path (h : Clear o d p n s) : ContDiffAt ℝ 2 (d.z p n) s :=
  h.cd.comp (g:=zAll d) (f:=fun t => (p, n, t)) s (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))

lemma via_period (s : ℝ) : ∃ j : ℤ, |s+j • (2*π)| ≤ π := by
  obtain ⟨j, hj⟩ := (existsUnique_add_zsmul_mem_Ico Real.two_pi_pos s (-π)).exists
  exact ⟨j, abs_le.mpr ⟨hj.1, by linarith only [hj.2]⟩⟩

lemma wheel_per : Periodic wheel (2*π) := fun s => by simp [wheel]
lemma edge_per : Periodic edge (2*π) := fun s => by simp [edge]

lemma twist {f : ℝ → Z} {c} (hf : Periodic f c) : Periodic (deriv f) c :=
  fun s => by rw [← deriv_comp_add_const, funext hf]

namespace Fine

variable (h : Fine u o d)
local notation "σ" => rim u
include h

lemma pos : 0 < σ := mul_pos (by norm_num) h.tiny.1

lemma room (hp : |p-u.P| ≤ 2*σ) (hn : |n| ≤ 2*σ) : u.RoomR p n :=
  have a : 2*σ < 100*u.W := by unfold rim; linarith only [h.tiny.1]
  ⟨hp.trans_lt a, hn.trans_lt a⟩

lemma full (hp : |p-u.P| ≤ 2*σ) (hn : |n| ≤ 2*σ) (s) : Clear o d p n s := by
  obtain ⟨j, hj⟩ := via_period s
  let c := j • (2*π)
  have a := h.clear hp hn hj
  have ⟨p₁, n₁⟩ := h.room hp hn
  have l := h.loop (h.room hp hn)
  have P : ∀ᶠ p in 𝓝 p, |p-u.P| < 100*u.W :=
    (continuous_id'.sub continuous_const).abs.continuousAt.eventually (gt_mem_nhds p₁)
  have N : ∀ᶠ n in 𝓝 n, |n| < 100*u.W :=
    continuous_id'.abs.continuousAt.eventually (gt_mem_nhds n₁)
  constructor
  · apply (a.cd.comp (p, n, s) (contDiffAt_fst.prodMk
      (contDiffAt_snd.fst.prodMk (contDiffAt_snd.snd.add (contDiffAt_const (c:=c)))))).congr_of_eventuallyEq
    filter_upwards [continuous_fst.continuousAt.eventually P,
        continuous_snd.fst.continuousAt.eventually N] with x hp hn
    exact ((h.loop ⟨hp, hn⟩).zsmul j _).symm
  · simpa only [wheel_per.zsmul j s, l.zsmul j s] using a.pos
  · have e : (d.z · n (s+c)) =ᶠ[𝓝 p] (d.z · n s) :=
      P.mono fun _ hp => (h.loop ⟨hp, n₁⟩).zsmul j s
    rw [← e.deriv_eq, ← wheel_per.zsmul j s]
    exact a.posP
  · have e : (d.z p · (s+c)) =ᶠ[𝓝 n] (d.z p · s) :=
      N.mono fun _ hn => (h.loop ⟨p₁, hn⟩).zsmul j s
    rw [← e.deriv_eq, ← wheel_per.zsmul j s]
    exact a.posN
  simpa only [edge_per.zsmul j s, (twist l).zsmul j s] using a.posT

def diff (u : Quay.Pin) (o : ℝ) (d : Roll ℝ) (p n s) :=
  spoke (depth u.P o p n) s - d.z p n s

omit h in
private lemma lip {D : Set ℝ} (hD : Convex ℝ D) {f : ℝ → Z} {c x w}
    (hx : x ∈ D) (hw : w ∈ D) (hf : ∀ x ∈ D, ∃ v, ‖v‖ ≤ c ∧ HasDerivAt f v x) :
    ‖f x - f w‖ ≤ c*|x-w| :=
  hD.norm_image_sub_le_of_norm_deriv_le (fun x h => (hf x h).choose_spec.2.differentiableAt)
    (fun x h => by obtain ⟨_, hv, j⟩ := hf x h; rwa [j.deriv]) hw hx

lemma abs_o : |o| = 1 := by rcases h.sign with rfl|rfl <;> simp

lemma shallow (hp : |p-u.P| ≤ 2*σ) (hn : |n| ≤ 2*σ) : |depth u.P o p n| ≤ δ := by
  rw [depth, abs_mul, h.abs_o, one_mul]
  apply (abs_sub _ _).trans
  unfold rim at hp hn
  linarith only [hp, hn, h.tiny.2]

local notation "E" => diff u o d

lemma bound (hp : |p-u.P| ≤ 2*σ) (hn : |n| ≤ 2*σ) (s) : ‖E p n s‖ ≤ ε := by
  rw [diff, spoke, add_smul, one_smul, add_comm, add_sub_assoc]
  apply (norm_add_le ..).trans
  rw [norm_smul, norm_sub_rev]
  exact (add_le_add ((mul_le_of_le_one_right (norm_nonneg _) (wheel_le _)).trans (h.shallow hp hn))
    (h.full hp hn s).pos).trans (by norm_num)

lemma pitch {q} (hp : |p-u.P| ≤ 2*σ) (hq : |q-u.P| ≤ 2*σ) (hn : |n| ≤ 2*σ) (s) :
    ‖E p n s - E q n s‖ ≤ δ*|p-q| := by
  apply lip (f:= (E · n s)) (convex_closedBall u.P _) hp hq
  intro p hp
  have a := h.full hp hn s
  have hd : DifferentiableAt ℝ (d.z · n s) p :=
    (a.cd.differentiableAt (by decide)).comp (g:=zAll d) (f:=fun t => (t, n, s)) p
      (differentiableAt_id.prodMk (differentiableAt_const _))
  have k := ((((hasDerivAt_id' p).sub_const u.P).const_sub n).const_mul o).const_add 1
  refine ⟨_, ?_, (k.smul_const (wheel s)).sub hd.hasDerivAt⟩
  rw [mul_neg_one, neg_smul, norm_sub_rev, sub_neg_eq_add]
  exact a.posP

lemma normal {m} (hp : |p-u.P| ≤ 2*σ) (hn : |n| ≤ 2*σ) (hm : |m| ≤ 2*σ) (s) :
    ‖E p n s - E p m s‖ ≤ δ*|n-m| := by
  apply lip (f:= (E p · s)) (convex_Icc ..) (abs_le.mp hn) (abs_le.mp hm)
  intro n hn
  have a := h.full hp (abs_le.mpr hn) s
  have hd : DifferentiableAt ℝ (d.z p · s) n :=
    (a.cd.differentiableAt (by decide)).comp (g:=zAll d) (f:=fun t => (p, t, s)) n (by fun_prop)
  have k := (((hasDerivAt_id' n).sub_const (p-u.P)).const_mul o).const_add 1
  refine ⟨_, ?_, (k.smul_const (wheel s)).sub hd.hasDerivAt⟩
  rw [mul_one, norm_sub_rev]
  exact a.posN

lemma angle (hp : |p-u.P| ≤ 2*σ) (hn : |n| ≤ 2*σ) (s t) :
    ‖E p n s - E p n t‖ ≤ ε*|s-t| := by
  apply lip convex_univ trivial trivial
  intro s _
  have a := h.full hp hn s
  have k := (wheel_der s).const_smul (1+depth u.P o p n)
  refine ⟨_, ?_, k.sub (a.path.differentiableAt (by decide)).hasDerivAt⟩
  rw [add_smul, one_smul, add_comm, add_sub_assoc]
  apply (norm_add_le ..).trans
  rw [norm_smul, norm_sub_rev]
  exact (add_le_add ((mul_le_of_le_one_right (norm_nonneg _) (edge_bound _)).trans (h.shallow hp hn))
    a.posT).trans (by norm_num)

local notation "A" => station u.P o
local notation "B" => height o
local notation "Y" => line u.P o d

lemma rooms (i : Way) {q r} (hq : |q| ≤ σ) (hr : |r| ≤ σ) :
    |A i q r-u.P| ≤ 2*σ ∧ |B i q r| ≤ 2*σ := by
  cases i
  · simp only [station, height, sub_sub_cancel_left, abs_neg, abs_mul, h.abs_o, abs_zero]
    constructor <;> linarith only [hr, h.pos]
  simp only [station, height, add_sub_cancel_left]
  constructor
  · linarith only [hq, h.pos]
  apply (abs_add_le ..).trans; rw [abs_mul, h.abs_o]; linarith only [hq, hr]

lemma error (i) (p) (x : S) :
    Lens.err (fun x => Y i (p, x)) x = E (A i p x.1) (B i p x.1) x.2 := by
  rw [Lens.err, diff, depth_station h.sign]; rfl

lemma delta (i) (p q r v) :
    |A i p r-A i q v| + |B i p r-B i q v| ≤ 2*|p-q|+|r-v| := by
  cases i
  · simp only [station, height, sub_sub_sub_cancel_left, sub_self, abs_zero, add_zero]
    rw [← mul_sub, abs_mul, h.abs_o, one_mul, abs_sub_comm]
    exact le_add_of_nonneg_left (by positivity)
  simp only [station, height, add_sub_add_left_eq_sub]
  rw [add_sub_add_comm p, ← mul_sub]
  have a := abs_add_le (p-q) (o*(r-v))
  rw [abs_mul, h.abs_o] at a
  linarith only [a]

lemma step (i) {p q} {x v : S} (hp : |p| ≤ σ) (hq : |q| ≤ σ) (hx : |x.1| ≤ σ) (hv : |v.1| ≤ σ) :
    ‖Lens.err (fun x => Y i (p, x)) x - Lens.err (fun x => Y i (q, x)) v‖ ≤
      ε * (|p-q| + |x.1-v.1| + |x.2-v.2|) := by
  rw [h.error, h.error]
  obtain ⟨a, b⟩ := h.rooms i hp hx
  obtain ⟨c, e⟩ := h.rooms i hq hv
  apply (norm_sub_le_norm_sub_add_norm_sub _ (E (A i q v.1) (B i q v.1) x.2) _).trans
  apply (add_le_add ((norm_sub_le_norm_sub_add_norm_sub ..).trans
    (add_le_add (h.pitch a c b x.2) (h.normal c b e x.2))) (h.angle c e x.2 v.2)).trans
  linarith only [h.delta i p q x.1 v.1, abs_nonneg (p-q), abs_nonneg (x.1-v.1)]

lemma family (i : Way) : Lens.Family σ (Y i) where
  fit {p} hp := by
    have r {t} (ht : |t| ≤ σ) := h.room (h.rooms i hp ht).1 (h.rooms i hp ht).2
    refine ⟨⟨h.pos.le, by unfold rim; linarith only [h.tiny.2]⟩, ?_, ?_,
      fun ht => h.loop (r ht), fun ht => h.rev (r ht)⟩
    · intro x hx; rw [h.error]; exact h.bound (h.rooms i hp hx).1 (h.rooms i hp hx).2 _
    intro x v hx hv
    simpa only [sub_self, abs_zero, zero_add] using h.step i hp hp hx hv
  cd {p x} hp hx :=
    let a := h.full (h.rooms i hp hx).1 (h.rooms i hp hx).2 x.2
    (a.cd.of_le (by decide)).comp (g:=zAll d)
      (f:=fun x => (A i x.1 x.2.1, B i x.1 x.2.1, x.2.2)) (p, x)
      (by cases i <;> simp only [station, height] <;> fun_prop)
  varies {p q x} hp hq hx := by
    rw [norm_sub_rev]
    simpa only [Lens.err, sub_sub_sub_cancel_left, sub_self, abs_zero, add_zero] using h.step i hp hq hx hx

lemma round (hc : ∀ p s, |p-u.P| ≤ 2*σ → |s| ≤ π → Convexity d p s)
    (q : ℝ) : Lens.Round σ (fun x => Y .plain (q, x)) := by
  intro r hr
  let p := u.P - o*r
  obtain ⟨hp, h0⟩ := h.rooms .plain (q:=0) (by simpa using h.pos.le) hr
  change |p-u.P| ≤ _ at hp; change |(0:ℝ)| ≤ _ at h0
  let f := d.z p 0
  change Continuous (fun s => f s 0) ∧ Differentiable ℝ (deriv (fun s => f s 0)) ∧ _
  have cd : ContDiff ℝ 2 f := contDiff_iff_contDiffAt.mpr fun s => (h.full hp h0 s).path
  have proj {g : ℝ → Z} (hg : Differentiable ℝ g) :
      deriv (fun s => g s 0) = fun s => deriv g s 0 :=
    funext fun s => (hasDerivAt_pi.mp (hg s).hasDerivAt 0).deriv
  have cd' : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp cd).2.2
  rw [proj (cd.differentiable (by decide))]
  refine ⟨(contDiff_pi.mp cd 0).continuous, (contDiff_pi.mp cd' 0).differentiable (by decide), ?_⟩
  intro s
  obtain ⟨j, hj⟩ := via_period s
  have k : ‖deriv (deriv f) s + wheel s‖ ≤ δ := by
    have l : Periodic f (2*π) := h.loop (h.room hp h0)
    rw [← (twist (twist l)).zsmul j s, ← wheel_per.zsmul j s]
    exact hc p _ hp hj
  change |deriv (deriv (fun s => f s 0)) s + s.cos| ≤ ε
  rw [proj (cd.differentiable (by decide)), proj (cd'.differentiable (by decide))]
  exact (val_smaller _ 0).trans (k.trans (by norm_num))

end Fine

lemma Lens.Family.compare {σ : ℝ} {y y' : ℝ × S → Z}
    (h : Lens.Family σ y) (h' : Lens.Family σ y') (hp : |p| ≤ σ) (z) :
    ∃ t : S, |t.1| ≤ σ ∧ |t.2| ≤ π ∧
      ‖Lens.straighten σ y (p, z) - Lens.straighten σ y' (p, z)‖ ≤
        2*‖y (p, t) - y' (p, t)‖ := by
  let D := Icc (-σ) σ ×ˢ Icc (-π) π
  have c : ContinuousOn (fun t => ‖y (p, t)-y' (p, t)‖) D := fun t ht =>
    (((h.cd hp (abs_le.mpr ht.1)).sub (h'.cd hp (abs_le.mpr ht.1))).continuousAt.comp
      (continuousAt_const.prodMk (continuousAt_id' _))).norm.continuousWithinAt
  obtain ⟨t, ht, k⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ⟨(p, 0), abs_le.mp hp, neg_nonpos.mpr Real.pi_pos.le, Real.pi_pos.le⟩ c
  refine ⟨t, abs_le.mpr ht.1, abs_le.mpr ht.2, ?_⟩
  have b (x : S) (hx : |x.1| ≤ σ) : ‖y (p, x)-y' (p, x)‖ ≤ ‖y (p, t)-y' (p, t)‖ := by
    obtain ⟨j, hj⟩ := via_period x.2
    have a := k (show (x.1, x.2+j • (2*π)) ∈ D from ⟨abs_le.mp hx, abs_le.mp hj⟩)
    simpa only [mem_ofPred_eq, ((h.fit hp).per hx).zsmul j x.2, ((h'.fit hp).per hx).zsmul j x.2] using a
  simpa only [Lens.straighten, Lens.map, add_sub_add_left_eq_sub, sub_self, norm_zero, mul_zero, add_zero]
    using (h.fit hp).compare (h'.fit hp) (norm_nonneg _) b z z

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Deckhouse
