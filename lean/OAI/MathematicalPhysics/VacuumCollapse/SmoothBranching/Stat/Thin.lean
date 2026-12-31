module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Freq
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierUltraSum
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.FreqBasic
import Mathlib.MeasureTheory.Group.Integral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Thin slices for dispersion relations

For short-segment averaging in V.D8 and Rf9.1, we need that few frequencies
are nearly resonant along any given line. We treat both Euclidean volume and
lattice counting, by translations and an elementary quadratic test.
The slopes are linear plus square-root quadratic, with complex coefficient
allowed to include damped modes. No general oscillatory integral or
restriction theorem is required.

Here "small" means `≺ₛ 1`, a power gain in the main frequency ("significant"
means not small); soft means `≲ₛ 1`. The slope function is `Dispersive`.
We consider amplitudes of soft size on a soft compact support not containing
the origin among the active frequencies.

* `Concentrated.integral`, `Concentrated.tsum`: if the amplitude is small
  unless the slope is close to z, the normalized integral/sum is small.
* `Dispersive.decay`: power gain for an oscillatory integral.
* Also general integral/sum bound lemmas for these support conditions.

The thin-slice proof:

1. Near-resonance ⇒ small value of a quadratic polynomial in frequency.
   This polynomial has significant quadratic coefficient in some soft
   direction d, using nondegeneracy of the elliptic form.
2. If a long average over shifts by h*d is significant, there must be
   three points of significant amplitude. But this contradicts the
   formula for second differences. We first get uniformity of the
   near-resonance condition to choose a suitable step size h. For the
   lattice we round the shift (adjust d); the coefficient is stable.
3. This proves pointwise smallness of a smeared amplitude of soft
   support, while preserving its integral or sum.

For decay, also smear by a tiny *dilation*, which has little effect on
integrals. Where the phase slope is significant the dilation average is
small by a geometric sum, so the resulting amplitude has the concentration
property just handled.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Thin

set_option autoImplicit false

noncomputable section

open scoped Ultra.Grow

open Micro Ultra MeasureTheory

local notation "P" => V 3
variable [Freq]
local notation "N" => Freq.N

@[expose] public section

/-- The square-root part uses a positive definite form; at least one of
the two parts is significant. -/
structure Model (f : Hy (P → ℂ)) (L : Hy (P →ₗ[ℝ] ℝ))
    (B : Hy (P →ₗ[ℝ] P →ₗ[ℝ] ℝ)) (c : Hy ℂ) : Prop where
  eqn : Ev (∀ x, x ≠ 0 → f x = L x + c * Real.sqrt (B x x))
  pos : Ev (∀ x, 0 ≤ B x x)
  lin (x : Hy P) : L x ≲ₛ ‖x‖
  bil (x y : Hy P) : B x y ≲ₛ ‖x‖ * ‖y‖
  det (x : Hy P) : ‖x‖ ^ 2 ≲ₛ B x x
  scalar : ‖c‖ ≲ₛ 1
  significant : 1 ≲ₛ ‖c‖ ∨ ∃ x : Hy P, ‖x‖ ≲ₛ 1 ∧ 1 ≲ₛ L x

def Dispersive (f : Hy (P → ℂ)) : Prop :=
  ∃ L B c, Model f L B c

end

/-! ## A useful quadratic coefficient -/

def q (L : P →ₗ[ℝ] ℝ) (B : P →ₗ[ℝ] P →ₗ[ℝ] ℝ) (c : ℂ)
    (z : ℂ) (x : P) : ℂ :=
  (L x - z) ^ 2 - c ^ 2 * B x x

omit [Freq] in
lemma perp (L : P →ₗ[ℝ] ℝ) : ∃ x, L x = 0 ∧ ‖x‖ = 1 := by
  obtain ⟨x, hx, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := L) (by simp [V]))
  simp only [LinearMap.mem_ker] at hx
  refine ⟨‖x‖⁻¹ • x, by rw [map_smul, hx, smul_zero], ?_⟩
  simp [norm_smul, hne]

variable {f : Hy (P → ℂ)} {L : Hy (P →ₗ[ℝ] ℝ)}
  {B : Hy (P →ₗ[ℝ] P →ₗ[ℝ] ℝ)} {c : Hy ℂ}

lemma Model.direction (hf : Model f L B c) :
    ∃ d : Hy P, ‖d‖ ≲ₛ 1 ∧ 1 ≲ₛ ‖q L B c 0 d‖ := by
  by_cases h : 1 ≲ₛ ‖c‖
  · obtain ⟨d, hd⟩ := ev_exists.mp (.of_forall (perp L))
    obtain ⟨hd, hn⟩ := ev_and.mp hd
    refine ⟨d, by ugrow [hn], ?_⟩
    unfold q
    vgrow! [hd, hn, hf.det d, h]
  · obtain ⟨d, hd, hn⟩ := hf.significant.resolve_left h
    refine ⟨d, hd, ?_⟩
    unfold q
    vgrow! [hd, hn, hf.bil d d, h]

omit [Freq] in
lemma q_sub (l : P →ₗ[ℝ] ℝ) (b : P →ₗ[ℝ] P →ₗ[ℝ] ℝ) (k : ℂ) (x y : P) :
    q l b k 0 x - q l b k 0 y =
      l (x-y) * ((l x : ℂ) + l y) - k^2 * ((b (x-y) x : ℂ) + b y (x-y)) := by
  simp only [q, map_sub, LinearMap.sub_apply, Complex.ofReal_sub]
  ring

lemma Model.stable (hf : Model f L B c) {x y : Hy P} (hx : ‖x‖ ≲ₛ 1)
    (hq : 1 ≲ₛ ‖q L B c 0 x‖) (hy : ‖y-x‖ ≺ₛ 1) :
    1 ≲ₛ ‖q L B c 0 y‖ := by
  have hu : ‖y‖ ≲ₛ 1 := by vgrow! [hx, hy]
  have he : ‖q L B c 0 y - q L B c 0 x‖ ≺ₛ 1 := by
    simp only [q_sub]
    vgrow [hf.lin x, hf.lin y, hf.lin (y-x), hf.bil (y-x) y, hf.bil x (y-x), hf.scalar, hx, hy, hu]
  vgrow! [he, hq]

lemma Model.small (hf : Model f L B c) {x : Hy P} (hx : ‖x‖ ≲ₛ 1)
    (hne : Ev (x ≠ 0)) {z : Hy ℂ} {r : Hy ℝ} (hr : r ≲ₛ 1)
    (hz : ‖f x - z‖ ≲ₛ r) :
    ‖q L B c z x‖ ≲ₛ r := by
  have he : Ev (q L B c z x = (f x - z) * ((f x - z) - 2 * c * Real.sqrt (B x x))) := by
    filter_upwards [hf.eqn, hf.pos, hne] with _ he hp hne
    have hs : (Real.sqrt (B x x) : ℂ)^2 = B x x := by exact_mod_cast Real.sq_sqrt (hp _)
    rw [q, he x hne]
    linear_combination c ^ 2 * hs
  vgrow [he, hz, hr, hf.scalar, hx, hf.bil x x]

omit [Freq] in
lemma q_line (l : P →ₗ[ℝ] ℝ) (b : P →ₗ[ℝ] P →ₗ[ℝ] ℝ) (k z : ℂ) (x d : P) :
    ∃ u v : ℂ, ∀ t : ℝ,
      q l b k z (x + t • d) = u + t * v + (t : ℂ)^2 * q l b k 0 d := by
  refine ⟨q l b k z x, 2 * ((l x : ℂ)-z) * l d - k^2 * ((b d x : ℂ) + b x d), fun t => ?_⟩
  simp only [q, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    Complex.ofReal_mul, Complex.ofReal_add]
  ring

omit [Freq] in
lemma q_three (l : P →ₗ[ℝ] ℝ) (b : P →ₗ[ℝ] P →ₗ[ℝ] ℝ) (k z : ℂ) (x d : P) (t u v : ℝ) :
    ((t-u : ℝ) : ℂ) * (t-v : ℝ) * (v-u : ℝ) * q l b k 0 d =
      (v-u : ℝ) * q l b k z (x + t • d) +
      (t-v : ℝ) * q l b k z (x + u • d) -
      (t-u : ℝ) * q l b k z (x + v • d) := by
  obtain ⟨_, _, e⟩ := q_line l b k z x d
  simp only [e, Complex.ofReal_sub]
  ring

lemma sparse {x d : Hy P} {z : Hy ℂ} {r h t u v : Hy ℝ}
    (hd : 1 ≲ₛ ‖q L B c 0 d‖)
    (ht : ‖q L B c z (x + t • d)‖ ≲ₛ r)
    (hu : ‖q L B c z (x + u • d)‖ ≲ₛ r)
    (hv : ‖q L B c z (x + v • d)‖ ≲ₛ r)
    (ha : h ≲ₛ t-u) (hb : h ≲ₛ t-v) (hc : h ≲ₛ v-u)
    (hr : r ≺ₛ h^2) : False := by
  vgrow [Ev.of_forall (q_three L B c z x d t u v), hd, ht, hu, hv, ha, hb, hc, hr]

/-! ## Smoothing by shifts -/

variable {E : Type*} [NormedAddCommGroup E]

lemma pick {a : Hy (ℕ → E)} {s : Hy (Finset ℕ)} {J : Hy ℝ}
    (hJ : 1 ≺ₛ J) (hcard : ↑s.card ≲ₛ J) (hs : J ≲ₛ ‖∑ i ∈ s, a i‖)
    (ha : ∀ i : Hy ℕ, ‖a i‖ ≲ₛ 1) :
    ∃ i : Hy ℕ, Ev (i ∈ s) ∧ 1 ≲ₛ ‖a i‖ ∧
      ↑(s.erase i).card ≲ₛ J ∧ J ≲ₛ ‖∑ k ∈ s.erase i, a k‖ := by
  obtain ⟨i, hi, h⟩ : ∃ i : Hy ℕ, Ev (i ∈ s) ∧ 1 ≲ₛ ‖a i‖ := by
    by_contra! hn
    have he : ‖∑ i ∈ s, a i‖ ≺₀[subpow] s.card * 1 :=
      GRel.norm_hsum_const (fun i hi => by ugrow [hn i hi])
    exact (show ¬ (J ≲ₛ ‖∑ i ∈ s, a i‖) by ugrow [he, hcard, hJ]) hs
  refine ⟨i, hi, h, .trans (subpow.of_bound (.of_le (.of_forall (Nat.cast_nonneg _))
    (.of_forall (Nat.cast_le.mpr (Finset.card_erase_le ..))))) hcard, ?_⟩
  vgrow [hs, hi.mono fun hi => Finset.sum_erase_add _ a hi, ha i, hJ]

lemma pick_three {a : Hy (ℕ → E)} {J : Hy ℕ} (hJ : 1 ≺ₛ ↑J)
    (hs : ↑J ≲ₛ ‖∑ i ∈ Finset.range J, a i‖) (ha : ∀ i : Hy ℕ, ‖a i‖ ≲ₛ 1) :
    ∃ i j k : Hy ℕ, Ev (i ≠ j) ∧ Ev (i ≠ k) ∧ Ev (k ≠ j) ∧
      1 ≲ₛ ‖a i‖ ∧ 1 ≲ₛ ‖a j‖ ∧ 1 ≲ₛ ‖a k‖ := by
  have hc : ↑(Finset.range J).card ≲ₛ ↑J := by
    simp only [Finset.card_range]
    exact .refl _
  obtain ⟨i, -, hi, hc, h⟩ := pick hJ hc hs ha
  obtain ⟨j, hj, hj', hc, h⟩ := pick hJ hc h ha
  obtain ⟨k, hk, hk', -⟩ := pick hJ hc h ha
  simp only [Finset.mem_erase, ev_and] at hj hk
  exact ⟨i, j, k, hj.1.mono fun h => h.symm, hk.2.1.mono fun h => h.symm, hk.1, hi, hj', hk'⟩

section

variable {X : Type*} [AddCommGroup X]

/-- Tests insignificant away from near-resonance at z. If an individual term
is significant, the slope must be near z. Compact frequency support allowed
at soft cost. -/
public structure Concentrated (f : Hy (P → ℂ)) (z : Hy ℂ)
    (ξ : Hy (X → P)) (a : Hy (X → E)) : Prop where
  size (x : Hy X) : ‖a x‖ ≲ₛ 1
  support {x : Hy X} : Ev (a x ≠ 0) → Ev (ξ x ≠ 0) ∧ ‖ξ x‖ ≲ₛ 1
  near {x : Hy X} : 1 ≲ₛ ‖a x‖ → ‖f (ξ x) - z‖ ≺ₛ 1

variable {z : Hy ℂ} {ξ : Hy (X → P)} {a : Hy (X → E)}

lemma Concentrated.uniform (ha : Concentrated f z ξ a) :
    ∃ r : Hy ℝ, N⁻¹ ≲ₛ r ∧ r ≺ₛ 1 ∧
      ∀ x : Hy X, 1 ≲ₛ ‖a x‖ → ‖f (ξ x) - z‖ ≲ₛ r := by
  let u : Hy (X → ℝ) := fun x => min ‖a x‖ ‖f (ξ x) - z‖
  have aux (x : Hy X) : u x ≺₀[subpow] 1 := by
    have hu : Ev (0 ≤ u x ∧ u x ≤ ‖a x‖ ∧ u x ≤ ‖f (ξ x) - z‖) :=
      .of_forall ⟨le_min (norm_nonneg _) (norm_nonneg _), min_le_left .., min_le_right ..⟩
    by_cases h : 1 ≲ₛ ‖a x‖
    · ugrow [hu, ha.near h]
    · ugrow [hu, h]
  obtain ⟨r, hr, hp, hb⟩ := subpow.uniform_little (fun _ => True) u (fun _ => 1) (fun x _ => aux x)
  refine ⟨r + N⁻¹, by ugrow [hp, Freq.huge.pos], by ugrow [hr, Freq.large], fun x hx => ?_⟩
  have hm : Ev (‖a x‖ ≤ r ∨ ‖f (ξ x) - z‖ ≤ r) := by
    simp only [abs_one, mul_one] at hb
    exact hb.mono fun h => min_le_iff.mp ((le_abs_self _).trans (h x trivial))
  ugrow [hp, Freq.huge.pos, hm, hx, hr]

lemma spacing (h : Hy ℝ) {i j : Hy ℕ} (hne : Ev (i ≠ j)) :
    h ≲ₛ (i : ℝ)*h - (j : ℝ)*h := by
  simp only [← sub_mul]
  have h : Ev (1 ≤ |(i : ℝ)-(j : ℝ)|) := by
    filter_upwards [hne]
    intro _ h
    rw [le_abs, neg_sub]
    rcases lt_or_gt_of_ne h with h|h
    · right; rw [le_sub_iff_add_le']
      exact_mod_cast h
    · left; rw [le_sub_iff_add_le']
      exact_mod_cast h
  ugrow [h]

end

variable {X : Type*} [AddCommGroup X] {z : Hy ℂ}
  {ξ : Hy (X →+ P)} {a : Hy (X → E)}

def smear (J : ℕ) (y : X) (m : X → E) (x : X) : E :=
  ∑ i ∈ Finset.range J, m (x + i • y)

lemma decay (hf : Model f L B c) (ha : Concentrated f z ξ a)
    {r h : Hy ℝ} (hr : r ≲ₛ 1)
    (hw : ∀ x : Hy X, 1 ≲ₛ ‖a x‖ → ‖f (ξ x) - z‖ ≲ₛ r)
    (hh : r ≺ₛ h^2)
    {d : Hy P} (hd : 1 ≲ₛ ‖q L B c 0 d‖)
    {y : Hy X} (hy : Ev (ξ y = h • d))
    {J : Hy ℕ} (hJ : 1 ≺ₛ ↑J) (x : Hy X) :
    ‖smear J y a x‖ ≺ₛ ↑J := by
  have band {i : Hy ℕ} (hi : 1 ≲ₛ ‖a (x + i • y)‖) :
      ‖q L B c z (ξ x + ((i : ℝ)*h) • d)‖ ≲ₛ r := by
    have hn : Ev (a (x + i • y) ≠ 0) :=
      (hi.nz (.of_forall one_ne_zero)).mono fun h => norm_ne_zero_iff.mp h
    obtain ⟨hn, hm⟩ := ha.support hn
    refine .trans (subpow.of_bound (.of_ev_eq ?_)) (hf.small hm hn hr (hw _ hi))
    filter_upwards [hy] with _ hy
    rw [map_add, map_nsmul, hy, mul_smul, Nat.cast_smul_eq_nsmul]
  by_contra hs
  have ht : ↑J ≲ₛ ‖smear J y a x‖ := by ugrow [hs]
  obtain ⟨i,j,k,hij,hik,hkj,hi,hj,hk⟩ :=
    pick_three (a := fun i => a (x + i • y)) hJ ht (fun i => ha.size _)
  exact sparse hd (band hi) (band hj) (band hk)
    (spacing h hij) (spacing h hik) (spacing h hkj) hh

lemma smeared_support (ha : Concentrated f z ξ a) {J : Hy ℕ} {y : Hy X}
    (hm : ↑J * ‖ξ y‖ ≲ₛ 1) (x : Hy X)
    (hne : Ev (smear J y a x ≠ 0)) :
    ‖ξ x‖ ≲ₛ 1 := by
  have hb : Ev (∃ i : ℕ, (i : ℝ) < J ∧ a (x + i • y) ≠ 0) := by
    filter_upwards [hne] with _ hne
    by_contra! hn
    exact hne (Finset.sum_eq_zero (fun i hi =>
      hn i (Nat.cast_lt.mpr (Finset.mem_range.mp hi))))
  obtain ⟨i, hi⟩ := ev_exists.mp hb
  obtain ⟨hi, hx⟩ := ev_and.mp hi
  have h := (ha.support hx).2
  simp only [map_add, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ] at h
  vgrow! [hi, Ev.of_forall (Nat.cast_nonneg (α := ℝ) i), h, hm]

lemma smoothing (hf : Dispersive f) (ha : Concentrated f z ξ a)
    (dense : ∀ x : Hy P, ∃ y : Hy X, ‖ξ y - x‖ ≲ₛ N⁻¹) :
    ∃ (J : Hy ℕ) (y : Hy X), 1 ≺ₛ ↑J ∧
      (∀ x : Hy X, ‖smear J y a x‖ ≺ₛ ↑J) ∧
      ∀ x : Hy X, Ev (smear J y a x ≠ 0) → ‖ξ x‖ ≲ₛ 1 := by
  obtain ⟨r, hrN, hr, hw⟩ := ha.uniform
  obtain ⟨L, B, c, hf⟩ := hf
  obtain ⟨u, hu, hc⟩ := hf.direction
  let h : Hy ℝ := Real.sqrt (Real.sqrt |r|)
  have rates : Ev (0 < h) ∧ h ≺ₛ 1 ∧ r ≺ₛ h^2 ∧ N⁻¹ ≺ₛ h := by
    unfold h
    ugrow [hrN, hr, Freq.huge.pos]
  obtain ⟨y, hy⟩ := dense (h • u)
  let d : Hy P := h⁻¹ • ξ y
  have eqn : Ev (ξ y = h • d) :=
    rates.1.mono fun hi => (smul_inv_smul₀ hi.ne' _).symm
  have e' : Ev (ξ y - h • u = h • (d-u)) :=
    eqn.mono fun e => by rw [smul_sub, ← e]
  have hdu : ‖d-u‖ ≺ₛ 1 := by vgrow [e', hy, rates]
  let J : Hy ℕ := ⌈h⁻¹⌉₊
  have hJ : Ev (h⁻¹ ≤ ↑J ∧ (J : ℝ) < h⁻¹ + 1) :=
    rates.1.mono fun hi => ⟨Nat.le_ceil _, Nat.ceil_lt_add_one (inv_nonneg.mpr hi.le)⟩
  have large : 1 ≺ₛ ↑J := by ugrow [hJ, rates]
  exact ⟨J, y, large,
    decay hf ha hr.bound hw rates.2.2.1 (hf.stable hu hc hdu) eqn large,
    smeared_support ha (by vgrow! [hy, hu, hJ, rates])⟩

/-! ## Integrals -/

section

variable [NormedSpace ℝ E]

section

variable {Y : Type*} [Nonempty Y] [MeasurableSpace Y]

omit [Freq] in
public theorem setIntegral_bound {R : Hy ℝ → Hy ℝ → Prop} {b : Budget} [hr : GRel R b]
    {u : Hy (Y → E)} {s : Hy (Set Y)} {μ : Hy (Measure Y)}
    {A V' : Hy ℝ} (hfin : Ev (μ s < ⊤)) (hv : μ.real s ≲[b] V')
    (h : ∀ x : Hy Y, Ev (x ∈ s) → R ‖u x‖ A) :
    R ‖∫ x in s, u x ∂μ‖ (A * V') := by
  obtain ⟨C, hc, -, hb⟩ := GRel.uniform (R := R) (· ∈ s) (fun x => ‖u x‖) (fun _ => A) h
  have hca : R (C * |A|) A := by
    simpa only [one_mul] using GRel.mul_left hc (show |A| ≲[b] A by ugrow [])
  refine GRel.pre (b.of_bound (.of_le (.of_forall (norm_nonneg _)) ?_)) (GRel.mul_left hca hv)
  simp only [abs_norm] at hb
  filter_upwards [hb, hfin] with _ hb hfin using norm_setIntegral_le_of_norm_le_const hfin hb

end

omit [Freq] in
public theorem integral_bound {R : Hy ℝ → Hy ℝ → Prop} {b : Budget} [hr : GRel R b]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [MeasurableSpace Y] [BorelSpace Y] {μ : Measure Y} [μ.IsAddHaarMeasure]
    {u : Hy (Y → E)} {A : Hy ℝ} (hs : ∀ x : Hy Y, Ev (u x ≠ 0) → ‖x‖ ≲[b] 1)
    (h : ∀ x : Hy Y, R ‖u x‖ A) :
    R ‖∫ x, u x ∂μ‖ A := by
  obtain ⟨r, hr, hp, hs⟩ := GRel.uniform (fun x => u x ≠ 0) (fun x => ‖x‖) (fun _ => 1) hs
  simp only [abs_norm, abs_one, mul_one] at hs
  have hv : μ.real (Metric.closedBall 0 r) ≲[b] 1 := by
    have h₁ (k : ℕ) : r ^ k ≲[b] 1 := by
      induction k with
      | zero => simp only [pow_zero]; exact .refl _
      | succ k ih => simpa only [pow_succ, mul_one] using ih.mul hr
    have h₂ := (h₁ (Module.finrank ℝ Y)).mul (show μ.real (Metric.ball (0:Y) 1) ≲[b] 1 by ugrow [])
    simp only [mul_one] at h₂
    exact .trans (b.of_bound (.of_ev_eq
      (hp.mono fun h => μ.addHaar_real_closedBall _ h.le))) h₂
  have hb := setIntegral_bound (u := u) (R := R) (.of_forall measure_closedBall_lt_top) hv
    (fun x _ => h x)
  simp only [mul_one] at hb
  refine GRel.pre (b.of_bound (.of_ev_eq ?_)) hb
  filter_upwards [hs] with _ hs
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro x hx
  by_contra h
  exact hx (by rw [Metric.mem_closedBall, dist_zero_right]; exact hs x h)

/-- Euclidean version: the integral is small for an amplitude concentrated
near resonance in the sense above. -/
public theorem Concentrated.integral {u : Hy (P → E)} (hu : Concentrated f z id u)
    (hf : Dispersive f) : ‖∫ x, u x‖ ≺ₛ 1 := by
  obtain ⟨J, y, hJ, hd, hs⟩ := smoothing (ξ := AddMonoidHom.id _) hf hu (by
    intro x
    refine ⟨x, ?_⟩
    simp only [AddMonoidHom.id_apply, sub_self, norm_zero]
    exact subpow.of_bound .zero)
  by_cases hi : Ev (Integrable u)
  · have he : Ev (∫ x, smear J y u x = (J : ℝ) • ∫ x, u x) := by
      filter_upwards [hi] with _ hi
      unfold smear
      rw [integral_finsetSum _ (fun i _ => hi.comp_add_right (i • y))]
      simp only [integral_add_right_eq_self, Finset.sum_const, Finset.card_range,
        Nat.cast_smul_eq_nsmul]
    have hb : ‖∫ x, smear J y u x‖ ≺₀[subpow] ↑J :=
      integral_bound hs (fun x => .inr (hd x))
    vgrow [he, hb, hJ]
  · vgrow [(ev_not.mpr hi).mono fun h => integral_undef h]

end

/-! ## Lattice sums -/

section

def normalized : Hy (Λ 3 →+ P) :=
  { toFun := fun k => N⁻¹ • freq k
    map_zero' := by rw [freq_zero, smul_zero]
    map_add' := fun k l => by rw [freq_add, smul_add] }

lemma lattice_dense (x : Hy P) : ∃ k : Hy (Λ 3), ‖normalized k - x‖ ≲ₛ N⁻¹ := by
  let t : Hy ℝ := N⁻¹ * (2 * Real.pi)
  obtain ⟨k, hk⟩ := ev_exists.mp (.of_forall (exists_norm_add_grid_le (-(t⁻¹ • x))))
  have he : Ev (normalized k - x = t • (-(t⁻¹ • x) + grid k)) := by
    filter_upwards [Freq.huge.pos] with _ hp
    have ht : t ≠ 0 := by unfold t; positivity
    change N⁻¹ • freq k - x = _
    rw [freq_grid, smul_add, smul_neg, smul_inv_smul₀ ht, ← mul_smul, neg_add_eq_sub]
  refine ⟨k, ?_⟩
  have ht : t ≲ₛ N⁻¹ := by unfold t; ugrow []
  vgrow [he, hk, ht]

/-- Sum bound for a sequence supported at frequencies no larger than
the main frequency, up to soft losses. -/
public theorem lattice_bound {R : Hy ℝ → Hy ℝ → Prop} [hr : GRel R subpow]
    {u : Hy (Λ 3 → E)} {A : Hy ℝ}
    (hs : ∀ k : Hy (Λ 3), Ev (u k ≠ 0) → ‖freq k‖ ≲ₛ N)
    (h : ∀ k : Hy (Λ 3), R ‖u k‖ A) :
    R ‖∑' k, u k‖ (N ^ 3 * A) := by
  obtain ⟨C, hC, hp, hs⟩ := GRel.uniform (fun k => u k ≠ 0) (fun k => ‖freq k‖) (fun _ => N) hs
  simp only [abs_norm] at hs
  let K : Hy (Finset (Λ 3)) := freqBall 3 (C * |N|)
  have he : Ev (∑' k, u k = ∑ k ∈ K, u k) := by
    filter_upwards [hs] with _ hs
    exact tsum_eq_sum (fun k hk => by
      by_contra h
      exact hk (mem_freqBall.mpr (hs k h)))
  have hc : Ev (0 ≤ (K.card : ℝ) ∧ (K.card : ℝ) ≤ (C * |N| + 1) ^ 3) :=
    hp.mono fun h => ⟨Nat.cast_nonneg _, card_freqBall_le (by positivity)⟩
  refine GRel.pre (by vgrow [he])
    (GRel.post (GRel.norm_hsum_const (s := K) (fun k _ => h k)) ?_)
  ugrow [hc, hC, Freq.large]

variable [NormedSpace ℝ E]

/-- A near-resonant sum gains a power over the counting bound. -/
public theorem Concentrated.tsum {u : Hy (Λ 3 → E)}
    (hu : Concentrated f z (fun k => N⁻¹ • freq k) u)
    (hf : Dispersive f) : ‖∑' k, u k‖ ≺ₛ N^3 := by
  obtain ⟨J, y, hJ, hd, hs⟩ := smoothing (ξ := normalized) hf hu lattice_dense
  by_cases hi : Ev (Summable u)
  · have he : Ev (∑' k, smear J y u k = (J : ℝ) • ∑' k, u k) := by
      filter_upwards [hi] with _ hi
      refine HasSum.tsum_eq ?_
      have aux (j : ℕ) : HasSum (fun k => u (k + j • y)) (∑' k, u k) :=
        (Equiv.addRight _).hasSum_iff.mpr hi.hasSum
      unfold smear
      simpa only [Finset.sum_const, Finset.card_range, Nat.cast_smul_eq_nsmul] using
        hasSum_sum (s := Finset.range J) (fun j _ => aux j)
    have hb : ‖∑' k, smear J y u k‖ ≺₀[subpow] N ^ 3 * J := by
      refine lattice_bound ?_ (fun k => .inr (hd k))
      intro k hk
      have hx : ‖N⁻¹ • freq k‖ ≲ₛ 1 := hs k hk
      vgrow [hx, Freq.large]
    vgrow [he, hb, hJ, Freq.large]
  · vgrow [(ev_not.mpr hi).mono fun h => tsum_eq_zero_of_not_summable h, Freq.large]

end

/-! ## Oscillatory integrals

Positive homogeneity allows averaging by small changes in radius.
-/

namespace Radial

lemma cis_diff {x : Hy ℝ} (hx : x ≺ₛ 1) :
    x ≲ₛ ‖cis x - 1‖ := by
  have hi : Ev (‖Complex.I * (x : ℂ)‖ = |x|) := .of_forall (by intro; simp)
  have h : Ev (‖Complex.I * (x : ℂ)‖ ≤ 1) := by ugrow [hi, hx]
  unfold cis
  vgrow! [hi, hx, h.mono fun h => Complex.norm_exp_sub_one_sub_id_le h]

def root (x : ℝ) (J : ℕ) : ℂ :=
  ∑ i ∈ Finset.range J, cis x ^ i

lemma root_bound {x : Hy ℝ} {J : Hy ℕ} (hx : x ≺ₛ 1) (hJ : 1 ≺ₛ ↑J * x) :
    ‖root x J‖ ≺ₛ ↑J := by
  have hp : Ev (‖cis x ^ J‖ = 1) := .of_forall (by intro; simp)
  have he : Ev (root x J * (cis x - 1) = cis x ^ J - 1) := .of_forall (geom_sum_mul ..)
  vgrow [cis_diff hx, he, hp, hJ]

variable [NormedSpace ℂ E]

def pull (J : ℕ) (h : ℝ) (u : P → E) (x : P) : E :=
  (J : ℝ)⁻¹ • ∑ i ∈ Finset.range J, u ((1 + i * h) • x)

omit [Freq] in
lemma compare (J : ℕ) (h : ℝ) (hJ : 0 < J)
    (hs : ∀ i ∈ Finset.range J, 0 < 1 + i * h ∧ 1 + i * h ≤ 1)
    (u : P → E) : ‖∫ x, u x‖ ≤ ‖∫ x, pull J h u x‖ := by
  by_cases hu : Integrable u
  swap
  · rw [integral_undef hu, norm_zero]; exact norm_nonneg _
  unfold pull
  rw [integral_smul, integral_finsetSum _ (fun i hi => hu.comp_smul (hs i hi).1.ne')]
  let r i := ((1 + (i : ℕ) * h) ^ Module.finrank ℝ P)⁻¹
  rw [Finset.sum_congr (g := fun i => r i • ∫ x, u x) rfl (fun i hi =>
      volume.integral_comp_smul_of_nonneg u _ (hR := (hs i hi).1.le)),
    ← Finset.sum_smul, smul_smul, norm_smul, Real.norm_eq_abs]
  apply le_mul_of_one_le_left (norm_nonneg _)
  refine le_trans ?_ (le_abs_self _)
  rw [le_inv_mul_iff₀ (by positivity : 0 < (J : ℝ)), mul_one]
  suffices ∑ _ ∈ Finset.range J, 1 ≤ ∑ i ∈ Finset.range J, r i by simpa using this
  exact Finset.sum_le_sum (fun i hi => (one_le_inv₀ (pow_pos (hs i hi).1 _)).mpr
    (pow_le_one₀ (hs i hi).1.le (hs i hi).2))

def integrand (T : ℝ) (s : P → ℝ) (u : P → E) (x : P) : E :=
  cis (T * s x) • u x

omit [Freq] in
lemma pull_sub (T : ℝ) (s : P → ℝ) (u : P → E) (x : P) (J : ℕ) (h : ℝ)
    (hs : ∀ i ∈ Finset.range J, s ((1 + i*h) • x) = (1 + i*h) * s x) :
    pull J h (integrand T s u) x - (J : ℝ)⁻¹ • root (h*T*s x) J • integrand T s u x =
    (J : ℝ)⁻¹ • ∑ i ∈ Finset.range J, cis (T * s ((1 + i*h) • x)) •
      (u ((1 + i*h) • x) - u x) := by
  unfold pull root integrand
  rw [← smul_sub, Finset.sum_smul, ← Finset.sum_sub_distrib]
  refine congrArg _ (Finset.sum_congr rfl (fun i hi => ?_))
  rw [smul_sub, smul_smul, hs i hi,
    show T * ((1 + i*h) * s x) = i * (h*T*s x) + T*s x by ring, cis_add]
  have hf (y : ℝ) : cis (i * y) = cis y ^ i := by
    unfold cis
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hf]

end Radial

open Radial

lemma Dispersive.size (hf : Dispersive f) {x : Hy P} (hx : ‖x‖ ≲ₛ 1) (hn : Ev (x ≠ 0)) :
    ‖f x‖ ≲ₛ 1 := by
  obtain ⟨L, B, c, hf⟩ := hf
  have he : Ev (f x = L x + c * Real.sqrt (B x x)) := by
    filter_upwards [hf.eqn, hn] with _ h hn using h x hn
  vgrow [he, hf.lin x, hf.bil x x, hx, hf.scalar]

/-- Decay by radial averaging. The amplitude has soft compact support
excluding the origin, bounded size and continuity under small relative
radial changes (all in the asymptotic sense). -/
public theorem Dispersive.decay [NormedSpace ℂ E]
    {s : Hy (P → ℝ)} (hs : Dispersive (fun x => s x))
    (hom : Ev (∀ r : ℝ, 0 < r → ∀ x, s (r • x) = r * s x))
    {T : Hy ℝ} (hT : Ev (0 < T)) (large : 1 ≺ₛ T)
    {u : Hy (P → E)}
    (supp : ∀ x : Hy P, Ev (u x ≠ 0) → Ev (x ≠ 0) ∧ ‖x‖ ≲ₛ 1)
    (hu : ∀ x : Hy P, ‖u x‖ ≲ₛ 1)
    (slow : ∀ x : Hy P, Ev (x ≠ 0) → ‖x‖ ≲ₛ 1 → ∀ δ : Hy ℝ, δ ≺ₛ 1 →
      ‖u ((1 + δ) • x) - u x‖ ≺ₛ 1) :
    ‖∫ x, cis (T * s x) • u x‖ ≺ₛ 1 := by
  let J : Hy ℕ := ⌈T⌉₊
  let h : Hy ℝ := -(T * Real.sqrt T)⁻¹
  let w : Hy (P → E) := integrand T s u
  let a : Hy (P → E) := pull J h w
  have hc : Ev (T ≤ ↑J ∧ (J : ℝ) < T + 1) :=
    hT.mono fun hi => ⟨Nat.le_ceil _, Nat.ceil_lt_add_one hi.le⟩
  obtain ⟨hJ, h₀, h₁, h₂, h₃⟩ :
      Ev (0 < (J : ℝ)) ∧ Ev (h ≤ 0) ∧ ↑J*h ≺ₛ 1 ∧ h*T ≺ₛ 1 ∧ 1 ≺ₛ ↑J*h*T := by
    unfold h
    ugrow [hc, large, hT]
  have index (i : Hy ℕ) (hi : Ev (i ∈ Finset.range J)) :
      ↑i*h ≺ₛ 1 ∧ Ev (0 < 1 + i*h ∧ 1 + i*h ≤ 1) := by
    have b : Ev (0 ≤ (i : ℝ) ∧ (i : ℝ) < J) :=
      hi.mono fun hi => ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr (Finset.mem_range.mp hi)⟩
    have hm : ↑i*h ≺ₛ 1 ∧ Ev (0 < 1 + i*h) := by ugrow [b, h₁]
    exact ⟨hm.1, ev_and.mpr ⟨hm.2, h₀.mono fun h =>
      add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h)⟩⟩
  have legal : Ev (∀ i ∈ Finset.range J, 0 < 1 + i*h ∧ 1 + i*h ≤ 1) :=
    ev_forall.mpr fun i => ev_imp.mpr fun hi => (index i hi).2
  have wx (x : Hy P) : ‖w x‖ ≲ₛ 1 := by
    simp only [w, integrand, norm_smul, norm_cis, one_mul]
    exact hu x
  have support (x : Hy P) (hx : Ev (a x ≠ 0)) : Ev (x ≠ 0) ∧ ‖x‖ ≲ₛ 1 := by
    have hex : Ev (∃ i ∈ Finset.range J, u ((1 + i*h) • x) ≠ 0) := by
      filter_upwards [hx] with _ hx
      by_contra! hn
      apply hx
      unfold a pull w integrand
      rw [Finset.sum_eq_zero (fun i hi => by rw [hn i hi, smul_zero]), smul_zero]
    obtain ⟨i, hi⟩ := ev_exists.mp hex
    obtain ⟨hi, hn⟩ := ev_and.mp hi
    obtain ⟨he, hb⟩ := supp _ hn
    refine ⟨he.mono fun he eq => he (eq.symm ▸ ?_), ?_⟩
    · exact smul_zero _
    vgrow [hb, (index i hi).1]
  suffices ha : Concentrated (fun x => (s x : ℂ)) 0 id a by
    change ‖∫ x, w x‖ ≺ₛ 1
    have he : Ev (‖∫ x, w x‖ ≤ ‖∫ x, a x‖) := by
      filter_upwards [legal, hJ] with _ hl hp
      exact Radial.compare J h (Nat.cast_pos.mp hp) hl w
    ugrow [ha.integral hs, he]
  refine ⟨?_, support _, ?_⟩
  · intro x
    have hb : ‖∑ i ∈ Finset.range J, w ((1+i*h) • x)‖ ≲ₛ ↑J := by
      simpa only [Finset.card_range, mul_one] using
        (GRel.norm_hsum_const (s := Finset.range J)
          (f := fun i => w ((1+i*h) • x)) (fun i _ => wx _))
    unfold a pull
    vgrow [hb]
  · intro x hx
    obtain ⟨hne, hsoft⟩ := support x (hx.nz (.of_forall one_ne_zero) |>.mono fun h =>
      norm_ne_zero_iff.mp h)
    have fr := hs.size hsoft hne
    have he : Ev (a x - (J : ℝ)⁻¹ • root (h*T*s x) J • w x =
        (J : ℝ)⁻¹ • ∑ i ∈ Finset.range J, cis (T * s ((1 + i*h) • x)) •
          (u ((1 + i*h) • x) - u x)) := by
      filter_upwards [legal, hom] with _ hl hh
      exact pull_sub T s u x J h (fun i hi => hh _ (hl i hi).1 _)
    have sm : ‖∑ i ∈ Finset.range J, cis (T * s ((1 + i*h) • x)) •
        (u ((1 + i*h) • x) - u x)‖ ≺₀[subpow] ↑J := by
      simpa only [Finset.card_range, mul_one] using
        (GRel.norm_hsum_const (R := subpow.Little) (r := 1) (s := Finset.range J)
          (f := fun i => cis (T * s ((1 + i*h) • x)) • (u ((1 + i*h) • x) - u x))
          (fun i hi => by
            simp only [norm_smul, norm_cis, one_mul]
            exact .inr (slow x hne hsoft _ (index i hi).1)))
    have hr : ↑J ≲ₛ ‖root (h*T*s x) J‖ := by vgrow! [he, sm, hx, hJ, wx x]
    simp only [id_eq, sub_zero]
    by_contra hz
    have hsmall : h*T*s x ≺ₛ 1 := by vgrow [fr, h₂]
    have hbig : 1 ≺ₛ ↑J*(h*T*s x) := by vgrow [hz, h₃]
    exact root_bound hsmall hbig hr

/-! ## Verifying dispersive data: shared estimates -/

public lemma add_all {ι : Type*} [Fintype ι] {R : Hy ℝ → Hy ℝ → Prop}
    [hr : GRel R subpow] {r : Hy ℝ} {v : Hy E} {f : Hy (ι → E)}
    (e : Ev (v = ∑ i, f i)) (h : ∀ i, R ‖f i‖ r) :
    R ‖v‖ r := by
  classical
  have a (s : Finset ι) : R ‖∑ i ∈ s, f i‖ r := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty, norm_zero] using (GRel.zero (R := R) (y := r))
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact GRel.pre (by vgrow []) (GRel.add (h i) ih)
  exact GRel.pre (by vgrow [e]) (a Finset.univ)

open scoped Matrix Matrix.Norms.Elementwise

variable {n : ℕ}

lemma sum {u : Hy (Fin n → ℝ)} {a : Hy ℝ} (h : ∀ i : Hy (Fin n), u i ≲ₛ a) :
    ∑ i, u i ≲ₛ a :=
  (GRel.hsum_const (fun i _ => h i)).trans (by ugrow [])

public lemma dot (x y : Hy (V n)) : x ⬝ᵥ y ≲ₛ ‖x‖ * ‖y‖ :=
  sum (fun _ => by vgrow [])

public lemma form_bound {g : Hy (Matrix (Fin n) (Fin n) ℝ)} (hg : ‖g‖ ≲ₛ 1)
    (x y : Hy (V n)) :
    x ⬝ᵥ g *ᵥ y ≲ₛ ‖x‖ * ‖y‖ := by
  refine sum ?_
  intro i
  have e : (g *ᵥ y) i ≲ₛ ‖y‖ := by
    unfold Matrix.mulVec
    refine sum (fun j => ?_)
    vgrow [hg, Ev.of_forall (show ‖g i j‖ ≤ ‖g‖ from Matrix.norm_entry_le_entrywise_sup_norm _)]
  vgrow [e]

omit [Freq] in
lemma component (v : V 4) :
    ‖v‖ ≤ ‖v 0‖ ∨ ∃ x, ‖x‖ ≤ 1 ∧ ‖v‖ ≤ ‖sp v ⬝ᵥ x‖ := by
  obtain ⟨i, -, hi⟩ := Finset.univ.exists_max_image (fun i => ‖v i‖) Finset.univ_nonempty
  have h := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun j => hi j (Finset.mem_univ _))
  cases i using Fin.cases with
  | zero => exact .inl h
  | succ j =>
    refine .inr ⟨Pi.single j 1, by rw [Pi.norm_single, norm_one], ?_⟩
    rw [dotProduct_single, mul_one]
    exact h

public lemma significant {v : Hy (V 4)} (hv : 1 ≲ₛ ‖v‖) (hc : v 0 ≲ₛ ‖c‖)
    (err : ∀ x : Hy P, L x - sp v ⬝ᵥ x ≲ₛ ‖c‖ * ‖x‖) :
    1 ≲ₛ ‖c‖ ∨ ∃ x : Hy P, ‖x‖ ≲ₛ 1 ∧ 1 ≲ₛ L x := by
  refine or_iff_not_imp_left.mpr fun hn => ?_
  rcases ev_or.mp (.of_forall (component v)) with h|h
  · exfalso
    vgrow [hn, hv, h, hc]
  obtain ⟨x, hx⟩ := ev_exists.mp h
  obtain ⟨hb, h⟩ := ev_and.mp hx
  exact ⟨x, by ugrow [hb], by vgrow! [hn, hv, h, hb, err x]⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Thin
