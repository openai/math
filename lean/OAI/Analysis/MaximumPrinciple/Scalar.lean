module

public import OAI.Analysis.Calculus.JointSpatial.Calculus
public import OAI.Analysis.VectorCalculus.Identities
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Complex.ExponentialBounds
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Maximum principles

* Parabolic comparison (Paper I): local and global, with a right time derivative.
* Scalar confining (Papers IV, V): maximum principle for an
  arbitrary drift satisfying a radial test. Elliptic Liouville.

## Parabolic

Comparison for Hilbert-valued fields. Assumes an energy inequality at
"test points," where the field is large, and spatial derivatives test
favorably against small drift and (possibly degenerate) diffusion
directions. We can accommodate nonlocal equations: this inequality is only
needed under additional control of the field on a small neighborhood. For
the local version, all of this takes place on a compact patch, with
spatial sizes and neighborhoods determined by a supplied gauge.

Proof: test the squared norm against an exponentially growing wall on the
patch. At a violation one finds an interior spatial maximum relative to
the wall, with strictly favorable spatial drift and diffusion tests there.
These inequalities transfer by compactness to the *same* point at slightly
earlier times. The time derivative would still pay, contradicting such a
maximum. Thus only a **right** time derivative is needed, and no continuity
of coefficients; we do ask joint continuity of the spatial derivatives
through order two.

For the global version it suffices for test directions to be bounded
(not necessarily small), by using arbitrarily large patches.
-/

open OAI.Analysis.VectorCalculus

open OAI.Analysis.Calculus.JointSpatial OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.Analysis

@[expose] public noncomputable section
set_option autoImplicit false
namespace MaximumPrinciple.Parabolic

open Set Filter
open scoped Topology ContDiff RealInnerProductSpace FastNormed

/-! ## Scalar maximum tests -/

variable {a b : ℝ}

/-- A continuous function attaining its max at the right endpoint cannot
have strictly negative right derivative everywhere immediately to the left. -/
lemma not_negative_near_max {f : ℝ → ℝ} (hab : a < b)
    (hc : ContinuousOn f (Icc a b)) (hm : ∀ t ∈ Icc a b, f t ≤ f b) :
    ¬ ∀ᶠ t in 𝓝[<] b, ∃ d < 0, HasDerivWithinAt f d (Ici t) t := by
  intro h
  obtain ⟨x, hxb, h⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp (inter_mem (Ico_mem_nhdsLT hab) h)
  change x < b at hxb
  have hx := (h (left_mem_Ico.mpr hxb)).1.1
  obtain ⟨t, ht, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hxb.le)
    (hc.mono (Icc_subset_Icc hx le_rfl))
  obtain ⟨t, ht, hmin⟩ : ∃ t ∈ Ico x b, IsMinOn f (Icc x b) t := by
    rcases ht.2.lt_or_eq with htb | rfl
    · exact ⟨t, ⟨ht.1, htb⟩, hmin⟩
    · exact ⟨x, left_mem_Ico.mpr hxb, fun _ hy => (hm _ ⟨hx, hxb.le⟩).trans (hmin hy)⟩
  obtain ⟨d, hd, hd'⟩ := (h ht).2
  refine hd.not_ge (ge_of_tendsto
    ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hd'.Ioi_of_Ici) ?_)
  filter_upwards [Ioc_mem_nhdsGT ht.2] with y hy
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.mpr (hmin ⟨ht.1.trans hy.1.le, hy.2⟩)) (sub_nonneg.mpr hy.1.le)

lemma ray_max {f d : ℝ → ℝ} {d2 : ℝ}
    (hm : IsLocalMax f 0) (hd : ∀ᶠ t in 𝓝 0, HasDerivAt f (d t) t)
    (h2 : HasDerivAt d d2 0) :
    d 0 = 0 ∧ d2 ≤ 0 := by
  have h0 := hm.hasDerivAt_eq_zero hd.self_of_nhds
  refine ⟨h0, ?_⟩
  by_contra! hp
  obtain ⟨a, b, hz, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem hd hm)
  obtain ⟨z, haz, hz'⟩ := exists_between hz.1
  have hc {t : ℝ} (ht : t ∈ Icc z 0) := hab ⟨haz.trans_le ht.1, ht.2.trans_lt hz.2⟩
  apply not_negative_near_max hz'
    (fun t ht => (hc ht).1.continuousAt.continuousWithinAt) (fun t ht => (hc ht).2)
  have h := ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).mp
    h2.hasDerivWithinAt).eventually (lt_mem_nhds hp)
  filter_upwards [h, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hd] with t ht hlt hdt
  refine ⟨_, ?_, hdt.hasDerivWithinAt⟩
  change t < 0 at hlt
  change 0 < slope d 0 t at ht
  rwa [slope_def_field, h0, sub_zero, sub_zero, lt_div_iff_of_neg hlt, zero_mul] at ht

/-! ## Comparing a squared norm to an exponential on lines -/

variable {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {f : X → Y} {x : X}

/-- Half the first directional derivative of squared norm. -/
def driftTest (f : X → Y) (x v : X) :=
  ⟪f x, fderiv ℝ f x v⟫

/-- Half the second directional derivative of squared norm. -/
def heatTest (f : X → Y) (x v : X) :=
  ⟪f x, fderiv ℝ (fderiv ℝ f) x v v⟫ + ‖fderiv ℝ f x v‖ ^ 2

-- Store half of first and second derivative, for testing squared norms.
private def Ray (g : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ d, (∀ᶠ t in 𝓝 0, HasDerivAt g (d t) t) ∧ d 0 = 2 * a ∧ HasDerivAt d (2 * b) 0

private lemma ray_cmp {g h : ℝ → ℝ} {a b c d : ℝ}
    (hg : Ray g a b) (hh : Ray h c d)
    (eq : g 0 = h 0) (le : ∀ᶠ t in 𝓝 0, g t ≤ h t) :
    a = c ∧ b ≤ d := by
  obtain ⟨g', hg, ha, hb⟩ := hg
  obtain ⟨h', hh, hc, hd⟩ := hh
  have hm : IsLocalMax (g - h) 0 :=
    le.mono fun _ ht => by simpa only [Pi.sub_apply, eq, sub_self] using sub_nonpos.mpr ht
  have k := Parabolic.ray_max hm ((hg.and hh).mono fun _ ht => ht.1.sub ht.2) (hb.sub hd)
  simp only [ha, hc] at k
  constructor <;> linarith only [k.1, k.2]

private lemma ray_norm {u v : ℝ → Y} {w : Y}
    (h : ∀ᶠ t in 𝓝 0, HasDerivAt u (v t) t) (h' : HasDerivAt v w 0) :
    Ray (fun t => ‖u t‖ ^ 2) ⟪u 0, v 0⟫ (⟪u 0, w⟫ + ‖v 0‖ ^ 2) := by
  refine ⟨fun t => 2 * ⟪u t, v t⟫, h.mono (fun _ ht => ht.norm_sq), rfl, ?_⟩
  simpa using (h.self_of_nhds.inner ℝ h').const_mul 2

private lemma ray_exp {g : ℝ → ℝ} {a b : ℝ}
    (hg : Ray g a b) (p q : ℝ) :
    Ray (fun t => p * Real.exp (q * g t))
      (p * Real.exp (q * g 0) * (q * a))
      (p * Real.exp (q * g 0) * (q * b + 2 * (q * a) ^ 2)) := by
  obtain ⟨g', hg, ha, hb⟩ := hg
  refine ⟨fun t => p * (Real.exp (q * g t) * (q * g' t)),
    hg.mono (fun _ ht => (ht.const_mul q).exp.const_mul p), by simp only [ha]; ring, ?_⟩
  convert! (((hg.self_of_nhds.const_mul q).exp).mul (hb.const_mul q)).const_mul p using 1
  simp only [ha]
  ring

-- Take the line in direction v; compute the first two derivatives there.
private lemma along_line (hf : ContDiffAt ℝ 2 f x) (v : X) :
    ∃ y : ℝ → X, y 0 = x ∧ (∀ t, HasDerivAt y v t) ∧
      (∀ᶠ t in 𝓝 0, HasDerivAt (f ∘ y) (fderiv ℝ f (y t) v) t) ∧
      HasDerivAt (fun t => fderiv ℝ f (y t) v) (fderiv ℝ (fderiv ℝ f) x v v) 0 := by
  let y (t : ℝ) := x + t • v
  have y0 : y 0 = x := by simp [y]
  have dy (t) : HasDerivAt y v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x
  have hy : Tendsto y (𝓝 0) (𝓝 x) := y0 ▸ (dy 0).continuousAt
  refine ⟨y, y0, dy, ?_, ?_⟩
  · filter_upwards [hy.eventually (hf.eventually (by decide))] with t ht
    exact (ht.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t (dy t)
  have hf2 : DifferentiableAt ℝ (fderiv ℝ f) (y 0) :=
    (y0.symm ▸ hf.fderiv_right (m := 1) le_rfl).differentiableAt (by decide)
  simpa [y0] using (hf2.hasFDerivAt.comp_hasDerivAt 0 (dy 0)).clm_apply (hasDerivAt_const 0 v)

private lemma barrier_test {L : X →L[ℝ] X} {c : X} {p q : ℝ}
    (hf : ContDiffAt ℝ 2 f x)
    (eq : ‖f x‖ ^ 2 = p * Real.exp (q * ‖L (x - c)‖ ^ 2))
    (le : ∀ᶠ y in 𝓝 x, ‖f y‖ ^ 2 ≤ p * Real.exp (q * ‖L (y - c)‖ ^ 2))
    (v : X) :
    driftTest f x v = ‖f x‖ ^ 2 * (q * ⟪L (x - c), L v⟫) ∧
    heatTest f x v ≤ ‖f x‖ ^ 2 * (q * ‖L v‖ ^ 2 + 2 * (q * ⟪L (x - c), L v⟫) ^ 2) := by
  obtain ⟨y, rfl, dy, hd, h2⟩ := along_line hf v
  have left := ray_norm hd h2
  have right := ray_exp (ray_norm (.of_forall fun t =>
      L.hasFDerivAt.comp_hasDerivAt t ((dy t).sub_const c))
    (hasDerivAt_const 0 (L v))) p q
  have k := ray_cmp left right eq ((dy 0).continuousAt.eventually le)
  rw [eq]
  simpa [driftTest, heatTest] using k

/-! ## Local comparison

A compact spatial patch contains a ball of radius `1/8`, measured in
the norm given by `L`. A large `E` prescribes an exponential wall; the
cheap parameter `K ≥ E` controls losses, and `M` the smallness of test
directions. Energy is tested in a worst-case way over drift and diffusion
directions up to length `1/M` in the spatial norm.
-/

/-- Neighborhood accessible to coefficients. -/
def near (L : X →L[ℝ] X) (E : ℝ) (x : X) :=
  {y | ‖L (y - x)‖ ≤ (E ^ 10)⁻¹}

lemma mem_near (L : X →L[ℝ] X) (E : ℝ) (x : X) : x ∈ near L E x := by
  change ‖L _‖ ≤ _
  rw [sub_self, map_zero, norm_zero]
  positivity

/-- Spatial tests at an interior point. -/
structure AtTest (L : X →L[ℝ] X) (K M E : ℝ) (f : X → Y) (x : X) (T : ℝ) : Prop where
  pos : 0 < T
  near : ∀ y ∈ near L E x, ‖f y‖ ≤ T
  drift (v) : ‖L v‖ ≤ M⁻¹ → driftTest f x v ≤ T ^ 2 / K ^ 10
  heat (v) : ‖L v‖ ≤ M⁻¹ → heatTest f x v ≤ T ^ 2 / K ^ 10

/-- Spatial geometry and budget. -/
structure Patch (L : X →L[ℝ] X) (K M E : ℝ) (S : Set X) (c : X) : Prop where
  cheap : 10 ≤ E ∧ E ≤ K ∧ K ^ 512 ≤ M
  compact : IsCompact S
  margin : ∀ x, ‖L (x - c)‖ ≤ 1 / 8 → x ∈ S

variable {L : X →L[ℝ] X} {K M E : ℝ} {S : Set X} {c y : X}
  {u : ℝ → X → Y} {r d t : ℝ}

private def spatial (L : X →L[ℝ] X) (E : ℝ) (c x : X) :=
  Real.exp (65536 * E * ‖L (x - c)‖ ^ 2)

namespace Patch
variable (h : Patch L K M E S c)
include h

private lemma compact_dirs : IsCompact {v | ‖L v‖ ≤ M⁻¹} := by
  have cont : Continuous (· - c) := continuous_id.sub continuous_const
  refine (h.compact.image cont).of_isClosed_subset
    (isClosed_le L.continuous.norm continuous_const) ?_
  rintro v (hv : ‖L v‖ ≤ _)
  exact ⟨v + c, h.margin _ (by rw [add_sub_cancel_right]; pay [hv, h.cheap]),
    add_sub_cancel_right ..⟩

private lemma one_spatial (x) : 1 ≤ spatial L E c x :=
  Real.one_le_exp_iff.mpr (by pay [h.cheap])

private lemma buffer (hx : ‖L (x - c)‖ ≤ 1 / 32) (hy : y ∈ near L E x) :
    y ∈ S ∧ spatial L E c y ≤ 4 * spatial L E c x := by
  have hw : ‖L (y - c)‖ ≤ ‖L (x - c)‖ + (E ^ 10)⁻¹ := by
    rw [← sub_add_sub_cancel y x c, map_add, add_comm]
    exact (norm_add_le ..).trans (add_le_add le_rfl hy)
  refine ⟨h.margin _ (by pay [hx, hw, h.cheap]), ?_⟩
  refine LE.le.trans ?_ (mul_le_mul_of_nonneg_right
    (Real.exp_one_lt_three.le.trans (by norm_num)) (Real.exp_pos _).le)
  unfold spatial
  rw [← Real.exp_add, Real.exp_le_exp]
  calc
    _ ≤ 65536 * E * (‖L (x - c)‖ + (E ^ 10)⁻¹) ^ 2 := by pay [hw, h.cheap]
    _ = 65536 * E * (2 * ‖L (x - c)‖ + (E ^ 10)⁻¹) * (E ^ 10)⁻¹ +
        65536 * E * ‖L (x - c)‖ ^ 2 := by ring
    _ ≤ _ := add_le_add (by pay [hx, h.cheap]) le_rfl

private def Strict (K : ℝ) (f : X → Y) (x v : X) : Prop :=
  max (driftTest f x v) (heatTest f x v) < (4 * ‖f x‖) ^ 2 / K ^ 10

/-- At an interior spatial maximum against the exponential, both tests
are strict simultaneously in all the small directions. By compactness,
this persists for nearby times in the slab. -/
private lemma strict
    (hu : SpatialContDiffOn 2 u (Icc a b ×ˢ S)) (ht : t ∈ Icc a b)
    (hx : ‖L (x - c)‖ ≤ 1 / 32) (pos : 0 < ‖u t x‖) {p : ℝ}
    (eq : ‖u t x‖ ^ 2 = p * spatial L E c x)
    (le : ∀ y ∈ S, ‖u t y‖ ^ 2 ≤ p * spatial L E c y) :
    ∀ᶠ s in 𝓝 t, ∀ v, ‖L v‖ ≤ M⁻¹ → s ∈ Icc a b → Strict K (u s) x v := by
  have hx' : ‖L (x - c)‖ < 1 / 8 := hx.trans_lt (by norm_num)
  have nh : S ∈ 𝓝 x := mem_of_superset
    ((L.continuous.comp (continuous_id.sub continuous_const)).norm.continuousAt
      (Iic_mem_nhds hx'))
    (fun _ hy => h.margin _ hy)
  have xm := mem_of_mem_nhds nh
  apply h.compact_dirs.eventually_forall_of_forall_eventually
  intro v hv
  change ‖L v‖ ≤ M⁻¹ at hv
  let Q := {z : ℝ × X | z.1 ∈ Icc a b}
  have cp : ContinuousOn (fun z => (z.1, x)) Q :=
    continuousOn_fst.prodMk continuousOn_const
  have hm : MapsTo (fun z => (z.1, x)) Q (Icc a b ×ˢ S) := fun _ hz => ⟨hz, xm⟩
  have hd := hu.fderiv (l := 1) le_rfl
  have h0 := hu.continuousOn.comp cp hm
  have h1 := (hd.continuousOn.comp cp hm).clm_apply continuousOn_snd
  have h2 := (((hd.continuousOn_fderiv le_rfl).comp cp hm).clm_apply
    continuousOn_snd).clm_apply continuousOn_snd
  refine (eventually_nhdsWithin_iff (s := Q)).mp ?_
  apply (((h0.inner h1).sup ((h0.inner h2).add (h1.norm.pow 2))) (t, v) ht).eventually_lt
    ((((continuousOn_const.mul h0.norm).pow 2).div_const _) (t, v) ht)
  change Strict K (u t) x v
  obtain ⟨d, e⟩ := barrier_test (hu.smooth ⟨ht, xm⟩)
    eq (eventually_of_mem nh le) v
  have hi := abs_real_inner_le_norm (L (x - c)) (L v)
  apply max_lt_iff.mpr
  constructor
  · pay [h.cheap, hx, hv, pos, d, hi]
  · rw [mul_pow (65536 * E), ← sq_abs ⟪_, _⟫] at e
    pay [h.cheap, hx, hv, pos, e, hi]

private def temporal (a r s : ℝ) := Real.exp (2 * r * (s - a))

variable (hr : 0 ≤ r) (hd : 0 ≤ d)
  (hu : SpatialContDiffOn 2 u (Icc a b ×ˢ S))
  (bound : ∀ t ∈ Icc a b, ∀ x ∈ S, ‖u t x‖ ≤ d * Real.exp (16 * E))
  (init : ∀ x ∈ S, ‖u a x‖ ≤ d)
  (energy : ∀ t ∈ Ico a b, ∀ x, near L E x ⊆ S →
    d < ‖u t x‖ → AtTest L K M E (u t) x (4 * ‖u t x‖) →
    ∃ g, HasDerivWithinAt (u · x) g (Ici t) t ∧ ⟪u t x, g⟫ < r * ‖u t x‖ ^ 2)

include hr hd hu bound init energy

private lemma no_peak (ht : t ∈ Icc a b) (hx : x ∈ S)
    {A : ℝ} (high : d ^ 2 < A)
    (eq : ‖u t x‖ ^ 2 = A * temporal a r t * spatial L E c x)
    (le : ∀ s ∈ Icc a b, ∀ y ∈ S,
      ‖u s y‖ ^ 2 ≤ A * temporal a r s * spatial L E c y) :
    False := by
  have htemp : 1 ≤ temporal a r t :=
    Real.one_le_exp (by pay [hr, sub_nonneg.mpr ht.1])
  have w := h.one_spatial x
  have hx' : d < ‖u t x‖ := by pay [eq, high, htemp, w, hd]
  have pos := hd.trans_lt hx'
  have lt : a < t := ht.1.lt_of_ne fun he => hx'.not_ge (he ▸ init x hx)
  -- Away from the center the wall strictly exceeds the crude bound.
  have close : ‖L (x - c)‖ ≤ 1 / 32 := by
    by_contra! far
    have big : Real.exp (32 * E) ≤ spatial L E c x :=
      Real.exp_le_exp.mpr (by pay [h.cheap, far])
    pay [big, h.cheap, eq, high, htemp, bound t ht x hx, hd]
  have sub : near L E x ⊆ S := fun _ hy => (h.buffer close hy).1
  have strict := h.strict hu ht close pos eq (le t ht)

  -- With space fixed at x, the time test: F attains a maximum at t.
  have hi : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl ht.2
  let F (s : ℝ) := ‖u s x‖ ^ 2 - A * temporal a r s * spatial L E c x
  have hc : ContinuousOn (fun s => u s x) (Icc a t) :=
    hu.continuousOn.comp (f := fun s => (s, x))
      (continuousOn_id.prodMk continuousOn_const) fun _ hm => ⟨hi hm, hx⟩
  have hF : ContinuousOn F (Icc a t) := (hc.norm.pow 2).sub (by unfold temporal; fun_prop)
  apply not_negative_near_max lt hF (fun s hs => by
    unfold F
    rw [eq, sub_self]
    exact sub_nonpos.mpr (le s (hi hs) x hx))
  -- Testing slightly earlier still gives a strictly negative right derivative.
  have late : ∀ᶠ s in 𝓝[<] t, max d (‖u t x‖ / 2) < ‖u s x‖ :=
    ((hc.norm t (right_mem_Icc.mpr lt.le)).mono_of_mem_nhdsWithin
      (mem_of_superset (Ico_mem_nhdsLT lt) Ico_subset_Icc_self))
      (Ioi_mem_nhds (max_lt hx' (half_lt_self pos)))
  filter_upwards [Ico_mem_nhdsLT lt, late, mem_nhdsWithin_of_mem_nhds strict] with s hs hs' cut
  have sj : s ∈ Icc a b := hi (Ico_subset_Icc_self hs)
  have test : AtTest L K M E (u s) x (4 * ‖u s x‖) := {
    pos := by pay [hs', hd]
    near y hy := by
      have mono : temporal a r s ≤ temporal a r t :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (sub_le_sub_right hs.2.le a) (by positivity))
      pay [hs', eq, high, htemp, w, mono, show 0 < temporal a r s from Real.exp_pos _,
        le s sj y (sub hy), h.one_spatial y, (h.buffer close hy).2]
    drift _ hv := (max_lt_iff.mp (cut _ hv sj)).1.le
    heat _ hv := (max_lt_iff.mp (cut _ hv sj)).2.le
  }
  obtain ⟨g, dg, hg⟩ := energy s ⟨hs.1, hs.2.trans_le ht.2⟩ x sub (max_lt_iff.mp hs').1 test
  have dt : HasDerivAt (temporal a r) (temporal a r s * (2 * r)) s := by
    simpa only [mul_one] using! (((hasDerivAt_id' s).sub_const a).const_mul (2 * r)).exp
  refine ⟨_, sub_neg.mpr ?_, dg.norm_sq.sub ((dt.hasDerivWithinAt.const_mul A).mul_const _)⟩
  have hi' := hg.trans_le (mul_le_mul_of_nonneg_left (le s sj x hx) hr)
  linarith only [hi']

/-- Local maximum principle on a patch with exponentially growing
bound allowed at the sides. The conclusion is for the center. The
right time derivative and its energy bound are needed only when the
field exceeds the initial cap and both spatial tests hold. -/
theorem comparison (ht : t ∈ Icc a b) :
    ‖u t c‖ ≤ Real.exp (r * (t - a)) * d := by
  by_contra! bad
  let F (z : ℝ × X) :=
    ‖u z.1 z.2‖ ^ 2 / (temporal a r z.1 * spatial L E c z.2)
  have pos s y : 0 < temporal a r s * spatial L E c y :=
    mul_pos (Real.exp_pos _) (Real.exp_pos _)
  have hf : ContinuousOn F (Icc a b ×ˢ S) :=
    (hu.continuousOn.norm.pow 2).div
      (by unfold temporal spatial; fun_prop) (fun _ _ => (pos _ _).ne')
  have hc : (t, c) ∈ Icc a b ×ˢ S := ⟨ht, h.margin _ (by simp)⟩
  obtain ⟨⟨s, x⟩, ⟨hs, hx⟩, hm⟩ :=
    (isCompact_Icc.prod h.compact).exists_isMaxOn ⟨_, hc⟩ hf
  apply h.no_peak hr hd hu bound init energy hs hx (A := F (s, x))
  · apply lt_of_lt_of_le _ (hm hc)
    simp only [F, temporal, show spatial L E c c = 1 by simp [spatial], mul_one]
    rw [mul_assoc 2 r]
    pay [bad, hd]
  · rw [mul_assoc]
    exact (div_mul_cancel₀ _ (pos s x).ne').symm
  · intro t ht y hy
    rw [mul_assoc]
    exact (div_le_iff₀ (pos t y)).mp (show F (t, y) ≤ _ from hm ⟨ht, hy⟩)

end Patch

/-! ## Specialization with fixed losses -/

def level (K E δ : ℝ) := K ^ 20 * max δ (Real.exp (-8 * E))

/-- For short/local applications we take fixed exponents for convenience,
testing only with a loose envelope `T` large compared to an initial/error
budget `δ`. -/
structure Localized (L : X →L[ℝ] X) (K M E a b : ℝ) (S : Set X) (u : ℝ → X → Y)
    (δ : ℝ) : Prop where
  smooth : SpatialContDiffOn 2 u (Icc a b ×ˢ S)
  bound : ∀ t ∈ Icc a b, ∀ x ∈ S, ‖u t x‖ ≤ M ^ 3
  initial : ∀ x ∈ S, ‖u a x‖ ≤ δ
  energy : ∀ t ∈ Ico a b, ∀ x, near L E x ⊆ S →
    ∀ T, AtTest L K M E (u t) x T → δ ≤ T / K ^ 10 →
    ∃ g, HasDerivWithinAt (u · x) g (Ici t) t ∧ ⟪u t x, g⟫ ≤ T ^ 2 / K ^ 4

/-- Local comparison with loss `K ^ 20` down to an exponentially small scale. -/
theorem Patch.localized {δ : ℝ} (h : Patch L K M E S c)
    (log : M ≤ Real.exp (E / 100))
    (hu : Localized L K M E a b S u δ)
    (ht : t ∈ Icc a b) (len : t - a ≤ K) :
    ‖u t c‖ ≤ level K E δ := by
  let d := K ^ 19 * max δ (Real.exp (-8 * E))
  have hd : 0 ≤ d := by unfold d; pay [h.cheap]
  have cost : Real.exp (K⁻¹ * (t - a)) ≤ K :=
    (Real.exp_le_exp.mpr (by pay [len, h.cheap])).trans
      (Real.exp_one_lt_three.le.trans (by pay [h.cheap]))
  have out : M ^ 3 ≤ d * Real.exp (16 * E) := by unfold d; pay [h.cheap, log]
  have start : δ ≤ d := by unfold d; pay [h.cheap]
  unfold level
  refine (h.comparison (r := K⁻¹) (by pay [h.cheap]) hd hu.smooth
    (fun t ht x hx => (hu.bound t ht x hx).trans out)
    (fun x hx => (hu.initial x hx).trans start) ?_ ht).trans (by unfold d; pay [cost, h.cheap])
  intro t ht x hx high test
  obtain ⟨g, dg, hg⟩ := hu.energy t ht x hx _ test (by unfold d at high; pay [high, h.cheap])
  exact ⟨g, dg, by pay [hg, high, hd, h.cheap]⟩

/-! ## Global version -/

/-- Round gauge of radius `R`. -/
def roundGauge (R : ℝ) : X →L[ℝ] X := R⁻¹ • ContinuousLinearMap.id ℝ X

lemma norm_roundGauge {R : ℝ} (hR : 0 < R) (x : X) :
    ‖roundGauge R x‖ = R⁻¹ * ‖x‖ := by
  change ‖R⁻¹ • x‖ = _
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]

/-- Whole-space maximum principle for a bounded field. At high values and
under favorable spatial tests (for directions up to norm `B`), assume a
strict growth bound in the half squared norm equation. -/
theorem whole [ProperSpace X] {B : ℝ} (hr : 0 ≤ r)
    (hu : SpatialContDiffOn 2 u (Icc a b ×ˢ univ))
    (bound : ∃ C, ∀ t ∈ Icc a b, ∀ x, ‖u t x‖ ≤ C)
    (init : ∀ x, ‖u a x‖ ≤ d)
    (energy : ∀ t ∈ Ico a b, ∀ x, d < ‖u t x‖ →
      (∀ v, ‖v‖ ≤ B → driftTest (u t) x v ≤ ‖u t x‖ ^ 2 / 100) →
      (∀ v, ‖v‖ ≤ B → heatTest (u t) x v ≤ ‖u t x‖ ^ 2 / 100) →
      ∃ g, HasDerivWithinAt (u · x) g (Ici t) t ∧ ⟪u t x, g⟫ < r * ‖u t x‖ ^ 2) :
    ∀ t ∈ Icc a b, ∀ x, ‖u t x‖ ≤ Real.exp (r * (t - a)) * d := by
  obtain ⟨C, hC⟩ := bound
  intro t ht x
  rw [← div_le_iff₀' (Real.exp_pos _)]
  apply le_of_forall_gt_imp_ge_of_dense
  intro D hD
  rw [div_le_iff₀' (Real.exp_pos _)]
  have pos := lt_of_le_of_lt ((norm_nonneg _).trans (init x)) hD
  -- Choose a tall enough wall, then a wide enough spatial patch.
  obtain ⟨E, hE, high⟩ : ∃ E : ℝ, 10 ≤ E ∧ C ≤ D * Real.exp (16 * E) := by
    refine ⟨max 10 (C / D), le_max_left .., ?_⟩
    pay [pos, Real.add_one_le_exp (16 * max 10 (C / D))]
  let R := E ^ 512 * max B 1
  have hR : 0 < R := by unfold R; pay [hE]
  have patch : Patch (roundGauge R) E (E ^ 512) E (Metric.closedBall x R) x :=
    ⟨⟨hE, le_rfl, le_rfl⟩, isCompact_closedBall .., fun y hy => by
      rw [norm_roundGauge hR] at hy
      rw [Metric.mem_closedBall, dist_eq_norm]
      pay [hR, hy]⟩
  have tiny {v : X} (hv : ‖v‖ ≤ B) : ‖roundGauge R v‖ ≤ (E ^ 512)⁻¹ := by
    rw [norm_roundGauge hR]
    unfold R
    pay [hv, hE]
  refine patch.comparison hr pos.le (hu.mono (fun _ hz => ⟨hz.1, trivial⟩))
    (fun t ht y _ => (hC t ht y).trans high) (fun y _ => (init y).trans hD.le) ?_ ht
  intro t ht y _ hy test
  have loss : (4 * ‖u t y‖) ^ 2 / E ^ 10 ≤ ‖u t y‖ ^ 2 / 100 := by pay [hE]
  exact energy t ht y (hD.trans hy) (fun v hv => (test.drift v (tiny hv)).trans loss)
    (fun v hv => (test.heat v (tiny hv)).trans loss)

end MaximumPrinciple.Parabolic

/-!
## Confining maximum principle

Quadratic barrier at infinity, combined with a Gaussian perturbation
implementing the strong maximum principle. We need the following version:
on a spatially closed domain, an ancient (here whole-time) subsolution,
with an upper bound linear in the radius, is nonpositive. We just need
that positive values are realized in the interior with the differential test
for *some* sufficiently confining drift (even just at one point at that
radius and value).

Gives also the elliptic principle: with bounded perturbation of OU
drift and at most linear growth, a subsolution on the whole space
is constant.
-/

namespace MaximumPrinciple

open Set Metric Filter
open scoped FastVector ContDiff Topology

variable {d : ℕ} {x : V d} {f : V d → ℝ}

lemma coordLaplacian_nonpos (hf : ContDiffAt ℝ 2 f x) (hm : IsLocalMax f x) :
    coordLaplacian f x ≤ 0 := by
  apply Finset.sum_nonpos
  intro i _
  rw [partialDeriv_partialDeriv_eq_fderiv i i hf]
  obtain ⟨y, rfl, dy, hd, h2⟩ := Parabolic.along_line hf (unitVec i)
  exact (Parabolic.ray_max ((dy 0).continuousAt.eventually hm) hd h2).2

lemma grad_norm_sq (x : V d) : grad (fun y => ‖y‖ ^ 2) x = (2 : ℝ) • x := by
  ext i
  simp [partialDeriv, ← dot_eq_inner]

lemma coordLaplacian_norm_sq (x : V d) : coordLaplacian (fun y => ‖y‖ ^ 2) x = 2 * d := by
  rw [← coordDivergence_grad (contDiff_norm_sq ℝ).contDiffAt,
    funext grad_norm_sq, coordDivergence_op.const_smul]
  simp [coordDivergence, partialDeriv_id]

/-- At a maximum after a quadratic perturbation. -/
lemma coordLaplacian_nonpos_quad {a : ℝ} (hf : ContDiffAt ℝ 2 f x)
    (hm : IsLocalMax (fun y => f y + a * ‖y‖ ^ 2) x) :
    coordLaplacian f x + a * (2 * d) ≤ 0 := by
  have hs : ContDiffAt ℝ 2 (fun y => a • ‖y‖ ^ 2) x :=
    (contDiff_const.mul (contDiff_norm_sq ℝ)).contDiffAt
  have h := coordLaplacian_nonpos (hf.add hs) hm
  rw [coordLaplacian_add hf hs, coordLaplacian_const_smul, coordLaplacian_norm_sq] at h
  exact h

namespace Confine

/-- Laplacian with drift. -/
def L (ν : ℝ) (b : V d) (f : V d → ℝ) (x : V d) :=
  ν * coordLaplacian f x - dot (grad f x) b

variable {ν : ℝ} {b : V d} {g : V d → ℝ}

lemma nonpos (hν : 0 < ν) (hf : ContDiff ℝ 2 f) (hm : IsLocalMax f x) :
    L ν b f x ≤ 0 := by
  rw [L, dot_grad_real, hm.fderiv_eq_zero, zero_apply, sub_zero]
  exact mul_nonpos_of_nonneg_of_nonpos hν.le (coordLaplacian_nonpos hf.contDiffAt hm)

private lemma L_add (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    L ν b (fun x => f x + g x) x = L ν b f x + L ν b g x := by
  unfold L
  rw [coordLaplacian_add hf.contDiffAt hg.contDiffAt, grad_op.add
    (hf.differentiable (by decide) x) (hg.differentiable (by decide) x),
    dot_add_left, mul_add, add_sub_add_comm]

private lemma L_mul (a : ℝ) (f : V d → ℝ) :
    L ν b (fun x => a * f x) x = a * L ν b f x := by
  change ν * coordLaplacian (fun x => a • f x) x - dot (grad (fun x => a • f x) x) _ = _
  rw [L, coordLaplacian_const_smul, grad_op.const_smul, dot_smul_left, mul_sub]
  rw [smul_eq_mul, mul_left_comm]

private lemma grad_exp (hf : ContDiff ℝ 2 f) :
    grad (fun x => Real.exp (f x)) = fun x => Real.exp (f x) • grad f x := by
  ext x i
  simp [partialDeriv, (hf.differentiable (by decide) x).hasFDerivAt.exp.fderiv]

private lemma L_exp (hf : ContDiff ℝ 2 f) :
    L ν b (fun x => Real.exp (f x)) x = Real.exp (f x) * (L ν b f x + ν * ‖grad f x‖ ^ 2) := by
  have he : ContDiff ℝ 2 (fun x => Real.exp (f x)) := hf.exp
  have hg : ContDiff ℝ 1 (grad f) := contDiff_grad hf (by decide)
  unfold L
  have dx : DifferentiableAt ℝ (fun x => Real.exp (f x)) x := he.differentiable (by decide) x
  have e := grad_exp hf
  rw [← coordDivergence_grad he.contDiffAt, e, coordDivergence_smul dx (hg.differentiable (by decide) x),
    advect_eq_dot, e, dot_smul_left, dot_smul_right, dot_self, coordDivergence_grad hf.contDiffAt]
  ring

open Real
variable {C : ℝ}

/-- A coercive radial perturbation giving a strict test away from the origin.
The negative square handles infinity, and the Gaussian gives a positive
operator contribution on the rest (indeed anywhere with radius ≥ r). -/
private lemma barrier (hν : 0 < ν) (C : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ g : V d → ℝ, ∃ B : ℝ, ContDiff ℝ 2 g ∧
      (∀ x y, ‖x‖ = ‖y‖ → g x = g y) ∧
      (∀ x, g x ≤ B - ‖x‖ ^ 2) ∧
      ∀ x, r ≤ ‖x‖ → ∀ b, ‖x‖ ^ 2 - C ≤ 2 * dot x b →
        1 < L ν b g x := by
  obtain ⟨M, hm, big⟩ : ∃ M, 0 < M ∧ ν * (2 * d) + C + 1 ≤ M :=
    ⟨_, zero_lt_one.trans_le (le_max_left ..), le_max_right ..⟩
  -- The drift operator on the square costs at most M - 1 - R. With a
  -- this large, on the Gaussian it gains a times the Gaussian. Choose
  -- amplitude to dominate M - R via the tangent at R = M.
  obtain ⟨a, ha, ha'⟩ : ∃ a, 0 < a ∧ M = a * (4 * ν * r ^ 2) :=
    ⟨M / (4 * ν * r ^ 2), by positivity, (div_mul_cancel₀ _ (by positivity)).symm⟩
  let B := exp (a * M) / a / a
  have hB : 0 < B := by unfold B; positivity
  let R (x : V d) := ‖x‖ ^ 2
  have hR : ContDiff ℝ 2 R := contDiff_norm_sq ℝ
  have hq := (contDiff_const (c := -a)).mul hR
  have he := (contDiff_const (c := B)).mul hq.exp
  have hn := (contDiff_const (c := (-1 : ℝ))).mul hR
  refine ⟨fun x => -1 * R x + B * exp (-a * R x), B, hn.add he,
    fun x y h => by simp only [R, h], fun x => ?_, ?_⟩
  · have top : exp (-a * R x) ≤ 1 := exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (sq_nonneg _))
    calc
      _ ≤ -1 * R x + B := add_le_add le_rfl (mul_le_of_le_one_right hB.le top)
      _ = _ := by unfold R; ring
  intro x hx b hb
  have hv : L ν b R x ≤ M - 1 - R x := by
    rw [L, coordLaplacian_norm_sq, grad_norm_sq, dot_smul_left]
    unfold R
    linarith only [hb, big]
  have hp : a ≤ -a * L ν b R x +
      ν * ‖grad (fun y => -a * R y) x‖ ^ 2 := by
    have hg : grad (fun y => -a * R y) x = (-a) • grad R x := grad_op.const_smul ..
    rw [hg, grad_norm_sq, norm_smul, norm_neg, norm_smul, Real.norm_of_nonneg ha.le]
    norm_num
    have hr' : M ≤ a * (4 * ν * ‖x‖ ^ 2) := calc
      _ = a * (4 * ν * r ^ 2) := ha'
      _ ≤ _ := by gcongr
    have hr0 : 0 ≤ R x := sq_nonneg _
    linear_combination a * hr' + a * hv + a * hr0
  rw [L_add hn he, L_mul, L_mul, L_exp hq, L_mul]
  refine lt_of_lt_of_le ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hp (exp_pos _).le) hB.le))
  have hl : M - R x < B * (exp (-a * R x) * a) := by
    unfold B
    field_simp
    rw [← exp_add]
    refine lt_of_lt_of_le ?_ (add_one_le_exp _)
    linarith only
  linarith only [hl, hv]

private def watch (t : ℝ) := √(1 + t ^ 2)

private lemma watch_abs (t : ℝ) : |t| ≤ watch t := Real.abs_le_sqrt (by simp)
private lemma watch_pos (t : ℝ) : 0 < watch t := by unfold watch; positivity

private lemma watch_deriv (t : ℝ) : HasDerivAt watch (t / watch t) t := by
  have h := (((hasDerivAt_id' t).fun_pow 2).const_add 1).sqrt (by positivity)
  convert! h using 1
  unfold watch
  ring

/-- Full-time scalar maximum principle. The drift test is only needed
at **one** point on each positive level and radius at each time. -/
lemma maximum (hν : 0 < ν) (D : ℝ) {K : Set (V d)} (closed : IsClosed K) {f : ℝ → V d → ℝ}
    (hc : Continuous (Function.uncurry f))
    (hf : ∀ t, ContDiff ℝ 2 (f t))
    (growth : ∀ t x, x ∈ K → f t x ≤ C * ‖x‖)
    (test : ∀ t x, x ∈ K → 0 < f t x →
      ∃ y b δ, f t y = f t x ∧ ‖y‖ = ‖x‖ ∧ K ∈ 𝓝 y ∧
        ‖y‖ ^ 2 - D ≤ 2 * dot y b ∧
        HasDerivAt (fun s => f s y) δ t ∧
        δ ≤ L ν b (f t) y) :
    ∀ t x, x ∈ K → f t x ≤ 0 := by
  intro t x hx
  by_contra! pos
  have hC : 0 < C := pos_of_mul_pos_left (pos.trans_le (growth t x hx)) (norm_nonneg _)
  let r := (f t x / 2) / C
  obtain ⟨g, B, hg, rad, gb, testg⟩ := barrier (d := d) hν D (show 0 < r by unfold r; positivity)
  obtain ⟨A, hA, high⟩ : ∃ A : ℝ, 0 < A ∧ B - g x + watch t ≤ A * (f t x / 2) :=
    ⟨max 1 ((B - g x + watch t) / (f t x / 2)), zero_lt_one.trans_le (le_max_left ..),
      (div_le_iff₀ (half_pos pos)).mp (le_max_right ..)⟩
  let J : Set (ℝ × V d) := Prod.snd ⁻¹' K
  let F (z : ℝ × V d) := A * f z.1 z.2 + g z.2 - watch z.1
  have cont : Continuous F := ((continuous_const.mul hc).add
    (hg.continuous.comp continuous_snd)).sub
    ((continuous_iff_continuousAt.mpr fun u => (watch_deriv u).continuousAt).comp
      continuous_fst)
  -- Maximize a large multiple of f, perturbed by the barrier and an
  -- extra coercive penalty in time (bounded slope).
  obtain ⟨⟨s, w⟩, hw, top⟩ := cont.continuousOn.exists_isMaxOn'
      (closed.preimage continuous_snd) (show (t, x) ∈ J from hx) (by
    rw [eventually_inf_principal]
    filter_upwards [tendsto_norm_cocompact_atTop.eventually
      (eventually_ge_atTop ((A * C + 1) ^ 2 / 4))] with z hz hzJ
    have hnorm : (A * C + 1) ^ 2 / 4 ≤ watch z.1 + ‖z.2‖ :=
      hz.trans (by
        rw [Prod.norm_def]
        exact max_le
          ((watch_abs z.1).trans (le_add_of_nonneg_right (norm_nonneg _)))
          (le_add_of_nonneg_left (watch_pos _).le))
    unfold F
    linarith only [high, gb z.2, mul_pos hA pos, hnorm,
      mul_le_mul_of_nonneg_left (growth z.1 z.2 hzJ) hA.le, sq_nonneg (2 * ‖z.2‖ - (A * C + 1))])
  have hw' : f t x / 2 ≤ f s w := by
    have b : F (t, x) ≤ F (s, w) := top hx
    unfold F at b
    apply le_of_mul_le_mul_left _ hA
    linarith only [b, high, gb w, sq_nonneg ‖w‖, watch_pos s]
  -- A maximum occurs away from zero where the barrier wins; it remains
  -- a maximum at the test witness y by radiality.
  obtain ⟨y, b, δ, e, en, hy, inward, ht, dt⟩ :=
    test s w hw ((half_pos pos).trans_le hw')
  have large : r ≤ ‖y‖ := en.symm ▸ (div_le_iff₀' hC).mpr (hw'.trans (growth s w hw))
  have eq : F (s, y) = F (s, w) := by simp only [F, e, rad y w en]
  have space : IsLocalMax (fun x => A * f s x + g x) y :=
    (eventually_mem_set.mpr hy).mono fun u hu =>
      (sub_le_sub_iff_right (watch s)).mp ((top (show (s, u) ∈ J from hu)).trans eq.ge)
  have time : IsLocalMax (fun t => F (t, y)) s :=
    Eventually.of_forall fun t =>
      (top (show (t, y) ∈ J from show y ∈ K from mem_of_mem_nhds hy)).trans eq.ge
  have ds := time.hasDerivAt_eq_zero (((ht.const_mul A).add_const (g y)).sub (watch_deriv _))
  have dif := (contDiff_const (c := A)).mul (hf s)
  have dx := nonpos (b := b) hν (dif.add hg) space
  rw [L_add dif hg, L_mul] at dx
  have lt : -1 ≤ s / watch s :=
    (le_div_iff₀ (watch_pos _)).mpr (by simpa using (abs_le.mp (watch_abs s)).1)
  linarith only [dx, ds, mul_le_mul_of_nonneg_left dt hA.le, lt, testg y large b inward]

lemma inward (h : ‖x - b‖ ≤ C) : ‖x‖ ^ 2 - C ^ 2 ≤ 2 * dot x b := by
  have h := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [norm_sub_sq_real, ← dot_eq_inner] at h
  linarith only [h, sq_nonneg ‖b‖]

private lemma L_offset (c : ℝ) : L ν b (fun y => f y - c) x = L ν b f x := by
  unfold L coordLaplacian grad partialDeriv
  simp only [fderiv_sub_const]

/-- Elliptic Liouville. The linear growth hypothesis is specified
from each center (convenient when estimating radial derivatives). -/
theorem elliptic (hν : 0 < ν) (hf : ContDiff ℝ 2 f) {b : V d → V d}
    (subsolution : ∀ z, 0 ≤ L ν (b z) f z)
    (bounded : ∀ z, ‖z - b z‖ ≤ C)
    (growth : ∀ y, ∃ A, ∀ z, f (y + z) - f y ≤ A * ‖z‖) (x y) :
    f x = f y := by
  suffices ∀ x y, f x ≤ f y from (this x y).antisymm (this y x)
  intro x y
  obtain ⟨A, g⟩ := growth y
  let F z := f (y + z) - f y
  have h : ContDiff ℝ 2 F := (hf.comp (contDiff_const.add contDiff_id)).sub contDiff_const
  suffices F (x - y) ≤ 0 by simpa [F] using this
  refine maximum hν ((C + ‖y‖) ^ 2) isClosed_univ (f := fun _ => F)
    (h.continuous.comp continuous_snd) (fun _ => h) (fun _ z _ => g z) ?_ 0 _ (mem_univ _)
  intro t z _ _
  refine ⟨z, b (y + z), _, rfl, rfl, univ_mem, inward ?_, hasDerivAt_const _ _, ?_⟩
  · simpa only [sub_right_comm _ _ y, add_sub_cancel_left] using
      (norm_sub_le (y + z - b (y + z)) y).trans (add_le_add (bounded _) le_rfl)
  · unfold F
    rw [L_offset, L, coordLaplacian_comp_add_left, grad_op.comp_add_left]
    exact subsolution _

end Confine

end MaximumPrinciple

end

end OAI.Analysis
