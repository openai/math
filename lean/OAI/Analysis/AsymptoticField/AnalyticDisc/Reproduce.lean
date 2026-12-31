module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
public import OAI.Analysis.AsymptoticField.AnalyticDisc.Basic
public import OAI.Analysis.AsymptoticField.Integral
import OAI.Analysis.AsymptoticField.NI
import OAI.Analysis.AsymptoticField.AnalyticDisc.Quad
import OAI.Analysis.AsymptoticField.Step
import OAI.Analysis.AsymptoticField.DirectionalJets
import OAI.Analysis.AsymptoticField.Derivative
import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscCol
import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscMap

/-!
# Smooth exact evaluation kernels

Take a unit-integral bump, compactly supported slightly to the right of
`a`. Dilation by `d` multiplies its nth moment by `d^n`. By quadrature
we can mix dilates with `d` just above 1 so that *all* standard moments
simulate the limit at `d=0` (i.e., the Dirac mass). Thus the kernel
reproduces at zero for any function given by restricted power series on
the closed unit disc.

For convenience, fix the localization width (1/8); choose the integration
interval containing the support as desired.

Application variants:
* At 1: one-sided extension, with all standard moments.
* At 0: tensor to reproduce space data.
* Subtract two such kernels to null all moments: a pulse invisible to
  slow data, constructed here with a lower bound on its squared integral.
-/

open OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

noncomputable section
namespace AnalyticDisc

open Set
open scoped FastCol

variable [Scale]

/-- A smooth reproducing kernel on [l,r], near a. -/
public structure Reproduces (a l r : 𝓡) (k : 𝓡 → 𝓡) : Prop where
  reg : Regular k
  jetNorm : ∀ t, JetBound {v | ‖v‖ ≤ 1} k t 1
  support : ∀ t, t ∉ Icc a (a + 1 / 8) → k t = 0
  reproduces {f : 𝓡 → 𝓡} : IsTate f → intervalIntegral l r (fun t => f t * k t) = f 0

/-! ### Change of scale -/

/-- Dilate a kernel by a (positive) factor. -/
@[expose] public def dilateKernel (k : 𝓡 → 𝓡) (d t : 𝓡) := k (d⁻¹ * t) * d⁻¹

variable {a b l r : 𝓡}
namespace dilateKernel

variable {k : 𝓡 → 𝓡} {d : 𝓡}

public lemma reg (hk : Regular k) (d : 𝓡) : Regular (dilateKernel k d) :=
  (hk.after ((RegularOn.const _).mul RegularOn.id)).mul (.const _)

/-- Jets of a dilate at matching scale. -/
public lemma jetNorm (hk : ∀ t, JetBound {v | ‖v‖ ≤ 1} k t 1) (hd : 0 < d) (t) :
    JetBound {v | ‖v‖ ≤ ‖d‖} (dilateKernel k d) t ‖d‖⁻¹ := by
  have m : MapsTo (fun x => d⁻¹ * x) {v | ‖v‖ ≤ ‖d‖} {v | ‖v‖ ≤ 1} :=
    fun _ hx => by
      change ‖_ * _‖ ≤ 1
      rw [norm_mul, norm_inv, inv_mul_le_one₀ (norm_pos_iff.mpr hd.ne')]
      exact hx
  have b := (hk _).comp_affine_one (x := t) 0 _ m
  simp only [zero_add] at b
  exact (b.mul (JetBound.const _)).mono (by simp)

variable (hd : 0 < d) (hk : ∀ t, t ∉ Icc a b → k t = 0)
include hd hk

public lemma span {t} (ht : dilateKernel k d t ≠ 0) :
    t ∈ Icc (a * d) (b * d) := by
  have h : d⁻¹ * t ∈ Icc a b :=
    by_contra fun n => left_ne_zero_of_mul ht (hk _ n)
  rwa [mem_Icc, inv_mul_eq_div, le_div_iff₀ hd, div_le_iff₀ hd] at h

/-- Test a dilate; only NI on the support interval required of the test. -/
public lemma test {f : 𝓡 → 𝓡} {x : 𝓡}
    (ni : NearlyInternal k) (hab : a ≤ b) (hf : NearlyInternalOn (fun t => f (x + t * d)) (Icc a b))
    (hl : l ≤ x + a * d) (hr : x + b * d ≤ r) :
    intervalIntegral l r (fun t => f t * dilateKernel k d (t - x)) =
      intervalIntegral a b (fun t => f (x + t * d) * k t) := by
  have h : NearlyInternal (fun t => f t * dilateKernel k d (t - x)) := by
    let g t := f (x + t * d)
    -- Clamp the argument of g where k vanishes.
    have m : NearlyInternal (fun t => g t * k t) := by
      let p t := max a (min t b)
      have np : NearlyInternal p := (NearlyInternalOn.const _).max
        (NearlyInternalOn.id.min (.const _))
      have n : NearlyInternal (fun t => g (p t)) :=
        hf.comp np (fun _ _ => ⟨le_max_left .., max_le hab (min_le_right ..)⟩)
      refine (n.mul ni).congr ?_
      intro t _
      by_cases ht : t ∈ Icc a b
      · simp [p, min_eq_left ht.2, max_eq_right ht.1]
      · simp [hk t ht]
    have h := (m.after (S := univ)
      ((NearlyInternalOn.const d⁻¹).mul (NearlyInternalOn.id.sub (.const x)))).mul
      (.const d⁻¹)
    simpa [dilateKernel, g, inv_mul_eq_div, hd.ne', mul_assoc] using h
  rw [intervalIntegral_on_support hl hr h, ← intervalIntegral_affine (h.mono (subset_univ _)),
    ← intervalIntegral_smul
      (h.after ((NearlyInternalOn.const _).add (NearlyInternalOn.id.mul (.const _))))]
  · refine intervalIntegral_congr fun t _ => ?_
    rw [smul_eq_mul, dilateKernel, add_sub_cancel_left, mul_comm t d,
      inv_mul_cancel_left₀ hd.ne', mul_left_comm d, mul_left_comm d,
      mul_inv_cancel₀ hd.ne', mul_one]
  · intro t ht
    by_contra ne
    have s := span hd hk (right_ne_zero_of_mul ne)
    exact ht ⟨le_sub_iff_add_le'.mp s.1, sub_le_iff_le_add'.mp s.2⟩

end dilateKernel

/-! ## Making the reproducer

We mix dilates by taking dilation factor d(s) affine in s,
then using quadrature in s representing evaluation at the value
making d(s)=0. Dilation factors at the quadrature *nodes* are
near 1, so dilates are regular, with uniform jet bounds.
-/

namespace Reproducer

/-- Base kernel of width 1/16. -/
def bump (a : 𝓡) := dirDerivWithin univ 1 (cramp a (1 / 16))

lemma bump_mass (a : 𝓡) : intervalIntegral a (a + 1 / 16) (bump a) = 1 := by
  rw [bump, intervalIntegral_dirDerivWithin (cramp.reg _ _), cramp.left (by norm_num) le_rfl,
    cramp.right (by norm_num) le_rfl, sub_zero, one_smul]

open Topology Filter

lemma bump_support {x : 𝓡} (hx : x ∉ Icc a (a + 1 / 16)) : bump a x = 0 := by
  rw [mem_Icc, not_and_or] at hx
  rcases hx with h | h
  · have e : cramp a (1 / 16) =ᶠ[𝓝 x] fun _ => 0 :=
      (ge_mem_nhds (not_le.mp h)).mono fun _ => cramp.left (by norm_num)
    rw [bump, dirDerivWithin_congr_near e, dirDerivWithin_const]
  · have e : cramp a (1 / 16) =ᶠ[𝓝 x] fun _ => 1 :=
      (le_mem_nhds (not_le.mp h)).mono fun _ => cramp.right (by norm_num)
    rw [bump, dirDerivWithin_congr_near e, dirDerivWithin_const]

lemma bump_regular (a) : Regular (bump a) := (cramp.reg _ _).cd uniqueDiffOn_univ _

abbrev atom (a d : 𝓡) := dilateKernel (bump a) d

lemma atom_regular (a d) : Regular (atom a d) :=
  dilateKernel.reg (bump_regular _) _

/-- Dilation factor. -/
def d (s : 𝓡) := 1 + 32⁻¹ * s

variable {s : 𝓡}

lemma d_left (hs : s ∈ Quad.sample) : 1 ≤ d s :=
  le_add_of_nonneg_right (mul_nonneg (by norm_num) ((by norm_num : (0 : 𝓡) ≤ 1 / 2).trans hs.1))

lemma positive (hs : s ∈ Quad.sample) : 0 < d s := one_pos.trans_le (d_left hs)

lemma fit (ha : a ∈ Icc (0 : 𝓡) 1) (hs : s ∈ Quad.sample) :
    a ≤ a * d s ∧ (a + 1 / 16) * d s ≤ a + 1 / 8 := by
  refine ⟨le_mul_of_one_le_right ha.1 (d_left hs), ?_⟩
  unfold d
  have h := mul_le_mul_of_nonneg_left hs.2 (add_nonneg ha.1 (by norm_num : (0 : 𝓡) ≤ 1 / 16))
  linarith [ha.2]

abbrev unit := {v : 𝓡 | ‖v‖ ≤ 1}

lemma atom_jetNorm (a t) (hs : s ∈ Quad.sample) : JetBound unit (atom a (d s)) t 1 := by
  have hn := norm_one.symm.trans_le (norm_mono zero_le_one (d_left hs))
  have hj (y) : JetBound unit (bump a) y 1 :=
    (cramp.jetNorm (by rw [norm_div, norm_ofNat_col, div_one, norm_one])).cd norm_one.le
  exact ((dilateKernel.jetNorm hj (positive hs) _).mono_set
    fun _ h => le_trans h hn).mono (inv_le_one_of_one_le₀ hn)

variable (q : Quad)

/-- The mixture given by the quadrature. -/
def mix (a t : 𝓡) := q.apply fun s => atom a (d s) t

lemma atom_ni (a) {S : Set 𝓡} :
    NearlyInternalOn (fun p : 𝓡 × 𝓡 => atom a (d p.2) p.1) (S ×ˢ Quad.sample) := by
  have h : NearlyInternalOn (fun p : 𝓡 × 𝓡 => d p.2) (S ×ˢ Quad.sample) := by unfold d; fun_prop
  have i := h.inv fun _ hp => (positive hp.2).ne'
  exact ((bump_regular _).ni.after (i.mul NearlyInternalOn.id.fst)).mul i

lemma mix_good (a) : Regular (mix q a) ∧ ∀ t, JetBound unit (mix q a) t 1 := by
  have h : DiscRegion 𝓡 univ unit := DiscRegion.univ_norm one_pos
  obtain ⟨r, j⟩ := regularOn_cjet_isum (A := 1)
    (f := fun t i => q.weight i * atom a (d (q.node i)) t) h
    (q.ni_uncurry_term (F := fun t s => atom a (d s) t) (atom_ni _))
    (fun i _ => (RegularOn.const _).mul (atom_regular _ _))
    (fun i hi t _ => ((JetBound.const _).mul (atom_jetNorm a t (q.node_mem i hi))).mono
      ((mul_one _).trans_le (q.norm_weight i hi)))
  exact ⟨r, fun t => (j t trivial).mono ((mul_one _).trans_le q.size)⟩

lemma d_tate : IsTate d := by
  open IsTate in
    exact (const (K := 𝓡) (1 : 𝓡)).add ((const (K := 𝓡) (32⁻¹ : 𝓡)).mul IsTate.id)

lemma d_small {s} (hs : s ∈ unit) : d s ∈ unit := by
  change ‖1 + _‖ ≤ (1 : ℝ)
  refine um_add norm_one.le ?_
  rw [norm_mul, norm_inv, norm_ofNat_col, inv_one, one_mul]
  exact hs

/-- Main identity: move the quadrature past integration and undo
dilation; then move it back across onto just the test, which is
where it can do exact evaluation on restricted power series. -/
lemma mix_test (hq : ∀ ⦃f⦄, IsTate f → q.apply f = f (-32))
    (ha : a ∈ Icc (0 : 𝓡) 1) (hl : l ≤ a) (hr : a + 1 / 8 ≤ r)
    (u : uIcc l r ⊆ unit) {f : 𝓡 → 𝓡} (hf : IsTate f) :
    intervalIntegral l r (fun t => f t * mix q a t) = f 0 := by
  have row (t) : NearlyInternalOn (fun s => atom a (d s) t) Quad.sample :=
    (atom_ni (S := univ) _).comp (f := fun s => (t, s)) (by fun_prop) fun _ h => ⟨trivial, h⟩
  have hab : a ≤ a + 1 / 16 := le_add_of_nonneg_right (by norm_num)
  have v : Icc a (a + 1 / 16) ⊆ unit :=
    (Icc_subset_Icc hl ((add_le_add le_rfl (by norm_num)).trans hr)).trans
      (Icc_subset_uIcc.trans u)
  have bound {t s} (ht : t ∈ Icc a (a + 1 / 16)) (hs : s ∈ unit) : t * d s ∈ unit :=
    (norm_mul ..).trans_le (ProductBound.le_one (v ht) (norm_nonneg _) (d_small hs))
  calc
    _ = intervalIntegral l r (fun t => q.apply fun s => f t * atom a (d s) t) :=
      intervalIntegral_congr fun t _ => (q.const_mul _ (row t)).symm
    _ = q.apply (fun s => intervalIntegral l r fun t => f t * atom a (d s) t) :=
      q.intervalIntegral_swap (F := fun t s => f t * atom a (d s) t)
        ((hf.niOn_unit.comp NearlyInternalOn.id.fst fun _ h => u h.1).mul (atom_ni _))
    _ = q.apply (fun s => intervalIntegral a (a + 1 / 16) fun t => f (t * d s) * bump a t) := by
      refine q.congr fun s hs => ?_
      simpa only [zero_add, sub_zero] using
        dilateKernel.test (positive hs) (fun _ h => bump_support h) (bump_regular a).ni hab
          (x := 0) (f := f) (by
            simp only [zero_add]
            exact hf.niOn_unit.comp (NearlyInternalOn.id.mul (.const _))
              (fun _ h => bound h (Quad.norm_sample hs)))
          (by simpa using hl.trans (fit ha hs).1)
          (by simpa using (fit ha hs).2.trans hr)
    _ = intervalIntegral a (a + 1 / 16) (fun t => q.apply fun s => f (t * d s) * bump a t) := by
      refine (q.intervalIntegral_swap (F := fun t s => f (t * d s) * bump a t) ?_).symm
      rw [uIcc_of_le hab]
      refine NearlyInternalOn.mul (hf.niOn_unit.comp (f := fun p : 𝓡 × 𝓡 => p.1 * d p.2) ?_ ?_)
        ((bump_regular a).ni.after NearlyInternalOn.id.fst)
      · unfold d
        fun_prop
      · exact fun _ h => bound h.1 (Quad.norm_sample h.2)
    _ = intervalIntegral a (a + 1 / 16) (fun t => f 0 * bump a t) := by
      refine intervalIntegral_congr ?_
      rw [uIcc_of_le hab]
      intro t ht
      have h := hf.compose ((IsTate.const (K := 𝓡) t).mul d_tate) (fun _ => bound ht)
      dsimp only
      rw [hq (h.mul (IsTate.const (K := 𝓡) (bump a t))),
        show d (-32) = 0 by norm_num [d], mul_zero]
    _ = _ := by rw [intervalIntegral_const_mul
      ((bump_regular a).ni.mono (subset_univ _)), bump_mass, mul_one]

end Reproducer
open Reproducer

/-- Smooth exact reproducer in a prescribed positive subinterval. -/
public theorem exists_reproduces (a l r : 𝓡) (ha : a ≤ 1) (hl : 0 ≤ l)
    (hl' : l ≤ a) (hr' : a + 1 / 8 ≤ r) (hr : ‖r‖ ≤ 1) :
    ∃ k, Reproduces a l r k := by
  obtain ⟨q, hq⟩ := Quad.exists_eval (-32) (by rw [norm_neg, norm_ofNat_col])
  obtain ⟨reg, jet⟩ := mix_good q a
  have h : a ∈ Icc (0 : 𝓡) 1 := ⟨hl.trans hl', ha⟩
  refine ⟨_, reg, jet, ?_, ?_⟩
  · intro t ht
    refine Eq.trans (q.congr ?_) q.zero
    intro s hs
    by_contra ne
    have m := dilateKernel.span (positive hs) (fun _ => bump_support) ne
    exact ht ⟨(fit h hs).1.trans m.1, m.2.trans (fit h hs).2⟩
  · have hlr : l ≤ r := hl'.trans ((le_add_of_nonneg_right (by norm_num)).trans hr')
    exact fun _ hf => mix_test q hq h hl' hr' (by
      rw [uIcc_of_le hlr]
      exact fun _ h => (norm_mono (hl.trans h.1) h.2).trans hr) hf

/-- A normalized-cost pulse with zero response against all Tate tests. -/
public theorem exists_pulse :
    ∃ f : 𝓡 → 𝓡, Regular f ∧
      (∀ t, JetBound {v | ‖v‖ ≤ 1} f t 1) ∧
      (∀ t ∉ Icc (1 / 3) (2 / 3), f t = 0) ∧
      (∀ g, IsTate g → intervalIntegral 0 1 (fun t => g t * f t) = 0) ∧
      1 ≤ ‖intervalIntegral 0 1 (fun t => f t * f t)‖ := by
  obtain ⟨k, hk⟩ := exists_reproduces (1 / 3) 0 1
    (by norm_num) le_rfl (by norm_num) (by norm_num) norm_one.le
  obtain ⟨j, hj⟩ := exists_reproduces (1 / 2) 0 1
    (by norm_num) le_rfl (by norm_num) (by norm_num) norm_one.le
  let f t := k t - j t
  have hf : Regular f := hk.reg.sub hj.reg
  have nk := hk.reg.ni.mono (subset_univ (uIcc 0 1))
  refine ⟨f, hf, fun t => ((hk.jetNorm t).sub (hj.jetNorm t)).mono (max_le le_rfl le_rfl), ?_, ?_, ?_⟩
  · intro t ht
    unfold f
    rw [hk.support t (fun h => ht
      (Icc_subset_Icc le_rfl (by norm_num) h)), hj.support t (fun h => ht
      (Icc_subset_Icc (by norm_num) (by norm_num) h)), sub_self]
  · intro g hg
    have n : NearlyInternalOn g (uIcc 0 1) := hg.niOn_unit.mono (by
      rw [uIcc_of_le zero_le_one]
      exact fun _ h => (norm_mono h.1 h.2).trans norm_one.le)
    simp only [f, mul_sub]
    rw [intervalIntegral_sub (n.mul nk) (n.mul (hj.reg.ni.mono (subset_univ _))),
      hk.reproduces hg, hj.reproduces hg, sub_self]
  -- Squared pulse dominates twice k minus one.
  have m : intervalIntegral 0 1 (fun t => 2 * k t - 1) = 1 := by
    rw [intervalIntegral_sub ((NearlyInternalOn.const _).mul nk) (.const _),
      hk.reproduces (IsTate.const (K := 𝓡) (2 : 𝓡)), intervalIntegral_const, smul_eq_mul]
    norm_num
  refine norm_one.symm.trans_le (norm_mono zero_le_one ?_)
  refine m.symm.trans_le (intervalIntegral_mono zero_le_one
    ((((NearlyInternalOn.const _).mul hk.reg.ni).sub (.const _)).mono (subset_univ _))
    ((hf.ni.mul hf.ni).mono (subset_univ _)) ?_)
  intro t _
  by_cases lt : t < 1 / 2
  · have e := hj.support t fun h => lt.not_ge h.1
    rw [show f t = k t by simp [f, e]]
    linarith only [sq_nonneg (k t - 1)]
  · rw [hk.support t fun h => lt (lt_of_le_of_lt h.2 (by norm_num))]
    exact le_trans (by norm_num) (mul_self_nonneg _)

end AnalyticDisc

end

end OAI.Analysis.AsymptoticField
