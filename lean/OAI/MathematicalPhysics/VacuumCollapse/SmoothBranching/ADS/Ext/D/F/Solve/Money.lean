module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Reads
public import Mathlib.LinearAlgebra.Vandermonde
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericComplex
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseShadow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcLimits
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.SolveAltar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Polar.Kit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.LayoutCounters
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.GliderBook
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.TallChance
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Launches and quadratures for return control

ADS demit, the real return equations and the weighted screen inverse.
Also geons F, unit F4. We prepare here both the controls of the marked short-ray
legs, and the **ideal** integrals that make the detuning and twin-emitter
rows work. Compare also the glider symbol pointwise evaluation: by
design, its leading profile at a transaction is just what we need
here (when armed with a well-conditioned kit). The actual integrals use
approximations to those profiles, with the powers in the errors
controlled uniformly through the placements of stations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Solve

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

/-!
## Snow

Exterior construction, emission (ADS, demit; see also F4). Gaussian
integrals for command of the detuning and emitter rows. We need a
nonvanishing solution of complex Gaussian quadrature, and inversion
across siblings of a cosine transform. Work directly in `K`. The kernels
have bounded support; no artificial truncation errors; derive the
identities by integration by parts and differentiation under the
integral. The cosine table on the prescribed tones is a Vandermonde
matrix up to row scaling.
-/

section
namespace Snow

open ZoomCalc

variable [Zoom]

/-- Strictly positive real shadow. -/
def Sunny (u : K) : Prop := ∃ r : ℝ, Shadows u r ∧ 0 < r

variable {u : K} {w : KC}

lemma Sunny.pos (hu : Sunny u) : 0 < u := by
  obtain ⟨_,h,h'⟩ := hu
  exact h.pos h'

lemma Sunny.exactPrice (hu : Sunny u) : ExactPrice 0 u := by
  obtain ⟨_,h,h'⟩ := hu
  exact h.exactPrice h'.ne'

lemma Sunny.limited (hu : Sunny u) : Limited u := by
  obtain ⟨_,h,-⟩ := hu
  exact h.limited

lemma sunny_of_pos {u : K} (hu : 0 < u) (hl : Limited u) (hb : ¬Shadows u 0) : Sunny u := by
  obtain ⟨r,hr⟩ := hl
  refine ⟨r,hr,(hr.nonneg hu.le).lt_of_ne ?_⟩
  exact fun e => hb (e.symm ▸ hr)

lemma Sunny.large (hu : Sunny u) (r : ℝ) : K.real r < u*K.logSize := by
  have hu0 := hu.pos
  obtain ⟨t,h,h'⟩ := hu
  have hq := (Shadows.real r).div h h'.ne'
  exact (div_lt_iff₀' hu0).mp ((hq.lt (.real (r/t+1)) (lt_add_one _)).trans (K.real_lt_logSize _))

/-! ## Kernel -/

def flake (w : KC) (k x : K) : KC :=
  KC.exp (-w*((x:KC)*x)+KC.I*k*x)

private lemma re_eq (w : KC) (k x : K) :
    (-w*((x:KC)*x)+KC.I*k*x).re = -(w.re*x^2) := by simp [sq]

private lemma ok (hw : Sunny w.re) (k x : K) :
    (-w*((x:KC)*x)+KC.I*k*x).re ≤ 0 := by
  rw [re_eq]; exact neg_nonpos.mpr (mul_nonneg hw.pos.le (sq_nonneg _))

lemma price_flake (hw : Sunny w.re) (k x : K) : Price 0 (flake w k x) := by
  apply price_norm_iff.mp
  apply Price.of_mon
  rw [mon_zero, abs_of_nonneg (KC.abs_nonneg _), flake, KC.abs_exp (.of_nonpos (ok hw k x))]
  exact (K.exp_le_exp .zero (ok hw k x)).trans_eq K.exp_zero

lemma flake_zero (hw : Sunny w.re) (k : K) {x} (hx : K.logSize ≤ |x|) :
    flake w k x = 0 := by
  by_contra h
  have ho := ExpOK.of_nonpos (ok hw k x)
  have hp := KC.abs_pos.mpr h
  rw [flake, KC.abs_exp ho, K.exp_pos_iff ho, expOK_iff, re_eq, neg_neg] at hp
  obtain ⟨p,hp⟩ := hp
  rw [K.log_mon] at hp
  apply hp.not_gt
  have hi := hw.large (-p)
  simp only [map_neg] at hi
  refine (mul_lt_mul_of_pos_right hi K.logSize_pos).trans_le ?_
  rw [mul_assoc, ← sq, ← sq_abs x]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ K.logSize_pos.le hx _) hw.pos.le

lemma lifts_flake {P R : Type} [Reps P R] {s : Set P}
    {w : P → KC} {k x : P → K} (lw : LiftsOn w s) (lk : LiftsOn k s) (lx : LiftsOn x s)
    (hw : ∀ p ∈ s, Sunny (w p).re) :
    LiftsOn (fun p => flake (w p) (k p) (x p)) s :=
  ((lw.neg.mul (lx.ofK.mul lx.ofK)).add
    (((LiftsOn.const KC.I).mul lk.ofK).mul lx.ofK)).cexp
      (fun p hp => .of_nonpos (ok (hw p hp) _ _))

private lemma lift (hw : Sunny w.re) (k : K) {s : Set K} :
    LiftsOn (flake w k) s :=
  lifts_flake (.const _) (.const _) .id (fun _ _ => hw)

lemma flake_calm (w : KC) (x : K) :
    flake w 0 x = KC.exp (-w*(x:KC)^2) := by simp [flake, sq]

lemma re_flake (u k x : K) :
    (flake u k x).re = K.exp (-u*x^2)*(k*x).cos := by
  simp [flake, KC.exp, sq]

/-! ## Quadrature -/

section Kernel

local notation "μ" => (boxZ (-K.logSize) K.logSize)

/-- Fourier quadrature of a complex Gaussian. -/
def G (w : KC) (k : K) : KC := integralZ μ (flake w k)

variable [IntegrationTheory]

lemma lifts_G {P R : Type} [Reps P R] {s : Set P}
    {w : P → KC} {k : P → K} (lw : LiftsOn w s) (lk : LiftsOn k s)
    (hw : ∀ p ∈ s, Sunny (w p).re) :
    LiftsOn (fun p => G (w p) (k p)) s := by
  refine liftsOn_boxZ (.const _) (.const _) ?_
  apply lifts_flake
  · exact lw.comp LiftsOn.id.fst (fun _ h => h.1)
  · exact lk.comp LiftsOn.id.fst (fun _ h => h.1)
  · exact LiftsOn.id.snd
  · exact fun _ h => hw _ h.1

lemma integral_flake (hw : Sunny w.re) (k : K) {a b : K}
    (ha : a ≤ -K.logSize) (hb : K.logSize ≤ b) :
    integralZ (boxZ a b) (flake w k) = G w k := by
  have step (a b : K) (ha : a ≤ -K.logSize) (hb : K.logSize ≤ b) :
      integralZ volumeZ (flake w k) = integralZ (boxZ a b) (flake w k) := by
    have hab := ha.trans ((neg_le_self K.logSize_pos.le).trans hb)
    apply volumeZ_eq_boxZ (lift hw k) (fun _ => hab)
    rw [boxZ_set_k, Set.uIcc_of_le hab]
    intro x hx
    obtain ⟨hl,hr⟩ := abs_lt.mp (lt_of_not_ge (fun h => hx (flake_zero hw k h)))
    exact ⟨ha.trans hl.le, hr.le.trans hb⟩
  exact (step a b ha hb).symm.trans (step _ _ le_rfl le_rfl)

section Mass

variable [GenericTheory]

lemma price_G (hw : Sunny w.re) (k : K) : Price 0 (G w k) := by
  have h : Price 0 (μ).mass := by
    rw [boxZ_mass_k]
    exact ExactPrice.logSize.price.sub ExactPrice.logSize.price.neg
  simpa only [G, zero_add] using price_integralZ_finite h (lift hw k)
    (fun x _ => price_flake hw k x)

private lemma mass_lower {f : K → K} {c : K} (hf : LiftsOn f Set.univ)
    (hn : ∀ x, 0 ≤ f x) (hc : ∀ x ∈ Set.Icc (0:K) 1, c ≤ f x) :
    c ≤ integralZ μ f := by
  have step (a b : K) (hab : a ≤ b) : 0 ≤ integralZ (boxZ a b) f := by
    rw [← integralZ_zero (boxZ a b)]
    exact integralZ_mono_finite (by rw [boxZ_mass_k]; exact sub_nonneg.mpr hab)
      (.const _) (hf.mono (Set.subset_univ _)) (fun x _ => hn x)
  rw [← boxZ_add_k (b := 0) (hf.mono (Set.subset_univ _)),
    ← boxZ_add_k (a := 0) (b := 1) (hf.mono (Set.subset_univ _))]
  refine le_add_of_nonneg_of_le (step _ _ (neg_nonpos.mpr K.logSize_pos.le)) ?_
  refine le_add_of_le_of_nonneg ?_ (step _ _ (by simpa using (K.real_lt_logSize 1).le))
  have h : c = ∫ᶻ _ in (0:K)..1, c := by rw [integralZ_const_boxZ]; simp
  rw [h]
  refine integralZ_mono_finite (by rw [boxZ_mass_k, sub_zero]; exact zero_le_one)
    (.const _) (hf.mono (Set.subset_univ _)) ?_
  rw [boxZ_set_k, Set.uIcc_of_le zero_le_one]
  exact hc

lemma exact_re_G (hu : Sunny u) : ExactPrice 0 (G u 0).re := by
  have hu' : Sunny (u:KC).re := by simpa using hu
  obtain ⟨r, hr⟩ := hu.limited
  have hs := hr.neg.exp
  refine ⟨(price_G hu' 0).re, (hs.low (Real.exp_pos _).ne').of_abs_le ?_⟩
  rw [abs_of_pos (hs.pos (Real.exp_pos _))]
  refine le_trans ?_ (le_abs_self _)
  rw [G, re_integralZ]
  have hok (x : K) : ExpOK (-u*x^2) :=
    .of_nonpos (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu.pos.le) (sq_nonneg _))
  apply mass_lower ((lift hu' 0).re)
  · intro x
    rw [re_flake, zero_mul, K.cos_zero, mul_one]
    exact K.exp_nonneg (hok x)
  · intro x hx
    rw [re_flake, zero_mul, K.cos_zero, mul_one]
    apply K.exp_le_exp (hok x)
    rw [neg_mul, neg_le_neg_iff]
    exact mul_le_of_le_one_right hu.pos.le (pow_le_one₀ hx.1 hx.2)

end Mass

/-! ## Identities -/

private def M₁ (w : KC) (k : K) : KC := ∫ᶻ x, (x:KC)*flake w k x ∂μ

private def M₂ (w : KC) (k : K) : KC := ∫ᶻ x, (x:KC)*((x:KC)*flake w k x) ∂μ

omit [IntegrationTheory] in
private lemma dif_coe {f : K → K} {x y : K} (hf : HasDifZ f x 1 y) :
    HasDifZ (fun t => (f t:KC)) x 1 y :=
  hf.linear (Algebra.linearMap K KC)

omit [IntegrationTheory] in
private lemma dif_id (x : K) : HasDifZ (fun t : K => (t:KC)) x 1 1 := by
  simpa only [KC.ofK_one] using dif_coe (x := x) HasDifZ.id

variable [ElemTheory]

omit [IntegrationTheory] in
private lemma dif_flake (hw : Sunny w.re) (k x : K) :
    HasDifZ (flake w k) x 1 (KC.I*k*flake w k x - 2*w*((x:KC)*flake w k x)) := by
  have hx := dif_id x
  have he := ((HasDifZ.const (-w)).mul (hx.mul hx)).add
    ((HasDifZ.const (KC.I*k)).mul hx)
  refine (he.cexp (.of_nonpos (ok hw k x))).congr_value ?_
  unfold flake
  ring

private lemma ibp₁ (hw : Sunny w.re) (k : K) : 2*w*M₁ w k = KC.I*k*G w k := by
  symm
  rw [← sub_eq_zero, G, M₁, ← integralZ_const_mul_c, ← integralZ_const_mul_c (c := 2*w),
    ← integralZ_sub]
  have hz := flake_zero hw k (le_abs_self K.logSize)
  have hn := @flake_zero _ _ hw k (-K.logSize) (by rw [abs_neg]; exact le_abs_self _)
  rw [integralZ_eq_sub (lift hw k), hz, hn, sub_self]
  · exact .sub (.mul (.const _) (lift hw k))
      (.mul (.const _) (.mul LiftsOn.id.ofK (lift hw k)))
  · exact fun x _ => dif_flake hw k x

private lemma ibp₂ (hw : Sunny w.re) : 2*w*M₂ w 0 = G w 0 := by
  symm
  rw [← sub_eq_zero, G, M₂, ← integralZ_const_mul_c, ← integralZ_sub]
  have hz := flake_zero hw 0 (le_abs_self K.logSize)
  have hn := @flake_zero _ _ hw 0 (-K.logSize) (by rw [abs_neg]; exact le_abs_self _)
  rw [integralZ_eq_sub (LiftsOn.id.ofK.mul (lift hw 0)), hz, hn, mul_zero, mul_zero, sub_self]
  · exact .sub (lift hw 0) (.mul (.const _)
      (LiftsOn.id.ofK.mul (LiftsOn.id.ofK.mul (lift hw 0))))
  · intro x _
    refine ((dif_id x).mul (dif_flake hw 0 x)).congr_value ?_
    rw [KC.ofK_zero]
    ring

private lemma dif_G {w : K → KC} {k : K → K} {w' : KC} {k' : K}
    (hw : ∀ t, Sunny (w t).re) (lw : LiftsOn w Set.univ) (lk : LiftsOn k Set.univ)
    (dw : ∀ t, HasDifZ w t 1 w') (dk : ∀ t, HasDifZ k t 1 k') (t : K) :
    HasDifZ (fun t => G (w t) (k t)) t 1 (KC.I*k'*M₁ (w t) (k t)-w'*M₂ (w t) (k t)) := by
  rw [M₁, M₂, ← integralZ_const_mul_c, ← integralZ_const_mul_c (c := w'), ← integralZ_sub]
  let S := Set.univ (α := K) ×ˢ (μ).set
  have x : LiftsOn (fun p => (p.2:KC)) S := LiftsOn.id.snd.ofK
  have f : LiftsOn (fun p => flake (w p.1) (k p.1) p.2) S :=
    lifts_flake (lw.comp LiftsOn.id.fst (fun _ h => h.1))
      (lk.comp LiftsOn.id.fst (fun _ h => h.1)) LiftsOn.id.snd (fun _ _ => hw _)
  refine hasDifZ_integralZ (f := fun t => flake (w t) (k t))
    (g := fun t x => KC.I*k'*((x:KC)*flake (w t) (k t) x) -
      w'*((x:KC)*((x:KC)*flake (w t) (k t) x)))
    (s := Set.univ) ⟨0,Set.subset_univ _⟩ f
    (.sub (.mul (.const _) (x.mul f)) (.mul (.const _) (x.mul (x.mul f)))) ?_
  intro y _ z _
  have he := ((dw y).neg.mul (.const ((z:KC)*z))).add
    (((HasDifZ.const KC.I).mul (dif_coe (dk y))).mul (.const (z:KC)))
  refine (he.cexp (.of_nonpos (ok (hw y) (k y) z))).congr_value ?_
  unfold flake
  ring

lemma complex_identity (hw : Sunny w.re) : w*(G w 0)^2 = (w.re:KC)*(G w.re 0)^2 := by
  let z (t : K) := (w.re:KC) + t*KC.I
  have hz (t : K) : Sunny (z t).re := by simpa [z] using hw
  have lz {S} : LiftsOn z S := .add (.const _) (LiftsOn.id.ofK.mul (.const _))
  have dz (t) : HasDifZ z t 1 KC.I :=
    ((HasDifZ.const (w.re:KC)).add ((dif_id t).mul (.const KC.I))).congr_value (by ring)
  have g {S} : LiftsOn (fun t => G (z t) 0) S :=
    lifts_G lz (.const _) (fun t _ => hz t)
  have id : z w.im*(G (z w.im) 0*G (z w.im) 0) = z 0*(G (z 0) 0*G (z 0) 0) := by
    apply eq_of_hasDifZ_zero (lz.mul (g.mul g))
    intro t _
    have d := dif_G hz lz (.const 0) dz (fun _ => .const 0) t
    rw [KC.ofK_zero, mul_zero, zero_mul, zero_sub] at d
    refine ((dz t).mul (d.mul d)).congr_value ?_
    rw [← ibp₂ (hz t)]
    ring
  simpa only [sq, z, KC.re_add_im, KC.ofK_zero, zero_mul, add_zero] using id

lemma exact_G [GenericTheory] (hw : Sunny w.re) (pw : Price 0 w) :
    ExactPrice 0 (G w 0) := by
  have hb : Low 0 (G w.re 0) := fun h => (exact_re_G hw).low h.re
  have hl := hw.exactPrice.low.ofK.mul (hb.mul hb)
  rw [← sq, ← complex_identity hw, sq] at hl
  have pg := price_G hw 0
  exact ⟨pg, fun h => hl (pw.mul_high (h.mul_price pg))⟩

lemma tone_identity (hu : Sunny u) {k : K} (hk : 0 ≤ k) :
    G u k = (K.exp (-(4*u)⁻¹*k^2):KC)*G u 0 := by
  have hz : Sunny (u:KC).re := by simpa using hu
  let a := (4*u)⁻¹
  let h (t : K) := a*(t*t-k*k)
  have ha : 0 < a := inv_pos.mpr (mul_pos (by norm_num) hu.pos)
  have hh (t) (ht : t ∈ Set.uIcc 0 k) : ExpOK (h t) := by
    rw [Set.uIcc_of_le hk] at ht
    exact .of_nonpos (mul_nonpos_of_nonneg_of_nonpos ha.le
      (sub_nonpos.mpr (mul_self_le_mul_self ht.1 ht.2)))
  have lh : LiftsOn h (Set.uIcc 0 k) :=
    .mul (.const _) (.sub (.mul .id .id) (.const _))
  have id : ((h k).exp:KC)*G u k = ((h 0).exp:KC)*G u 0 := by
    apply eq_of_hasDifZ_zero ((lh.exp hh).ofK.mul
      (lifts_G (.const _) .id (fun _ _ => hz)))
    intro t ht
    have i : HasDifZ (fun t : K => t) t 1 1 := .id
    have dh : HasDifZ h t 1 (2*a*t) :=
      ((HasDifZ.const a).mul ((i.mul i).sub (.const (k*k)))).congr_value (by ring)
    have d := dif_G (fun _ => hz) (.const _) .id (fun _ => .const _) (fun _ => .id) t
    rw [KC.ofK_one, mul_one, zero_mul, sub_zero] at d
    refine ((dif_coe (dh.exp (hh t (Set.uIoo_subset_uIcc_self ht)))).mul d).congr_value ?_
    have h1 : 2*a*(2*u) = 1 := by
      rw [show 2*a*(2*u) = a*(4*u) by ring]
      exact inv_mul_cancel₀ (mul_pos (by norm_num) hu.pos).ne'
    have h2 := congrArg KC.ofK h1
    push_cast at h2 ⊢
    rw [show M₁ u t = 2*(a:KC)*(2*u*M₁ u t) by rw [← mul_assoc, h2, one_mul], ibp₁ hz]
    linear_combination ((h t).exp:KC)*(2*(a:KC))*t*G u t * KC.I_sq
  simpa only [h, a, zero_mul, zero_sub, sub_self, mul_zero, mul_neg, neg_mul, K.exp_zero,
    KC.ofK_one, one_mul, sq] using id

end Kernel

/-! ## Table -/

/-- Whistle tone. -/
def key (j : ℕ) : K := K.sqrt (j + 1)

def node (u : K) : K := K.exp (-(4*u)⁻¹)

def pitch (u : K) : K := node u * (G u 0).re

lemma node_shadows {r : ℝ} (h : Shadows u r) (hr : 0 < r) :
    Shadows (node u) (Real.exp (-(4*r)⁻¹)) :=
  (((Shadows.ofNat 4).mul h).inv (mul_pos (by norm_num) hr).ne').neg.exp

lemma node_sunny (hu : Sunny u) : Sunny (node u) := by
  obtain ⟨_,h,hr⟩ := hu
  exact ⟨_, node_shadows h hr, Real.exp_pos _⟩

lemma lifts_node {P R : Type} [Reps P R] {s : Set P} {u : P → K} (lu : LiftsOn u s)
    (hu : ∀ p ∈ s, Sunny (u p)) : LiftsOn (fun p => node (u p)) s := by
  have h (p) (hp : p ∈ s) : 0 < 4 * u p := mul_pos (by norm_num) (hu p hp).pos
  exact (((LiftsOn.const 4).mul lu).inv (fun p hp => (h p hp).ne')).neg.exp
    (fun p hp => .of_nonpos (neg_nonpos.mpr (inv_pos.mpr (h p hp)).le))

private lemma nExp {x : K} (hx : x ≤ 0) (n : ℕ) : K.exp (x*n) = x.exp^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ok : ExpOK (x*n) :=
      .of_nonpos (mul_nonpos_of_nonpos_of_nonneg hx (Nat.cast_nonneg n))
    rw [Nat.cast_succ, mul_add, mul_one, K.exp_add ok (.of_nonpos hx), ih, pow_succ]

lemma G_key [IntegrationTheory] [ElemTheory] (hu : Sunny u) (j : ℕ) :
    (G u (key j)).re = pitch u * node u ^ j := by
  have hn : -(4*u)⁻¹ ≤ 0 := neg_nonpos.mpr (inv_pos.mpr (mul_pos (by norm_num) hu.pos)).le
  rw [key, tone_identity hu (K.sqrt_nonneg _), ← Nat.cast_succ,
    K.sq_sqrt (Nat.cast_nonneg _), nExp hn, pow_succ, KC.mul_re,
    KC.ofK_re, KC.ofK_im, zero_mul, sub_zero]
  unfold pitch node
  ring

lemma pitch_exact [IntegrationTheory] [GenericTheory] (hu : Sunny u) :
    ExactPrice 0 (pitch u) := by
  rw [pitch]
  simpa only [zero_add] using (node_sunny hu).exactPrice.mul (exact_re_G hu)

lemma lifts_pitch [IntegrationTheory] {P R : Type} [Reps P R] {s : Set P} {u : P → K}
    (lu : LiftsOn u s) (hu : ∀ p ∈ s, Sunny (u p)) :
    LiftsOn (fun p => pitch (u p)) s :=
  (lifts_node lu hu).mul (lifts_G lu.ofK (.const 0) (fun p hp => by simpa using hu p hp)).re

variable {n : ℕ} {f : Fin n → K}

structure Range (f : Fin n → K) : Prop where
  sun (i) : Sunny (f i)
  apart (i j) : i ≠ j → ¬Shadows (f i - f j) 0

def V (f : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  Matrix.vandermonde (fun i => node (f i))

lemma V_apply (f : Fin n → K) (i j) : V f i j = node (f i) ^ (j:ℕ) := by
  rw [V, Matrix.vandermonde_apply]

private lemma cond_mat {A : Matrix (Fin n) (Fin n) K} {B : Matrix (Fin n) (Fin n) ℝ}
    (h : Shadows A B) (d : B.det ≠ 0) : A.det ≠ 0 ∧ Price 0 A⁻¹ := by
  have r := Reads.rep A
  have hd : Shadows A.det B.det :=
    r.det.shadows ((continuous_id.matrix_det.tendsto B).comp (h r))
  have dn := hd.ne_zero d
  have c := continuousAt_matrix_inv B (by
    rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv by ext; rw [Ring.inverse_eq_inv]]
    exact continuousAt_inv₀ d)
  exact ⟨dn, ((r.inv_mat dn).shadows (c.tendsto.comp (h r))).price⟩

lemma cond (h : Range f) : (V f).det ≠ 0 ∧ Price 0 (V f)⁻¹ := by
  choose r hr hp using h.sun
  let v (i) := Real.exp (-(4*r i)⁻¹)
  apply cond_mat (B := Matrix.vandermonde v)
  · apply shadows_matrix_iff.mpr
    intro i j
    rw [V_apply, Matrix.vandermonde_apply]
    exact (node_shadows (hr i) (hp i)).pow _
  · rw [Matrix.det_vandermonde_ne_zero_iff]
    intro i j e
    have e1 := inv_inj.mp (neg_inj.mp (Real.exp_injective e))
    have e2 := mul_left_cancel₀ (by norm_num) e1
    by_contra ne
    apply h.apart i j ne
    simpa [e2] using (hr i).sub (hr j)

private lemma lifts_table {P R : Type} [Reps P R] {s : Set P} {f : P → Fin n → K}
    (lf : ∀ i, LiftsOn (fun p => f p i) s) (hf : ∀ p ∈ s, Range (f p)) :
    LiftsOn (fun p => (V (f p))⁻¹) s := by
  have lv : LiftsOn (fun p => V (f p)) s := by
    apply LiftsOn.matrix
    intro i j
    simp only [V_apply]
    exact (lifts_node (lf i) (fun p hp => (hf p hp).sun i)).pow _
  obtain ⟨M,hM⟩ := lv
  refine ⟨fun x => (M x)⁻¹, ?_⟩
  intro p hp x hx
  exact (hM hp hx).inv_mat (cond (hf p hp)).1

/-- Inverse tone table. -/
def weave (f : Fin n → K) (j i : Fin n) : K :=
  (V f)⁻¹ j i * (pitch (f i))⁻¹

variable [IntegrationTheory] [GenericTheory]

lemma price_weave (h : Range f) (j i) : Price 0 (weave f j i) := by
  rw [weave]
  simpa using ((cond h).2.entry j i).mul (pitch_exact (h.sun i)).low.inv

lemma lifts_weave {P R : Type} [Reps P R] {s : Set P} {f : P → Fin n → K}
    (lf : ∀ i, LiftsOn (fun p => f p i) s) (hf : ∀ p ∈ s, Range (f p)) (j i) :
    LiftsOn (fun p => weave (f p) j i) s :=
  ((lifts_table lf hf).entry j i).mul
    ((lifts_pitch (lf i) (fun p hp => (hf p hp).sun i)).inv
      (fun p hp => (pitch_exact ((hf p hp).sun i)).ne_zero))

variable [ElemTheory]

lemma weave_one (h : Range f) (i k) :
    ∑ j, (G (f i) (key j.val)).re * weave f j k = if i = k then 1 else 0 := by
  calc
    _ = ∑ j, pitch (f i) * (V f i j * (V f)⁻¹ j k) * (pitch (f k))⁻¹ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [G_key (h.sun i), V_apply, weave]
      ring
    _ = _ := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, ← Matrix.mul_apply,
          Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (cond h).1), Matrix.one_apply]
      split
      · subst k
        rw [mul_one, mul_inv_cancel₀ (pitch_exact (h.sun i)).ne_zero]
      · rw [mul_zero, zero_mul]

lemma weave_sum (h : Range f) (u : Fin n → K) (i) :
    ∑ j : Fin n, (G (f i) (key j.val)).re * ∑ k, weave f j k * u k = u i := by
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, weave_one h]
  simp

end Snow
end

section
namespace Snow
open ZoomCalc
variable [Zoom] [IntegrationTheory]

/-! ## Spike integrals -/

section
variable [GenericTheory] {B S : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
  {f : K → B} {a b : K} {p q w : ℝ}

lemma box_price (h : a ≤ b) (hw : Price w (b-a)) (lf : LiftsOn f (Set.Icc a b))
    (hf : ∀ x ∈ Set.Icc a b, Price p (f x)) : Price (w+p) (integralZ (boxZ a b) f) := by
  rw [← Set.uIcc_of_le h, ← boxZ_set_k] at lf hf
  exact price_integralZ_finite (by rwa [boxZ_mass_k]) lf hf

/-- Pointwise spikes with finitely many small-diameter clusters. The
clusters themselves need not be liftable. -/
lemma spikes {ι : Type} [Finite ι] (P : ι → K → Prop)
    (hab : a ≤ b) (hw : Price w (b-a)) (lf : LiftsOn f (Set.Icc a b))
    (hf : ∀ x ∈ Set.Icc a b, Price p (f x))
    (hb : ∀ x ∈ Set.Icc a b, (∀ i, ¬P i x) → Price (q+p-w) (f x))
    (hd : ∀ i, ∀ x ∈ Set.Icc a b, P i x → ∀ y ∈ Set.Icc a b, P i y → Price q (x-y)) :
    Price (q+p) (integralZ (boxZ a b) f) := by
  classical
  have splice {l r z} (hl : a ≤ l) (hlz : l ≤ z) (hzr : z ≤ r) (hr : r ≤ b) :=
    boxZ_add_k (a := l) (b := z) (c := r) (lf.mono (by
      rw [Set.uIcc_of_le hlz, Set.uIcc_of_le hzr]
      exact Set.union_subset (Set.Icc_subset_Icc hl (hzr.trans hr))
        (Set.Icc_subset_Icc (hl.trans hlz) hr)))
  apply Price.close
  intro k hk
  have hq : k-p < q := sub_lt_iff_lt_add.mpr hk
  let m := mon (k-p)
  have hm : 0 ≤ m := (mon_pos _).le
  let good (l r : K) := Price k (integralZ (boxZ l r) f)
  have split {l r z} (hl : a ≤ l) (hlz : l ≤ z) (hzr : z ≤ r) (hr : r ≤ b)
      (h : good l z) (g : good z r) : good l r := by
    unfold good at *
    rw [← splice hl hlz hzr hr]
    exact h.add g
  have short {l r} (hl : a ≤ l) (hlr : l ≤ r) (hr : r ≤ b) (h : r-l ≤ m) : good l r := by
    have sub := Set.Icc_subset_Icc hl hr
    have e := box_price hlr ((Price.mon _).of_le (sub_nonneg.mpr hlr) h)
      (lf.mono sub) (fun x h => hf x (sub h))
    rw [sub_add_cancel] at e
    exact e
  suffices ∀ s : Finset ι, ∀ l r, a ≤ l → l ≤ r → r ≤ b →
      (∀ y ∈ Set.Icc l r, ∀ i, P i y → i ∈ s) → good l r by
    let fin := Fintype.ofFinite ι
    exact this Finset.univ a b le_rfl hab le_rfl fun _ _ _ _ => Finset.mem_univ _
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro l r hl h hr hc
    have sub := Set.Icc_subset_Icc hl hr
    exact (box_price h (hw.of_le (sub_nonneg.mpr h) (sub_le_sub hr hl)) (lf.mono sub)
      (fun x hx => hb x (sub hx) (fun i hp => Finset.notMem_empty _ (hc x hx i hp)))).mono
        (by rw [add_sub_cancel]; exact hk.le)
  | @insert i s _ ih =>
    intro l r hl h hr hc
    have cut {u v} (hu : l ≤ u) (huv : u ≤ v) (hv : v ≤ r)
        (hno : ∀ y ∈ Set.Icc u v, ¬P i y) : good u v := by
      apply ih u v (hl.trans hu) huv (hv.trans hr)
      intro y hy j hp
      rcases Finset.mem_insert.mp (hc y (Set.Icc_subset_Icc hu hv hy) j hp) with e | e
      · exact (hno y hy (e ▸ hp)).elim
      · exact e
    by_cases hno : ∀ y ∈ Set.Icc l r, ¬P i y
    · exact cut le_rfl h le_rfl hno
    push Not at hno
    obtain ⟨x,⟨hlx,hxr⟩,hp⟩ := hno
    have ax := hl.trans hlx
    have xb := hxr.trans hr
    have near {y} (hy : y ∈ Set.Icc a b) (hp' : P i y) : -m < x-y ∧ x-y < m :=
      abs_lt.mp (((hd i x ⟨ax,xb⟩ hp y hy hp').high hq).abs_lt_mon)
    apply split hl hlx hxr hr
    · rcases le_total (x-m) l with lt|le
      · exact short hl hlx xb (sub_le_comm.mpr lt)
      have hx := sub_le_self x hm
      have he := hx.trans hxr
      refine split hl le hx xb (cut le_rfl le he ?_)
        (short (hl.trans le) hx xb (sub_le_comm.mpr le_rfl))
      intro y hy hp'
      exact hy.2.not_gt (sub_lt_comm.mp
        (near (Set.Icc_subset_Icc hl (hx.trans xb) hy) hp').2)
    · rcases le_total r (x+m) with lt|le
      · exact short ax hxr hr (sub_le_iff_le_add'.mpr lt)
      have hx : x ≤ x+m := le_add_of_nonneg_right hm
      refine split ax hx le hr (short ax hx (le.trans hr) (sub_le_iff_le_add'.mpr le_rfl))
        (cut (hlx.trans hx) le le_rfl ?_)
      intro y hy hp'
      have low := (near (Set.Icc_subset_Icc (ax.trans hx) hr hy) hp').1
      exact hy.1.not_gt (sub_lt_iff_lt_add'.mp (by rwa [← neg_lt_neg_iff, neg_sub]))

end

/-! ## Affine quadrature -/

lemma affine {A x₀ a b : K} (hA : A ≠ 0) {w : KC} (hw : Sunny w.re)
    (ha : (a-x₀)/A ≤ -K.logSize) (hb : K.logSize ≤ (b-x₀)/A) (k : K) :
    ∫ᶻ x in a..b, flake w k ((x-x₀)/A) = A * G w k := by
  have H := boxZ_scale (c := A⁻¹) (a := a-x₀) (b := b-x₀) (lift hw k)
  have one : Nat.card (Cart.Index K) = 1 := by change Nat.card Unit = 1; simp
  simp only [one, pow_one, smul_eq_mul, ← div_eq_inv_mul,
    integral_flake hw k ha hb] at H
  rw [← KC.smul_def, ← H, smul_inv_smul₀ hA]
  simp only [sub_eq_add_neg]
  exact boxZ_translate (a := a) (b := b) (t := -x₀) (f := fun x => flake w k (x/A))
    (lifts_flake (.const _) (.const _) (LiftsOn.id.div (.const _) (fun _ _ => hA))
      (fun _ _ => hw))

end Snow
end

/-!
## D launch profiles

ADS demit, setting the polarizations in a meeting. Here just the
placement: a profile in (t,v,Y) per transaction, assigned to the mark,
and harmless plateaux for its idles. The prediction map `fan`
allows prescribing that profile at the meeting up to a price gain,
while keeping widths and support at launch.
-/

section

open ZoomCalc Spool RoadRates

variable [Request] [Design] [Forecast] [Zoom] (f : Gateway)

abbrev Canvas := f.Txn → Slice → KC

namespace Canvas

def hood (p : Slice) : Set Slice := disc f.c.η p.1 ×ˢ disc f.c.yCore p.2

/-- Profile shape before sending to launch coordinates. -/
structure Shape (u : Slice → KC) : Prop where
  price : Price 0 u
  hol (p) : Hol u (hood f p)
  period {q y} : f.c.Loop q → f.c.DeckY y → ∀ z, u (z + (q, y)) = u z

structure OK (u : Canvas f) : Prop where
  shape (τ) : Shape f (u τ)
  aperture (τ p) : u τ p ≠ 0 → f.bell τ p.2 ≠ 0
  inner (a b p) : u (.inr (a,b)) p ≠ 0 → (f.front (f.carrierAt a)).Inner f.c (p.1.1, p.2)

def idle : Canvas f
  | .inl _ => fun _ => 1
  | .inr ab => fun p => (f.front (f.carrierAt ab.1)).gate (p.1.1, p.2)

def layer (u : Canvas f) (l : f.Leaf) : Slice → KC :=
  if l.2 = f.register.mark then u l.1 else idle f l.1

/-- D launch scalar, before token payment. -/
def paint (u : Canvas f) (l : f.Leaf) (p : Slice) : KC :=
  (f.shade l p.2 : KC) * layer f u l (p.1, f.fan l p.2)

/-- Assumptions from the calendar and layout bookkeeping. -/
structure Tools : Prop where
  warm : 0 < f.c.ω
  angular : f.c.flagFee ≤ f.c.yCore
  lifts : Lifts f.carrierAt

variable {f} {u : Canvas f}

lemma zero : OK f 0 where
  shape _ := ⟨Price.zero, fun _ => .const _, fun _ _ _ => rfl⟩
  aperture _ _ h := (h rfl).elim
  inner _ _ _ h := (h rfl).elim

lemma deckY_zero (c : Chance) : c.DeckY 0 :=
  ⟨0, by simp [T.Glide.Turn], by rw [mul_zero]⟩

lemma loop_zero (c : Chance) : c.Loop 0 := .zero

omit [Request] [Design] [Forecast] in
lemma hol_ofK {X : Type} [Arcs X] {S : Set X} {a : X → K} (ha : Hol a S) :
    Hol (fun x => (a x : KC)) S := ha.linear (Algebra.linearMap K KC)

private lemma sound (h : f.Won) (a : f.Cell) :
    (f.front (f.carrierAt a)).Sound f.c := h.orchestra.valid _

lemma shape_idle (h : f.Won) (t : Tools f) (τ : f.Txn) : Shape f (idle f τ) := by
  rcases τ with d | ⟨a,b⟩
  · exact ⟨fun _ => Price.one, fun _ => .const _, fun _ _ _ => rfl⟩
  have g := sound h a
  refine ⟨fun _ => (g.gate_price _).ofK, ?_, ?_⟩
  · intro p
    apply hol_ofK
    refine (g.gate_hol p.1.1 p.2).comp (Hol.id.fst.fst.pair Hol.id.snd) ?_
    rintro _ ⟨hp, hy⟩
    have he : f.c.η / 4 ≤ f.c.η := by unfold Chance.η; linarith [t.warm]
    exact ⟨(mem_disc.mp hp).fst.mono he, (mem_disc.mp hy).mono t.angular⟩
  · rintro q _ hq ⟨z,hz,rfl⟩ p
    exact congrArg KC.ofK (g.gate_deck hq.fast hz (p.1.1,p.2))

lemma OK.layer_shape (hu : OK f u) (h : f.Won) (t : Tools f) (l) :
    Shape f (layer f u l) := by
  unfold layer
  split
  · exact hu.shape _
  · exact shape_idle h t _

lemma OK.price (hu : OK f u) (h : f.Won) (t : Tools f) : Price 0 (paint f u) := by
  intro l p
  rw [paint, ← add_zero (0:ℝ)]
  exact (h.shades.shade l p.2).ofK.mul ((hu.layer_shape h t l).price _)

private lemma both {l : f.Leaf} {p : Pair} {x} (hp : paint f u l (p,x) ≠ 0) :
    f.shade l x ≠ 0 ∧ layer f u l (p, f.fan l x) ≠ 0 := by
  rw [paint, mul_ne_zero_iff] at hp
  exact ⟨fun he => hp.1 ((congrArg KC.ofK he).trans KC.ofK_zero), hp.2⟩

private lemma OK.front (hu : OK f u) (h : f.Won) (t : Tools f)
    {l : f.Leaf} {p : Pair} {x} (hp : paint f u l (p,x) ≠ 0)
    {i} (hi : f.pay.coupon l.1 i ≠ 0) :
    (f.front i).Outer f.c (p.1, f.start l) ∧
    (l.2 = f.register.mark → (f.front i).Inner f.c (p.1, f.start l)) := by
  obtain ⟨hs,hp⟩ := both hp
  have h1 : f.c.flagFee ≤ 0.19 * f.c.ω := by
    unfold Chance.flagFee; linarith [t.warm]
  have h2 : f.c.flagFee ≤ f.c.bellWidth := by
    unfold Chance.flagFee Chance.bellWidth κ; linarith [t.warm]
  have near : Price f.c.flagFee (f.fan l x - f.start l) := by
    have g := ((h.shades.seat hs).mono h2).sub ((h.shades.start l).mono h1)
    simpa only [sub_sub_sub_cancel_right] using g
  rcases l with ⟨d|⟨a,b⟩,j⟩
  · exact (hi rfl).elim
  obtain rfl := (Finsupp.single_apply_ne_zero.mp hi).1
  let l : f.Leaf := (.inr (a,b), j)
  unfold layer at hp
  split at hp
  · have hy := hu.inner a b (p,f.fan l x) hp
    have hy' : (f.front (f.carrierAt a)).Inner f.c (p.1,f.start l) := by
      intro w hw
      refine hy w ⟨hw.1,?_⟩
      change Price f.c.flagFee (w.2 - f.fan l x)
      rw [← sub_sub_sub_cancel_right w.2 (f.fan l x) (f.start l)]
      exact hw.2.sub near
    exact ⟨hy'.outer, fun _ => hy'⟩
  · rename_i he
    exact ⟨⟨(p.1,f.fan l x), ⟨by simp, near⟩, fun e =>
      hp ((congrArg KC.ofK e).trans KC.ofK_zero)⟩, fun e => (he e).elim⟩

lemma OK.launch (hu : OK f u) (h : f.Won) (t : Tools f) (l : f.Leaf)
    {n : ℕ} (hn : n ≤ f.c.wall) (h1 : 1 ≤ n) (cost : f.pay.cost (.beam l 1) ≤ n) :
    f.road.LaunchAt n l (paint f u l) where
  bed hp := (h.entry (both hp).1).1
  live {p x} hp :=
    let hb := h.braided p.1 x (f.start l)
    Road.live_beam _ _ hb cost (hb.mono hn h1 (h.entry (both hp).1).2)
      (fun _ hi => (hu.front h t hp hi).1)
      (fun he _ hi => (hu.front h t hp hi).2 he)
  hol p x := .mul (hol_ofK ((h.shades.hol l x).comp Hol.id.snd (fun _ w => w.2)))
    ((hu.layer_shape h t l).hol (p, f.fan l x) |>.comp
      (Hol.id.fst.pair ((h.shades.fan l x).comp Hol.id.snd (fun _ w => w.2)))
      (fun _ w => ⟨w.1, h.shades.maps l x w.2⟩))
  period {q} hq z := by
    have e := (hu.layer_shape h t l).period hq (deckY_zero f.c) (z.1, f.fan l z.2)
    simp only [Prod.mk_add_mk, add_zero] at e
    simp only [paint, Prod.fst_add, Prod.snd_add, add_zero, e]

section Split
omit [Request] [Design] [Forecast] [Zoom]
variable {A B C X P Q R S : Type} [Reps A P] [Reps B Q] [Reps C R] [Reps X S]

lemma lifts_cases {g : (A ⊕ B) × X → C}
    (l : Lifts fun p : A × X => g (.inl p.1,p.2)) (r : Lifts fun p : B × X => g (.inr p.1,p.2)) :
    Lifts g := by
  refine ⟨fun p => p.1.elim (fun a => l.model (a,p.2)) (fun b => r.model (b,p.2)), ?_⟩
  rintro ⟨a|b,x⟩ _ _ ⟨⟨_,hp,e⟩,hx⟩ <;> dsimp only at e
  · exact (l.models (Set.mem_univ (a,x)) (hp.pair hx)).congr
      (e.mono fun e => by dsimp only at e ⊢; rw [e]; rfl)
  · exact (r.models (Set.mem_univ (b,x)) (hp.pair hx)).congr
      (e.mono fun e => by dsimp only at e ⊢; rw [e]; rfl)

lemma lifts_select {I : Type} [Reps I I] [StandardZ I] [DiscreteZ I]
    {s : Set X} {f : X → I} (hf : LiftsOn f s)
    {g : I → X → C} (hg : ∀ i, LiftsOn (g i) s) :
    LiftsOn (fun x => g (f x) x) s := by
  refine ⟨fun y => (hg (hf.model y)).model y, ?_⟩
  intro x hx y hy
  exact ((hg (f x)).models hx hy).congr
    (((hf.models hx hy).ev_eq (.standard _)).mono fun e => by dsimp only at e ⊢; rw [e])

end Split

private lemma idle_lifts (h : f.Won) (t : Tools f) :
    Lifts (Function.uncurry (idle f)) := by
  apply lifts_cases
  · exact .const _
  · exact (((LiftsOn.id.fst.fst.post t.lifts).pair
      (LiftsOn.id.snd.fst.fst.pair LiftsOn.id.snd.snd)).post h.orchestra.gate).ofK

lemma paint_lifts (h : f.Won) (t : Tools f) {u : K → Canvas f}
    (hu : Lifts fun p : K × _ × _ => u p.1 p.2.1 p.2.2) :
    Lifts fun p : K × _ × _ => paint f (u p.1) p.2.1 p.2.2 := by
  let I := LiftsOn.id (A := K × f.Leaf × Slice) (U := Set.univ)
  have l := I.snd.fst
  have x := l.pair I.snd.snd.snd
  have p := l.fst.pair (I.snd.snd.fst.pair (x.post h.portable.fan))
  unfold paint layer
  simp only [ite_apply]
  exact (x.post h.portable.shade).ofK.mul ((l.snd.eq (.const _)).if_then_else
    ((I.fst.pair p).post hu) (p.post (idle_lifts h t)))

lemma paint_hol {s} {u : K → Canvas f} (hu : Hol u s) (l : f.Leaf) (p) :
    Hol (fun t => paint f (u t) l p) s := by
  unfold paint layer
  split
  · exact .mul (.const _) ((hu.apply _).apply _)
  · exact .const _

lemma paint_prelude (d : f.Detuner) {j} (hj : j ≠ f.register.mark) (p) :
    paint f u (.inl d,j) p = f.shade (.inl d,j) p.2 := by
  simp [paint, layer, hj, idle]

/-! ## Meeting price -/

omit [Request] [Design] [Forecast] in
private lemma prod_dist {I : Type} [Fintype I] {a b : I → KC} {p : ℝ}
    (ha : ∀ i, Price 0 (a i)) (hb : ∀ i, Price 0 (b i))
    (he : ∀ i, Price p (a i - b i)) : Price p ((∏ i, a i) - ∏ i, b i) := by
  classical
  generalize (Finset.univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hn ih =>
    have B : Price 0 (∏ j ∈ s, b j) := by simpa using Price.prod (s := s) (fun j _ => hb j)
    rw [Finset.prod_insert hn, Finset.prod_insert hn]
    have h := ((ha i).mul ih)
    have g := (he i).mul B
    rw [zero_add, mul_sub] at h
    rw [add_zero, sub_mul] at g
    simpa using h.add g

section Meet
variable [ArcTheory]

private lemma layer_dist {v} (hv : Shape f v) {p : Pair} {y x z : K} {r : ℝ} (hr : 0 < r)
    (hz : f.c.DeckY z) (h : Price (f.c.yCore + r) (y-x-z)) :
    Price r (v (p,x) - v (p,y)) := by
  have e := hv.period (loop_zero f.c) hz (p,x)
  rw [Prod.mk_add_mk, add_zero] at e
  rw [← e]
  have g := (hv.hol (p,y)).comp (U := disc f.c.yCore y) ((Hol.const p).pair .id)
    (fun _ h => ⟨by simp, h⟩)
  have d : Price (f.c.yCore + r) (x+z-y) := by simpa [sub_sub] using h.neg
  simpa only [zero_add, add_sub_cancel_left] using g.price_sub_disc (fun _ _ => hv.price _)
    (d.high (lt_add_of_pos_right _ hr)) (by simp) d

omit [ArcTheory] in
private lemma idle_one (hu : OK f u) {τ p} (hne : u τ p ≠ 0) :
    idle f τ p = 1 := by
  rcases τ with d | ⟨a,b⟩
  · rfl
  · have e := hu.inner a b p hne _ (f.c.self_gateBall _)
    simp [idle,e]

lemma OK.meet (hu : OK f u) (h : f.Won) (t : Tools f) (p : Pair) {τ q}
    (hc : f.Cross τ q) (hp : f.Precise τ q.1) :
    Price (1.9 * κ * f.c.ω)
      ((∏ i, paint f u (τ,i) (p,(f.arrow (τ,i)).foot q)) - u τ (p,q.2)) := by
  let shade (i) : KC := f.shade (τ,i) ((f.arrow (τ,i)).foot q)
  let goal i := shade i * layer f u (τ,i) (p,q.2)
  have exact_goal : ∏ i, goal i = u τ (p,q.2) := by
    by_cases e : u τ (p,q.2) = 0
    · rw [e]
      exact Finset.prod_eq_zero (Finset.mem_univ f.register.mark) (by simp [goal, layer, e])
    · have hs (i) : shade i = 1 := (congrArg KC.ofK
        (h.back hp (hu.aperture _ _ e) i).2).trans KC.ofK_one
      rw [Fintype.prod_eq_single f.register.mark]
      · simp [goal, hs, layer]
      · exact fun i hi => by simp [goal, hs, layer, hi, idle_one hu e]
  have sp (i) : Price 0 (shade i) := (h.shades.shade ..).ofK
  rw [← exact_goal]
  refine prod_dist (fun _ => hu.price h t _ _) (fun i => ?_) (fun i => ?_)
  · rw [← add_zero (0:ℝ)]
    exact (sp i).mul ((hu.layer_shape h t _).price _)
  · obtain ⟨z,hz,he⟩ := (h.exchange hc).fan hp i
    unfold goal shade
    rw [paint, ← mul_sub, ← zero_add (1.9 * κ * f.c.ω)]
    exact (sp i).mul (layer_dist (hu.layer_shape h t _)
      (mul_pos (by norm_num [κ]) t.warm) hz he)

end Meet

/-! ## Launch with token -/

/-- Marked or idle D ray, plus polarization. -/
def shoot (u : Canvas f) (l : f.Leaf) (p : Slice) (j : Fin 2) : KC :=
  if j = 0 then mon (f.token l).gross * paint f u l p else 0

lemma lift_token (h : f.Won) {X P : Type} [Reps X P] (a : Token f.c → X) :
    Lifts fun l => a (f.token l) := by
  apply lifts_cases
  · exact LiftsOn.id.snd.standard (fun j => a (.dt j))
  · unfold Press.token
    simp only [apply_ite a]
    exact (LiftsOn.id.snd.eq (.const _)).if_then_else
      ((LiftsOn.id.fst.fst.post h.portable.aim).snd.standard (fun k => a (.dart k)))
      (LiftsOn.id.snd.standard (fun j => a (.idle j)))

lemma shoot_lifts (h : f.Won) (t : Tools f) {u : K → Canvas f}
    (hu : Lifts fun p : K × _ × _ => u p.1 p.2.1 p.2.2) :
    Lifts fun p : K × _ × _ => shoot (u p.1) p.2.1 p.2.2 := by
  refine .pi fun j => ?_
  unfold shoot
  split
  · exact (LiftsOn.id.snd.fst.post (lift_token h (fun i => mon i.gross))).ofK.mul
      (paint_lifts h t hu)
  · exact .const _

lemma shoot_hol {s} {u : K → Canvas f} (hu : Hol u s) (l : f.Leaf) (p) :
    Hol (fun t => shoot (u t) l p) s := by
  refine hol_pi_iff.mpr (fun j => ?_)
  unfold shoot
  split
  · exact .mul (.const _) (paint_hol hu l p)
  · exact .const _

lemma OK.shoot_price (hu : OK f u) (h : f.Won) (t : Tools f) (l : f.Leaf) :
    Price (f.token l).gross (shoot u l) := by
  intro p j
  unfold shoot
  split
  · simpa only [add_zero] using
      (Price.mon (f.token l).gross).ofK.mul (hu.price h t l p)
  · exact Price.zero

private lemma paint_ne {l : f.Leaf} {p} (hp : shoot u l p ≠ 0) :
    paint f u l p ≠ 0 := by
  intro he
  exact hp (by funext j; simp [shoot,he])

lemma OK.shoot_at (hu : OK f u) (h : f.Won) (t : Tools f) (l : f.Leaf)
    {n : ℕ} (hn : n ≤ f.c.wall) (h1 : 1 ≤ n) (cost : f.pay.cost (.beam l 1) ≤ n) :
    f.road.LaunchAt n l (shoot u l) := by
  have g := hu.launch h t l hn h1 cost
  refine ⟨fun hp => g.bed (paint_ne hp), fun hp => g.live (paint_ne hp),
    fun p x => hol_pi_iff.mpr (fun j => ?_), ?_⟩
  · unfold shoot
    split
    · exact .mul (.const _) (g.hol p x)
    · exact .const _
  · intro q hq z
    funext j
    rw [shoot, shoot, g.period hq]

end Canvas
end

/-!
## Paying by integration

ADS `demit`, testing the returns. Integral geometry of the tests:
Gaussian radial aperture, detuner angular apertures.
-/

open scoped DPrice XPay

section

open ZoomCalc T.Glide Spool Snow Glider

variable [Request] [Design] [Forecast] [Zoom]

abbrev period (c : Chance) := c.b.a * (2 * K.pi)
abbrev radial (c : Chance) := c.b.a * c.penScale
abbrev tip (c : Chance) := c.ω * 1e-22
abbrev radius (c : Chance) := c.ω * 0.5 - tip c

lemma ω_pos (c : Chance) : 0 < c.ω := by xpay c.y.pos []

section
variable {c : Chance} (v : c.Valid)
include v

lemma a_width : Pos (tip c) c.b.a := v.regular.a.mono (by xpay c.y.pos [])

end

omit [Request] [Design] [Forecast] in
lemma low_pos {p} {x : K} (h : Pos p x) : Low p x := by
  simpa only [neg_neg, inv_inv] using h.inv.inv (inv_ne_zero h.pos.ne')

omit [Request] [Design] [Forecast] in
private lemma compare {p} {x y : K} (h : Low p y) (hx : High p x) : |x| < |y| :=
  lt_of_not_ge fun he => h.of_abs_le he hx

section
variable {c : Chance} (v : c.Valid)
include v

lemma period_width : Pos (tip c) (period c) where
  pos := mul_pos (a_width v).pos (mul_pos (by norm_num) K.pi_pos)
  val := by
    dprice c.y.pos [(a_width v).val, show ExactPrice 0 K.pi from .real Real.pi_ne_zero]
  inv := by
    dprice c.y.pos [low_pos (a_width v), show ExactPrice 0 K.pi from .real Real.pi_ne_zero]

lemma radial_pos : 0 < radial c := mul_pos (a_width v).pos (mon_pos _)

lemma radial_price : Price (radius c) (radial c) := by
  dprice c.y.pos [(a_width v).val]

lemma radial_low : Low (c.ω * 0.5 + tip c) (radial c) := by
  dprice c.y.pos [low_pos (a_width v)]

private def arc (c : Chance) (r y : K) : Prop :=
  ∃ z, c.DeckY z ∧ Price c.bellWidth (y-r-z)

private lemma deck {y} (h : c.DeckY y) : IntK (y / period c) := by
  obtain ⟨t,h,rfl⟩ := h
  rw [mul_div_mul_left _ _ (a_width v).pos.ne']
  exact h

private lemma diam {y y' r} (h : arc c r y) (h' : arc c r y')
    (hnear : |y-y'| ≤ period c / 2) : Price c.bellWidth (y-y') := by
  obtain ⟨z,hz,he⟩ := h
  obtain ⟨w,hw,hf⟩ := h'
  have pp := (period_width v).pos
  have lt := compare
    (show Low (tip c) (period c / 2) by dprice c.y.pos [low_pos (period_width v)])
    ((he.sub hf).high (by xpay c.y.pos []))
  rw [abs_of_pos (half_pos pp), abs_lt] at lt
  rw [abs_le] at hnear
  have e : z = w := by
    by_contra ne
    rcases lt_or_gt_of_ne ne with g | g
    · have k := (deck v hz).add_one_le (deck v hw) ((div_lt_div_iff_of_pos_right pp).mpr g)
      rw [div_add_one pp.ne', div_le_div_iff_of_pos_right pp] at k
      linarith only [lt.2,hnear.1,k]
    · have k := (deck v hw).add_one_le (deck v hz) ((div_lt_div_iff_of_pos_right pp).mpr g)
      rw [div_add_one pp.ne', div_le_div_iff_of_pos_right pp] at k
      linarith only [lt.1,hnear.2,k]
  simpa only [e,sub_sub_sub_cancel_right] using he.sub hf

/-- Gain the angular width in a detuner integral. -/
lemma angle [IntegrationTheory] [GenericTheory] {ι : Type} [Finite ι] (r : ι → K)
    {f : K → K} {p} (lf : LiftsOn f (Set.Icc 0 (period c)))
    (hf : ∀ y ∈ Set.Icc 0 (period c), Price p (f y))
    (hb : ∀ y ∈ Set.Icc 0 (period c),
      (∀ i, ¬ ∃ z, c.DeckY z ∧ Price c.bellWidth (y-r i-z)) →
      Price (c.bellWidth+p - -tip c) (f y)) :
    Price (c.bellWidth+p) (integralZ (boxZ 0 (period c)) f) := by
  let M := period c / 2
  let cut : Bool → K → Prop := Bool.rec (· ≤ M) (M ≤ ·)
  have w := period_width v
  refine spikes (fun i : ι × Bool => fun y => arc c (r i.1) y ∧ cut i.2 y)
    w.pos.le (w.val.sub Price.zero) lf hf ?_ ?_
  · intro y hy h
    apply hb y hy
    intro i near
    rcases le_total y M with lo | hi
    · exact h (i,false) ⟨near,lo⟩
    · exact h (i,true) ⟨near,hi⟩
  · rintro ⟨i,b⟩ x hx ⟨h,u⟩ y hy ⟨h',u'⟩
    refine diam v h h' (abs_le.mpr ?_)
    cases b <;> dsimp [cut,M] at u u' <;>
      constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2,u,u']

end

/-! ## Radial localization -/

section
variable {f : Gateway} {j : f.Stop} {x : K}
variable (v : f.c.Valid) (win : f.Won)

include v

lemma close (h : Price 0 (f.across j x)) :
    Price (radius f.c) (x - f.xSlot j) := by
  have p := h.mul (radial_price v)
  rw [Kiosk.across, div_mul_cancel₀ _ (radial_pos v).ne', zero_add] at p
  exact p

lemma precise {τ : f.Txn} (h : Price 0 (f.across (f.stop τ) x)) : f.Precise τ x :=
  (close v h).mono (by xpay f.c.y.pos [])

include win

lemma spread (h : Price 0 (f.across j x)) :
    High f.c.spreadRate (x-f.center) := by
  rw [← sub_add_sub_cancel _ (f.xSlot j)]
  exact ((close v h).high (by xpay f.c.y.pos [])).add
    ((win.good.spread j).high (by xpay f.c.y.pos []))

lemma center_unit (h : Price 0 (f.across j x)) : x ∈ Set.Icc (-1) 1 := by
  have h0 : High 0 x := by
    rw [← sub_add_cancel x f.center]
    exact ((spread v win h).price.high (by xpay f.c.y.pos [])).add
      ((Price.mon _).high (by xpay f.c.y.pos []))
  have hx := h0.abs_lt_mon
  rw [mon_zero] at hx
  exact abs_le.mp hx.le

lemma reaches (h : Price 0 (f.across j x)) :
    (f.side j = .wire → x ∈ Set.Icc f.center (f.center + mon f.c.outletRate)) ∧
    (f.side j = .gate → x ∈ Set.Icc f.road.outlet f.center) := by
  have l := abs_lt.mp
    (((spread v win h).price.high (by xpay f.c.y.pos [] :
        f.c.outletRate < f.c.spreadRate)).abs_lt_mon)
  have gap := compare (win.good.gap j) ((close v h).high (by xpay f.c.y.pos []))
  constructor
  · intro s
    rw [abs_of_pos (sub_pos.mpr (win.good.wire s)), abs_lt] at gap
    exact ⟨by linarith only [gap], by linarith only [l]⟩
  · intro s
    rw [abs_of_neg (sub_neg.mpr (win.good.gate s)), abs_lt] at gap
    exact ⟨by change f.center - mon f.c.outletRate ≤ x; linarith only [l],
      by linarith only [gap]⟩

end

/-- A radial window enclosing one station. -/
structure Band (f : Gateway) (j : f.Stop) (a b : K) : Prop where
  le : a ≤ b
  len : Price 0 (b-a)
  mem {x} : Price 0 (f.across j x) → x ∈ Set.Icc a b

variable {f : Gateway} {j : f.Stop} {a b : K}
variable (v : f.c.Valid)
include v

lemma whole (win : f.Won) : Band f j (-1) 1 where
  le := by norm_num
  len := Price.one.sub Price.one.neg
  mem := center_unit v win

lemma wire (win : f.Won) (h : f.side j = .wire) :
    Band f j f.center (f.center + mon f.c.outletRate) where
  le := le_add_of_nonneg_right (mon_pos _).le
  len := by
    rw [add_sub_cancel_left]
    exact (Price.mon _).mono (by xpay f.c.y.pos [])
  mem hx := (reaches v win hx).1 h

lemma gate (win : f.Won) (h : f.side j = .gate) :
    Band f j f.road.outlet f.center where
  le := sub_le_self _ (mon_pos _).le
  len := by
    change Price 0 (f.center - (f.center - mon f.c.outletRate))
    rw [sub_sub_cancel]
    exact (Price.mon _).mono (by xpay f.c.y.pos [])
  mem hx := (reaches v win hx).2 h

lemma radial_gain [IntegrationTheory] [GenericTheory] (band : Band f j a b)
    {B S : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
    {h : K → B} {p}
    (lh : LiftsOn h (Set.Icc a b)) (hh : ∀ x ∈ Set.Icc a b, Price p (h x))
    (off : ∀ x ∈ Set.Icc a b, ¬Price 0 (f.across j x) → Price (radius f.c + p) (h x)) :
    Price (radius f.c + p) (integralZ (boxZ a b) h) := by
  refine spikes (fun _ : Unit => fun x => Price 0 (f.across j x)) band.le band.len lh hh
    (by simpa only [sub_zero, forall_const] using off) ?_
  intro _ x _ hx y _ hy
  rw [← sub_sub_sub_cancel_right x y (f.xSlot j)]
  exact (close v hx).sub (close v hy)

lemma liftFlake {w : KC} (hw : Sunny w.re) (j : f.Stop) (k : K) {s} :
    LiftsOn (fun x => flake w k (f.across j x)) s :=
  lifts_flake (.const _) (.const _) ((LiftsOn.id.sub (.const _)).div
    (.const _) (fun _ _ => (radial_pos v).ne')) (fun _ _ => hw)

omit [Request] [Design] [Forecast] v in
lemma offFlake {w : KC} (hw : Sunny w.re) (k : K) {x : K} (hx : ¬Price 0 x) :
    flake w k x = 0 :=
  flake_zero hw _ (le_of_not_gt fun h =>
    hx (ExactPrice.logSize.price.of_abs_le (h.le.trans (le_abs_self _))))

lemma flakeFull [IntegrationTheory] (band : Band f j a b)
    {w : KC} (hw : Sunny w.re) (k : K) :
    (∫ᶻ x in a..b, flake w k (f.across j x)) = radial f.c * G w k := by
  have m (t : K) (p : Price 0 t) : t * radial f.c + f.xSlot j ∈ Set.Icc a b := by
    apply band.mem
    rw [Kiosk.across, add_sub_cancel_right, mul_div_cancel_right₀ _ (radial_pos v).ne']
    exact p
  refine affine (radial_pos v).ne' hw ?_ ?_ k
  · rw [div_le_iff₀ (radial_pos v), sub_le_iff_le_add]
    exact (m _ ExactPrice.logSize.price.neg).1
  · rw [le_div_iff₀ (radial_pos v), le_sub_iff_add_le]
    exact (m _ ExactPrice.logSize.price).2

lemma flakeFullRe [IntegrationTheory] (band : Band f j a b)
    {w : KC} (hw : Sunny w.re) (k : K) :
    (∫ᶻ x in a..b, (flake w k (f.across j x)).re) = radial f.c * (G w k).re := by
  rw [← re_integralZ, flakeFull v band hw, KC.mul_re, KC.ofK_re, KC.ofK_im, zero_mul, sub_zero]

end

open ZoomCalc T.Glide Spool Snow Glider Polar

variable [Request] [Design] [Forecast] [Zoom]

def coastD (c : Chance) :=
  mon (rate c) * radial c * mon (inkFee c) * mon c.bellWidth

abbrev ticketE (c : Chance) (i : Fin 2) := rate c + c.ω + hue c i + inkFee c

def coastE (c : Chance) (i : Fin 2) :=
  radial c * mon (ticketE c i)

variable {f : Gateway}

/-! ## Detuner mixer -/

def weight (f : Gateway) (d : f.Detuner) :=
  ∫ᶻ y in (0 : K)..period f.c, f.bell (.inl d) y

lemma exact_weight (win : f.Won) (d) : ExactPrice f.c.bellWidth (weight f d) :=
  win.banners.weight d

abbrev Count (f : Gateway) := Fin (2*f.c.singers)

def singer (f : Gateway) (s : f.Stop) (i : Count f) : f.Glider :=
  (s, finProdFinEquiv.symm i)

abbrev widths (k : Kit f) (s : f.Stop) (i) := k.widthD (singer f s i)

def tapD (k : Kit f) (j : f.Glider) :=
  mon (inkFee f.c) / k.boost j

def mixD (k : Kit f) (x : f.Glider → K) (d : f.Detuner) :=
  mon f.c.bellWidth / weight f d *
    ∑ i, weave (widths k d.1) d.2 i * (tapD k (singer f d.1 i) * x (singer f d.1 i))

private lemma lift_singer (f : Gateway) (i) : Lifts (fun s => singer f s i) :=
  LiftsOn.id.pair (.const _)

section
variable {k : Kit f} (ok : k.Good)
include ok

lemma sunD (j) : Sunny (k.widthD j) :=
  sunny_of_pos (ok.det j).1 (ok.det j).2.1 (ok.det j).2.2

private lemma widths_range (s) : Snow.Range (widths k s) where
  sun _ := sunD ok _
  apart i j h := (ok.gap (fun e : singer f s i = singer f s j =>
    h (finProdFinEquiv.symm.injective (congrArg Prod.snd e))) rfl).2

private lemma tap_price (j) : Price 0 (tapD k j) := by
  unfold tapD
  dprice f.c.y.pos [ok.low j]

private lemma lift_tap : Lifts (tapD k) :=
  (LiftsOn.const _).div ok.lift_boost fun j _ => (ok.low j).ne_zero

variable [IntegrationTheory] [GenericTheory]

omit ok in
private lemma lift_weight (win : f.Won) : Lifts (weight f) :=
  LiftsOn.integralZ_finite ((LiftsOn.id.fst.inl.pair LiftsOn.id.snd).post win.portable.bell)

lemma mixD_price (win : f.Won) {x} (hx : Price 0 x) : Price 0 (mixD k x) := by
  intro d
  unfold mixD
  rw [← add_zero (0:ℝ)]
  refine Price.mul ?_ (Price.sum fun i _ => ?_)
  · dprice f.c.y.pos [exact_weight win d]
  · simpa only [zero_add] using
      (price_weave (widths_range ok d.1) d.2 i).mul ((tap_price ok _).mul (hx (singer f d.1 i)))

lemma lift_mixD (win : f.Won) {P R : Type} [Reps P R] {d : P → f.Detuner}
    {x : P → f.Glider → K} (ld : Lifts d) (lx : Lifts (Function.uncurry x)) :
    Lifts fun p => mixD k (x p) (d p) := by
  refine ((LiftsOn.const _).div (ld.post (lift_weight win)) (fun _ _ =>
    (exact_weight win _).low.ne_zero)).mul (LiftsOn.sum fun i _ => ?_)
  have s (j) := ld.fst.post (lift_singer f j)
  refine LiftsOn.mul ?_ (((s i).post (lift_tap ok)).mul ((LiftsOn.id.pair (s i)).post lx))
  exact Canvas.lifts_select (g := fun j p => weave (widths k (d p).1) j i)
    ld.snd (fun j => lifts_weave (fun h => (s h).post ok.lift_widthD)
      (fun _ _ => widths_range ok _) j i)

variable [ElemTheory]

lemma mixD_exact (win : f.Won) (x) (j) :
    k.boost j * ∑ i : Count f, (G (k.widthD j) (key i)).re *
      (weight f (j.1,i) * mixD k x (j.1,i))
    = mon f.c.bellWidth * (mon (inkFee f.c) * x j) := by
  obtain ⟨s,i,rfl⟩ : ∃ s i, j = singer f s i :=
    ⟨j.1,finProdFinEquiv j.2, Prod.ext rfl (finProdFinEquiv.symm_apply_apply _).symm⟩
  let u r := tapD k (singer f s r) * x (singer f s r)
  have g := Snow.weave_sum (widths_range ok s) u i
  have eq (h) :
      weight f (s,h) * mixD k x (s,h) =
      mon f.c.bellWidth * ∑ r, weave (widths k s) h r * u r := by
    rw [mixD, ← mul_assoc, mul_div_cancel₀ _ (exact_weight win (s,h)).low.ne_zero]
  change k.boost _ * ∑ h : Count f, (G (widths k s i) (key h)).re *
    (weight f (s,h) * mixD k x (s,h)) = _
  simp_rw [eq, mul_left_comm _ (mon f.c.bellWidth)]
  rw [← Finset.mul_sum, g]
  dsimp only [u,tapD]
  field_simp [(ok.low (singer f s i)).ne_zero]

end

lemma mixD_hol {k : Kit f} {P : Type} [Arcs P] {S : Set P}
    {x : P → f.Glider → K} (hx : Hol x S) (d) :
    Hol (fun p => mixD k (x p) d) S :=
  .mul (.const _) (.sum (fun _ _ => .mul (.const _) (.mul (.const _) (hx.apply _))))

/-! ## Detuner receipt -/

section
variable {k : Kit f}

private lemma formD (j x y o) :
    k.profileD j x y o =
    mon (rate f.c) * k.boost j *
      ∑ i : Count f, (flake (k.widthD j) (key i) (f.across j.1 x)).re *
        (f.bell (.inl (j.1,i)) y * o (j.1,i)) := by
  rw [Kit.profileD, mul_assoc _ (K.exp _), Finset.mul_sum (a := K.exp _)]
  simp only [re_flake, key, Chance.penScale, Kiosk.across, Kiosk.signal, ← mul_div_assoc, mul_assoc]

variable (v : f.c.Valid) (win : f.Won) (ok : k.Good)
include ok

private lemma sunDC (j) : Sunny ((k.widthD j : KC).re) := by
  rw [KC.ofK_re]
  exact sunD ok j

include v win in
lemma lift_profileD (j o) :
    Lifts fun p : K × K => k.profileD j p.1 p.2 o := by
  simp_rw [formD]
  refine .mul (.const _) (.sum fun i _ => .mul ?_
    (.mul ((LiftsOn.pair (.const _) LiftsOn.id.snd).post win.portable.bell) (.const _)))
  exact (LiftsOn.id.fst.post (liftFlake v (sunDC ok j) j.1 _)).re

lemma offD {x j} (hx : ¬Price 0 (f.across j.1 x)) (y o) :
    k.profileD j x y o = 0 := by
  rw [formD]
  simp_rw [fun i => offFlake (sunDC ok j) i hx]
  simp

variable [IntegrationTheory] [GenericTheory] [ElemTheory]
include v win

lemma receiveD (j : f.Glider) (target : f.Glider → K) :
    (∫ᶻ y in (0 : K)..period f.c,
      ∫ᶻ x in (-1 : K)..1, k.profileD j x y (mixD k target)) =
    coastD f.c * target j := by
  simp_rw [formD]
  rw [show coastD f.c * target j = mon (rate f.c) * radial f.c *
    (mon f.c.bellWidth * (mon (inkFee f.c) * target j)) from by unfold coastD; ring]
  rw [← mixD_exact ok win]
  simp only [integralZ_const_mul, integralZ_sum, integralZ_mul_const,
    flakeFullRe v (whole v win) (sunDC ok j)]
  simp only [mul_assoc, ← Finset.mul_sum, weight]
  rw [mul_left_comm (k.boost j) f.c.b.a, mul_left_comm (k.boost j) f.c.penScale]

end

/-! ## Twin mixer -/

abbrev Targets (f : Gateway) :=
  f.Target → Fin f.c.banner → PairC

def mixE (k : Kit f) (x : Targets f) (a : f.Cell) (i) :=
  (G (k.widthE a) 0)⁻¹ * x (f.target a) (f.aim a).2 i

lemma mixE_zero {k : Kit f} {x : Targets f} {a} (h : x (f.target a) (f.aim a).2 = 0) :
    mixE k x a = 0 := by funext i; simp [mixE, h]

section
variable {k : Kit f} (ok : k.Good)
include ok

lemma sunE (a) : Sunny (k.widthE a).re :=
  sunny_of_pos (ok.emit a).1 (ok.emit a).2.1 (ok.emit a).2.2

variable [IntegrationTheory] [GenericTheory] [ElemTheory]

private lemma flakeE (a) : ExactPrice 0 (G (k.widthE a) 0) :=
  exact_G (sunE ok _) (ok.limited _).price

lemma lift_invE : Lifts fun a => (G (k.widthE a) 0)⁻¹ :=
  (lifts_G ok.lift_widthE (.const _) (fun _ _ => sunE ok _)).inv
    (fun _ _ => (flakeE ok _).low.ne_zero)

lemma mixE_price {x} (hx : Price 0 x) : Price 0 (mixE k x) := by
  intro a i
  simpa only [mixE, neg_zero, add_zero] using
    (flakeE ok a).low.inv.mul (hx (f.target a) (f.aim a).2 i)

end

/-! ## Twin receipt -/

section
variable {k : Kit f}

private lemma formE (j x y o s i) :
    k.profileE j x y o s i =
      mon (ticketE f.c i) * ∑ a ∈ s, f.bell (.inr (a,true)) y *
        flake (k.widthE a) 0 (f.across (f.port j).1 x) * o a i := by
  simp only [Kit.profileE, flake_calm, ticketE]

variable (v : f.c.Valid) (ok : k.Good)

include v ok in
lemma lift_profileE (j y o s i) : Lifts fun x => k.profileE j x y o s i := by
  simp_rw [formE]
  exact .mul (.const _) (.sum fun a _ =>
    .mul (.mul (.const _) (liftFlake v (sunE ok a) _ _)) (.const _))

include ok in
lemma offE {j x} (hx : ¬Price 0 (f.across (f.port j).1 x)) (y o s i) :
    k.profileE j x y o s i = 0 := by
  rw [formE]
  simp_rw [fun a => offFlake (sunE ok a) 0 hx]
  simp

variable [IntegrationTheory] [GenericTheory] [ElemTheory]
include v ok

lemma receiveE {t a b} (band : Band f (f.port t).1 a b)
    {s : Finset f.Cell} {y n} (hs : ∀ a ∈ s, f.aim a = (t,n))
    (hy : ∑ a ∈ s, f.bell (.inr (a,true)) y = 1) (target : Targets f) (i) :
    (∫ᶻ x in a..b, k.profileE t x y (mixE k target) s i) =
    coastE f.c i * target t n i := by
  simp_rw [formE]
  simp only [integralZ_const_mul_c, integralZ_sum, integralZ_mul_const_c]

  rw [Finset.mul_sum]
  calc
    _ = ∑ x ∈ s, (f.bell (.inr (x,true)) y : KC) * ((coastE f.c i : KC) * target t n i) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [flakeFull v band (sunE ok x), coastE, KC.ofK_mul (radial _) (mon _), mixE,
        Press.target, hs x hx]
      dsimp only
      field_simp [(flakeE ok x).low.ne_zero]
    _ = _ := by rw [← Finset.sum_mul, ← KC.ofK_sum, hy, KC.ofK_one, one_mul]

end

/-! ## The control -/

def sliceD (x : State f) (w : K) (j : f.Glider) := x.2.1 j w
def sliceE (x : State f) (z : Slice) : Targets f := fun t n => x.1 t n z

def mapD (k : Kit f) (x : State f) (w : K) :=
  mixD k (sliceD x w)

def mapE (k : Kit f) (x : State f) (z : Slice) :=
  mixE k (sliceE x z)

def ink (k : Kit f) (x : State f) : Canvas f
  | .inl d => fun z => k.requestD d z.2 (mapD k x (f.c.slowAngle z.1) d)
  | .inr e => fun z => k.requestE e z.2 (mapE k x z e.1)

lemma sliceD_price {x} (hx : Admissible f x) (w) : Price 0 (sliceD x w) :=
  fun j => hx.price.snd.fst j w

lemma sliceE_price {x} (hx : Admissible f x) (z) : Price 0 (sliceE x z) :=
  fun t n => hx.price.fst t n z

private lemma slow_add (c : Chance) (p q) :
    c.slowAngle (p+q) = c.slowAngle p + c.slowAngle q := by
  simp only [Chance.slowAngle, Prod.fst_add, Prod.snd_add, mul_add]
  abel

private lemma slow_maps {c : Chance} (v : c.Valid) (p) :
    Set.MapsTo c.slowAngle (disc c.η p) (disc c.η (c.slowAngle p)) := by
  intro q h
  obtain ⟨_,t⟩ := v.time
  have g := mem_disc.mp h
  rw [mem_disc, Chance.slowAngle, Chance.slowAngle, add_sub_add_comm, ← mul_sub]
  exact g.snd.add ((t.slow_price.mul_high g.fst).mono (by xpay c.y.pos []))

section
variable {k : Kit f} (v : f.c.Valid) (win : f.Won) (ok : k.Good)
variable {x : State f} (hx : Admissible f x)
include hx

include v win in
private lemma ink_hol (τ z) : Hol (ink k x τ) (Canvas.hood f z) := by
  have hb := ((win.banners.hol τ z.2).comp
    (U := Canvas.hood f z) Hol.id.snd (fun _ h => h.2))
  rcases τ with d | e
  · have g : Hol (fun p => sliceD x (f.c.slowAngle p.1)) (Canvas.hood f z) :=
      hol_pi_iff.mpr fun j => (hx.g.hol j (f.c.slowAngle z.1)).comp
        (Hol.id.fst.snd.add ((Hol.const _).mul Hol.id.fst.fst))
        (fun _ h => slow_maps v z.1 h.1)
    exact Canvas.hol_ofK (.mul (.const _) (hb.mul (mixD_hol g d)))
  · have g := (hx.e.trace (f.target e.1) (f.aim e.1).2).hol z.1 z.2
    exact (Canvas.hol_ofK hb).mul (.sum (fun i _ => .mul (.const _) (.mul (.const _) (g.apply i))))

include win in
private lemma ink_deck (τ : f.Txn) {q y} (hq : f.c.Loop q) (hy : f.c.DeckY y) (z) :
    ink k x τ (z+(q,y)) = ink k x τ z := by
  rcases τ with d | e
  · have sd : sliceD x (f.c.slowAngle (z.1 + q)) = sliceD x (f.c.slowAngle z.1) := by
      rw [slow_add]
      funext j
      exact hx.g.deck hq.slow j _
    simp only [ink, Kit.requestD, Prod.snd_add, win.banners.deck hy, Prod.fst_add, mapD, sd]
  · have se : sliceE x (z+(q,y)) = sliceE x z :=
      funext fun t => funext fun n => (hx.e.trace t n).period hq hy z
    simp only [ink, Kit.requestE, Prod.snd_add, win.banners.deck hy, mapE, se]

variable [IntegrationTheory] [GenericTheory] [ElemTheory]

include ok win in
omit [ElemTheory] in
lemma mapD_price (w) : Price 0 (mapD k x w) :=
  mixD_price ok win (sliceD_price hx _)

include ok in
lemma mapE_price (z) : Price 0 (mapE k x z) :=
  mixE_price ok (sliceE_price hx _)

include win ok in
private lemma ink_price : Price 0 (ink k x) := by
  intro τ z
  have hb := win.banners.price τ z.2
  rcases τ with d | e
  · simp only [ink, Kit.requestD]
    rw [← add_zero (0:ℝ)]
    exact .ofK ((ok.pot d).mul (by rw [← add_zero (0:ℝ)]; exact hb.mul (mapD_price win ok hx _ d)))
  · simp only [ink, Kit.requestE]
    rw [← add_zero (0:ℝ)]
    exact hb.ofK.mul (.sum (fun i _ => by
      rw [← add_zero (0:ℝ)]
      exact (ok.ink e i).mul (mapE_price ok hx _ e.1 i)))

include v win ok in
lemma ink_ok : Canvas.OK f (ink k x) where
  shape τ := ⟨ink_price win ok hx τ, ink_hol v win hx τ, ink_deck win hx τ⟩
  aperture τ z h e := h (by
    rcases τ with d | a
    · simp [ink, Kit.requestD, e]
    · simp [ink, Kit.requestE, e])
  inner a b z h :=
    (hx.e.trace _ (f.aim a).2).inner (fun hz => h (by
      have m : mapE k x z a = 0 := mixE_zero hz
      simp [ink, Kit.requestE, m]))

end

section
variable {k : Kit f}

lemma hol_ink {x : K → State f} {s} (hx : Hol x s) :
    Hol (fun t => ink k (x t)) s := by
  refine hol_pi_iff.mpr fun τ => hol_pi_iff.mpr fun z => ?_
  rcases τ with d | e
  · exact Canvas.hol_ofK (.mul (.const _) (.mul (.const _)
      (mixD_hol (hol_pi_iff.mpr fun j => (hx.snd.fst.apply j).apply _) d)))
  · exact .mul (.const _) (.sum fun i _ => .mul (.const _) (.mul (.const _)
      ((((hx.fst.apply _).apply _).apply z).apply i)))

variable [IntegrationTheory] [GenericTheory] [ElemTheory]

lemma lift_ink (win : f.Won) (ok : k.Good) {x} (hx : Path f x) :
    Lifts fun p : K × _ × _ => ink k (x p.1) p.2.1 p.2.2 := by
  suffices Lifts (fun p : _ × K × _ => ink k (x p.2.1) p.1 p.2.2) from
    (LiftsOn.id.snd.fst.pair (LiftsOn.id.fst.pair LiftsOn.id.snd.snd)).post this
  apply Canvas.lifts_cases
  · have ha : Lifts f.c.slowAngle := LiftsOn.id.snd.add ((LiftsOn.const _).mul LiftsOn.id.fst)
    exact .ofK ((LiftsOn.id.fst.post ok.lift_pot).mul
      (((LiftsOn.id.fst.inl.pair LiftsOn.id.snd.snd.snd).post win.portable.bell).mul
        (lift_mixD ok win LiftsOn.id.fst
          ((LiftsOn.id.fst.snd.fst.pair (LiftsOn.id.snd.pair
            (LiftsOn.id.fst.snd.snd.fst.post ha))).post hx.g))))
  · have l := LiftsOn.id (A := f.Emit × K × Slice) (U := Set.univ)
    have a := l.fst.fst
    have h := a.post win.portable.aim
    exact (((l.fst.inr.pair l.snd.snd.snd).post win.portable.bell).ofK).mul
      (.sum (fun i _ => ((l.fst.post ok.lift_ink).apply i).mul
        ((a.post (lift_invE ok)).mul
          (((l.snd.fst.pair (h.fst.pair (h.snd.pair l.snd.snd))).post hx.e).apply i))))

end

lemma annFee {c : Chance} (v : c.Valid) :
    -tip c ≤ c.annFee ∧ c.annFee ≤ tip c := by
  have w := a_width v
  have e := RoadRates.exact_price w.pos.ne'
  exact ⟨le_of_not_gt fun h => e.low (w.val.high h),
    le_of_not_gt fun h => low_pos w (e.price.high h)⟩

lemma tools (v : f.c.Valid) (win : f.Won) : Canvas.Tools f where
  warm := ω_pos _
  angular := by xpay f.c.y.pos [annFee v]
  lifts := Press.lift_carrierAt win.portable.aim

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Solve
