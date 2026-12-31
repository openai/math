module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Barrier.Geometry
import OAI.Analysis.IncompressibleFlow.Vorticity.Basic

/-!
# Passive bound in the unwinding regime

Paper I: “Transport estimates in physical space.” Sharp bounds for both
covectors and vectors. We take a common barrier route (instead of stochastic
representation), using the moving-frame cancellation intrinsic to the
proof. First, an exponential fence across the tail buffer (costs a gross
Grönwall factor); then a matrix weight in the interior. On this weight,
the unwinding and depth rate combine to give nonnegative damping, and
diffusion commutators are affordable.

We write the estimates on any prefix for use in continuation. Two precisions
for tails allow charging a first solution as a source for a second.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.VortexLayer.Barrier

open Set Parabolic
open scoped Topology ContDiff FastVector RealInnerProductSpace

local notation "D " => fderiv ℝ

/-- Prefix of the time interval. -/
structure Window (p : Param) (f : Fluid) (b : ℝ) : Prop where
  lo : p.start f ≤ b
  hi : b ≤ 1

/-- Physical assumptions needed on the drift. -/
structure Drift (p : Param) (s : Schedule) (f : Fluid) (b : ℝ) (v : Field) : Prop
    extends Window p f b where
  ok : s.Good p
  jet : ∀ t ∈ Icc (p.start f) b,
    JetBoundOn 1 2 (p.G * p.R t)⁻¹ (v t - s.H t) univ (p.R t ^ (-1.25 : ℝ))

/-- Pointwise size and improved bound outside an interior strip. -/
structure Localized (p : Param) (s : Schedule) (t w A e : ℝ) (g : R3 → R3) : Prop where
  size : ∀ x, ‖g x‖ ≤ A
  tail : ∀ x, x ∉ core p s t w → ‖g x‖ ≤ e

/-- Pair of tail precisions. -/
inductive Reach (p : Param) : ℝ → ℝ → Prop
  | strong : Reach p (p.eps 25) (p.eps 20)
  | mild : Reach p (p.eps 15) (p.eps 12)

/-- Problem for the passive bound. -/
structure Rider (p : Param) (s : Schedule) (f : Fluid) (b M : ℝ) (k : Form)
    (v F u : Field) (q w e : ℝ) : Prop extends Drift p s f b v where
  low : k.threshold ≤ q
  high : q ≤ 3
  width : w ∈ Icc (0 : ℝ) 70
  reg : CxPer 2 s.L u (Icc (p.start f) b)
  eqn : Transport k (p.nu f) v F u (p.start f) b
  initial : Localized p s (p.start f) w (M / p.R (p.start f) ^ q) e (u (p.start f))
  force : ∀ t ∈ Icc (p.start f) b, Localized p s t w (M / p.R t ^ q) e (F t)

variable {p : Param} {s : Schedule} {f : Fluid} {b M : ℝ} {k : Form}
  {v F u : Field} {q w e d t : ℝ}

namespace Window
variable (hw : Window p f b)
include hw

lemma subset : Icc (p.start f) b ⊆ p.I f := Icc_subset_Icc_right hw.hi

lemma unit : Icc (p.start f) b ⊆ Icc (0 : ℝ) 1 := hw.subset.trans (p.I_subset f)

lemma start : p.start f ∈ Icc (p.start f) b := left_mem_Icc.mpr hw.lo

lemma range (ht : t ∈ Icc (p.start f) b) :
    p.Rf ≤ p.R t ∧ p.R t ≤ p.V ^ (0.68 : ℝ) := p.range (hw.unit ht)

lemma length (ht : t ∈ Icc (p.start f) b) :
    0 ≤ t - p.start f ∧ t - p.start f ≤ 1 :=
  ⟨sub_nonneg.mpr ht.1, (sub_le_self _ (p.start_nonneg _)).trans (hw.unit ht).2⟩

end Window

section Motion

namespace Drift

variable [rich : Rich p M] (h : Drift p s f b v) (t) (ht : t ∈ Icc (p.start f) b) (x : R3)
include h ht rich

omit rich in
lemma close : ‖v t x - s.H t x‖ ≤ p.R t ^ (-1.25 : ℝ) :=
  (h.jet t ht x trivial).norm_le

lemma size : ‖v t x‖ ≤ p.G :=
  (norm_le_insert' _ (s.H t x)).trans (by pay [h.close t ht x, h.range ht,
    (h.ok.H_jet t (h.unit ht) 0 x trivial).norm_le])

lemma dclose : ‖D (v t) x - D (s.H t) x‖ ≤ p.R t ^ (-0.1 : ℝ) := by
  have H := h.ok.H_jet t (h.unit ht) 1 x trivial
  have j := h.jet t ht x trivial
  rw [← sub_add_cancel (v t) (s.H t), fderiv_add (j.smooth.differentiableAt (by decide))
    (H.smooth.differentiableAt (by decide)), add_sub_cancel_right]
  pay [h.range ht, j.fderiv_le (by pay [h.range ht]) le_rfl]

lemma deriv : ‖D (v t) x‖ ≤ p.G :=
  (norm_le_insert' _ (D (s.H t) x)).trans (by pay [h.dclose t ht x, h.range ht,
    (h.ok.H_jet t (h.unit ht) 1 x trivial).fderiv_le (by pay []) le_rfl])

end Drift

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Price to switch to actual transport. -/
private lemma Drift.error [rich : Rich p M] (hv : Drift p s f b v)
    (ht : t ∈ Ico (p.start f) b) {g : ℝ → R3 → E} {x : R3} {a : E}
    {A : ℝ} (hA : 0 ≤ A)
    (hg : Size (g t) x A (p.R t)) (hr : Ref s g t x a) :
    ∃ δ, TransportAt (p.nu f) (v t x) t x g (a + δ) ∧
      ‖δ‖ ≤ A * p.R t ^ (-0.1 : ℝ) := by
  have ht' := Ico_subset_Icc_self ht
  refine ⟨D (g t) x (v t x - s.H t x) - p.nu f • coordLaplacian (g t) x, ?_, ?_⟩
  · unfold TransportAt
    unfold Ref at hr
    convert hr.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem
        ⟨(hv.unit ht').1, ht.2.trans_le hv.hi⟩) using 1
    rw [map_sub]
    abel
  · pay [hg.lap, hg.der, hv.close t ht' x, hv.range ht', hA, p.nu_range f]

lemma blanket {z : ℝ → R3 → E} {a b L : ℝ}
    (hz : CxPer 2 L z (Icc a b)) (hL : 0 < L) :
    ∃ K, ∀ t ∈ Icc a b, ∀ x, ‖z t x‖ ≤ K := by
  obtain ⟨K, h⟩ := hz.bdd (k := 2) hL isCompact_Icc
  exact ⟨K, fun t ht x =>
    (((hz.slice t ht).bc (k := 2) hL).everywhere x).norm_le.trans (h t ht)⟩

end Motion

lemma small_exp {x : ℝ} (hx : x ≤ 16) : Real.exp x ≤ 2 ^ 32 := by
  have h : Real.exp (1 / 2) ≤ 2 :=
    (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  pay [lin% hx, h]

variable [rich : Rich p M]
include rich

/-- Fence height levels: full interior discount equals input tail cost;
even with Grönwall growth that still buys the output tail. -/
private theorem Reach.fee (h : Reach p e d) :
    ∃ a, 0 ≤ a ∧ a ≤ p.G ^ 30 ∧ Real.exp (-a) = e ∧
      (p.eps 3)⁻¹ * e ≤ d := by
  cases h with
  | strong => exact ⟨p.G ^ (25 : ℝ), by pay [], by pay [], rfl, by pay []⟩
  | mild => exact ⟨p.G ^ (15 : ℝ), by pay [], by pay [], rfl, by pay []⟩

private theorem Reach.tail (h : Reach p e d) : d ≤ p.eps 1 := by
  cases h <;> pay []

namespace Rider
variable (r : Rider p s f b M k v F u q w e)
include r

omit rich in
private theorem inner : w + 1 ≤ 80 :=
  (add_le_add_left r.width.2 _).trans (by norm_num)

private theorem span (ht : t ∈ Icc (p.start f) b) :
    (p.Rf ≤ p.R t ∧ p.R t ≤ p.V ^ (0.68 : ℝ)) ∧
      p.R t ≤ p.R t ^ q ∧ p.R t ^ q ≤ p.R t ^ (3 : ℝ) := by
  have hr : 1 ≤ p.R t := by pay [r.range ht]
  have hl : 1 ≤ q := le_trans (by cases k <;> norm_num [Form.threshold]) r.low
  exact ⟨r.range ht, (Real.rpow_one _).symm.le.trans
    (Real.rpow_le_rpow_of_exponent_le hr hl),
    Real.rpow_le_rpow_of_exponent_le hr r.high⟩

/-- Exponential fence handles localized data. -/
private theorem cost {φ : ℝ → R3 → ℝ} {a : ℝ}
    (hφ : Fence p s M w a φ) (he : Real.exp (-a) = e)
    (ht : t ∈ Icc (p.start f) b) {g : R3 → R3}
    (hg : Localized p s t w (M / p.R t ^ q) e g) (x : R3) :
    Real.exp (φ t x) * ‖g x‖ ≤ e := by
  by_cases hx : x ∈ core p s t w
  · rw [hφ.inner t (r.unit ht) x hx]
    pay [he, r.span ht, hg.size x]
  · pay [lin% hφ.nonpos t (r.unit ht) x, hg.tail x hx]

/-- Tail compression: we can afford a large Grönwall factor because
the weight is exponential with plenty of margin. -/
theorem tail (h : Reach p e d) :
    ∀ t ∈ Icc (p.start f) b, ∀ x, x ∉ core p s t (w + 1) → ‖u t x‖ ≤ d := by
  obtain ⟨a, h0, ha, he, hd⟩ := h.fee
  obtain ⟨φ, hφ⟩ := fence r.ok r.width.1 (r.inner.trans_lt (by norm_num)) h0 ha
  suffices hb : ∀ t ∈ Icc (p.start f) b, ∀ x,
      Real.exp (φ t x) * ‖u t x‖ ≤
        Real.exp ((2 * p.G ^ 2 + 10) * (t - p.start f)) * e by
    intro t ht x hx
    specialize hb t ht x
    rw [hφ.outer t (r.unit ht) x hx, Real.exp_zero, one_mul] at hb
    apply hb.trans (le_trans _ hd)
    apply mul_le_mul_of_nonneg_right _ (by pay [he])
    rw [Param.eps, Real.exp_neg, inv_inv, Real.exp_le_exp]
    pay [r.length ht]
  refine exp_max (K := p.G) (fun _ _ => p.nu_range f) (sq_nonneg _) (by pay [he])
    (hφ.cx.mono (prod_mono r.unit Subset.rfl)) r.reg.toSpatialContDiffOn ?_
    (r.cost hφ he r.start r.initial) ?_
  · obtain ⟨L, hL⟩ := blanket r.reg r.ok.L_pos
    refine ⟨L, fun t ht x => ?_⟩
    pay [lin% hφ.nonpos t (r.unit ht) x, hL t ht x]
  intro t ht x hx
  have ht' := Ico_subset_Icc_self ht
  have hs := hφ.size t (r.unit ht') x
  have hr := r.range ht'
  constructor
  · intro i
    pay [hs.pd i, hr, p.nu_range f]
  obtain ⟨δ, hq, hδ⟩ := r.error ht (by pay [hr]) hs (hφ.ref t (r.unit ht') x)
  rw [zero_add] at hq
  refine ⟨_, _, _, r.size t ht' x, hq, r.eqn t ht x, ?_, ?_⟩
  · pay [hδ, hr, le_abs_self δ]
  · have hact := (k.norm_act (D (v t) x)).trans_le (r.deriv t ht' x)
    generalize k.act (D (v t) x) = A at hact ⊢
    pay [r.cost hφ he ht' (r.force t ht') x, hx, hact]

/-- Sharp bound on weighted components. -/
private theorem weighted (h : Reach p e d)
    {B} (hb : Basis p s M k q B) :
    ∀ t ∈ Icc (p.start f) b, ∀ x, ‖B t x (u t x)‖ ≤
      Real.exp ((3 + 10) * (t - p.start f)) * M ^ 2 := by
  refine frame_max (K := p.G) (fun _ _ => p.nu_range f) (by norm_num) (sq_nonneg _)
    (hb.cx.mono (prod_mono r.unit Subset.rfl)) r.reg.toSpatialContDiffOn ?_ ?_ ?_
  · obtain ⟨L, hL⟩ := blanket r.reg r.ok.L_pos
    refine ⟨p.V ^ 4 * L, fun t ht x => ?_⟩
    pay [r.span ht, (hb.size t (r.unit ht) x).val, hL t ht x]
  · intro x
    pay [r.span r.start, (hb.size _ (r.unit r.start) x).val, r.initial.size x]
  intro t ht x hx
  have ht' := Ico_subset_Icc_self ht
  have hr := r.span ht'
  have hs := hb.size t (r.unit ht') x
  -- Large weighted value, so we must be in the interior.
  have hi : x ∈ core p s t 80 := by
    apply core_mono p s t r.inner
    by_contra hw
    pay [h.tail, r.tail h t ht' x hw, hs.val, hx, hr]
  have hj := hb.invert t (r.unit ht') x hi
  constructor
  · intro i z
    pay [hj z, hs.pd i, p.nu_range f, hr]
  obtain ⟨δ, hq, hδ⟩ := r.error ht (by pay [hr]) hs (hb.ref t (r.unit ht') x hi)
  refine ⟨_, _, _, r.size t ht' x, hq, r.eqn t ht x,
    k.frame_test r.low p.gamma_pos.le _ _ _ _ _ _ ?_ ?_ ?_⟩
  · pay [hs.val, (r.force t ht').size x, hx, hr]
  · pay [hs.val, r.dclose t ht' x, hj (u t x), hr]
  · pay [hδ, hj (u t x), hr]

/-- The passive estimate. -/
theorem localized (h : Reach p e d) (ht : t ∈ Icc (p.start f) b) :
    Localized p s t (w + 1) (M ^ 4 / p.R t ^ q) d (u t) := by
  refine ⟨fun x => ?_, r.tail h t ht⟩
  by_cases hx : x ∈ core p s t (w + 1)
  · obtain ⟨B, hb⟩ := basis r.ok k q
    have hc := core_mono p s t r.inner hx
    have hh : (3 + 10) * (t - p.start f) ≤ 16 :=
      (mul_le_of_le_one_right (by norm_num) (r.length ht).2).trans (by norm_num)
    pay [hb.invert t (r.unit ht) x hc (u t x), r.weighted h hb t ht x,
      r.span ht, small_exp hh]
  · pay [r.tail h t ht x hx, h.tail, r.span ht]

end Rider

/-! ## Zero-initial passengers (for longitude) -/

omit rich in
lemma Localized.of_support {A : ℝ} {g : R3 → R3} (hg : ∀ x, ‖g x‖ ≤ A)
    (he : 0 ≤ e) (hs : Function.support g ⊆ core p s t w) :
    Localized p s t w A e g := by
  refine ⟨hg, fun x hx => ?_⟩
  have hz : g x = 0 := not_ne_iff.mp fun h => hx (hs h)
  exact (norm_le_zero_iff.mpr hz).trans he

namespace Drift
variable (hv : Drift p s f b v)
include hv

theorem covector
    (hu : CxPer 2 s.L u (Icc (p.start f) b))
    (heq : Impulses (fun _ => p.nu f) v F u (Icc (p.start f) b))
    (hi : u (p.start f) = 0)
    (hb : ∀ t ∈ Icc (p.start f) b, ∀ x, ‖F t x‖ ≤ p.R t ^ (-2.21 : ℝ))
    (hs : ∀ t ∈ Icc (p.start f) b, Function.support (F t) ⊆ core p s t 70) :
    ∀ t ∈ Icc (p.start f) b, ∀ x, ‖u t x‖ ≤ p.R t ^ (-2.2 : ℝ) := by
  have hr : Rider p s f b M .cov v F u 2.21 70 (p.eps 25) := by
    refine ⟨hv, by norm_num [Form.threshold], by norm_num,
      right_mem_Icc.mpr (by norm_num), hu, transport_cov heq, ?_, ?_⟩
    · rw [hi]
      refine ⟨fun x => ?_, fun x _ => ?_⟩ <;>
        rw [Pi.zero_apply, norm_zero] <;> pay [hv.range hv.start]
    · exact fun t ht => .of_support (fun x => by pay [hv.range ht, hb t ht x])
        (p.eps_pos _).le (hs t ht)
  intro t ht x
  pay [hv.range ht, (hr.localized .strong ht).size x]

theorem scalar {q δ : ℝ → R3 → ℝ}
    (hu : CxPer 2 s.L δ (Icc (p.start f) b))
    (heq : Passive (fun _ => p.nu f) v q δ (Icc (p.start f) b))
    (hi : δ (p.start f) = 0)
    (hb : ∀ t ∈ Icc (p.start f) b, ∀ x, ‖q t x‖ ≤ p.R t ^ (-3.21 : ℝ)) :
    ∀ t ∈ Icc (p.start f) b, ∀ x, ‖δ t x‖ ≤ p.R t ^ (-3.2 : ℝ) := by
  intro t ht x
  have hr := hv.range ht
  have hc := hu.mono (Icc_subset_Icc_right ht.2)
  have ha : (1 + 1) * (t - p.start f) ≤ 16 := by pay [hv.length ht]
  refine (transport_max (K := p.G) (M := p.R t ^ (-3.21 : ℝ)) (fun _ _ => p.nu_range f)
    zero_le_one (by pay [hr]) hc.toSpatialContDiffOn (blanket hc hv.ok.L_pos)
    ?_ ?_ t (right_mem_Icc.mpr ht.1) x).trans (by pay [hr, small_exp ha])
  · intro y
    rw [hi, Pi.zero_apply, norm_zero]
    pay [hr]
  intro a hta y hy
  have ha' : a ∈ Ico (p.start f) b := ⟨hta.1, hta.2.trans_le ht.2⟩
  have ha'' := Ico_subset_Icc_self ha'
  refine ⟨_, q a y, hv.size a ha'' y, ?_, ?_⟩
  · unfold TransportAt
    rw [fderiv_eq_sum_partialDeriv]
    exact (heq y).right ha'
  · refine (real_inner_le_norm ..).trans (le_trans ?_
      (le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => sq_nonneg _)))
    pay [p.strictAnti_R hta.2, hr, hb a ha'' y, hy]

end Drift
end VorticityPreparation.VortexLayer.Barrier

end

end OAI.MathematicalPhysics.NavierStokes
