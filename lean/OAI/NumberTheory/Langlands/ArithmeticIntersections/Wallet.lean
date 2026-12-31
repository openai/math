module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GermDepth
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimePlaces.PlacesValid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.SampleMeasure
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalLoss
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ReturnWindow

/-!
# A wallet of evaluated losses

At depth `b`, on a finite set `W` of primes with a sample, integrate
the scaled loss against the sample weight. This "wallet" is nonnegative
and monotone in depth. The factor `δ_p` in the weight cancels the
scaling of local lengths. Thus (for rational cuts) the wallet is bounded
by the arithmetic degree excess, independently of sample, depth and W.

These are basic tools for charging and paying for specialization failures
(sup/inf etc.) at different depths and over many disjoint windows.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter _root_.MeasureTheory Arith
open scoped Topology Ac

variable {R : Arith} {P : PrimePlaces R}

namespace PPoint

variable (q : PPoint P) (b : ℝ) (A B : R.Bundle) (f : Mor A.obj B.obj)

/-- Scaled pointwise loss. -/
def lossMap (X : A.Cut) (Y : B.Cut) : ℝ :=
  q.evaluation.lossMap (P.spec q.1) (depthLo q.1 b) 0 A B f X Y / deltaPrime q.1

lemma measurable_lossMap (X : A.Cut) (Y : B.Cut) :
    Measurable (fun q : PPoint P => q.lossMap b A B f X Y) := by
  refine measurable_sigma.mpr fun p => ?_
  change Measurable (fun e : (P.place p).Eval =>
    e.lossMap (P.spec p) (depthLo p b) 0 A B f X Y / deltaPrime p)
  exact (Place.Eval.continuous_lossMap (P.spec p) (depthLo p b) 0 A B f X Y).measurable.div_const _

lemma lossMap_eq (X : A.Cut) (Y : B.Cut) :
    q.lossMap b A B f X Y = max b 0 * gap ((A.map B f).push X) Y -
      q.scaledGap (((P.reduceDepth q.1 b).map f).push (P.spDepth q.1 b A X))
        (P.spDepth q.1 b B Y) := by
  rw [lossMap, Place.Eval.lossMap, depth_width, sub_div, mul_right_comm,
    mul_div_cancel_right₀ _ (deltaPrime_positive _).ne']
  rfl

lemma lossMap_le (X : A.Cut) (Y : B.Cut) :
    q.lossMap b A B f X Y ≤ max b 0 * gap ((A.map B f).push X) Y := by
  rw [lossMap, div_le_iff₀ (deltaPrime_positive _), mul_right_comm, ← depth_width]
  exact Place.Eval.lossMap_le ..

variable [EvalRank]

lemma lossMap_nonneg (h : (P.spec q.1).Good) (X : A.Cut) (Y : B.Cut) :
    0 ≤ q.lossMap b A B f X Y :=
  div_nonneg (Place.Eval.lossMap_nonneg ..) (deltaPrime_positive _).le

lemma lossMap_sub_le (h : (P.spec q.1).Good) (X X' : A.Cut) (Y Y' : B.Cut) :
    q.lossMap b A B f X Y - q.lossMap b A B f X' Y' ≤
      max b 0 * (dist X X' + dist Y Y') := by
  rw [lossMap, lossMap, ← sub_div, div_le_iff₀ (deltaPrime_positive _),
    mul_right_comm, ← depth_width]
  exact Place.Eval.lossMap_sub_le ..

lemma lossMap_mono (h : (P.spec q.1).Good) (X : A.Cut) (Y : B.Cut)
    {c : ℝ} (hle : b ≤ c) :
    q.lossMap b A B f X Y ≤ q.lossMap c A B f X Y :=
  div_le_div_of_nonneg_right
    (Place.Eval.lossMap_mono _ _ _ _ _ _ _ _ _ (depthLo_anti _ hle)) (deltaPrime_positive _).le

end PPoint

namespace Sample

variable {G : Type*} (s : Sample P G)

/-- Wallet with a map. -/
def walletMap (W : Finset Nat.Primes) (b : ℝ) (A B : R.Bundle) (f : Mor A.obj B.obj)
    (X : A.Cut) (Y : B.Cut) : ℝ :=
  ∫ q, PPoint.lossMap q b A B f X Y ∂s.weight W

variable [MeasurableSpace G]

structure Sound : Prop extends s.IsMeasurable where
  valid : P.ValidOn s.uses

namespace Sound

variable {s} (hs : s.Sound)
    (W : Finset Nat.Primes) (b : ℝ) (A B : R.Bundle) (f : Mor A.obj B.obj)
include hs

lemma ae_good : ∀ᵐ q ∂s.weight W, (P.spec q.1).Good :=
  (hs.toIsMeasurable.ae_mem_win W).mono fun q h => hs.valid.spec ⟨q.2, h.1⟩

variable [EvalRank]

variable (X : A.Cut) (Y : B.Cut)

lemma integrable_lossMap :
    Integrable (fun q => PPoint.lossMap q b A B f X Y) (s.weight W) := by
  refine (integrable_const (max b 0 * gap ((A.map B f).push X) Y)).mono'
    (PPoint.measurable_lossMap b A B f X Y).aestronglyMeasurable ?_
  filter_upwards [hs.ae_good W] with q h
  rw [Real.norm_of_nonneg (q.lossMap_nonneg b A B f h X Y)]
  exact q.lossMap_le ..

lemma walletMap_nonneg : 0 ≤ s.walletMap W b A B f X Y :=
  integral_nonneg_of_ae ((hs.ae_good W).mono fun q h => q.lossMap_nonneg b A B f h X Y)

lemma walletMap_mono {c : ℝ} (hle : b ≤ c) :
    s.walletMap W b A B f X Y ≤ s.walletMap W c A B f X Y :=
  integral_mono_ae (hs.integrable_lossMap W b A B f X Y) (hs.integrable_lossMap W c A B f X Y)
    ((hs.ae_good W).mono fun q h => q.lossMap_mono b A B f h X Y hle)

private lemma walletMap_sum :
    s.walletMap W b A B f X Y = ∑ p ∈ W,
      ∫ e in s.sel p, Place.Eval.lossMap e (P.spec p) (depthLo p b) 0 A B f X Y ∂pLaw P p := by
  rw [walletMap, s.integral_weight (hs.integrable_lossMap W b A B f X Y)]
  apply Finset.sum_congr rfl
  intro p _
  simp only [PPoint.lossMap]
  rw [integral_div, mul_div_cancel₀ _ (deltaPrime_positive _).ne']

lemma walletMap_union {V : Finset Nat.Primes} (h : Disjoint W V) :
    s.walletMap (W ∪ V) b A B f X Y =
      s.walletMap W b A B f X Y + s.walletMap V b A B f X Y := by
  simp only [hs.walletMap_sum, Finset.sum_union h]

lemma walletMap_empty : s.walletMap ∅ b A B f X Y = 0 := by
  rw [hs.walletMap_sum, Finset.sum_empty]

lemma walletMap_singletons :
    s.walletMap W b A B f X Y = ∑ p ∈ W, s.walletMap {p} b A B f X Y := by
  simp only [hs.walletMap_sum, Finset.sum_singleton]

private lemma walletMap_singleton_unused {p : Nat.Primes} (h : p ∉ s.uses) :
    s.walletMap {p} b A B f X Y = 0 := by
  have h0 : s.sel p = ∅ := Set.not_nonempty_iff_eq_empty.mp h
  rw [hs.walletMap_sum, Finset.sum_singleton, h0, setIntegral_empty]

private lemma walletMap_singleton_le {p : Nat.Primes} (h : p ∈ s.uses) :
    s.walletMap {p} b A B f X Y ≤
      (P.place p).weight * (P.spec p).excessMap (depthLo p b) 0 A B f X Y := by
  have := hs.valid.spec h
  rw [hs.walletMap_sum, Finset.sum_singleton, hs.valid.weight h, one_mul,
    ← Place.Eval.integral_lossMap]
  change (∫ e in (s.sel p : Set (P.place p).Eval),
    Place.Eval.lossMap e (P.spec p) (depthLo p b) 0 A B f X Y ∂(P.place p).law) ≤ _
  apply setIntegral_le_integral _ (.of_forall fun _ => Place.Eval.lossMap_nonneg ..)
  simp_rw [Place.Eval.lossMap_eq]
  exact (integrable_const _).sub ((P.place p).integrable_len _)

variable [Excess R] {X Y}

lemma walletMap_le (hx : A.Rational X) (hy : B.Rational Y) :
    s.walletMap W b A B f X Y ≤
      (B.d ((A.map B f).push X ⊔ Y)).toReal + (A.d (X ⊓ (A.map B f).pull Y)).toReal -
        (A.d X).toReal - (B.d Y).toReal := by
  classical
  let F := W.filter (· ∈ s.uses)
  have mem (p : F) : p.val ∈ s.uses := (Finset.mem_filter.mp p.property).2
  rw [hs.walletMap_singletons, ← Finset.sum_subset (show F ⊆ W from Finset.filter_subset ..)
    (fun p hp hp' => hs.walletMap_singleton_unused b A B f X Y
      (by exact fun hh => hp' (Finset.mem_filter.mpr ⟨hp, hh⟩))),
    ← F.sum_attach]
  have : ∀ p : F, (P.spec p).Good := fun _ => hs.valid.spec (mem _)
  have cop : Pairwise (fun p q : F => (P.place p).Coprime (P.place q)) :=
    fun _ _ hn => hs.valid.coprime (mem _) (mem _) (fun he => hn (Subtype.ext he))
  exact le_trans (Finset.sum_le_sum (fun p _ => hs.walletMap_singleton_le b A B f X Y (mem p)))
    (sum_weight_mul_excessMap_le (v := fun p : F => P.place p) cop (fun p => P.spec p)
      F.attach (fun p => depthLo p b) (fun _ => 0) f hx hy)

lemma walletMap_neutral_le (ha : A.Neutral) (hb : B.Neutral)
    (hx : A.Rational X) (hy : B.Rational Y) :
    s.walletMap W b A B f X Y ≤ -(A.d X).toReal - (B.d Y).toReal := by
  apply (hs.walletMap_le W b A B f hx hy).trans
  rw [← zero_sub]
  exact sub_le_sub (sub_le_sub (add_nonpos
    (EReal.toReal_nonpos (hb.nonpos _)) (EReal.toReal_nonpos (ha.nonpos _))) le_rfl) le_rfl

lemma tendsto_walletMap (hx : A.Rational X) (hy : B.Rational Y)
    {K : Set ℝ} (hK : BddBelow K) :
    Tendsto (fun n => s.walletMap (returnWindow n K) b A B f X Y) atTop (𝓝 0) := by
  let g (p : Nat.Primes) := s.walletMap {p} b A B f X Y
  apply Tendsto.congr (f₁ := fun n => ∑ p ∈ returnWindow n K, g p)
    (fun n => (hs.walletMap_singletons ..).symm)
  exact tendsto_sum_returnWindow hK (fun _ => hs.walletMap_nonneg ..)
    (fun W => (hs.walletMap_singletons W b A B f X Y).ge.trans (hs.walletMap_le W b A B f hx hy))

end Sound
end Sample
end OAI.NumberTheory.Langlands.ArithmeticIntersections
