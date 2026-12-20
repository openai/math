module

import OAI.NumberTheory.BSD.C03.PlaceSpecCross
import OAI.NumberTheory.BSD.C08.Core.CylinderBase
public import OAI.NumberTheory.BSD.C04.LocalEval.Pull
import OAI.NumberTheory.BSD.C04.LocalEval.Extreme
import OAI.NumberTheory.HeckeWeil.G.Represent
import OAI.NumberTheory.BSD.Cat.Grid.CutFlat
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# Existence and uniqueness of evaluations

Fill both EvalGap and PullEvalGap.

Ordinary weight is a state; state space compact. We represent by
midpoint states, a closed set containing extreme points. Reuse the
full-support representation theorem in HeckeWeil. We realize the
pack in Type 1: coordinates on a small skeleton suffice.
We also prove specialized lengths are constant on the pack via a second
moment calculation.

On midpoint states, weights span a dense space of continuous functions.
Use Stone–Weierstrass; to approximate products we recursively halve.
-/

noncomputable section
open Set Function MeasureTheory OAI.NumberTheory.ShaFiniteness Stage Obj

namespace OAI.NumberTheory.BSD.LocalEval
open AC BarePlace

/-! ## Existence -/

section measure
variable {A : AC} [A.Tensor] (v : A.BarePlace)

private theorem stateLaw_ord : v.StateLaw v.ord.wt where
  toBaseLaw := v.baseLaw_ord
  bundle {X} hx B := by
    rw [ord_wt, ord_wt, A.degree_iso (X.braid B.obj), B.degree_tens, hx.vol]
    ring

section
variable {E : Type*} [TopologicalSpace E] {x : E} {S : Set E}

private theorem eq_closure (hx : x ∈ closure S) {f g : E → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ y ∈ S, f y = g y) : f x = g x :=
  closure_minimal h (isClosed_eq hf hg) hx

private theorem le_closure (hx : x ∈ closure S) {f g : E → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ y ∈ S, f y ≤ g y) : f x ≤ g x :=
  closure_minimal h (isClosed_le hf hg) hx

end

private theorem closed_states : IsClosed (states v) := by
  refine isClosed_of_closure_subset fun w hw => ?_
  exact {
    nonneg := fun {X} hx => le_closure hw continuous_const (continuous_apply X)
      (fun _ h => BaseLaw.nonneg (StateLaw.toBaseLaw h) hx)
    short := fun {X Y Z} hy _ _ ss =>
      eq_closure hw ((continuous_apply X).add (continuous_apply Z)) (continuous_apply Y)
        (fun _ h => BaseLaw.short (StateLaw.toBaseLaw h) hy ss)
    R := fun t B => eq_closure hw (continuous_apply _) continuous_const
      (fun _ h => BaseLaw.R (StateLaw.toBaseLaw h) t B)
    other := fun {X} hx => eq_closure hw (continuous_apply X) continuous_const
      (fun _ h => BaseLaw.other (StateLaw.toBaseLaw h) hx)
    bundle := fun {X} hx B => eq_closure hw (continuous_apply _)
      ((continuous_apply X).mul continuous_const)
      (fun _ h => StateLaw.bundle h hx B) }

private theorem compact_states : IsCompact (states v) := by
  have bound (X : A.C.Obj) :
      ∃ s : Set ℝ, IsCompact s ∧ ∀ w ∈ states v, w X ∈ s := by
    by_cases hx : v.IsLocal X
    · obtain ⟨t,ht,hx'⟩ := hx.exists_pos
      obtain ⟨r,hr⟩ := covered X
      exact ⟨Icc 0 (t*r), isCompact_Icc, fun w h =>
        ⟨(StateLaw.toBaseLaw h).nonneg hx, hr.wt_le hx' (StateLaw.toBaseLaw h) ht.le⟩⟩
    · exact ⟨{v.ord.wt X}, isCompact_singleton, fun _ h => (StateLaw.toBaseLaw h).other hx⟩
  choose s hs hs' using bound
  exact (isCompact_univ_pi hs).of_isClosed_subset (closed_states v)
    (fun w h X _ => hs' X w h)

private def mids : Set (A.C.Obj → ℝ) :=
  {w | v.MidLaw w}

private theorem incl : mids v ⊆ states v :=
  fun _ h => MidLaw.toStateLaw h

private theorem closed_mids : IsClosed (mids v) := by
  refine isClosed_of_closure_subset fun w hw => ?_
  refine ⟨closure_minimal (incl v) (closed_states v) hw, ?_⟩
  intro t ht X Y hx hy B f hf
  exact le_closure hw
    ((((continuous_const (y := t)).mul (continuous_apply (X ⊗ₒ Y))).sub
      ((continuous_apply X).mul (continuous_apply Y))).abs)
    (continuous_const.mul ((continuous_const.mul (continuous_apply _)).sub (continuous_apply X)))
    (fun _ h => MidLaw.midpoint h ht hx hy B f hf)

private instance : CompactSpace (mids v) :=
  isCompact_iff_compactSpace.mp
    ((compact_states v).of_isClosed_subset (closed_mids v) (incl v))

open HeckeWeil.G.Means

/-- Push forward along a continuous surjection to small space. -/
private theorem pack (Γ : HeckeWeil.AR.EvalSpace)
    {E : Type 1} [TopologicalSpace E] [T2Space E]
    (p : Γ.Ω → E) (hp : Continuous p) (hs : Surjective p)
    (wt : E → A.C.Obj → ℝ) (ext : Injective wt)
    (mid : ∀ e, v.MidLaw (wt e))
    (hc : ∀ X, Continuous (fun e => wt e X))
    (hb : ∀ X, ∫ x, wt (p x) X ∂Γ.μ = v.ord.wt X) :
    ∃ P : v.EvalPack, ∀ e, v.MidLaw (P.wt e) := by
  borelize E
  have : CompactSpace E := ⟨hs.range_eq ▸ isCompact_range hp⟩
  have : IsProbabilityMeasure (Γ.μ.map p) :=
    (Measure.isProbabilityMeasure_map_iff hp.measurable.aemeasurable).mpr inferInstance
  have : (Γ.μ.map p).InnerRegular := Measure.InnerRegular.map_of_continuous hp
  let P : v.EvalPack := {
    E := E
    μ := Γ.μ.map p
    pos := hp.isOpenPosMeasure_map hs
    wt := wt
    base e := (mid e).toBaseLaw
    ext := by
      intro a b h
      apply ext
      funext X
      by_cases hx : v.IsLocal X
      · exact h X hx
      · rw [(mid a).other hx, (mid b).other hx]
    cont := hc
    bary X := (integral_map hp.measurable.aemeasurable
      (hc X).aestronglyMeasurable).trans (hb X) }
  exact ⟨P, mid⟩

/-- Existence, projecting onto the coordinates given by a small skeleton. -/
private theorem exists_mid_pack [v.IsMonoidal] :
    ∃ P : v.EvalPack, ∀ e, v.MidLaw (P.wt e) := by
  have : CompactSpace (states v) := isCompact_iff_compactSpace.mp (compact_states v)
  obtain ⟨Γ, f, hf, hb⟩ := representation (inclusion (incl v)) (continuous_inclusion _)
    (fun y hy => ⟨⟨y.1, extreme_midLaw hy⟩, rfl⟩)
    ⟨v.ord.wt, stateLaw_ord v⟩
  obtain ⟨ι, X, h⟩ := Bounded.skeleton (C := A.C)
  choose rep hr using h
  let g (x : Γ.Ω) (i : ι) := (f x).val (X i)
  have hg : Continuous g := continuous_pi (fun i =>
    (continuous_apply (X i)).comp (continuous_subtype_val.comp hf))
  let wt (e : range g) (Y : A.C.Obj) := e.val (rep Y)
  have mid (x) : v.MidLaw (f x).val := (f x).property
  have wt_eq (x) : wt (rangeFactorization g x) = (f x).val :=
    funext (fun Y => ((mid x).toBaseLaw.iso (hr Y).some).symm)
  refine pack v Γ _ hg.rangeFactorization rangeFactorization_surjective wt ?_ ?_ ?_ ?_
  · rintro a b he
    obtain ⟨x, rfl⟩ := rangeFactorization_surjective a
    obtain ⟨y, rfl⟩ := rangeFactorization_surjective b
    rw [wt_eq, wt_eq] at he
    exact Subtype.ext (funext (fun i => congrFun he (X i)))
  · intro a
    obtain ⟨x,rfl⟩ := rangeFactorization_surjective a
    rw [wt_eq]; exact mid x
  · exact fun Y => (continuous_apply _).comp continuous_subtype_val
  · intro Y
    simp only [wt_eq]
    exact hb (fun w => w.val Y)
      ⟨(continuous_apply Y).comp continuous_subtype_val,
        fun _ _ _ _ _ _ _ _ h => (congrFun h Y).symm⟩

end measure

section variance
open HeckeWeil.AR
variable {A : AC} [A.Tensor]

/-- Vanishing second central moment; ordinary zero defect gives pointwise zero
defect by averaging the nonnegative defect, so exact tensor formula applies. -/
private theorem invariant_of_sq (v : A.BarePlace) (P : v.EvalPack)
    (mid : ∀ e, v.MidLaw (P.wt e))
    {t : ℝ} (ht : 0 < t) {X : A.C.Obj} (hx : v.Killed t X)
    (hd : v.midDefect v.ord.wt t X = 0)
    (hsq : t * v.ord.wt (X ⊗ₒ X) = (v.ord.wt X)^2)
    (e : P.E) : P.wt e X = v.ord.wt X := by
  let c := v.ord.wt X
  have h : (fun a => (P.wt a X - c)^2) =
      (fun a => (t * P.wt a (X ⊗ₒ X) + c^2) - (2*c)*P.wt a X) := by
    funext a
    rw [(mid a).wt_tens_of_zero ht hx hx (P.midDefect_zero mid ht hx hd a)]
    ring
  have hz : ∫ a, (P.wt a X - c)^2 ∂P.μ = 0 := by
    rw [h, integral_sub, integral_add, integral_const_mul, integral_const_mul,
      integral_const, probReal_univ, one_smul, P.bary, P.bary, hsq]
    · dsimp [c]
      ring
    · exact (P.integrable _).const_mul _
    · exact integrable_const _
    · exact ((P.integrable _).const_mul _).add (integrable_const _)
    · exact (P.integrable _).const_mul _
  have h' := P.zero_of_int (((P.cont X).sub continuous_const).pow 2)
    (fun _ => sq_nonneg _) hz e
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp h')

private theorem ordQ (v : A.Place) (t : ℝ) (B : A.Bundle) (U : B.Cut) :
    v.ord.wt (v.spec t B U).quot = max t 0 * (B.rank - len U) := by
  rw [v.ord.wt_quot (v.isLocal_R ..), ord_wt_R, v.ord_len_spec, mul_sub]

private theorem special (v : A.Place) (P : v.toBarePlace.EvalPack)
    (mid : ∀ e, v.MidLaw (P.wt e))
    (e : P.E) (t : ℝ) (B : A.Bundle) (U : B.Cut)
    (iso : (v.spec t (B ⊗ᵦ B) (U.cross U)).quot ≅ₒ
      (v.spec t B U).quot ⊗ₒ (v.spec t B U).quot) :
    P.wt e (v.spec t B U).sub = max t 0 * len U := by
  have h := (mid e).short (v.isLocal_R ..) (v.spec t B U).short
  rw [(mid e).R] at h
  rcases le_or_gt t 0 with ht|ht
  · rw [max_eq_right ht, zero_mul] at h ⊢
    exact (add_eq_zero_iff_of_nonneg ((mid e).nonneg ((v.isLocal_R ..).sub _))
      ((mid e).nonneg ((v.isLocal_R ..).quot _)) |>.mp h).1
  have hc : (B ⊗ᵦ B).rank - len (U.cross U) = (B.rank - len U)*(B.rank - len U) :=
    Cut.codim_cross U U
  have hs : t * v.ord.wt ((v.spec t B U).quot ⊗ₒ (v.spec t B U).quot) =
      (v.ord.wt (v.spec t B U).quot)^2 := by
    rw [← v.baseLaw_ord.iso iso, ordQ, ordQ, hc, max_eq_left ht.le]
    ring
  rw [invariant_of_sq _ P mid ht ((v.killed_R ..).quot _)
    (v.midDefect_ord_spec_quot ht.le B U) hs, ordQ] at h
  linear_combination h

end variance

private def sqIso {A : AC} [A.Tensor] (v : A.Place) (t : ℝ) (B : A.Bundle) (U : B.Cut) :
    (v.spec t (B ⊗ᵦ B) (U.cross U)).quot ≅ₒ
      (v.spec t B U).quot ⊗ₒ (v.spec t B U).quot := by
  rw [v.spec_cross]
  exact v.cylQuotIso ..

public theorem evalGap : EvalGap where
  exists_good {A} _ v _ := by
    obtain ⟨P,mid⟩ := exists_mid_pack v
    refine ⟨P, ⟨⟨fun d e t B U => ?_⟩, mid⟩⟩
    exact special ⟨v,d⟩ P mid e t B U (sqIso ..)

/-! ## Uniqueness -/

section approximation
variable {E : Type*} [TopologicalSpace E] [CompactSpace E]

private def Approx (M : Submodule ℝ C(E, ℝ)) (f d : E → ℝ) : Prop :=
  ∃ g ∈ M, ∀ e, |f e - g e| ≤ d e

variable {M : Submodule ℝ C(E, ℝ)} {f g d r : E → ℝ}

omit [CompactSpace E] in
private theorem Approx.mono (h : Approx M f d)
    (ht : ∀ e, f e = g e) (he : ∀ e, d e ≤ r e) : Approx M g r := by
  rw [← funext ht]
  obtain ⟨a, ha, h⟩ := h
  exact ⟨a, ha, fun e => (h e).trans (he e)⟩

omit [CompactSpace E] in
private theorem Approx.add (h : Approx M f d) (k : Approx M g r) :
    Approx M (fun e => f e + g e) (fun e => d e + r e) := by
  obtain ⟨a, ha, h⟩ := h
  obtain ⟨b, hb, k⟩ := k
  refine ⟨_, M.add_mem ha hb, fun e => ?_⟩
  rw [ContinuousMap.add_apply, add_sub_add_comm]
  exact (abs_add_le ..).trans (add_le_add (h e) (k e))

omit [CompactSpace E] in
private theorem Approx.scale (h : Approx M f d) {c : ℝ} (hc : 0 ≤ c) :
    Approx M (fun e => c * f e) (fun e => c * d e) := by
  obtain ⟨a, ha, h⟩ := h
  refine ⟨_, M.smul_mem c ha, fun e => ?_⟩
  rw [ContinuousMap.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left (h e) hc

omit [CompactSpace E] in
private theorem Approx.avg (h : Approx M f d) (k : Approx M g r) :
    Approx M (fun e => 2⁻¹ * (f e + g e)) (fun e => 2⁻¹ * (d e + r e)) :=
  (h.add k).scale (by norm_num)

private theorem mem_of_steps (hc : IsClosed (M : Set C(E, ℝ))) (f : C(E, ℝ))
    (h : ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, ∀ n : ℕ,
      Approx M (fun e => n * f e) (fun _ => n * δ + K)) :
    f ∈ M := by
  apply hc.closure_subset
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨K, h⟩ := h (ε/4) (by positivity)
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (4*K/ε))
  obtain ⟨hn, hk⟩ := max_lt_iff.mp hn
  obtain ⟨a, ha, he⟩ := (h n).scale (inv_nonneg.mpr hn.le)
  refine ⟨a, ha, lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  rw [ContinuousMap.dist_le (half_pos hε).le]
  intro e
  specialize he e
  dsimp only at he
  rw [inv_mul_cancel_left₀ hn.ne'] at he
  rw [Real.dist_eq]
  refine he.trans ?_
  rw [inv_mul_le_iff₀ hn]
  linarith only [(div_lt_iff₀ hε).mp hk]

/-- Stone–Weierstrass criterion for dense linear span: binary products of
generators in closed span suffice for the algebra condition. -/
private theorem stone {ι : Type*} (g : ι → C(E, ℝ))
    (he : ∀ a b, (∀ i, g i a = g i b) → a = b)
    (hu : ∃ i, g i = 1)
    (hm : ∀ N : Submodule ℝ C(E, ℝ), IsClosed (N : Set C(E, ℝ)) →
      (∀ i, g i ∈ N) → ∀ i j, g i * g j ∈ N)
    (hc : IsClosed (M : Set C(E, ℝ))) (hg : ∀ i, g i ∈ M)
    (f : C(E, ℝ)) : f ∈ M := by
  let S (x) := ∀ N : Submodule ℝ C(E, ℝ), IsClosed (N : Set C(E, ℝ)) →
    (∀ i, g i ∈ N) → x ∈ N
  have extend (N : Submodule ℝ C(E, ℝ)) (hn : IsClosed (N : Set C(E, ℝ)))
      (x y) (h : ∀ i, x * g i ∈ N) (hy : S y) : x * y ∈ N :=
    hy (N.comap (ContinuousLinearMap.mul ℝ _ x).toLinearMap)
      (hn.preimage (ContinuousLinearMap.mul ℝ _ x).continuous) h
  let B : Subalgebra ℝ C(E, ℝ) := {
    carrier := {x | S x}
    algebraMap_mem' := by
      intro c N _ hg
      obtain ⟨i,hi⟩ := hu
      rw [Algebra.algebraMap_eq_smul_one, ← hi]
      exact N.smul_mem _ (hg i)
    add_mem' := fun hx hy N hn hg => N.add_mem (hx N hn hg) (hy N hn hg)
    mul_mem' := by
      intro x y hx hy N hn hg
      refine extend N hn x y (fun i => ?_) hy
      rw [mul_comm]
      exact extend N hn _ _ (hm N hn hg i) hx }
  have hs : B.SeparatesPoints := by
    intro a b h
    obtain ⟨i,hi⟩ := not_forall.mp (mt (he a b) h)
    exact ⟨_, ⟨g i, fun _ _ h => h i, rfl⟩, hi⟩
  have hi : (B : Set C(E, ℝ)) ⊆ M := fun _ hx => hx M hc hg
  exact closure_minimal hi hc
    (ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints B hs f)

end approximation

section split
variable {A : AC} [A.Tensor] (v : A.BarePlace)

private def coord (X : A.C.Obj) : C(mids v, ℝ) :=
  ⟨fun e => e.val X, (continuous_apply X).comp continuous_subtype_val⟩

private def normed (t : ℝ) (X : A.C.Obj) : C(mids v, ℝ) :=
  t⁻¹ • coord v X

variable {v} {t : ℝ} {X : A.C.Obj}

private theorem normed_split (hx : v.IsLocal X) (t : ℝ) (e : mids v) :
    normed v (t/2) ((v.red (t/2)).obj X) e +
      normed v (t/2) (v.ideal (t/2) X).sub e = 2 * normed v t X e := by
  change (t/2)⁻¹ * e.val _ + (t/2)⁻¹ * e.val _ = 2 * (t⁻¹ * e.val X)
  rw [add_comm, ← mul_add, split hx (MidLaw.toStateLaw e.property).toBaseLaw]
  rw [inv_div]
  ring

private theorem normed_sq_le {r : ℝ}
    (ht : 0 < t) (hx : v.Killed t X) (hr : Covered r X) (e : mids v) :
    (normed v t X e)^2 ≤ r^2 := by
  have h := (MidLaw.toStateLaw e.property).toBaseLaw
  change (t⁻¹ * e.val X)^2 ≤ _
  exact pow_le_pow_left₀ (mul_nonneg (inv_pos.mpr ht).le (h.nonneg hx.isLocal))
    ((inv_mul_le_iff₀ ht).mpr (hr.wt_le hx h ht.le)) _

variable {M : Submodule ℝ C(mids v, ℝ)} (hg : ∀ X, coord v X ∈ M)
variable {Y : A.C.Obj} {r s : ℝ}

private theorem scale_mid {t a b c s d : ℝ} (ht : 0 < t)
    (h : |t*c - a*b| ≤ 3*t*s*(2*d-a)) :
    |t⁻¹ * a * (t⁻¹ * b) - t⁻¹ * c| ≤ 3*s*((t/2)⁻¹*d - t⁻¹*a) := by
  rw [abs_sub_comm]
  apply le_of_mul_le_mul_left _ (pow_pos ht 2)
  rw [← abs_of_pos (pow_pos ht 2), ← abs_mul, abs_of_pos (pow_pos ht 2)]
  have e : t^2 * (t⁻¹*c - t⁻¹*a*(t⁻¹*b)) = t*c - a*b := by field_simp
  rw [e]
  refine h.trans_eq ?_
  field_simp

include hg in
/-- First approximation to product of two normalized coordinate functions,
with defect error, directly from midpoint law. -/
private theorem approx_mid (ht : 0 < t) (hx : v.Killed t X) (hy : v.Killed t Y)
    (hs : Covered s Y) :
    Approx M (fun e => normed v t X e * normed v t Y e)
      (fun e => 3*s*(normed v (t/2) ((v.red (t/2)).obj X) e - normed v t X e)) := by
  obtain ⟨B,f,rfl,hf⟩ := hs.from_R hy
  refine ⟨normed v t (X ⊗ₒ Y), M.smul_mem _ (hg _), fun e => ?_⟩
  exact scale_mid ht (MidLaw.midpoint e.property ht hx hy B f hf)

private theorem potential {C' s δ a b x n r : ℝ} (hs : ∀ p, 3*s*p ≤ δ + C'*p^2)
    (hx : a + b = 2*x) :
    2⁻¹ * ((n*δ + C'*(r^2-a^2)) + (n*δ + C'*(r^2-b^2))) + 3*s*(a-x) ≤
      (n+1)*δ + C'*(r^2-x^2) := by
  have hb : b = 2*x-a := by linarith only [hx]
  rw [hb]
  linear_combination hs (a-x)

private theorem exists_pot (s δ : ℝ) (hd : 0 < δ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ p, 3*s*p ≤ δ + c*p^2 := by
  refine ⟨(3*s)^2/(4*δ), by positivity, fun p => ?_⟩
  rw [← sub_le_iff_le_add', div_mul_eq_mul_div]
  apply (le_div_iff₀ (by positivity : 0 < 4*δ)).mpr
  linear_combination sq_nonneg (2*δ-3*s*p)

include hg
/-- Recursive approximation. To approximate (n+1) times a product, average
approximants to n times the four child products, and add a first approximation.
The squared normalized first coordinate increases, on average, by the squared
defect; thus potential (error bound here) has room for the defect error. -/
private theorem approx_step {c δ : ℝ}
    (hc : 0 ≤ c) (hc' : ∀ p, 3*s*p ≤ δ + c*p^2)
    (n : ℕ) (ht : 0 < t)
    (hx : v.Killed t X) (hr : Covered r X)
    (hy : v.Killed t Y) (hs : Covered s Y) :
    Approx M (fun e => n * (normed v t X e * normed v t Y e))
      (fun e => n*δ + c*(r^2-(normed v t X e)^2)) := by
  induction n generalizing t X Y with
  | zero =>
    refine ⟨0, M.zero_mem, fun e => ?_⟩
    simp only [Nat.cast_zero, zero_mul, ContinuousMap.zero_apply, sub_self, abs_zero, zero_add]
    exact mul_nonneg hc (sub_nonneg.mpr (normed_sq_le ht hx hr e))
  | succ n ih =>
    have avgY (Z : A.C.Obj) (hz : v.Killed (t/2) Z) (hr : Covered r Z) :
        Approx M (fun e => n * (normed v (t/2) Z e * normed v t Y e))
          (fun e => n*δ + c*(r^2-(normed v (t/2) Z e)^2)) := by
      refine ((ih (half_pos ht) hz hr (v.killed_red _ Y) (hs.red ..)).avg
        (ih (half_pos ht) hz hr (killed_half hy ht.le) (hs.ideal ..))).mono (fun e => ?_) (fun e => ?_)
      · rw [← mul_add, ← mul_add, normed_split hy.isLocal]
        ring
      · exact le_of_eq (by ring)
    simp only [Nat.cast_succ]
    refine (((avgY _ (v.killed_red _ X) (hr.red ..)).avg
      (avgY _ (killed_half hx ht.le) (hr.ideal ..))).add
      (approx_mid hg ht hx hy hs)).mono (fun e => ?_) (fun e => ?_)
    · rw [← mul_add, ← add_mul, normed_split hx.isLocal]
      ring
    · exact potential hc' (normed_split hx.isLocal t e)

private theorem product_mem_local (hc : IsClosed (M : Set C(mids v, ℝ)))
    (hx : v.IsLocal X) (hy : v.IsLocal Y) :
    coord v X * coord v Y ∈ M := by
  obtain ⟨u,hu,hx⟩ := hx.exists_pos
  obtain ⟨z,_,hy⟩ := hy.exists_pos
  let t := max u z
  have ht : 0 < t := hu.trans_le (le_max_left ..)
  obtain ⟨r,hr⟩ := covered X
  obtain ⟨s,hs⟩ := covered Y
  have h : normed v t X * normed v t Y ∈ M := by
    refine mem_of_steps hc _ (fun δ hd => ?_)
    obtain ⟨c,hc0,hc'⟩ := exists_pot s δ hd
    exact ⟨c*r^2, fun n =>
      (approx_step hg hc0 hc' n ht (hx.mono (le_max_left ..)) hr
        (hy.mono (le_max_right ..)) hs).mono (fun _ => rfl) fun _ =>
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) hc0)⟩
  have he (Z : A.C.Obj) : t • normed v t Z = coord v Z := by
    rw [normed, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  rw [← he, ← he Y, smul_mul_assoc, mul_smul_comm]
  exact M.smul_mem _ (M.smul_mem _ h)

private theorem product_mem_other (hx : ¬ v.IsLocal X) :
    coord v X * coord v Y ∈ M := by
  have eq : coord v X * coord v Y = v.ord.wt X • coord v Y := by
    ext e
    exact congrArg (· * e.val Y) ((MidLaw.toStateLaw e.property).other hx)
  rw [eq]
  exact M.smul_mem _ (hg Y)

private theorem dense_coord (hc : IsClosed (M : Set C(mids v, ℝ)))
    (f : C(mids v, ℝ)) : f ∈ M := by
  refine stone (coord v) (fun _ _ h => Subtype.ext (funext h)) ?_ ?_ hc hg f
  · refine ⟨v.R 1 A.unit, ?_⟩
    ext e
    exact ((MidLaw.toStateLaw e.property).R ..).trans (by simp)
  · intro N hn hg X Y
    by_cases hx : v.IsLocal X
    · by_cases hy : v.IsLocal Y
      · exact product_mem_local hg hn hx hy
      · rw [mul_comm]
        exact product_mem_other hg hy
    · exact product_mem_other hg hx

end split

section factor

variable {ι : Type*} {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]

section
variable [MeasurableSpace K] [BorelSpace K]

private def avg (μ : Measure K) [IsFiniteMeasure μ] : C(K, ℝ) →L[ℝ] ℝ :=
  have integr (f : C(K, ℝ)) : Integrable f μ :=
    f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  LinearMap.mkContinuous {
    toFun := fun f => ∫ x, f x ∂μ
    map_add' := fun f g => integral_add (integr f) (integr g)
    map_smul' := fun c f => integral_smul c f
  } (μ.real univ) (fun f =>
    (norm_integral_le_of_norm_le_const
      (Filter.Eventually.of_forall f.norm_coe_le_norm)).trans_eq (mul_comm ..))

private theorem unique (g : ι → C(K, ℝ))
    (dense : ∀ M : Submodule ℝ C(K, ℝ), (∀ i, g i ∈ M) →
      IsClosed (M : Set C(K, ℝ)) → ∀ f, f ∈ M)
    (μ ν : Measure K) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [μ.Regular] [ν.Regular]
    (h : ∀ i, ∫ x, g i x ∂μ = ∫ x, g i x ∂ν) : μ = ν := by
  let d := avg μ - avg ν
  have hd (f : C(K, ℝ)) :
      f ∈ d.ker ↔ ∫ x, f x ∂μ = ∫ x, f x ∂ν := sub_eq_zero
  exact Measure.ext_of_integral_eq_on_compactlySupported fun f =>
    (hd f.toContinuousMap).mp
      (dense d.ker (fun i => (hd _).mpr (h i)) d.isClosed_ker _)

end

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]

omit [CompactSpace K] in
private theorem mem_range [MeasurableSpace K] [BorelSpace K]
    (μ : Measure X) (ν : Measure Y) [μ.IsOpenPosMeasure]
    {f : X → K} {g : Y → K} (hf : Continuous f) (hg : Continuous g)
    (h : μ.map f = ν.map g) (x : X) : f x ∈ range g := by
  by_contra hn
  have hu := (isCompact_range hg).isClosed.isOpen_compl
  have pos := (hu.preimage hf).measure_pos μ ⟨x, hn⟩
  have empty : g ⁻¹' (range g)ᶜ = ∅ := eq_empty_iff_forall_notMem.mpr
    fun y hy => hy (mem_range_self y)
  rw [← Measure.map_apply hf.measurable hu.measurableSet, h,
    Measure.map_apply hg.measurable hu.measurableSet, empty, measure_empty] at pos
  exact lt_irrefl _ pos

/-- Two full-support representations agreeing on dense-span moments factor
one through the other if the latter injective into the common space. -/
private theorem factor [CompactSpace X] [T2Space X] [T2Space Y]
    (w : ι → C(K, ℝ))
    (dense : ∀ M : Submodule ℝ C(K, ℝ), (∀ i, w i ∈ M) →
      IsClosed (M : Set C(K, ℝ)) → ∀ f, f ∈ M)
    (μ : Measure X) (ν : Measure Y)
    [IsFiniteMeasure μ] [μ.Regular] [μ.IsOpenPosMeasure]
    [IsFiniteMeasure ν] [ν.Regular] [ν.IsOpenPosMeasure]
    {f : X → K} {g : Y → K} (hf : Continuous f) (hg : Continuous g) (hi : Injective g)
    (h : ∀ i, ∫ x, w i (f x) ∂μ = ∫ y, w i (g y) ∂ν) :
    ∃ p : X → Y, Continuous p ∧ MeasurePreserving p μ ν ∧ Surjective p ∧
      ∀ x, g (p x) = f x := by
  borelize K
  have : (μ.map f).InnerRegular := Measure.InnerRegular.map_of_continuous hf
  have : (ν.map g).InnerRegular := Measure.InnerRegular.map_of_continuous hg
  have he : μ.map f = ν.map g := by
    refine unique w dense _ _ (fun i => ?_)
    rw [integral_map hf.measurable.aemeasurable (w i).continuous.aestronglyMeasurable,
      integral_map hg.measurable.aemeasurable (w i).continuous.aestronglyMeasurable,
      h i]
  choose p hp using mem_range μ ν hf hg he
  have eq : g ∘ p = f := funext hp
  have emb := hg.isClosedEmbedding hi
  have hc : Continuous p := by rw [emb.isInducing.continuous_iff, eq]; exact hf
  refine ⟨p, hc, ⟨hc.measurable, emb.measurableEmbedding.map_injective ?_⟩, ?_, hp⟩
  · rw [Measure.map_map hg.measurable hc.measurable, eq, he]
  · intro y
    obtain ⟨x,hx⟩ := mem_range ν μ hg hf he.symm y
    exact ⟨x, hi ((hp x).trans hx)⟩

end factor

public theorem pullEvalGap [EvalGap] : PullEvalGap where
  universal {A} _ v _ {E} _ _ _ _ _ μ _ _ _ wt mid cont bary := by
    let f (x : E) : mids v := ⟨wt x, mid x⟩
    let g (e : v.Eval) : mids v := ⟨e.slice.wt, e.midLaw⟩
    have hf : Continuous f := (continuous_pi cont).subtype_mk _
    have hg : Continuous g := (continuous_pi v.continuous_wt).subtype_mk _
    have hi : Injective g := fun _ _ h => Eval.ext fun X _ =>
      congrFun (congrArg Subtype.val h) X
    obtain ⟨p,hc,hp,hs,h⟩ := factor (coord v) (fun _ => dense_coord)
      μ v.prob hf hg hi (fun X => (bary X).trans (v.integral_wt X).symm)
    exact ⟨p, hc, hp, hs, fun x X => congrFun (congrArg Subtype.val (h x)) X⟩

end OAI.NumberTheory.BSD.LocalEval
