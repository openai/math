module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.CoreAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.Credit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Focal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GermAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.Reach
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.Visit
import OAI.NumberTheory.Langlands.Profile.Translate
import OAI.NumberTheory.Langlands.Profile.Margin
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSurvey
import OAI.NumberTheory.Langlands.ArithmeticIntersections.TestLower

/-!
# Obtaining a rational approximation on credit (upper half of `transfer:finite`)
-/
@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter _root_.MeasureTheory TimeGroup
open scoped Topology ENNReal

namespace Sample

open Combinatorics.Langlands

variable {R : Arith} {P : PrimePlaces R} {G : Type} [TopologicalSpace G] [Group G]
  (s : Sample P G) (A : R.Bundle)

/-- Budget covers: cost and fee of a rational witness Y; cost of
pretending that Y covers the test cut X; and (optionally) cost
of a core shadow Z approximating Y. -/
def Buys (fee : A.Cut → ℝ) (r h : ℝ) (X : A.Cut) (cost : ℝ) : Prop :=
  ∃ Y Z, A.Rational Y ∧ (0 < h → s.Core A Z) ∧
    fee Y - A.valD Y + r * gap X Y + h * dist Y Z ≤ cost

variable {s A} {r h c c' : ℝ} {fee fee' : A.Cut → ℝ} {X X' : A.Cut}

lemma Buys.mono (hx : s.Buys A fee r h X c) (hle : c ≤ c') :
    s.Buys A fee r h X c' :=
  let ⟨_,_,hy,hz,h⟩ := hx
  ⟨_,_,hy,hz,h.trans hle⟩

lemma Buys.inf (hx : s.Buys A fee r h X c) (hx' : s.Buys A fee' r h X' c')
    (hf : Monotone fee) (hf' : Monotone fee')
    (hr : 0 ≤ r) (hh : 0 ≤ h) (hs : s.Action) (ha : A.Neutral) :
    s.Buys A (fee + fee') r h (X ⊓ X') (c+c') := by
  obtain ⟨Y,Z,hy,hz,h⟩ := hx
  obtain ⟨Y',Z',hy',hz',h'⟩ := hx'
  refine ⟨_,_,hy.inf hy', fun p => hs.core_inf (hz p) (hz' p), ?_⟩
  rw [Pi.add_apply]
  apply le_trans _ (add_le_add h h')
  rw [add_add_add_comm (_ + _) _ (_ + _) _, add_add_add_comm (fee Y - _) _ (fee' Y' - _) _,
    ← mul_add, ← mul_add, ← add_sub_add_comm]
  apply add_le_add
  · refine add_le_add (sub_le_sub (add_le_add (hf inf_le_left) (hf' inf_le_right)) ?_)
      (mul_le_mul_of_nonneg_left (gap_inf₂ ..) hr)
    exact (hy.valD_super hy').trans (add_le_of_nonpos_left
      (EReal.coe_nonpos.mp ((hy.sup hy').valD_eq.trans_le (ha.nonpos _))))
  · exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left (rdist_nonneg _ _)).trans
      (rdist_sup_add_rdist_inf ..)) hh

lemma eventually_buys {Z : ℝ → A.Cut} (hz : ∀ n, s.Core A (Z n)) (hc : A.Cheap Z)
    {b : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r) (hh : 0 ≤ h) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ {W Y fee}, s.Billed A W b Y fee → ∀ X,
      s.Buys A fee r h X (fee (Z n) + r * gap X (Z n) + ε) := by
  let δ := ε/(1+b+r+h)
  filter_upwards [hc δ (by unfold δ; positivity)] with n hn W T fee hfee X
  obtain ⟨Y,hy,hd⟩ := hn
  have hy' : A.Rational Y := by
    by_contra h
    rw [Arith.Bundle.d_eq_bot.mpr h] at hd
    simp at hd
  refine ⟨_,_,hy', fun _ => hz n, ?_⟩
  rw [← hy'.valD_eq, EReal.coe_le_coe_iff] at hd
  have h₁ := (hfee.sub_le Y (Z n)).trans (mul_le_mul_of_nonneg_left
    ((gap_le_rdist ..).trans ((dist_comm ..).trans_le hy)) hb)
  have h₂ : r * gap X Y ≤ r * (gap X (Z n) + δ) :=
    mul_le_mul_of_nonneg_left ((gap_triangle ..).trans
      (add_le_add le_rfl ((gap_le_rdist ..).trans hy))) hr
  have he : (1+b+r+h)*δ = ε := mul_div_cancel₀ _ (by positivity)
  rw [dist_comm]
  linarith only [hd,he,h₁,h₂,mul_le_mul_of_nonneg_left hy hh]

/-- Sell one fee. Can leave any finite list of rational model cuts
almost unaffected and stay disjoint from any finite list of prime slots,
as long as we sell the test late enough. -/
def Offer (s : Sample P G) (A : R.Bundle) (r h b : ℝ) (T : A.Cut) (X : ℝ → A.Cut)
    (c : ℝ) : Prop :=
  ∀ (V : Finset Nat.Primes) (S : Finset A.Cut), (∀ x ∈ S, A.Rational x) → ∀ δ > (0 : ℝ),
    ∀ᶠ n in atTop, ∃ W fee, Disjoint V W ∧ s.Billed A W b T fee ∧
      (∀ x ∈ S, rebate A b T fee x ≤ δ) ∧ s.Buys A fee r h (X n) c

variable [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [GermRankAPI] [Arith.EvalRank] [Arith.Excess R]

/-- A visit underwriting an offer, with accounting via a core shadow Z.
b: cost coefficient; a: lower bound on return duration;
p: short return bound.
Use the ordinary gap penalty to cover any missing duration. -/
lemma Visit.offer {m : ℝ} (hs : s.Valid m)
    {T : A.Cut} (ht : A.Visible T) {Z : ℝ → A.Cut} (hz : ∀ n, s.Core A (Z n)) (hc : A.Cheap Z)
    (hr : 0 ≤ r) (hh : 0 ≤ h) {a b p : ℝ} (hb : 0 ≤ b) (ha : a ≤ b) (hp : 0 ≤ p)
    {u : ℝ → s.Route} (hu : Visit u) (hd : ∀ᶠ n in atTop, a ≤ (u n).duration)
    (hshort : ∀ γ : ReturnGerm P, γ.Selected s → ∃ d,
      (∀ᶠ i in γ.filter, (u i.1).depth i.2 = d) ∧
      (0 < d → gap (γ.bar A d Z) (γ.bar A d fun _ => T) ≤ d*p))
    {X : ℝ → A.Cut} {ε : ℝ} (hε : 0 < ε)
    (hle : ∀ n, b*p + (b-a)*gap (Z n) T + r*gap (X n) (Z n) + ε ≤ c) :
    s.Offer A r h b T X c := by
  intro V S hS δ hδ
  obtain ⟨K,hK,hW⟩ := hu.window
  obtain ⟨d,hd'⟩ := hu.bound
  filter_upwards [hd, eventually_returnWindow_disjoint hK.bddBelow V,
    hu.fee hs A Z (fun _ => T) hp hshort (half_pos hε),
    eventually_buys hz hc hb hr hh (half_pos hε),
    (eventually_all_finset S).mpr (fun x hx => hs.sound.eventually_rebate_price hK.bddBelow
      d hb (hS x hx).visible ht hδ)] with n hd hdis hf hbuy hreb
  obtain ⟨t,ht₀,ht₁,hta,htb⟩ : ∃ t ≥ (0 : ℝ), t ≤ 1 ∧
      a ≤ t*(u n).duration ∧ t*(u n).duration ≤ b := by
    rcases le_or_gt (u n).duration b with h|h
    · exact ⟨1,zero_le_one,le_rfl,by simpa using hd, by simpa⟩
    · have hp := hb.trans_lt h
      refine ⟨b/_,div_nonneg hb hp.le,(div_le_one hp).mpr h.le,?_⟩
      rw [div_mul_cancel₀ _ hp.ne']; exact ⟨ha,le_rfl⟩
  have hbill := (u n).billed_price A hs.sound ht₀ ht₁ htb T
  rw [← hW] at hdis
  refine ⟨_,_,hdis,hbill,fun x hx => hreb x hx _ (hW n) (hd' n) t ht₀ ht₁ htb,
    (hbuy hbill (X n)).mono (le_trans ?_ (hle n))⟩
  have hh' : t * (u n).fee A (Z n) T ≤ b*p + ε/2 := by
    refine (mul_le_mul_of_nonneg_left hf ht₀).trans ?_
    rw [mul_add, ← mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_right htb hp)
      (mul_le_of_le_one_left (by positivity) ht₁)
  rw [Route.price]
  linarith only [hh', mul_le_mul_of_nonneg_right hta (gap_nonneg (Z n) T)]

end Sample

/-! ## Underwriting one request by a return survey -/

open FiniteTest
namespace KernelSource.Good

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
      [Group G] [IsTopologicalGroup G] [CompactSpace G]
      [T2Space G] [SecondCountableTopology G]
      {R : Arith} [Arith.Ambient R] {P : PrimePlaces R} {s : Sample P G} {m : ℝ}
  [CoreAPI] [GermAPI] [Arith.EvalRank] [Arith.Excess R]
  {k : KernelSource R G} (hk : k.Good s m)
  {A : R.Bundle} {v h : ℝ} {i : Request G A}
include hk

omit [Arith.EvalRank] [Arith.Excess R] [T2Space G] [SecondCountableTopology G]
  [Arith.Ambient R] [CoreAPI] in
private lemma bar_short (F g : Profile G) {γ : ReturnGerm P} (hγ : γ.Selected s) (d : ℝ)
    (hg : γ.bar (k.T v) d (fun n => k.ker v (g.right (tauBack n))) ≤
      γ.bar (k.T v) d fun _ => k.ker v F)
    (hf : (k.T v).rank - rk (k.ker v F) = k.focal F)
    (hp : 0 < k.focal F)
    {e : ℝ} (hi : dist (γ.bar A d fun _ => i.target)
      (γ.bar A d fun n => s.act A (tauBack n) i.target) ≤ d * e) :
    gap (γ.bar (A.tensor (k.T v)) d fun n => k.test s v A i.target g (tauBack n))
      (γ.bar (A.tensor (k.T v)) d fun _ => i.target.boxPlus (k.ker v F)) ≤
      d * (e*k.focal F) := by
  have h := hγ.good hk.sample.places
  unfold test
  rw [h.bar_boxPlus, h.bar_boxPlus, ← mul_assoc]
  apply (gap_mono_left (sup_le_sup le_rfl (((γ.cyl_right ..).scales _).mono hg)) _).trans
  have he := (h.sup_right A (k.T v) d (fun _ => k.ker v F)).map_gap
  rw [γ.lim_const, hf] at he
  rw [dist_comm] at hi
  exact (he _ _).trans_le (mul_le_mul_of_nonneg_right ((gap_le_rdist ..).trans hi) hp.le)

omit [Arith.EvalRank] [Arith.Excess R] [CoreAPI] [GermAPI]
  [T2Space G] [SecondCountableTopology G] in
lemma gap_test_same (hv : 0 ≤ v) (X : A.Cut) (f g : Profile G) (z : TimeGroup G) :
    gap (k.test s v A X f z) (k.test s v A X g z) ≤ A.rank * (k.mult * dist f g) := by
  rw [test, test, Sb.gap_boxPlus_right]
  refine mul_le_mul (sub_le_self _ (rk_nonneg _)) ((gap_le_rdist ..).trans ?_)
    (gap_nonneg ..) (R.rank_nonneg _)
  simpa using! hk.dist_ker_le hv (f.right z) (g.right z)

lemma sale (hv : 0 < v) (hh : 0 ≤ h) (hi : s.Core A i.target) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ F in k.focusing v 1,
      s.Offer (A.tensor (k.T v)) (k.focal F / k.mult) h i.mass
        (i.target.boxPlus (k.ker v F))
        (fun n => k.test s v A i.target i.f (tauBack n))
        (k.focal F * (i.mass * s.err m i + ε)) := by
  have hb := i.mass.prop
  have hr := hk.mult_pos
  have hA : 0 ≤ A.rank := R.rank_nonneg _
  obtain ⟨δ,hδ,hδ'⟩ : ∃ δ > (0 : ℝ), (i.mass + 2*A.rank + 1)*δ = ε :=
    ⟨ε/_,by positivity,mul_div_cancel₀ _ (by positivity)⟩
  obtain ⟨he,S,hS,hiS,T,hT,hiT,hs⟩ :=
    Sample.reach_of_err_lt (lt_add_of_pos_right (s.err m i) hδ)
  obtain ⟨g,hg,hgS,hgT,hig⟩ := i.f.exists_lsc_approx hS hiS hiT hδ
  have hm : i.mass - δ < scale (1 : TimeGroup G) * g.mass := by
    rw [scale_one, one_mul, sub_lt_iff_lt_add']
    simpa using! lt_of_le_of_lt (dist_triangle i.f g 0) (add_lt_add_left hig _)
  filter_upwards [hk.eventually_focal hv 1, hk.survey (k.aims_focusing v 1) hg hm]
    with F hf hu
  obtain ⟨hp,_,hf,_⟩ := hf
  obtain ⟨u,hu,hd,hdu⟩ := hu hv.le
  have ht := hk.core_test hv.le hi F 1
  rw [test, hi.act_one, show F.right 1 = F by simp] at ht
  refine hu.offer hk.sample ht.visible
    (fun n => hk.core_test hv.le hi g (tauBack n)) ?_ (by positivity) hh hb (sub_le_self _ hδ.le)
    (mul_nonneg he hp.le) hd ?_ (mul_pos hp hδ) ?_
  · simpa only [hk.act_test hv.le hi, one_mul] using (hk.core_test hv.le hi g 1).cheap
  · intro γ hγ
    obtain ⟨d,h₁,h₂⟩ := hdu γ hγ
    refine ⟨d,h₁, fun hpos => hk.bar_short F g hγ d (h₂ hpos).2 hf hp ?_⟩
    obtain ⟨hd,_⟩ := h₂ hpos
    rw [scale_one, one_mul, one_mul] at hd
    specialize hs 1 1 γ hγ
    simp only [scale_one, hi.act_one, one_mul, mul_one] at hs
    refine hs (hgS (subset_tsupport _ ?_)) hpos (hd.trans (mul_le_mul_of_nonneg_left
      ((hgT _).trans (by linarith only [hT])) hk.sample.pos.le))
    intro hzero
    rw [hzero,mul_zero] at hd
    exact hpos.not_ge hd
  · intro n
    rw [sub_sub_cancel]
    have hu (Z : (A.tensor (k.T v)).Cut) :
        gap Z (i.target.boxPlus (k.ker v F)) ≤ A.rank * k.focal F := by
      apply (gap_mono_left le_top _).trans
      rw [← Sb.top_boxPlus (k.ker v F), Sb.gap_boxPlus_left]
      erw [hf]
      refine mul_le_mul_of_nonneg_right ?_ hp.le
      rw [gap, Sb.rk_top]
      exact sub_le_self _ (rk_nonneg _)
    apply le_trans (add_le_add (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (hu _) hδ.le)) (mul_le_mul_of_nonneg_left ((hk.gap_test_same hv.le ..).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hig.le hr.le) hA))
        (div_nonneg hp.le hr.le))) le_rfl)
    rw [← hδ']
    apply le_of_eq
    field_simp
    ring!

end KernelSource.Good
end OAI.NumberTheory.Langlands.ArithmeticIntersections
