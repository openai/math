module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.RibbonCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sample.Algebra
import Mathlib.Analysis.Complex.TaylorSeries

/-!
# Truncation of ribbons

To Laurent polynomials over a number field, with height on
coefficients and on the unit circle. And with error after
conjugation estimated at points of a small circle.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
open Laurent Filter Topology Sample Real

abbrev Till := IntermediateField ℚ (AlgebraicClosure ℚ)
abbrev far : BSD.Place ℚ := .infinite ratInf

/-- Scalar entry price; nonnegative cost not required. -/
structure Deposit (K : Till) (a : Bill) (p : Sample.Poly) : Prop where
  mem (n) : p.coeff n ∈ K
  fin (v : FPlace ℚ) (g : GalAbs ℚ) (n) :
    v.absClosure (g (p.coeff n)) ≤ exp (a (.finite v))
  arch (g : GalAbs ℚ) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖ev g z p‖ ≤ exp (a far)

variable {K : Till} {a b : Bill}

namespace Deposit

variable {p : Sample.Poly}

lemma mono (h : Deposit K a p) (hab : a ≤ b) : Deposit K b p :=
  ⟨h.mem, fun v g n => (h.fin v g n).trans (exp_le_exp.mpr (hab _)),
    fun g z hz => (h.arch g z hz).trans (exp_le_exp.mpr (hab _))⟩

lemma zero : Deposit K a 0 :=
  ⟨by simp, by simp [(exp_pos _).le], by simp [(exp_pos _).le]⟩

lemma int_mul (h : Deposit K a p) (i : ℤ) {c : ℝ} (hc : |(i:ℝ)| ≤ exp c) :
    Deposit K (c • spike + a) ((i:Sample.Poly) * p) := by
  have e n : ((i:Sample.Poly) * p).coeff n = i * p.coeff n := by
    rw [← zsmul_eq_mul,AddMonoidAlgebra.coeff_smul,Finsupp.smul_apply,zsmul_eq_mul]
  refine ⟨fun n => ?_,fun v g n => ?_,fun g z hz => ?_⟩
  · rw [e]; exact mul_mem (intCast_mem _ _) (h.mem _)
  · rw [e]
    exact LB.mul (v := .finite v) (g := g) (LB.intCast hc) (h.fin v g n)
  · rw [map_mul,map_intCast,norm_mul, Complex.norm_intCast,Finsupp.add_apply,
      Finsupp.smul_apply,spike_inf,smul_eq_mul,mul_one,exp_add]
    exact mul_le_mul hc (h.arch _ _ hz) (norm_nonneg _) (exp_pos _).le

end Deposit

@[expose] def Minted (K : Till) (f : ℂ → ℂ) : Prop :=
  ∀ n, coeff n f ∈ Plate.alg ∧ recoup (coeff n f) ∈ K

private lemma recoup_zero : recoup 0 = 0 := by simpa using recoup_apply 0

variable {f : ℂ → ℂ}

open Classical in
/-- Slice through exponents < m. -/
def slice (m : ℤ) (f : ℂ → ℂ) : Sample.Poly :=
  if h : MeromorphicAt f 0 then
    ⟨Finsupp.ofSupportFinite (fun n => if n < m then recoup (coeff n f) else 0) (by
      obtain ⟨l,hl⟩ := meromorphicAt_iff.mp h
      refine (Set.finite_Ico l m).subset (fun n hn => ?_)
      rw [Function.mem_support] at hn
      split at hn
      · exact ⟨le_of_not_gt (fun h => hn (by rw [hl.coeff_eq_zero h,recoup_zero])),
          by assumption⟩
      · exact False.elim (hn rfl))⟩
  else 0

lemma slice_coeff (h : MeromorphicAt f 0) (m n : ℤ) :
    (slice m f).coeff n = if n < m then recoup (coeff n f) else 0 := by
  rw [slice,_root_.dite_eq_left h]; rfl

lemma slice_zero (m) : slice m 0 = 0 := by
  ext n
  rw [slice_coeff (f := 0) (.const _ _)]; simp [recoup_zero]

section Eval
variable (g : GalAbs ℚ) (p : Sample.Poly)

private lemma ev_eq :
    (fun z => ev g z p) =ᶠ[𝓝[≠] 0]
      (fun z => ∑ i ∈ p.coeff.support, z^i * emb g (p.coeff i)) := by
  filter_upwards [eventually_mem_nhdsWithin] with z hz
  rw [ev_sum g hz]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm ..)

private lemma ev_mero : MeromorphicAt (fun z => ev g z p) 0 := by
  refine MeromorphicAt.congr ?_ (ev_eq g p).symm
  refine MeromorphicAt.congr (MeromorphicAt.sum (s := p.coeff.support) (x := (0:ℂ))
    (fun i _ => (starts_term i (emb g (p.coeff i))).meromorphicAt)) ?_
  exact Eventually.of_forall fun _ => Finset.sum_apply ..

private lemma ev_analytic {z : ℂ} (hz : z ≠ 0) :
    AnalyticAt ℂ (fun z => ev g z p) z := by
  refine AnalyticAt.congr ?_ ((eventually_ne_nhds hz).mono (fun _ h => (ev_sum g h p).symm))
  exact Finset.analyticAt_fun_sum _ (fun _ _ => analyticAt_const.mul (analyticAt_id.zpow hz))

private lemma coeff_ev (n : ℤ) :
    coeff n (fun z => ev g z p) = emb g (p.coeff n) := by
  rw [coeff_congr _ (ev_eq g p), coeff_fun_sum]
  simp_rw [coeff_term]
  rw [Finset.sum_ite_eq']
  by_cases h : p.coeff n = 0 <;> simp [h]

end Eval

lemma starts_hasSum {m : ℤ} (hs : Starts m f) {r : ℝ}
    (ha : ∀ y, y ≠ 0 → ‖y‖ < r → AnalyticAt ℂ f y)
    {z} (hz : z ≠ 0) (hr : ‖z‖ < r) :
    HasSum (fun n : ℕ => coeff (m+n) f * z^(m+n)) (f z) := by
  obtain ⟨u,hu,e⟩ := hs.global
  have h : DifferentiableOn ℂ u (Metric.ball 0 r) := by
    intro y hy
    apply DifferentiableAt.differentiableWithinAt
    by_cases hn : y = 0
    · subst y; exact hu.differentiableAt
    · have q := (analyticAt_id.zpow (n := -m) hn).mul (ha _ hn (by simpa using hy))
      exact (q.congr ((eventually_ne_nhds hn).mono fun x hx => by
        change x^(-m)*f x = u x
        rw [e _ hx, zpow_neg, inv_mul_cancel_left₀ (zpow_ne_zero m hx)])).differentiableAt
  have he : f =ᶠ[𝓝[≠] 0] fun z => z^m * u z := eventually_mem_nhdsWithin.mono e
  rw [e _ hz]
  refine ((Complex.hasSum_taylorSeries_on_ball h (by simpa)).mul_left (z^m)).congr_fun fun n => ?_
  rw [coeff_congr _ he, coeff_shift, add_sub_cancel_left, coeff_nat _ hu,
    zpow_add₀ hz,zpow_natCast,smul_eq_mul,smul_eq_mul,sub_zero]
  ring

/-- Price ignoring arch geometric loss. -/
@[expose] def billAt (a b : Bill) (N j : ℕ) : Bill :=
  b + ((N:ℝ)+2*j) • a

abbrev billLeak (e : ℕ+) (b : Bill) := b + leak (((e:ℕ):ℝ)⁻¹) • spike

variable {e : ℕ+} {F : ℕ → ℂ → ℂ}

lemma Stripe.deposit (h : Stripe e a b F) (ha : spike ≤ a) (N j : ℕ)
    (hm : MeromorphicAt (F j) 0) (hk : Minted K (F j)) :
    Deposit K (billAt a (billLeak e b) N j)
      (slice ((e:ℕ)*N) (F j)) := by
  let m : ℤ := (e:ℕ)*N
  let d := ((e:ℕ):ℝ)⁻¹
  let p := slice m (F j)
  have hd : 0 < d := by unfold d; positivity
  have hm' : (m:ℝ)*d = N := by unfold m d; push_cast; field_simp
  have he v : billAt a (billLeak e b) N j v =
      billAt a b N j v + spike v * leak d := by
    simp [billAt,billLeak,d]; ring
  have hc (n : ℤ) (hn : n ∈ p.coeff.support) : n < m := by
    rw [Finsupp.mem_support_iff,slice_coeff hm] at hn
    by_contra! hh
    exact hn (_root_.ite_eq_right (not_lt_of_ge hh))
  have hv (v g n) :
      ab v g (p.coeff n) ≤ exp (billAt a b N j v - spike v * ((m-n:ℤ)*d)) := by
    rw [slice_coeff hm]
    split
    · rename_i hn
      rw [← cash_qbar,recoup_spec (hk n).1]
      refine (h j v g n).mono ?_
      rw [billAt,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,
        div_eq_mul_inv, ← hm']
      have ht : 0 ≤ (((m-n:ℤ):ℝ))*d :=
        mul_nonneg (by exact_mod_cast sub_nonneg.mpr hn.le) hd.le
      refine le_trans ?_ (sub_le_sub_left (mul_le_mul_of_nonneg_right (ha v) ht) _)
      push_cast; unfold d; exact le_of_eq (by ring)
    · rw [map_zero]; positivity
  constructor
  · intro n
    rw [slice_coeff hm]
    split
    · exact (hk n).2
    · exact zero_mem _
  · intro v g n
    rw [he]
    simpa only [spike_fin,zero_mul,add_zero,sub_zero] using! hv (.finite v) g n
  · intro g z hz
    rw [he,spike_inf,one_mul,exp_add,ev_sum g (norm_ne_zero_iff.mp (by simp [hz]))]
    have hg := geom_sum p.coeff.support (m - ·) sub_right_injective
      (fun n hn => sub_nonneg.mpr (hc n hn).le) hd
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hg (exp_pos _).le)
    rw [Finset.mul_sum]
    apply norm_sum_le_of_le
    intro n _
    rw [norm_mul,norm_zpow,hz,one_zpow,mul_one,← exp_add]
    have h := hv far g n
    rw [spike_inf,one_mul] at h
    exact h

lemma Stripe.error (h : Stripe e a b F) (N j : ℕ)
    (hm : MeromorphicAt (F j) 0) (hk : Minted K (F j))
    (g : GalAbs ℚ) {f' : ℂ → ℂ} (hm' : MeromorphicAt f' 0)
    (hc : ∀ n, signet g (coeff n (F j)) = coeff n f')
    {L : ℝ} (ha : a far + 1 ≤ L)
    {r : ℝ} (han : ∀ y, y ≠ 0 → ‖y‖ < r → AnalyticAt ℂ f' y)
    {z : ℂ} (hz : ‖z‖ = exp (-L/(e:ℕ))) (hr : ‖z‖ < r) :
    ‖ev g z (slice ((e:ℕ)*N) (F j)) - f' z‖ ≤
      exp (billAt a (billLeak e b) N j far - L * N) := by
  let m : ℤ := (e:ℕ)*N
  let p := slice m (F j)
  let u := f' - (fun z => ev g z p)
  have he (n) :
      coeff n u = if n < m then 0 else signet g (coeff n (F j)) := by
    unfold u; rw [map_sub, coeff_ev, slice_coeff hm, ← hc]
    split
    · exact sub_eq_zero.mpr ((charter_signet g).recoup (hk n).1).symm
    · rw [map_zero, sub_zero]
  have hs : Starts m u :=
    starts_iff.mpr ⟨hm'.sub (ev_mero ..), fun n hn => (he n).trans (_root_.ite_eq_left hn)⟩
  have hn : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; positivity)
  have sum := starts_hasSum hs (fun y hy h => (han y hy h).sub (ev_analytic g p hy)) hn hr

  let d := ((e:ℕ):ℝ)⁻¹
  have hd : 0 < d := by unfold d; positivity
  let c := billAt a b N j far - L*N
  have eLeak : billAt a (billLeak e b) N j far - L*N = c + leak d := by
    simp [c,billAt,billLeak,d,far]; ring
  rw [norm_sub_rev,eLeak,exp_add,exp_leak hd]
  have hg := hasSum_geometric_of_lt_one (exp_pos (-d)).le (by simpa)
  refine sum.norm_le_of_bounded (hg.mul_left (exp c)) (fun i => ?_)
  rw [norm_mul,norm_zpow,hz,he,_root_.ite_eq_right (by omega)]
  have hl := h j far g (m+i)
  rw [Tax,cash_arch] at hl
  rw [← rpow_intCast, ← exp_mul, ← exp_nat_mul]
  refine (mul_le_mul_of_nonneg_right hl (exp_pos _).le).trans ?_
  rw [← exp_add, ← exp_add,exp_le_exp]
  have hmd : (m:ℝ)*d = N := by unfold m d; push_cast; field_simp
  simp only [c,billAt,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,← hmd,
    Int.cast_add, Int.cast_natCast,div_eq_mul_inv]
  have h₁ := mul_le_mul_of_nonneg_right ha (show 0 ≤ (i:ℝ)*d by positivity)
  unfold d at *
  linarith only [h₁]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
