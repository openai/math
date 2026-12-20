module

public import OAI.NumberTheory.BSD.C11.H.Dimension.Rank
public import OAI.NumberTheory.BSD.C11.Tape
import OAI.NumberTheory.BSD.C11.G.Moment.Penalty
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Algebra.BigOperators.Expect

noncomputable section
set_option autoImplicit false
open scoped Quaternion RealInnerProductSpace BigOperators
open MeasureTheory

namespace OAI.NumberTheory.BSD.C11
variable {ι : Type*}

namespace Signed

private def sign (e : ι → Bool) (i : ι) : ℤ := if e i then 1 else -1

private theorem sign_sq (e : ι → Bool) (i) : (sign e i : ℝ)^2 = 1 := by
  unfold sign
  split <;> norm_num

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (y : ι → E)

private def term (e : ι → Bool) (i : ι) : E := (sign e i : ℝ) • y i

private theorem norm_term (e i) : ‖term y e i‖ = ‖y i‖ := by
  unfold term sign
  split <;> simp

variable [Fintype ι]

private def S (e : ι → Bool) := ∑ i, term y e i

private def V (e : ι → Bool) : ℝ := ‖S y e‖^2

private def B (i e) := ⟪S y e, term y e i⟫

private theorem split_V (e) : V y e = ∑ i, B y i e := by
  rw [V, ← real_inner_self_eq_norm_sq]
  exact inner_sum ..

variable [DecidableEq ι]

private def twist (i : ι) (e : ι → Bool) : ι → Bool :=
  fun j => if j = i then !(e i) else e j

private theorem invariant (f : (ι → Bool) → ℝ) (i) :
    𝔼 e, f (twist i e) = 𝔼 e, f e := by
  have h : Function.Involutive (twist i) := by
    intro e
    funext j
    by_cases hj : j = i <;> simp [twist,hj]
  exact Fintype.expect_bijective _ h.bijective _ _ (fun _ => rfl)

omit [Fintype ι] in
private theorem twist_term (e i) : term y (twist i e) i = -term y e i := by
  cases he : e i <;> simp [term,sign,twist,he]

private theorem twist_S (e i) :
    S y (twist i e) = S y e - (2:ℝ) • term y e i := by
  rw [eq_sub_iff_add_eq, add_comm, ← eq_sub_iff_add_eq, S, S, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single i]
  · rw [twist_term, sub_neg_eq_add, two_smul ℝ]
  · intro j _ hj
    simp [term,sign,twist,hj]
  · simp

private theorem twist_B (e i) : B y i (twist i e) = 2 * ‖y i‖^2 - B y i e := by
  rw [B, twist_S, twist_term, inner_neg_right, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, norm_term, neg_sub]
  rfl

private theorem twist_V (e i) :
    V y e - V y (twist i e) = 4 * (B y i e - ‖y i‖^2) := by
  rw [V, V, twist_S, norm_sub_sq_real, real_inner_smul_right, norm_smul,
    norm_term, Real.norm_of_nonneg (by norm_num), B]
  ring

private theorem mean_B (i) : 𝔼 e, B y i e = ‖y i‖^2 := by
  have h := invariant (B y i) i
  simp_rw [twist_B] at h
  rw [Finset.expect_sub_distrib, Fintype.expect_const] at h
  linear_combination -h/2

private theorem mean_V : 𝔼 e, V y e = ∑ i, ‖y i‖^2 := by
  simp only [split_V, Finset.expect_sum_comm, mean_B]

private theorem second_B (i) :
    𝔼 e, (B y i e)^2 = ∑ j, ⟪y i,y j⟫^2 := by
  have h (e) : (B y i e)^2 = V (fun j => ⟪y i,y j⟫) e := by
    rw [B, real_inner_comm, term, real_inner_smul_left, mul_pow, sign_sq, one_mul,
      V, Real.norm_eq_abs, sq_abs]
    simp [S,term,inner_sum,real_inner_smul_right]
  simp only [h,mean_V,Real.norm_eq_abs,sq_abs]

private theorem mean_BV (i) :
    𝔼 e, B y i e * V y e =
      ‖y i‖^2 * (∑ j, ‖y j‖^2) + 2 * ((∑ j, ⟪y i,y j⟫^2) - (‖y i‖^2)^2) := by
  have h (e) :
      (2 * ‖y i‖^2 - B y i (twist i e)) * V y (twist i e) =
        B y i e * V y e - 4 * ((B y i e)^2 - ‖y i‖^2 * B y i e) := by
    rw [twist_B, sub_sub_cancel]
    linear_combination -B y i e * twist_V y e i
  have k := invariant (fun e => (2 * ‖y i‖^2 - B y i e) * V y e) i

  simp only [h, sub_mul, Finset.expect_sub_distrib, ← Finset.mul_expect, mean_B, mean_V,
    second_B] at k
  linear_combination k/2

private theorem second_V : 𝔼 e, (V y e)^2 =
    (∑ i, ‖y i‖^2)^2 + 2 * ((∑ i, ∑ j, ⟪y i,y j⟫^2) - ∑ i, (‖y i‖^2)^2) := by
  have h (e) : (V y e)^2 = ∑ i, B y i e * V y e := by
    rw [← Finset.sum_mul, ← split_V, sq]
  simp only [h, Finset.expect_sum_comm, mean_BV]
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, Finset.sum_sub_distrib, ← sq]

omit [DecidableEq ι] in
private theorem trace [FiniteDimensional ℝ E] :
    (∑ i, ‖y i‖^2)^2 ≤ Module.finrank ℝ E * ∑ i, ∑ j, ⟪y i,y j⟫^2 := by
  let e := stdOrthonormalBasis ℝ E
  let b k := ∑ i, ⟪y i,e k⟫ • y i
  have ht : ∑ k, ⟪e k,b k⟫ = ∑ i, ‖y i‖^2 := by
    simp only [b, inner_sum, real_inner_smul_right]
    rw [Finset.sum_comm]
    simp only [e.sum_inner_mul_inner, real_inner_self_eq_norm_sq]
  have hb : ∑ k, ⟪b k,b k⟫ = ∑ i, ∑ j, ⟪y i,y j⟫^2 := by
    simp only [b]
    simp_rw [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul, sq]
    congr 1
    exact (Finset.sum_congr rfl fun k _ =>
      congrArg (_ * ·) (real_inner_comm _ _)).trans (e.sum_inner_mul_inner ..)
  rw [← ht, ← hb]
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => 1) (fun k => ⟪e k,b k⟫)
  simp at h
  refine h.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (Nat.cast_nonneg _))
  simpa only [← sq,real_inner_self_eq_norm_sq,e.norm_eq_one,one_pow,one_mul]
    using real_inner_mul_inner_self_le (e k) (b k)

private theorem second_lower [FiniteDimensional ℝ E] {d : ℝ} (hd : 0 < d)
    (hr : Module.finrank ℝ (Submodule.span ℝ (Set.range y)) ≤ d) :
    (1 + 2/d) * (∑ i, ‖y i‖^2)^2 - 2 * (∑ i, (‖y i‖^2)^2)
      ≤ 𝔼 e, (V y e)^2 := by
  let z i : Submodule.span ℝ (Set.range y) := ⟨y i, Submodule.subset_span ⟨i,rfl⟩⟩
  have ht : (∑ i, ‖y i‖^2)^2 ≤ d * ∑ i, ∑ j, ⟪y i,y j⟫^2 :=
    (trace z).trans (mul_le_mul_of_nonneg_right hr
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
  rw [second_V, add_mul, div_mul_eq_mul_div, mul_div_assoc]
  linear_combination 2 * (div_le_iff₀' hd).mpr ht

end Signed

@[expose] public section

namespace Gram

variable [DecidableEq ι]

def diag (q : Gram ι) (i : ι) : ℝ := q (Pi.single i 1)

variable [Fintype ι]

theorem continuous_diag (i : ι) : Continuous (fun q : Gram ι => q.diag i) :=
  Continuous.quad_app (E := ι → ℍ) (F := ℝ) continuous_id continuous_const

def summary (q : Gram ι) : ℝ × ℝ := (∑ i, q.diag i, ∑ i, (q.diag i)^2)

theorem continuous_summary : Continuous (summary (ι := ι)) :=
  (continuous_finsetSum _ (fun i _ => continuous_diag i)).prodMk
    (continuous_finsetSum _ (fun i _ => (continuous_diag i).pow _))

variable {κ : Type*} [DecidableEq κ] [Fintype κ]

theorem split_summary (q : Gram (ι ⊕ κ)) :
    q.summary = q.left.summary + q.right.summary := by
  rw [← minor_inl, ← minor_inr]
  simp only [summary, diag, minor_apply, push_single, Fintype.sum_sum_type]
  rfl

end Gram

namespace Tape
open G

/-- Additive summary statistics: tag, trace and diagonal square-sum. -/
abbrev Stats := Tag × ℝ × ℝ

def K (β k : ℝ) (s : Stats) : ℝ :=
  2 * s.2.2 + s.2.1 * Plane.pair β s.1.g s.1.T -
    s.1.T.det * Plane.penalty β s.1.g - k * s.2.1^2

def weight (a : ℕ) : ℝ := 1 + 2/(4*(a:ℝ)-1)

theorem continuous_K (β k) : Continuous (K β k) := by
  unfold K Plane.pair Plane.penalty Tag.g Tag.T
  fun_prop

variable [Fintype ι] [DecidableEq ι]

def stats (x : Tape ι) : Stats := (x.tag, x.gram.summary)

theorem continuous_stats : Continuous (stats (ι := ι)) :=
  continuous_tag.prodMk (Gram.continuous_summary.comp continuous_gram)

def potential (a : ℕ) (x : Tape ι) : ℝ := K (a:ℝ)⁻¹ (weight a) x.stats

end Tape
end

namespace Tape
open G Signed

variable [Fintype ι] [DecidableEq ι] {x : Tape ι} {n a : ℕ} {y : ι → Multi n}

private abbrev trace (x : Tape ι) : ℝ := x.stats.2.1

private theorem diag (h : x.gram.Model y) (i) : x.gram.diag i = ‖y i‖^2 := by
  rw [Gram.diag, h, Multi.mix_single, Multi.rsmul_one]

omit [DecidableEq ι] in
private theorem sign_eq (hv : IsScore x.1) (h : x.gram.Model y) (e) :
    signed (sign e) x = V y e := by
  simpa only [signed, V, S, term, Complex.ofReal_intCast, Pi.one_apply, Multi.rsmul_one]
    using hv.score h 1 (fun i => sign e i)

private theorem mean_signed (hv : IsScore x.1) :
    𝔼 e, signed (sign e) x = trace x := by
  obtain ⟨n,y,h,-⟩ := hv.model
  change x.gram.Model y at h
  change _ = ∑ i, x.gram.diag i
  simp only [diag h, sign_eq hv h, mean_V]

private theorem diag_le (hv : IsScore x.1) (i) : ‖x.gram.diag i‖ ≤ ‖trace x‖ := by
  have hn (j) : 0 ≤ x.gram.diag j := hv.nonneg (Pi.single j 1) 1
  rw [Real.norm_of_nonneg (hn i)]
  exact (Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i)).trans (le_abs_self _)

private theorem second_signed (ha : 0 < a) (hv : IsScore x.1)
    (hr : ∀ e : Fin (4*a) ↪ ι, ¬(x.gram.minor e).Definite) :
    weight a * (trace x)^2 - 2 * x.stats.2.2 ≤ 𝔼 e, (signed (sign e) x)^2 := by
  obtain ⟨n,y,h,-⟩ := hv.model
  change x.gram.Model y at h
  have hdim : Module.finrank ℝ (Submodule.span ℝ (Set.range y)) < 4*a := by
    by_contra! hd
    rw [← Fintype.card_fin (4*a)] at hd
    obtain ⟨e,he⟩ := h.exists_definite_minor hd
    exact hr e he
  simp only [weight, trace, stats, Gram.summary, diag h, sign_eq hv h]
  apply second_lower
  · rw [sub_pos]
    exact_mod_cast (show 1 < 4*a by omega)
  · rw [le_sub_iff_add_le]
    exact_mod_cast Nat.succ_le_iff.mpr hdim

private theorem slack_le (ha : 0 < a) (hv : IsScore x.1)
    (hr : ∀ e : Fin (4*a) ↪ ι, ¬(x.gram.minor e).Definite) :
    𝔼 e, slack (a:ℝ)⁻¹ x.tag (signed (sign e) x) ≤ potential a x := by
  unfold slack potential K
  rw [Finset.expect_sub_distrib, Finset.expect_sub_distrib, Fintype.expect_const,
    ← Finset.expect_mul, mean_signed hv]
  rw [show x.stats.1 = x.tag from rfl]
  linear_combination second_signed ha hv hr

private theorem memLp_expect {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype α] {f : α → Ω → ℝ} {p} (h : ∀ i, MemLp (f i) p μ) :
    MemLp (fun x => 𝔼 i, f i x) p μ := by
  simp only [Fintype.expect_eq_sum_div_card, div_eq_mul_inv]
  exact (memLp_finsetSum _ (fun i _ => h i)).mul_const _

private theorem integral_expect {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype α] {f : α → Ω → ℝ} (h : ∀ i, Integrable (f i) μ) :
    ∫ x, (𝔼 i, f i x) ∂μ = 𝔼 i, ∫ x, f i x ∂μ := by
  simp only [Fintype.expect_eq_sum_div_card]
  rw [integral_div, integral_finsetSum _ (fun i _ => h i)]

namespace Quality
variable {μ : Measure (Tape ι)} (h : Quality a μ)
include h

omit [DecidableEq ι] in
private theorem sign_moment (e : ι → Bool) :
    LawMoment (a:ℝ)⁻¹ (a * Fintype.card ι) μ tag (signed (sign e)) :=
  h.moment _ (fun i => by unfold sign; split <;> simp)

private theorem trace_ae : (fun x => 𝔼 e, signed (sign e) x) =ᵐ[μ] trace :=
  h.score.mono fun _ hx => mean_signed hx

public theorem memLp_trace : MemLp (fun x => x.stats.2.1) 2 μ :=
  (memLp_expect (fun e => (h.sign_moment e).memLp)).ae_eq h.trace_ae

public theorem mean_trace [IsFiniteMeasure μ] :
    ∫ x, x.stats.2.1 ∂μ = (a:ℝ) * Fintype.card ι := by
  change ∫ x, trace x ∂μ = _
  rw [← integral_congr_ae h.trace_ae,
    integral_expect (fun e => (h.sign_moment e).memLp.integrable (by norm_num))]
  simp only [(h.sign_moment _).mean, Fintype.expect_const]

public theorem integrable_potential : Integrable (potential a) μ := by
  have hd (i : ι) : MemLp (fun x => x.gram.diag i) 2 μ :=
    h.memLp_trace.mono
      (((Gram.continuous_diag i).comp continuous_gram).aestronglyMeasurable)
      (h.score.mono fun _ hx => diag_le hx i)
  have hs : Integrable (fun x => x.stats.2.2) μ :=
    integrable_finsetSum _ (fun i _ => (hd i).integrable_sq)
  exact (((hs.const_mul _).add (h.memLp_trace.integrable_mul (memLp_pair h.tagLaw _))).sub
    (integrable_det_penalty h.tagLaw _)).sub (h.memLp_trace.integrable_sq.const_mul _)

public theorem potential_nonneg (ha : 0 < a)
    (hr : ∀ᵐ x ∂μ, ∀ e : Fin (4*a) ↪ ι, ¬(x.gram.minor e).Definite) :
    0 ≤ ∫ x, potential a x ∂μ := by
  let f (e : ι → Bool) (x : Tape ι) := slack (a:ℝ)⁻¹ x.tag (signed (sign e) x)
  have hi (e) : Integrable (f e) μ :=
    integrable_slack h.tagLaw (h.sign_moment e).memLp _
  have he : Integrable (fun x => 𝔼 e, f e x) μ :=
    memLp_one_iff_integrable.mp (memLp_expect fun e => memLp_one_iff_integrable.mpr (hi e))
  refine le_trans ?_ (integral_mono_ae he h.integrable_potential ?_)
  · rw [integral_expect hi]
    exact Finset.expect_nonneg (fun e _ => (h.sign_moment e).second)
  · filter_upwards [h.score, hr] with x hx hxr
    exact slack_le ha hx hxr

end Quality
end Tape
end OAI.NumberTheory.BSD.C11
