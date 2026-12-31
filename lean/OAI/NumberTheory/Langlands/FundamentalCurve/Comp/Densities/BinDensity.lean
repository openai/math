module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.ComponentPrimeDensity
public import OAI.NumberTheory.Langlands.TapePrimes
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Analysis.PSeries

/-!
# Natural and Dirichlet density from the horizon

For the split-law consequence. Use a short log bin (length τ)
to change weights from `log p / p` to `p^(-s)` with small multiplicative
distortion, uniformly for 0 ≤ s ≤ 2.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Densities
open ArithmeticIntersections Filter Topology Set

@[expose] public def bin (A : Set Nat.Primes) (x τ : ℝ) : Finset Nat.Primes :=
  ((finite_logPrime_le (x+τ)).subset
    (show {p | p ∈ A ∧ logPrime p ∈ Ioc x (x+τ)} ⊆ _ from fun _ h => h.2.2)).toFinset

@[expose] public def Rate (A : Set Nat.Primes) (d : ℝ) : Prop :=
  ∀ τ : ℝ, 0 < τ →
    Tendsto (fun x => ∑ p ∈ bin A x τ, deltaPrime p) atTop (𝓝 (d * τ))

private def part (A : Set Nat.Primes) (x : ℝ) : Finset Nat.Primes :=
  ((finite_logPrime_le x).subset (inter_subset_right (s := A))).toFinset

public theorem mem_bin (p : Nat.Primes) (A : Set Nat.Primes) (x τ) :
    p ∈ bin A x τ ↔ p ∈ A ∧ logPrime p ∈ Ioc x (x+τ) :=
  Finite.mem_toFinset _

private lemma mem_part (p : Nat.Primes) (A : Set Nat.Primes) (x) :
    p ∈ part A x ↔ p ∈ A ∧ logPrime p ≤ x :=
  Finite.mem_toFinset _

private lemma part_mono {x y : ℝ} (h : x ≤ y) (A) : part A x ⊆ part A y := by
  intro p
  rw [mem_part, mem_part]
  exact fun ⟨a,k⟩ => ⟨a,k.trans h⟩

private def wt (s : ℝ) (p : Nat.Primes) := (p.val : ℝ) ^ (-s)
private def prefixSum (A) (x s : ℝ) := ∑ p ∈ part A x, wt s p

private lemma prefix_add {τ : ℝ} (t : 0 ≤ τ) (A) (x s) :
    prefixSum A (x+τ) s =
      prefixSum A x s + ∑ p ∈ bin A x τ, wt s p := by
  have e : bin A x τ = part A (x+τ) \ part A x := by
    ext p
    simp [mem_bin,mem_part]
    tauto
  rw [e,add_comm (prefixSum A x _)]
  exact (Finset.sum_sdiff (part_mono (by linarith) A)).symm

private def scale (x s : ℝ) := Real.exp (x * (1-s)) / x
private lemma compare {x τ s : ℝ} (hx : 1 ≤ x) (hs : s ∈ Icc 0 2)
    (A) :
    scale x s * (∑ p ∈ bin A x τ, deltaPrime p) ≤ Real.exp (2*τ) * ∑ p ∈ bin A x τ, wt s p ∧
    (∑ p ∈ bin A x τ, wt s p) ≤ Real.exp (2*τ) * scale x s * ∑ p ∈ bin A x τ, deltaPrime p := by
  have pos : 0 < x := by linarith
  have atp p : wt s p = scale (logPrime p) s * deltaPrime p := by
    have p' : (0:ℝ) < p.val := by exact_mod_cast p.prop.pos
    have p'' : 0 < logPrime p := Real.log_pos (by exact_mod_cast p.prop.one_lt)
    rw [wt,Real.rpow_def_of_pos p',scale,deltaPrime,
      show logPrime p * (1-s) = logPrime p + logPrime p * -s by ring, Real.exp_add,
      show Real.exp (logPrime p) = _ from Real.exp_log p']
    change Real.exp (logPrime p * _) = _
    field_simp
  have rel {y z : ℝ} (hy : 1 ≤ y) (hz : 1 ≤ z) (d : |y-z| ≤ τ) :
      scale y s ≤ Real.exp (2*τ) * scale z s := by
    rw [scale,scale,two_mul,Real.exp_add,mul_assoc]
    have em : z ≤ Real.exp τ * y := by
      nlinarith [Real.add_one_le_exp τ,(abs_le.mp d).1, (abs_nonneg _).trans d]
    rw [← mul_assoc,← mul_div_assoc,div_le_div_iff₀ (by linarith) (by linarith)]
    have k : (y-z)*(1-s) ≤ τ :=
      (le_abs_self _).trans (by
        rw [abs_mul]
        simpa using mul_le_mul d
          (show |1-s| ≤ 1 by rw [abs_le]; constructor <;> linarith [hs.1,hs.2]) (abs_nonneg _)
          ((abs_nonneg _).trans d))
    have a : Real.exp (y*(1-s)) ≤ Real.exp τ * Real.exp (z*(1-s)) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith
    exact (mul_le_mul a em (by linarith) (by positivity)).trans_eq (by ring)
  constructor <;> simp only [Finset.mul_sum] <;> refine Finset.sum_le_sum fun p m => ?_
  all_goals
    obtain ⟨-,a,b⟩ := (mem_bin ..).mp m
    have pd : 0 ≤ deltaPrime p := div_nonneg (by linarith) (by positivity)
    rw [atp]
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (rel hx (by linarith) (by rw [abs_le]; constructor <;> linarith)) pd
  · exact mul_le_mul_of_nonneg_right (rel (by linarith) hx (by rw [abs_le]; constructor <;> linarith)) pd

variable {A B : Set Nat.Primes} {a b : ℝ}

private lemma budget (u : Rate A a) (v : Rate B b)
    {c d : ℝ} (cp : 0 ≤ c) (dp : 0 ≤ d) (h : c*a < d*b) :
    ∃ C, ∀ y, ∀ s ∈ Icc (0:ℝ) 2, c * prefixSum A y s ≤ d * prefixSum B y s + C := by
  obtain ⟨τ,t,j⟩ : ∃ τ : ℝ, 0 < τ ∧ Real.exp (2*τ)^2*c*a < d*b := by
    have k : Tendsto (fun t : ℝ => Real.exp (2*t)^2*c*a) (𝓝[>] 0) (𝓝 (c*a)) := by
      have : Continuous (fun t : ℝ => Real.exp (2*t)^2*c*a) := by fun_prop
      simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    exact ((eventually_mem_nhdsWithin).and (k.eventually (gt_mem_nhds h))).exists
  let K := Real.exp (2*τ)
  have kp : 0 < K := Real.exp_pos _
  obtain ⟨X,g⟩ := eventually_atTop.mp ((eventually_ge_atTop (1:ℝ)).and
    (Tendsto.eventually_lt
      ((u τ t).const_mul (K^2*c)) ((v τ t).const_mul d)
      (by rw [←mul_assoc, ←mul_assoc d]; exact mul_lt_mul_of_pos_right j t)))
  refine ⟨c * (part A (X+τ)).card, fun y s hs => ?_⟩
  obtain ⟨n,hn⟩ := exists_nat_gt ((y-X)/τ)
  rw [div_lt_iff₀ t] at hn
  induction n generalizing y
  all_goals
    by_cases hy : y ≤ X+τ
    · apply le_add_of_nonneg_of_le (by unfold prefixSum wt; positivity)
      apply mul_le_mul_of_nonneg_left _ cp
      exact (Finset.sum_le_card_nsmul _ _ 1 (fun p _ => Real.rpow_le_one_of_one_le_of_nonpos
        (by exact_mod_cast p.prop.one_lt.le) (by linarith [hs.1]))).trans
        (by simpa using (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_card (part_mono hy A)))
  · simp at hn; linarith
  · rename_i n ih
    generalize hx : y-τ = x
    have ey : y = x+τ := by linarith
    rw [ey, prefix_add t.le, prefix_add t.le, mul_add,mul_add,add_right_comm _ (_ * ∑ p ∈ bin B x τ, wt s p)]
    push_cast at hn
    refine add_le_add (ih x (by linarith)) ?_
    obtain ⟨hx,h⟩ := g x (by linarith)
    have z : 0 < scale x s := div_pos (Real.exp_pos _) (by linarith)
    apply le_of_mul_le_mul_left _ kp
    have i := mul_le_mul_of_nonneg_left (compare (τ := τ) hx hs A).2 (mul_nonneg kp.le cp)
    have j := mul_le_mul_of_nonneg_left (compare (τ := τ) hx hs B).1 dp
    have k := mul_le_mul_of_nonneg_left h.le z.le
    dsimp [K] at i k ⊢
    linarith only [i,j,k]

private lemma ratio {ι : Type} {l : Filter ι} {x y : ι → ℝ} {a : ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : Tendsto y l atTop)
    (upper : ∀ d : ℝ, a < d → ∃ C, ∀ᶠ i in l, x i ≤ d * y i + C)
    (lower : ∀ d : ℝ, 0 ≤ d → d < a → ∃ C, ∀ᶠ i in l, d * y i ≤ x i + C) :
    Tendsto (fun i => x i / y i) l (𝓝 a) := by
  have pos := hy.eventually (eventually_gt_atTop 0)
  apply tendsto_order.mpr
  constructor
  · intro c m
    by_cases cp : 0 ≤ c
    · obtain ⟨d,e,f⟩ := exists_between m
      obtain ⟨C,h⟩ := lower d (cp.trans e.le) f
      filter_upwards [pos,h,hy.eventually (eventually_gt_atTop (C/(d-c)))] with i yp h t
      exact (lt_div_iff₀ yp).mpr (by linarith [(div_lt_iff₀ (by linarith : 0 < d-c)).mp t])
    filter_upwards [pos] with i yp
    exact lt_of_lt_of_le (not_le.mp cp) (div_nonneg (hx _) yp.le)
  · intro c m
    obtain ⟨d,e,f⟩ := exists_between m
    obtain ⟨C,h⟩ := upper d e
    filter_upwards [pos,h,hy.eventually (eventually_gt_atTop (C/(c-d)))] with i yp h t
    exact (div_lt_iff₀ yp).mpr (by linarith [(div_lt_iff₀ (by linarith : 0 < c-d)).mp t])

private lemma sweep : Tendsto (part univ) atTop atTop := by
  refine tendsto_atTop.2 (fun S => ?_)
  change ∀ᶠ x in atTop, ∀ p ∈ S, p ∈ part univ x
  rw [eventually_all_finset]
  intro p _
  simpa only [mem_part, mem_univ,true_and] using eventually_ge_atTop (logPrime p)

/-- PrimeDirichlet series converge in the germ in question. -/
public lemma summable {s : ℝ} (hs : 1 < s) :
    Summable (fun p : Nat.Primes => (p.val : ℝ) ^ (-s)) :=
  (Real.summable_nat_rpow.mpr (neg_lt_neg hs)).subtype _

private lemma sweeps {s : ℝ} (hs : 1 < s) :
    Tendsto (fun x => prefixSum A x s) atTop (𝓝 (∑' p : A, wt s p)) := by
  classical
  rw [tsum_subtype]
  refine (((summable hs).indicator A).hasSum.comp sweep).congr (fun x => ?_)
  have e : {p ∈ part univ x | p ∈ A} = part A x := by ext; simp [mem_part,and_comm]
  rw [prefixSum,←e,Finset.sum_filter]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
private lemma rich (r : ℝ) : ∃ S : Finset Nat.Primes, r < ∑ p ∈ S, wt 1 p := by
  by_contra! z
  have : Summable (wt 1) := summable_of_sum_le (fun p => by show 0 ≤ wt 1 p; unfold wt; positivity) z
  apply not_summable_one_div_on_primes
  rw [←summable_subtype_iff_indicator]
  change Summable (fun p : Nat.Primes => _)
  refine this.congr (fun p => ?_)
  simp [wt,Real.rpow_neg (by positivity : (0:ℝ) ≤ p.val)]

private lemma mass_prefix :
    Tendsto (fun x => prefixSum univ x 0) atTop atTop := by
  refine tendsto_atTop.2 (fun r => ?_)
  obtain ⟨S,h⟩ := rich r
  filter_upwards [sweep.eventually (eventually_ge_atTop S)] with x m
  refine h.le.trans ((Finset.sum_le_sum (g := wt 0) ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg m (fun p _ _ => by unfold wt; positivity)))
  exact fun p _ => Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast p.prop.one_lt.le) (by norm_num)

private lemma mass :
    Tendsto (fun s => ∑' p : ↥(univ : Set Nat.Primes), wt s p) (𝓝[>] 1) atTop := by
  refine tendsto_atTop.2 (fun r => ?_)
  obtain ⟨S,h⟩ := rich r
  have c : Continuous (fun s => ∑ p ∈ S, wt s p) := by
    apply continuous_finsetSum
    intro p _
    exact continuous_const.rpow continuous_id'.neg
      (fun _ => Or.inl (by exact_mod_cast p.prop.pos.ne'))
  filter_upwards [(c.tendsto _).mono_left nhdsWithin_le_nhds |>.eventually (lt_mem_nhds h),
    self_mem_nhdsWithin] with s z hs
  rw [tsum_subtype,indicator_univ]
  exact z.le.trans ((summable hs).sum_le_tsum _ (fun p _ => Real.rpow_nonneg (by positivity) _))

set_option backward.isDefEq.respectTransparency.types false in
public theorem of_rate (u : Rate A a) (v : Rate univ 1) (pa : 0 ≤ a) : Densities A a := by
  have hi d (g : a < d) := budget u v (c := 1) (d := d) zero_le_one (pa.trans g.le) (by simpa)
  have lo d pd (g : d < a) := budget v u (c := d) (d := 1) pd zero_le_one (by simpa)
  constructor
  · have t : Tendsto (fun x => prefixSum A x 0 / prefixSum univ x 0) atTop (𝓝 a) := by
      refine ratio (fun x => by unfold prefixSum wt; positivity) mass_prefix ?_ ?_
      · intro d g
        obtain ⟨C,h⟩ := hi d g
        exact ⟨C,Eventually.of_forall fun x => by simpa using h x 0 (by norm_num)⟩
      · intro d pd g
        obtain ⟨C,h⟩ := lo d pd g
        exact ⟨C,Eventually.of_forall fun x => by simpa using h x 0 (by norm_num)⟩
    refine (t.comp Real.tendsto_log_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    have e D : D ∩ {p : Nat.Primes | p.val ≤ x} = ↑(part D (Real.log x)) := by
      ext p
      rw [Finset.mem_coe,mem_part,logPrime,Real.log_le_log_iff
        (by exact_mod_cast p.prop.pos) hx]
      rfl
    rw [e, show {p : Nat.Primes | p.val ≤ x} = ↑(part univ (Real.log x))
      from by simpa only [univ_inter] using e univ]
    simp [prefixSum,wt]
  · have t : Tendsto
        (fun s => (∑' p : A, wt s p) / ∑' p : ↥(univ : Set Nat.Primes), wt s p)
        (𝓝[>] 1) (𝓝 a) := by
      have e : ∀ᶠ s in 𝓝[>] (1:ℝ), 1 < s ∧ s ∈ Icc (0:ℝ) 2 :=
        Eventually.and self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
          (Icc_mem_nhds (by norm_num) (by norm_num)))
      refine ratio (fun _ => tsum_nonneg fun _ => by unfold wt; positivity) mass ?_ ?_
      · intro d g
        obtain ⟨C,h⟩ := hi d g
        exact ⟨C,e.mono fun s m => le_of_tendsto_of_tendsto' (sweeps m.1)
          (((sweeps m.1).const_mul d).add_const C) (fun x => by simpa using h x s m.2)⟩
      · intro d pd g
        obtain ⟨C,h⟩ := lo d pd g
        exact ⟨C,e.mono fun s m => le_of_tendsto_of_tendsto' ((sweeps m.1).const_mul d)
          ((sweeps m.1).add_const C) (fun x => by simpa using h x s m.2)⟩
    simp_rw [tsum_subtype univ,indicator_univ] at t
    exact t

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Densities
