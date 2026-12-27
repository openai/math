module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Setup
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Elementary tools for Euler products and sparse sums
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment

open Filter
open scoped Topology Real Complex

open scoped Classical

/-! ## Euler products with and without primes masked out -/

def pp (p : Nat.Primes) : ℕ+ := ⟨p,p.prop.pos⟩

lemma pp_inj : Function.Injective pp :=
  fun _ _ h => Subtype.ext (congrArg PNat.val h)

lemma pp_cp (p : Nat.Primes) (n : ℕ+) :
    (pp p).Coprime n ↔ ¬p.val ∣ n.val := by
  rw [← PNat.coprime_coe]
  exact p.prop.coprime_iff_not_dvd

lemma pp_pow_inj (p : Nat.Primes) :
    Function.Injective (fun k : ℕ => pp p ^ k) := by
  intro i j h
  exact pow_right_strictMono₀ p.prop.one_lt |>.injective (congrArg PNat.val h)

lemma primeSeries {f : ℕ+ → ℂ}
    (h₁ : f 1 = 1)
    (hm : ∀ {m n : ℕ+}, m.Coprime n → f (m*n) = f m * f n)
    {z} (hs : HasSum f z) :
    HasProd (fun p => ∑' k : ℕ, f (pp p ^ k)) z := by
  let g n := if h : 0 < n then f ⟨n,h⟩ else 0
  have sq (n : ℕ+) : g n = f n := _root_.dite_eq_left n.2
  have gz : g 0 = 0 := _root_.dite_eq_right (by simp)
  have hg : HasSum g z :=
    listVia hs PNat.val Subtype.val_injective
      (by
        rintro (_|n) hn
        · exact (hn gz).elim
        · exact ⟨⟨_, Nat.succ_pos _⟩,rfl⟩)
      (by intro n; rw [sq])
  rw [← hg.tsum_eq]
  refine (EulerProduct.eulerProduct_hasProd ((sq 1).trans h₁) ?_ hg.summable.norm gz).congr_fun ?_
  · intro m n h
    rcases m.eq_zero_or_pos with rfl|hm'
    · rw [gz, zero_mul, zero_mul, gz]
    rcases n.eq_zero_or_pos with rfl|hn'
    · rw [gz, mul_zero, mul_zero, gz]
    let M : ℕ+ := ⟨_,hm'⟩
    let N : ℕ+ := ⟨_,hn'⟩
    change g (M*N : ℕ+) = g M * g N
    rw [sq, sq, sq]
    exact hm (PNat.coprime_coe.mp h)
  · exact fun p => tsum_congr fun k => (sq (pp p ^ k)).symm

def mask (a : ℕ+) (f : ℕ+ → ℂ) (n : ℕ+) : ℂ :=
  if n.Coprime a then f n else 0

lemma mask_le (a : ℕ+) (f : ℕ+ → ℂ) (n : ℕ+) : ‖mask a f n‖ ≤ ‖f n‖ := by
  unfold mask
  split <;> simp

lemma mask_sum (a : ℕ+) {f : ℕ+ → ℂ} (hs : Summable f) : Summable (mask a f) :=
  hs.norm.of_norm_bounded (mask_le a f)

lemma maskSeries {f : ℕ+ → ℂ} (a : ℕ+) (hs : Summable f)
    (h₁ : f 1 = 1)
    (hm : ∀ {m n : ℕ+}, m.Coprime n → f (m*n) = f m * f n) :
    HasProd (fun p => if (pp p).Coprime a then ∑' k : ℕ, f (pp p ^ k) else 1)
      (∑' n, mask a f n) := by
  refine (primeSeries ?_ ?_ (mask_sum a hs).hasSum).congr_fun ?_
  · simp [mask,h₁]
  · intro m n h
    by_cases h' : m.Coprime a <;> simp [mask, cp_mul₁, hm h,h',mul_ite]
  · intro p
    split
    · rename_i h
      exact tsum_congr (fun k => (_root_.ite_eq_left (cp_pow h k)).symm)
    · rename_i h
      rw [tsum_eq_single 0]
      · simp [mask,h₁]
      · rintro (_|k) hk
        · contradiction
        · simp [mask, pow_succ, cp_mul₁, h]

variable {α : Type*} {c : α → ℝ}

lemma mask_hard {f : ℕ+ → ℂ} {a : ℕ+} {z : ℂ} :
    HasSum (mask a f) z ↔ HasSum (fun n : Hard a => f n.1) z := by
  constructor
  · intro h
    refine listFrom h _ Subtype.val_injective ?_ (fun n => (_root_.ite_eq_left n.2).symm)
    intro n hn
    exact ⟨⟨n,by_contra fun h => hn (_root_.ite_eq_right h)⟩,rfl⟩
  · intro h
    refine listVia h _ Subtype.val_injective ?_ (fun n => _root_.ite_eq_left n.2)
    intro n hn
    exact ⟨⟨n,by_contra fun h => hn (_root_.ite_eq_right h)⟩,rfl⟩

/-- Normally convergent product of holomorphic functions. -/
lemma Pays.normal {f : α → ℂ → ℂ} {U : Set ℂ} (hc : Pays c) (ho : IsOpen U)
    (hb : ∀ i z, z ∈ U → Tab (f i z - 1) (c i))
    (hd : ∀ i z, z ∈ U → DifferentiableAt ℂ (f i) z) :
    let F z := ∏' i, f i z
    ∀ z ∈ U, HasProd (fun i => f i z) (F z) ∧ DifferentiableAt ℂ F z ∧ Tab (F z) (fee c) := by
  intro F z hz
  have hl : HasProdLocallyUniformlyOn f F U := by
    simpa [F] using hc.exp.hasProdLocallyUniformlyOn_one_add
      (f := fun i z => f i z - 1) ho (Eventually.of_forall hb)
      (fun i z h => ((hd i z h).continuousAt.sub continuousAt_const).continuousWithinAt)
  refine ⟨hl.hasProd hz, ?_, ?_⟩
  · exact (TendstoLocallyUniformlyOn.differentiableOn hl (Eventually.of_forall fun _ =>
      DifferentiableOn.fun_finsetProd fun i _ z hz =>
        (hd i z hz).differentiableWithinAt) ho).differentiableAt (ho.mem_nhds hz)
  · refine le_of_tendsto (Tendsto.norm (hl.hasProd hz)) (Eventually.of_forall fun l => ?_)
    refine le_trans ?_ (Real.exp_le_exp.mpr (hc.exp.sum_le_tsum l fun _ _ => Real.exp_nonneg _))
    rw [norm_prod,Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => ?_)
    refine le_trans ?_ (Real.add_one_le_exp _)
    simpa using (norm_add_le (f i z - 1) 1).trans (add_le_add (hb i z hz) le_rfl)

open scoped ComplexOrder in
lemma Pays.prod_pos {f : α → ℂ} {z : ℂ} (hc : Pays c) (h : HasProd f z)
    (hb : ∀ i, Tab (f i - 1) (c i)) (hp : ∀ i, 0 < f i) : 0 < z := by
  have hn : z ≠ 0 := by
    rw [← h.tprod_eq]
    simpa using tprod_one_add_ne_zero_of_summable
      (fun i => by simpa using (hp i).ne') (hc.summable hb).norm
  exact lt_of_le_of_ne (ge_of_tendsto h (Eventually.of_forall fun _ =>
    Finset.prod_nonneg (fun i _ => (hp i).le))) hn.symm

lemma pp_growth (p : Nat.Primes) : 0 < ht (pp p) :=
  Real.log_pos (by exact_mod_cast p.prop.one_lt)

/-! ## Divisors -/

theorem tau_exp {ε : ℝ} (h : 0 < ε) :
    ∃ C : ℝ, ∀ n : ℕ+, (n.val.divisors.card : ℝ) ≤ rexp (C + ε * ht n) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (rexp (1 / ε))
  let r := ε * Real.log 2
  have hr : 0 < r := by unfold r; positivity
  let f (p : ℕ) := if p < N then 1/r else 0
  have hf (p) : 0 ≤ f p := by unfold f; split <;> positivity
  refine ⟨∑ p ∈ Finset.range N, f p, fun n ↦ ?_⟩
  rw [Nat.card_divisors n.pos.ne']
  push_cast
  have hsum : ∑ p ∈ n.val.primeFactors, f p ≤ ∑ p ∈ Finset.range N, f p := by
    have := Finset.filter_subset (fun p => p < N) n.val.primeFactors
    rw [← Finset.sum_subset this (f := f)]
    · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ ↦ hf p)
      intro p hp
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    · intro p hp hp'
      exact _root_.ite_eq_right fun hlt ↦ hp' (Finset.mem_filter.mpr ⟨hp, hlt⟩)
  refine le_trans ?_ (Real.exp_le_exp.mpr (add_le_add_left hsum _))
  rw [ht, Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization,
    Finset.mul_sum, ← Finset.sum_add_distrib, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) ?_
  intro p hp
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have ht' : (0:ℝ) ≤ n.val.factorization p := by positivity
  generalize (n.val.factorization p : ℝ) = t at *
  rw [mul_left_comm ε t]
  unfold f
  split
  · refine le_trans ?_ (Real.exp_le_exp.mpr <| add_le_add_right (mul_le_mul_of_nonneg_left
      (show r ≤ ε * Real.log p from mul_le_mul_of_nonneg_left
        (Real.log_le_log (by norm_num) hp2) h.le) ht') _)
    rw [Real.exp_add]
    refine le_trans ?_ (mul_le_mul (Real.add_one_le_exp _) (Real.add_one_le_exp _)
      (by positivity) (by positivity))
    have : 1 / r * (t * r) = t := by field_simp
    linarith [show 0 ≤ t*r by positivity, show 0 ≤ 1/r by positivity]
  · rename_i lo
    have hl : 1 ≤ ε * Real.log p := by
      rw [← div_le_iff₀' h, ← Real.exp_le_exp, Real.exp_log (by linarith)]
      exact hN.le.trans (by exact_mod_cast not_lt.mp lo)
    exact (Real.add_one_le_exp _).trans <| Real.exp_le_exp.mpr <| by
      linarith [mul_le_mul_of_nonneg_left hl ht']

section CardRegion

variable {α : Type*} {U : ℝ}

lemma card_region (I : Finset α) (f : α → ℕ+) (hf : Set.InjOn f I)
    (hs : ∀ i ∈ I, ht (f i) ≤ U) : (I.card : ℝ) ≤ rexp U := by
  rw [← Nat.le_floor_iff (by positivity)]
  rw [← Nat.sub_zero ⌊rexp U⌋₊, ← Nat.card_Ioc]
  refine Finset.card_le_card_of_injOn (fun i => (f i).val) ?_ ?_
  · intro i hi
    apply Finset.mem_Ioc.mpr
    refine ⟨(f i).pos, Nat.le_floor ?_⟩
    rw [← exp_ht]
    exact Real.exp_le_exp.mpr (hs i hi)
  · intro i hi j hj e
    exact hf hi hj (Subtype.ext e)

lemma card_fee (I : Finset α) (f : α → ℕ+) (hf : Set.InjOn f I)
    (n : ℕ+) (hs : ∀ i ∈ I, f i ∣ n) : I.card ≤ n.val.divisors.card := by
  refine Finset.card_le_card_of_injOn (fun i => (f i).val) ?_ ?_
  · intro i hi
    exact Nat.mem_divisors.mpr ⟨PNat.dvd_iff.mp (hs i hi), n.pos.ne'⟩
  · intro i hi j hj e
    exact hf hi hj (Subtype.ext e)

end CardRegion

lemma Pays.fee_inj {β : Type*} {d : β → ℝ} (hc : Pays c)
    (i : β → α) (hi : Function.Injective i) (h : ∀ b, d b ≤ c (i b)) :
    fee d ≤ fee c :=
  Summable.tsum_le_tsum_of_inj i hi (fun _ _ => Real.exp_nonneg _)
    (fun b => Real.exp_le_exp.mpr (h b)) ((hc.comp i hi).mono h).exp hc.exp

/-- The whole monoid on the primes of M is sparse. -/
lemma sparse_soft {p ε : ℝ} (hp : p < 0) (he : 0 < ε) :
    ∃ C, ∀ M : ℕ+,
      Pays (fun c : SoftPart M => p * ht c.1) ∧
      fee (fun c : SoftPart M => p * ht c.1) ≤ rexp (C + ε * ht M) := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1/(-p)) (show (1:ℝ)<2 by norm_num)
  rw [div_lt_iff₀ (by linarith)] at hk
  induction k generalizing p ε with
  | zero =>
    rw [pow_zero] at hk
    have h := pays_ht p (by linarith)
    refine ⟨fee (fun c => p * ht c), fun M => ⟨h.sub _,?_⟩⟩
    exact (h.fee_inj (fun c : SoftPart M => c.1) Subtype.val_injective (fun _ => le_refl _)).trans
      ((le_fee _).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right
        (mul_nonneg he.le (ht_nonneg _)))))
  | succ k ih =>
    rw [pow_succ] at hk
    obtain ⟨B,hB⟩ := ih (p := 2*p) (by linarith) (half_pos he) (by linarith)
    obtain ⟨A,hA⟩ := tau_exp (half_pos he)
    refine ⟨B+A, fun M => ?_⟩
    let I := M.val.divisors
    have hex (c : SoftPart M) :
        ∃ i : SoftPart M × I, c.val.val = i.1.val.val^2 * i.2.val := by
      obtain ⟨x,D,e⟩ := core_exists c.1
      have hm := (c.2.of_dvd (dv' e.symm)).squarefree D.2
      exact ⟨⟨⟨_,c.2.of_dvd (dv₂ e.symm)⟩,⟨D.1,Nat.mem_divisors.mpr
        ⟨PNat.dvd_iff.mp hm,M.pos.ne'⟩⟩⟩,congrArg PNat.val e⟩
    choose i hi using hex
    have inj : Function.Injective i := by
      intro c c' h
      exact Subtype.ext (PNat.coe_inj.mp (by rw [hi c,hi c',h]))
    have bill (c : SoftPart M) : p * ht c.1 ≤ 2 * p * ht (i c).1.1 + 0 := by
      have h := mul_le_mul_of_nonpos_left (ht_le (show (i c).1.1 ^ 2 ∣ c.1 from
        PNat.dvd_iff.mpr ⟨_,hi c⟩)) hp.le
      rw [ht_pow] at h
      push_cast at h
      linarith
    have pair := (hB M).1.prod (show Pays (fun _ : I => 0) from little)
    have pay := (pair.comp i inj).mono bill
    refine ⟨pay, (pair.fee_inj i inj bill).trans ?_⟩
    rw [fee,pair.exp.tsum_prod]
    simp [tsum_mul_left]

    rw [show B + A + ε * ht M = (A + ε/2 * ht M)+(B + ε/2 * ht M) by ring, Real.exp_add]
    exact mul_le_mul (hA M) (hB M).2 (tsum_nonneg fun _ => Real.exp_nonneg _) (Real.exp_nonneg _)

lemma pays_soft_all {p : ℝ} (M : ℕ+) (hp : p < 0) :
    Pays (fun c : SoftPart M => p * ht c.1) :=
  let ⟨_,h⟩ := sparse_soft hp zero_lt_one
  (h M).1

/-! ## Multiplicative induction -/

lemma on_prime_parts {P : ℕ+ → Prop} (n : ℕ+)
    (one : P 1) (prime : ∀ (p : Nat.Primes) (k : ℕ), 0 < k → P (pp p ^ k))
    (mult : ∀ a b : ℕ+, a.Coprime b → P a → P b → P (a*b)) : P n := by
  rcases n with ⟨n, hn⟩
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => exact one
  | prime_pow p k hp hk => exact prime ⟨p,hp⟩ k hk
  | coprime a b ha hb h x y =>
    exact mult ⟨a,by omega⟩ ⟨b,by omega⟩ (PNat.coprime_coe.mp h) (x _) (y _)

def dd (n : ℕ+) : ℝ := n.val.divisors.card

lemma dd_nonneg (n : ℕ+) : 0 ≤ dd n := by unfold dd; positivity
lemma dd_one : dd 1 = 1 := by simp [dd]

lemma dd_mult {a b : ℕ+} (h : a.Coprime b) :
    dd (a*b) = dd a * dd b := by
  simp [dd, (PNat.coprime_coe.mpr h).card_divisors_mul]

lemma dd_prime (p : Nat.Primes) (k : ℕ) : dd (pp p ^ k) = k + 1 := by
  simp [dd, pp, Nat.divisors_prime_pow p.prop]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment
