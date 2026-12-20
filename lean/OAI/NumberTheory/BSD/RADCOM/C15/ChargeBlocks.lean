module
public import OAI.NumberTheory.BSD.RADCOM.C15.SmallPolynomial

namespace OAI.NumberTheory.BSD.RADCOM.C15

open Finset Filter

private lemma blocks {l b : ℕ} (hb : b ∣ l) (cost : ℕ → ℝ) (t : ℝ)
    (h : ∀ j, j+b ≤ l → t ≤ ∑ k ∈ range b, cost (j+k)) :
    (l:ℝ) * t ≤ b * ∑ k ∈ range l, cost k := by
  obtain ⟨k,rfl⟩ := hb
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ] at h ⊢
    rw [sum_range_add, mul_add, Nat.cast_add, add_mul]
    exact add_le_add (ih fun j hj => h j (by omega)) (mul_le_mul_of_nonneg_left (h _ le_rfl)
      (by positivity))

@[expose] public section

/-- Length of the block at prime q. -/
def block (n L : ℕ) (q : Nat.Primes) : ℕ := n * q.val * L

/-- There is no degree chain obeying all charge constraints. -/
def NoChain (σ ρ C R M : ℝ) (S : Finset Nat.Primes) (n L l : ℕ) : Prop :=
  ∀ (rank : ℝ) (m : ℕ) (deg : ℕ → ℝ) (cost : ℕ → Nat.Primes → ℝ),
    0 < rank → m ≤ 4*l →
    -R * m * rank ≤ deg 0 →
    deg l ≤ M * m * rank →
    (∀ j < l, deg j + ∑ q ∈ S, cost j q ≤ deg (j+1) + C*rank) →
    (∀ q ∈ S, ∀ j, j + block n L q ≤ l →
        σ * (rank * (ρ * Real.log q.val)) ≤ ∑ k ∈ range (block n L q), cost (j+k) q) →
    False

end

private lemma noChain {σ ρ C R M : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ)
    (hR : 0 ≤ R) (hM : 0 ≤ M)
    {S : Finset Nat.Primes} {n L l : ℕ} (hn : 0 < n) (hL : 0 < L) (hl : 0 < l)
    (hprice : (4*(R+M)+C)*n < L*(σ*ρ))
    (hmass : (L:ℝ)^2 ≤ ∑ q ∈ S, Real.log q.val / q.val)
    (hdvd : ∀ q ∈ S, block n L q ∣ l) :
    NoChain σ ρ C R M S n L l := by
  intro rank m deg cost hr hm h0 hfinal hstep hblock
  apply lt_irrefl ((4*(R+M)+C) * (l * rank))
  calc
    _ < (L:ℝ)*(σ*ρ)/n * (l * rank) := by
      exact mul_lt_mul_of_pos_right ((lt_div_iff₀ (by positivity)).mpr hprice) (by positivity)
    _ = (σ*rank*ρ*l/((n:ℝ)*L)) * L^2 := by field_simp
    _ ≤ _ * (∑ q ∈ S, Real.log q.val / q.val) :=
      mul_le_mul_of_nonneg_left hmass (by positivity)
    _ ≤ ∑ j ∈ range l, ∑ q ∈ S, cost j q := by
      rw [mul_sum, sum_comm]
      refine sum_le_sum fun q hq => ?_
      have hqp := q.property.pos
      have bpos : 0 < (block n L q:ℝ) := by unfold block; positivity
      rw [← mul_le_mul_iff_right₀ bpos]
      apply le_of_eq_of_le _ (blocks (hdvd q hq) (fun j => cost j q) _ (hblock q hq))
      unfold block; push_cast; field_simp
    _ ≤ ∑ j ∈ range l, (deg (j+1) - deg j + C*rank) := by
      refine sum_le_sum fun j hj => ?_
      rw [sub_add_eq_add_sub, le_sub_iff_add_le']
      exact hstep j (mem_range.mp hj)
    _ ≤ M*m*rank - (-R*m*rank) + l * (C*rank) := by
      rw [sum_add_distrib, sum_range_sub, sum_const, card_range, nsmul_eq_mul]
      gcongr
    _ = (R+M)*(m*rank) + C*(l*rank) := by ring
    _ ≤ (R+M)*((4*(l:ℝ))*rank) + C*(l*rank) := by
      gcongr
      exact_mod_cast hm
    _ = _ := by ring

/-- Fix comparison fraction `σ`, duration parameter `ρ`, cost `C` per step,
initial lower slope bound `-R*m`, final upper slope bound `M*m`, and comparison
low width `n`. We can choose the prime set and forcing polynomial, with the
simultaneous charging contradiction available for arbitrarily large step counts. -/
public theorem exists_noChain {σ ρ R M : ℝ} (C : ℝ) (hσ : 0 < σ) (hρ : 0 < ρ)
    (hR : 0 ≤ R) (hM : 0 ≤ M)
    {n : ℕ} (hn : 0 < n)
    {P : Nat.Primes → Prop} (hp : ∀ᶠ q in cofinite, P q) :
    ∃ L > 0, ∃ S : Finset Nat.Primes, (∀ q ∈ S, P q) ∧
      (∃ h f, SmallPolynomial S L h f) ∧
      ∃ᶠ l in atTop, NoChain σ ρ C R M S n L l := by
  obtain ⟨L,hL⟩ := exists_nat_gt (max 3 ((4*(R+M)+C)*n/(σ*ρ)))
  rcases max_lt_iff.mp hL with ⟨hL₀,hprice⟩
  have L4 : 3 < L := by exact_mod_cast hL₀
  obtain ⟨S,hS,hmass,hPoly⟩ := SmallPolynomial.exists_many hp L4
  refine ⟨L, by omega, S, hS, hPoly, frequently_atTop'.mpr fun i => ?_⟩
  have hb : 0 < ∏ q ∈ S, block n L q := prod_pos fun q _ => by
    have := q.property.pos; unfold block; positivity
  refine ⟨(i+1) * ∏ q ∈ S, block n L q,
    Nat.lt_of_succ_le (Nat.le_mul_of_pos_right _ hb),
    noChain hσ hρ hR hM hn (by omega) (by positivity)
      ((div_lt_iff₀ (by positivity)).mp hprice) hmass
      (fun q hq => dvd_mul_of_dvd_right (dvd_prod_of_mem _ hq) _)⟩

end OAI.NumberTheory.BSD.RADCOM.C15
