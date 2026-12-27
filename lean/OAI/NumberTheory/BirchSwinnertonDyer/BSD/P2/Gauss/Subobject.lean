module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss.Safe
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss.Amplify.Layers
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Mul
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthBasic
import OAI.NumberTheory.BirchSwinnertonDyer.DirectSum


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P2.Gauss

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory SharedCat

/-- Tensor power. -/
@[expose] public def stroke {C : Type*} [Category* C] [MonoidalCategory C] (X : C) : ℕ → C
  | 0 => 𝟙_ C
  | n+1 => stroke X n ⊗ X

variable {d : Type} {p : SVal d} {T : Test d}
variable {C : Type*} [Category* C] [Abelian C] [Linear ℚ C]

namespace Amplify

open scoped Classical

theorem direct {I : Type} [Fintype I] {W Y Z : I → C} {g : ∀ i, Y i ⟶ Z i}
    (h : ∀ i, T.Factors (W i) (g i)) : T.Factors (⨁ W) (biproduct.map g) := by
  choose a b e using h
  refine ⟨fun j => biproduct.map (a · j), fun j => biproduct.map (b · j), fun k => ?_⟩
  apply biproduct.hom_ext'
  intro i
  simpa [Preadditive.comp_sum, Preadditive.sum_comp] using
    congrArg (· ≫ biproduct.ι Z i) (e i k)

variable [Length C] {X A B Y Z : C}

theorem ambient (hx : Safe p X)
    (u : B ⟶ X) [Mono u] (v : B ⟶ A) [Epi v]
    {g : Y ⟶ Z} (h : T.Factors A g) :
    T.price p * rk g ≤ T.budget p * len X := by
  obtain ⟨_,_,e,h'⟩ := h.of_epi v
  obtain ⟨_,_,e',hf⟩ := h'.of_mono u
  rw [← e, ← e']
  exact hx T _ hf

/-- Achieving a given multiple of the expected bound. -/
def Achieve (p : SVal d) (T : Test d) (A : C) (c : ℝ) : Prop :=
  ∃ (Y Z : C) (g : Y ⟶ Z), T.Factors A g ∧
    T.price p * rk g = T.budget p * (c * len A)

variable {c : ℝ}

theorem Achieve.direct {I : Type} [Fintype I] {W : I → C}
    (h : ∀ i, Achieve p T (W i) c) : Achieve p T (⨁ W) c := by
  choose Y Z g hf e using h
  refine ⟨_,_,_,Amplify.direct hf,?_⟩
  simp [rk_biproduct_map, len_biproduct, Finset.mul_sum, e]

variable [MonoidalCategory C] [Length.Multiplicative C] [TensorExact C]

theorem Achieve.whisker (h : Achieve p T A c) : Achieve p T (A ⊗ B) c := by
  obtain ⟨_,_,_,hf,e⟩ := h
  exact ⟨_,_,_,hf.whiskerRight _,by rw [rk_whiskerRight, ← mul_assoc, e, len_tensor_obj]; ring⟩

theorem Achieve.prod {U : Test d} {r : ℝ} (hp : Scalar p)
    (h : Achieve p T A c) (h' : Achieve p U B r) :
    Achieve p (T.prod U) (A ⊗ B) (c*r) := by
  obtain ⟨_,_,_,hf,e⟩ := h
  obtain ⟨_,_,_,hf',e'⟩ := h'
  refine ⟨_,_,_,hf.tensor hf',?_⟩
  rw [Test.prod_price _ _ hp, rk_tensorHom, mul_mul_mul_comm, e, e',
    Test.prod_budget _ _ hp, len_tensor_obj]
  ring

def first : Test d where
  I := Unit
  F := Format.leg 0 Unit
  n := Unit
  m := Unit
  s _ := 1
  t _ := 1

def repeatTest (T : Test d) : ℕ → Test d
  | 0 => first
  | n+1 => (repeatTest T n).prod T

theorem first_budget (hp : Scalar p) : first.budget p = 1 :=
  by dsimp [Test.budget, first]; apply hp.one

omit [MonoidalCategory C] [Length.Multiplicative C] [TensorExact C] in
theorem achieve_first (hp : Scalar p) : Achieve p first A 1 := by
  have e : first.price p = 1 := by dsimp [Test.price, first]; apply hp.one
  refine ⟨_,_,𝟙 A,⟨fun _ => 𝟙 A, fun _ => 𝟙 A, ?_⟩,
    by rw [e, rk_id, first_budget hp, one_mul, one_mul]⟩
  intro
  change (1:ℚ) • 𝟙 A = ∑ _ : Unit × Unit, (1:ℚ) • (𝟙 A ≫ 𝟙 A)
  simp

theorem budget_pos (hp : Scalar p) (h : 0 < T.budget p) (n) :
    0 < (repeatTest T n).budget p := by
  induction n with
  | zero => rw [repeatTest, first_budget hp]; norm_num
  | succ _ ih => rw [repeatTest, Test.prod_budget _ _ hp]; exact mul_pos ih h

/-- In the kth tensor power use filtration weights 0, 1, m,
with m > k so that the total weight remembers multiplicities.
The number of middle hits is weight mod m. -/
theorem trials
    (u : B ⟶ X) [Mono u] (v : B ⟶ A) [Epi v]
    (hp : Scalar p) (h : Achieve p T A c)
    (q : ℝ) (hq : len A = q * len X)
    {m : ℕ} (hm : 1 < m) (k : ℕ) (hk : k < m) :
    ∃ a : Book (stroke X k),
      (∀ i, (a.gen i).wt ≤ k*m ∧ (a.gen i).wt % m ≤ k ∧
        Achieve p (repeatTest T ((a.gen i).wt % m)) (a.gen i).part (c ^ ((a.gen i).wt % m))) ∧
      ∑ i, ((a.gen i).wt % m : ℕ) * len (a.gen i).part =
        k * q * len (stroke X k) := by
  induction k with
  | zero =>
    refine ⟨unit _, fun i => ?_, ?_⟩
    · simpa [unit, repeatTest] using achieve_first (A := stroke X 0) hp
    · simp [unit]
  | succ k ih =>
    obtain ⟨a,go,s⟩ := ih (by omega)
    have inc (i) : ((a.gen i).wt + 1) % m = (a.gen i).wt % m + 1 := by
      rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt]
      have := (go i).2.1; omega
    rw [stroke]
    refine ⟨a.prod (basicBook u v hm), ?_, ?_⟩
    · rintro ⟨i,j⟩
      obtain ⟨hw,hc,ha⟩ := go i
      rw [Nat.succ_mul]
      rcases j with _|(_|_) <;>
        simp only [Book.prod, basicBook, Seed.prod, basicSeeds, add_zero, Nat.add_mod_right,
          inc] <;>
        refine ⟨by omega, by omega, ?_⟩
      · exact ha.whisker
      · exact ha.whisker
      · rw [pow_succ, repeatTest]
        exact Achieve.prod hp ha h
    · change (∑ i : a.I × Option Bool,
          (((a.gen i.1).wt + (basicSeeds u v m i.2).wt) % m : ℕ) *
          len ((a.gen i.1).part ⊗ (basicSeeds u v m i.2).part)) = _
      simp only [Fintype.sum_prod_type,
        Fintype.sum_option, Fintype.sum_bool, basicSeeds, len_tensor_obj,
        add_zero, Nat.add_mod_right, inc, Nat.cast_add, Nat.cast_one]
      trans ∑ i, ((((a.gen i).wt % m : ℕ) : ℝ) * len (a.gen i).part * len X +
        len (a.gen i).part * len A)
      · apply Finset.sum_congr rfl
        intro i _
        rw [len_kernel, rk_of_epi, len_cokernel, rk_of_mono]
        ring
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, s, a.total, hq]
      ring

open Filter Finset

theorem large {q : ℝ} (hq : 0 < q) (hc : 1 < c) :
    ∃ k : ℕ, 0 < k ∧ 3 * (k:ℝ)^2 < c^(q/2 * k) * (q/2) := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt 2
    (Real.one_lt_rpow hc (half_pos hq))).eventually
    (gt_mem_nhds (by positivity : 0 < q/6))
  obtain ⟨k,hk,h⟩ := ((eventually_gt_atTop 0).and h).exists
  have : 0 < c := zero_lt_one.trans hc
  refine ⟨k,hk,?_⟩
  rw [Real.rpow_mul_natCast this.le]
  linarith only [(div_lt_iff₀ (by positivity)).mp h]

theorem choose_page {N : ℕ} (hN : 0 < N) {q L k : ℝ} (hq : 0 < q) (hL : 0 < L) (hk : 0 < k)
    {hits mass : ℕ → ℝ} (bound : ∀ n, hits n ≤ k) (pos : ∀ n, 0 ≤ mass n)
    (tot : ∑ n ∈ range N, mass n = L)
    (mean : ∑ n ∈ range N, hits n * mass n = k * q * L) :
    ∃ n < N, q/2 * k ≤ hits n ∧ q/2 * L ≤ N * mass n := by
  have le : ∑ _n ∈ range N, q/2 * k * L ≤
      ∑ n ∈ range N, N * ((hits n - q/2 * k) * mass n) := by
    rw [← Finset.mul_sum]
    simp only [sub_mul, sum_sub_distrib, mean, ← Finset.mul_sum, tot, sum_const,
      card_range, nsmul_eq_mul]
    exact le_of_eq (by ring)
  obtain ⟨n,hn,h⟩ := exists_le_of_sum_le ⟨0,mem_range.mpr hN⟩ le
  refine ⟨n,mem_range.mp hn, ?_, ?_⟩
  · have hp := (by positivity : 0 < q/2 * k * L).trans_le h
    exact sub_nonneg.mp (pos_of_mul_pos_left
      (pos_of_mul_pos_right hp (by positivity)) (pos n)).le
  · have small : hits n - q/2 * k ≤ k := (sub_le_self _ (by positivity)).trans (bound n)
    apply le_of_mul_le_mul_left _ hk
    calc
      _ = q/2 * k * L := by ring
      _ ≤ N * (k * mass n) := h.trans (by gcongr; exact pos n)
      _ = _ := by ring

theorem no_gain
    (u : B ⟶ X) [Mono u] (v : B ⟶ A) [Epi v]
    (hp : Scalar p) (hs : ∀ k : ℕ, 0 < k → Safe p (stroke X k))
    (hl : 0 < len A)
    (ht : 0 < T.budget p) (h : Achieve p T A c) : c ≤ 1 := by
  by_contra! hc
  have c0 := zero_lt_one.trans hc
  have hx := (hl.trans_le (len_le_of_epi v)).trans_le (len_le_of_mono u)
  let q := len A / len X
  have q0 : 0 < q := div_pos hl hx
  have hq : len A = q * len X := (div_mul_cancel₀ _ hx.ne').symm
  obtain ⟨k,hk,hbig⟩ := large q0 hc
  let m := k+1
  let N := 3 * k^2
  obtain ⟨a,go,s⟩ := trials u v hp h q hq (m := m) (by omega) k (by omega)
  have hN (i) : (a.gen i).wt < N := by
    apply (go i).1.trans_lt
    unfold N m
    nlinarith
  have hL (j) : 0 < len (stroke X j) := by
    induction j with
    | zero => rw [stroke, Length.Multiplicative.len_unit]; norm_num
    | succ j ih => rw [stroke, len_tensor_obj]; exact mul_pos ih hx
  let hits (n : ℕ) : ℝ := (n % m : ℕ)
  let mass (n : ℕ) : ℝ := len (a.page n)
  obtain ⟨n, hn, high, heavy⟩ := choose_page (N := N) (by unfold N; positivity)
    q0 (hL k) (Nat.cast_pos.mpr hk) (hits := hits) (mass := mass)
    (fun n => Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Nat.mod_lt n (Nat.succ_pos k))))
    (fun _ => len_nonneg _) (by
      simp only [mass, Book.page, len_biproduct]
      rw [a.total_pages hN (fun i => len (a.gen i).part), a.total])
    (by
      rw [← s, ← a.total_pages hN]
      simp only [mass, Book.page, len_biproduct, Finset.mul_sum, hits]
      exact sum_congr rfl fun n _ => sum_congr rfl fun i _ => by rw [i.property])
  have ah : Achieve p (repeatTest T (n % m)) (a.page n) (c ^ (n % m)) :=
    Achieve.direct fun i => by simpa only [i.property] using (go i).2.2
  have ub : c ^ (n % m) * mass n ≤ len (stroke X k) := by
    obtain ⟨π,_⟩ := a.onto_page hN hn
    obtain ⟨_,_,_,hf,e⟩ := ah
    have b := ambient (hs k hk) (image.ι _) π hf
    rw [e] at b
    exact le_of_mul_le_mul_left b (budget_pos hp ht _)
  have big : (N : ℝ) < c ^ (n % m) * (q/2) := by
    unfold N; push_cast
    apply hbig.trans_le
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [← Real.rpow_natCast] -- natural exponent
    exact Real.rpow_le_rpow_of_exponent_le hc.le high
  apply lt_irrefl ((N:ℝ) * len (stroke X k))
  calc
    _ < c ^ (n % m) * (q/2 * len (stroke X k)) := by
      rw [← mul_assoc]
      exact mul_lt_mul_of_pos_right big (hL k)
    _ ≤ c ^ (n % m) * (N * mass n) := mul_le_mul_of_nonneg_left heavy (by positivity)
    _ ≤ _ := by rw [mul_left_comm]; gcongr

end Amplify

end BSD.P2.Gauss

namespace BSD.P2.Gauss

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory SharedCat

public theorem Safe.safe_subquot
    {d : Type} {p : SVal d} (hp : Scalar p)
    {C : Type*} [Category* C] [Abelian C] [Linear ℚ C] [Length C]
    [MonoidalCategory C] [Length.Multiplicative C] [TensorExact C]
    {X A B : C} (u : B ⟶ X) [Mono u] (v : B ⟶ A) [Epi v]
    (hs : ∀ k : ℕ, 0 < k → Safe p (stroke X k)) : Safe p A := by
  intro T Y Z g hf
  rcases (len_nonneg A).eq_or_lt with ha|ha
  · rw [← ha, mul_zero]
    by_cases he : T.t = 0
    · simp [Test.price, he, hp.zero]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp he
    obtain ⟨a,b,e⟩ := hf
    have z := Length.faithful ha.symm
    have g0 : T.t i • g = 0 := by
      rw [e]
      exact Finset.sum_eq_zero fun j _ => by rw [z.eq_of_tgt (a j.1) 0, zero_comp, smul_zero]
    rw [(smul_eq_zero.mp g0).resolve_left hi, rk_zero, mul_zero]
  have hb : 0 ≤ T.budget p := hp.nonneg _ _
  rcases hb.eq_or_lt with ht|ht
  · have x : Safe p X := (hs 1 (by decide)).iso (λ_ X)
    simpa only [← ht, zero_mul] using Amplify.ambient x u v hf
  apply (div_le_one (mul_pos ht ha)).mp
  exact Amplify.no_gain u v hp hs ha ht
    ⟨_,_,_,hf,by rw [mul_left_comm, div_mul_cancel₀ _ (mul_pos ht ha).ne']⟩

end BSD.P2.Gauss

end OAI.NumberTheory.BirchSwinnertonDyer
