module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift.Combo
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

/-!
# Semiring pre-order on tensors

Here we prove the supply relation is transitive, contains restriction and
is compatible with products and disjoint sums, for number fields on a
nonempty finite party set.

## Digit decomposition of restrictions

Digit palette lemma: if each entry of a kernel has a d-ternary-digit
expansion (common weights), the restriction splits into d^#P scaled
digital restrictions. We apply for integer kernels of exponential
size using binary, and tensor powers using a list of polynomially
many possible entry values.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Flat.Lift

open Filter

variable {P I K : Type} [Field K]

lemma act_sum {A B : Box P} [Fintype I] {k : Ker A B K}
    (l : I → Ker A B K) (c : I → K) (h : ∀ a b, k.val a b = ∑ i, c i * (l i).val a b)
    (v : A.I → K) :
    k.act v = ∑ i, (c i) • (l i).act v := by
  let := Fintype.ofFinite A.I
  funext b
  simp only [Ker.act, finsum_eq_sum_of_fintype, h, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_left_comm ..

def Written [Fintype I] (w : I → K) (x : K) : Prop :=
  ∃ d : I → K, (∀ i, d i ∈ Gate.digital K) ∧ x = ∑ i, w i * d i

lemma written [Fintype I] (w : I → K) (i : I) : Written w (w i) := by
  classical
  refine ⟨fun j ↦ if j = i then 1 else 0, fun j ↦ ?_, by simp⟩
  dsimp
  split <;> simp

open BSD.H

lemma restrict_digits [Finite P] [Fintype I]
    {x : Ten P K} {B : Box P} (k : Ker x.toBox B K) (w : I → K)
    (h : ∀ a b, Written w (k.val a b)) (s : K) :
    Combo (Term x B) ((Nat.card I : ℝ)^Nat.card P) 0 (s • k.act x.val) := by
  classical
  let := Fintype.ofFinite P
  let f := x.fmt.prod B.fmt
  let v := Function.uncurry k.val
  by_cases hv : ∃ z, v z ≠ 0
  swap
  · push Not at hv
    rw [show k = 0 by ext a b; exact hv (a,b), Ker.zero_act, smul_zero]
    exact Combo.zero.mono (by positivity) le_rfl
  obtain ⟨z,hz⟩ := hv
  have hs : f.Sep v := k.sep
  choose d hd ed using (show ∀ t, Written w (v t) from fun _ ↦ h _ _)
  let g p i y := d (f.mix {p} y z) i
  have hg p i : f.Local p (g p i) := fun _ _ he ↦
    congrArg (fun t ↦ d t i) (f.local_shot p z he)
  let l (j : P → I) : Ker x.toBox B K :=
    ⟨fun a b ↦ ∏ p, g p (j p) (a,b), Format.Sep.prod fun _ _ ↦ (hg ..).sep⟩
  have hl j : (l j).Digital := fun _ _ ↦ Gate.prod _ (fun _ _ ↦ hd ..)
  let c (j : P → I) := v z * ∏ p, ((v z)⁻¹ * w (j p))
  have e a b : k.val a b = ∑ j, c j * (l j).val a b := by
    have e p : (v z)⁻¹ * v (f.mix {p} (a,b) z) =
        ∑ i, (v z)⁻¹ * w i * g p i (a,b) := by
      rw [ed (f.mix _ _ _), Finset.mul_sum]
      simp [g, mul_assoc]
    refine (hs.factor z hz Finset.univ (a,b) (by simp)).trans ?_
    simp only [e]
    rw [Fintype.prod_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.prod_mul_distrib, ← mul_assoc]
  rw [act_sum l c e, Finset.smul_sum,
    ← Nat.cast_pow, ← Nat.card_fun]
  exact Combo.sum_terms fun j ↦ Term.smul ⟨_,_,hl j,rfl⟩ s


/-! Palette for restrictions with bounded integer entries -/

def IntSize (a : ℝ) (x : K) : Prop := ∃ z : ℤ, |(z:ℝ)| ≤ a ∧ x = ↑z

lemma IntSize.mono {a b : ℝ} {x : K} (h : IntSize a x) (e : a ≤ b) : IntSize b x :=
  let ⟨_,g,h⟩ := h
  ⟨_,g.trans e,h⟩

lemma IntSize.mul {a b : ℝ} {x y : K} (h : IntSize a x) (g : IntSize b y) :
    IntSize (a*b) (x*y) := by
  obtain ⟨m,h,rfl⟩ := h
  obtain ⟨n,g,rfl⟩ := g
  exact ⟨m*n,by rw [Int.cast_mul, abs_mul]; gcongr; exact (abs_nonneg _).trans h,by simp⟩

lemma IntSize.finsum [Finite I] {a : ℝ} {f : I → K} (h : ∀ i, IntSize a (f i)) :
    IntSize (Nat.card I * a) (∑ᶠ i, f i) := by
  let := Fintype.ofFinite I
  rw [finsum_eq_sum_of_fintype]
  choose z hz ez using h
  refine ⟨∑ i, z i, ?_, by simp [ez]⟩
  rw [Int.cast_sum]
  exact (Finset.abs_sum_le_sum_abs ..).trans
    ((Finset.sum_le_sum (fun i _ ↦ hz i)).trans (by simp [Nat.card_eq_fintype_card]))

lemma dig_size {x : K} (h : x ∈ Gate.digital K) : IntSize 1 x := by
  rcases h with (rfl|rfl|rfl)
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · exact ⟨-1, by simp⟩

lemma trans_size {A B C : Box P} {k : Ker A B K} {l : Ker B C K}
    (hk : k.Digital) (hl : l.Digital) (i j) :
    IntSize (Nat.card B.I) ((k.trans l).val i j) := by
  change IntSize _ (∑ᶠ z, k.val i z * l.val z j)
  nth_rw 1 [← mul_one (Nat.card B.I : ℝ)]
  exact IntSize.finsum fun _ ↦ dig_size (Gate.mul _ (hk ..) (hl ..))

lemma written_binary (K : Type) [Field K] {n : ℕ} {z : ℤ} (h : |z| < 2^n) :
    Written (fun i : Fin n ↦ (2:K)^i.val) z := by
  induction n generalizing z with
  | zero =>
    rw [pow_zero, abs_lt] at h
    rw [show z = 0 by omega]
    exact ⟨0,by simp⟩
  | succ n ih =>
    rw [pow_succ, abs_lt] at h
    obtain ⟨d,hd,e⟩ : ∃ d : ℤ, (d:K) ∈ Gate.digital K ∧ |z - 2^n * d| < 2^n := by
      rcases lt_trichotomy z 0 with hz|hz|hz
      · refine ⟨-1, Or.inr (Or.inr (by simp)), ?_⟩
        rw [mul_neg_one, abs_lt]
        omega
      · exact ⟨0,by simp, by simp [hz]⟩
      · exact ⟨1,by simp, by rw [mul_one, abs_lt]; omega⟩
    obtain ⟨v,hv,ev⟩ := ih e
    refine ⟨Fin.snoc v (d:K), Fin.lastCases (by simpa) (by simpa), ?_⟩
    rw [Fin.sum_univ_castSucc]
    push_cast at ev
    simpa using sub_eq_iff_eq_add.mp ev

lemma IntSize.binary {x : K} {a : ℝ} {n : ℕ} (h : IntSize a x) (ha : a < 2^n) :
    Written (fun i : Fin n ↦ (2:K)^i.val) x := by
  obtain ⟨z,hz,rfl⟩ := h
  apply written_binary
  exact_mod_cast hz.trans_lt ha

lemma restrict_int [Finite P] {x : Ten P K} {B : Box P} (k : Ker x.toBox B K)
    {n : ℕ} (h : ∀ a b, IntSize (2^n) (k.val a b)) (s : K) :
    Combo (Term x B) (((n:ℝ)+1)^Nat.card P) 0 (s • k.act x.val) := by
  have ha : (2:ℝ)^n < 2^(n+1) := pow_lt_pow_right₀ (by norm_num) (by omega)
  simpa using restrict_digits k _ (fun a b ↦ (h a b).binary ha) s

/-! ### Palette from histogram -/

lemma prod_histogram [Fintype I] {n : ℕ} (f : I → K) (x : Fin n → I) :
    ∏ j, f (x j) = ∏ i, f i ^ (hist x i).val := by
  classical
  rw [← Equiv.prod_comp (histSort x _ rfl), Fintype.prod_sigma]
  simp [histSort_ok]

lemma restricted_power [Finite P] {x y : Ten P K} (h : y ≤ x) (n : ℕ) :
    Approx (x^n) (y^n)
      (((n:ℝ)+1)^(Nat.card (x.I × y.I) * Nat.card P)) 0 := by
  classical
  obtain ⟨k,ek⟩ := h
  intro s
  rw [show (y^n).val = (k.pow n).act (x^n).val by
    funext i; rw [Ten.pow_val, k.pow_act_val, ek]]
  let := Fintype.ofFinite (x.I × y.I)
  let w (j : x.I × y.I → Fin (n+1)) := ∏ i, k.val i.1 i.2 ^ (j i).val
  have h a b : Written w ((k.pow n).val a b) := by
    let p (i : Fin n) := (a i,b i)
    change Written w (∏ᶠ i, Function.uncurry k.val (p i))
    rw [finprod_eq_prod_of_fintype, prod_histogram]
    exact written w (hist p)
  simpa only [Nat.card_fun, Nat.card_fin, Nat.cast_pow, Nat.cast_add, Nat.cast_one, pow_mul]
    using (restrict_digits (B := (y^n).toBox) (x := x^n) (k.pow n) w h s)

/-! ### Subexponential overheads -/

variable {a b c d e r : ℝ} {f g : ℕ → ℝ}

def Cheap (f : ℕ → ℝ) : Prop := ∀ c : ℝ, 1 < c → ∀ᶠ n in atTop, |f n| ≤ c^n

lemma Cheap.bound (h : Cheap f) (hc : 1 < c) : ∀ᶠ n in atTop, f n ≤ c^n :=
  (h _ hc).mono fun _ h ↦ (le_abs_self _).trans h

lemma Cheap.absorb (h : Cheap f) (ha : 0 < a) (e : a < b) :
    ∀ᶠ n in atTop, f n * a^n ≤ b^n := by
  filter_upwards [h.bound ((one_lt_div ha).mpr e)] with n hn
  rwa [← le_div_iff₀ (by positivity), ← div_pow]

lemma cheap_const (a : ℝ) : Cheap (fun _ ↦ a) :=
  fun _ hc ↦ (tendsto_pow_atTop_atTop_of_one_lt hc).eventually (eventually_ge_atTop _)

lemma rate_gap (x : ℝ) (ha : 0 < a) (e : a < b) :
    ∀ᶠ n : ℕ in atTop, x * a^n ≤ b^n :=
  (cheap_const x).absorb ha e

lemma cheap_id : Cheap (fun n ↦ n) := by
  intro c hc
  have hc' : 0 < c := by linarith
  filter_upwards [((isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) 1 hc).bound
    (show (0:ℝ)<1 by norm_num))] with n hn
  simpa [Real.norm_of_nonneg, abs_of_pos hc'] using hn

lemma rate_two (hc : 1 < c) : ∃ r, 1 < r ∧ r*r < c := by
  obtain ⟨d, hd, e⟩ := exists_between hc
  exact ⟨√d, by simpa using Real.sqrt_lt_sqrt (by norm_num) hd, by rwa [Real.mul_self_sqrt (by linarith)]⟩

lemma Cheap.mul (h : Cheap f) (k : Cheap g) : Cheap (fun n ↦ f n * g n) := by
  intro c hc
  obtain ⟨r,hr,e⟩ := rate_two hc
  have : 0 < r := by linarith
  filter_upwards [h r hr, k r hr] with n hn kn
  rw [abs_mul]
  refine (mul_le_mul hn kn (abs_nonneg _) (by positivity)).trans ?_
  rw [← mul_pow]
  gcongr

lemma Cheap.pow (h : Cheap f) (d : ℕ) : Cheap (fun n ↦ (f n)^d) := by
  induction d with
  | zero => simpa using cheap_const 1
  | succ d ih => simpa [pow_succ] using ih.mul h

lemma Cheap.add (h : Cheap f) (k : Cheap g) : Cheap (fun n ↦ f n + g n) := by
  intro c hc
  obtain ⟨r,hr,e⟩ := exists_between hc
  have : 0 < r := by linarith
  filter_upwards [h r hr, k r hr, rate_gap 2 this e] with n hn kn en
  exact (abs_add_le ..).trans ((add_le_add hn kn).trans (by rwa [← two_mul]))

lemma cheap_succ : Cheap (fun n ↦ n+1) := cheap_id.add (cheap_const _)

lemma digit_cost (a : ℝ) (d : ℕ) : Cheap (fun n ↦ (a*n+1)^d) :=
  (((cheap_const a).mul cheap_id).add (cheap_const _)).pow _

/-! ### Composition -/

variable {x y z : Ten P K}

lemma approximate_act [Finite P] {B : Box P}
    (h : Approx x y a r) {v : B.I → K} (hv : Term y B v)
    {n : ℕ} (hy : (Nat.card y.I : ℝ) ≤ 2^n) :
    Combo (Term x B) (a * ((n:ℝ)+1)^Nat.card P) (Nat.card y.I * r) v := by
  obtain ⟨l,s,hl,rfl⟩ := hv
  let T w := Combo (Term x B) (((n:ℝ)+1)^Nat.card P) 0 w
  rw [← Ker.act_smul]
  refine Combo.split (S := T) ?_ (by positivity) (fun _ ht ↦ ht)
  refine (h s).map l.act l.act_add (fun _ w ↦ w.act hl) (fun _ w ↦ w.act hl) ?_
  rintro _ ⟨k,t,hk,rfl⟩
  rw [Ker.act_smul, ← Ker.act_trans]
  exact restrict_int _ (fun i j ↦ (trans_size hk hl i j).mono hy) t

lemma Approx.trans [Finite P] (h : Approx x y a r) (g : Approx y z b e)
    (ha : 0 ≤ a) (hr : 0 ≤ r) {n : ℕ} (hy : (Nat.card y.I : ℝ) ≤ 2^n) :
    Approx x z (b * (a * ((n:ℝ)+1)^Nat.card P)) (e+b*(Nat.card y.I*r)) :=
  fun s ↦ (g s).bind (by positivity) (by positivity) fun _ hv ↦ approximate_act h hv hy

/-! ### Products -/

open NumberField
open scoped nonZeroDivisors

section
variable [NumberField K]

lemma scalar_whole [Finite I] (v : I → K) : ∃ s : K, s ≠ 0 ∧ Whole (s • v) := by
  obtain ⟨s,hs⟩ := IsLocalization.exist_integer_multiples_of_finite (𝓞 K)⁰ v
  refine ⟨s.val, ?_, fun i ↦ ?_⟩
  · exact fun h ↦ nonZeroDivisors.ne_zero s.property (Subtype.ext h)
  obtain ⟨x,e⟩ := hs i
  change IsIntegral ℤ (s.val • v i)
  exact (show (x:K) = _ from e) ▸ x.property

lemma small_some [Finite I] (v : I → K) : ∃ b, 1 ≤ b ∧ Small b v := by
  obtain ⟨b,h⟩ := (Set.finite_range (fun i : I × (K →+* ℂ) ↦ ‖i.2 (v i.1)‖)).bddAbove
  exact ⟨max 1 b, le_max_left _ _, fun i σ ↦ (h ⟨(i,σ),rfl⟩).trans (le_max_right ..)⟩

lemma approximate_pair (h : x.Supplies y) (z : Ten P K) (hc : 1 < c) (he : 0 < e) :
    ∀ᶠ N : ℕ in atTop, ∀ n ≤ N, ∀ m ≤ N,
      Approx (x^n * z^m) (y^n * z^m) (c^N) (e^N) := by
  obtain ⟨s, hs, hw⟩ := scalar_whole z.val
  obtain ⟨b, hb, hsmall⟩ := small_some (s • z).val
  have : 0 < b := by linarith
  filter_upwards [h.2 _ hc (e/b) (by positivity)] with N hN n hn m hm
  have H : Whole ((s • z)^m).val := Ten.Integral.pow (x := s • z) hw m
  have G := hsmall.pow_le hb hm
  rw [val_pow_smul] at H G
  exact ((hN n hn).mul_fixed (pow_ne_zero _ hs) H G).mono le_rfl
    (by rw [← mul_pow, div_mul_cancel₀ _ this.ne'])

end

end BSD.Flat.Lift

namespace BSD.Flat.Ten

open Filter Lift

/-! ### The supply preorder -/

variable {P K : Type} [Field K] {x y z : Ten P K}

lemma supplies_of_le [Finite P] (h : y ≤ x) : x.Supplies y := by
  refine ⟨NZ.of_le h, fun c hc e he ↦ ?_⟩
  filter_upwards [(cheap_succ.pow (Nat.card (x.I × y.I) * Nat.card P)).bound hc]
    with N hN n hn
  refine (restricted_power h n).mono (le_trans ?_ hN) (by positivity)
  gcongr

lemma Supplies.trans [Finite P] (h : x.Supplies y) (g : y.Supplies z) :
    x.Supplies z := by
  refine ⟨fun hz ↦ h.1 (g.1 hz), fun c hc e he ↦ ?_⟩
  obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt (Nat.card y.I : ℝ) (show (1:ℝ)<2 by norm_num)
  obtain ⟨a, ha, gap⟩ := rate_two hc
  have a0 : 0 < a := by linarith
  obtain ⟨b,b0,be⟩ := exists_between he
  filter_upwards [g.2 _ ha _ b0, h.2 _ ha (b/(a*2^d)) (by positivity),
    (digit_cost d (Nat.card P)).absorb (by positivity) gap, rate_gap 2 b0 be]
    with N gN hN cnt err n hn
  have hy := card_pow_le hd.le (one_le_pow₀ (by norm_num)) hn
  rw [← pow_mul] at hy
  refine ((hN n hn).trans (gN n hn) (by positivity) (by positivity) hy).mono ?_ ?_
  · rw [← mul_assoc, ← mul_pow, Nat.cast_mul, mul_comm]
    exact cnt
  · refine le_trans ?_ err
    rw [two_mul]
    refine add_le_add le_rfl ?_
    grw [hy]
    rw [← mul_assoc, pow_mul, ← mul_pow, ← mul_pow, mul_div_cancel₀ _ (by positivity)]

lemma Supplies.mul_right [NumberField K] (h : x.Supplies y) (z : Ten P K) :
    (x*z).Supplies (y*z) := by
  refine ⟨?_, fun c hc e he ↦ ?_⟩
  · rw [mul_nz, mul_nz]
    exact And.imp_left h.1
  filter_upwards [approximate_pair h z hc he] with N hN n hn
  exact (hN n hn n hn).iso (Iso.mulPow ..).symm (Iso.mulPow ..).symm

lemma Supplies.add_right [NumberField K] [Finite P] [Nonempty P]
    (h : x.Supplies y) (z : Ten P K) : (x+z).Supplies (y+z) := by
  refine ⟨?_, fun c hc e he ↦ ?_⟩
  · rw [add_nz, add_nz]
    exact Or.imp_left h.1
  obtain ⟨a,ha,gap⟩ := exists_between hc
  obtain ⟨b,b0,be⟩ := exists_between he
  have a0 : 0 < a := by linarith
  filter_upwards [approximate_pair h z ha b0,
    cheap_succ.absorb a0 gap, cheap_succ.absorb b0 be] with N hN cnt err n hn
  refine (approx_broadcast (I := Fin (n+1)) (isStack_add_pow x z n) (isStack_add_pow y z n)
    (by positivity) (fun i ↦ hN i (by omega) (n-i) (by omega))).mono ?_ ?_
  · rw [Nat.card_fin, Nat.cast_add, Nat.cast_one]
    exact le_trans (by gcongr) cnt
  · rw [Nat.card_fin, Nat.cast_add, Nat.cast_one]
    exact le_trans (by gcongr) err

end BSD.Flat.Ten

end OAI.NumberTheory.BirchSwinnertonDyer
