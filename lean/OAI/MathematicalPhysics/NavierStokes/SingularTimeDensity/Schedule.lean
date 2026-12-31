module

public import OAI.MathematicalPhysics.NavierStokes.SingularTimeDensity.Statement


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace SingularTimeDensity

open Filter Finset
open scoped Topology

@[expose] public section

/-- Bounded prefix averages (used with f nonnegative). -/
def Average (f : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ n, ∑ j ∈ range n, f j ≤ C * n

/-- A program `s`. Label viscosity a in band p, scale index k
and intended time window d. -/
structure Schedule where
  p : ℕ → ℤ
  a : ℕ → ℝ
  k : ℕ → ℕ
  d : ℕ → ℕ

lemma band_pos {q : ℤ} {ν : ℝ} (hν : ν ∈ band q) : 0 < ν :=
  lt_of_lt_of_le (by positivity) hν.1

namespace Schedule

/-- Gaps pay for shifts between space and time indices,
and in Band leave room to suppress the effects of all other blocks. -/
structure Valid (s : Schedule) (M : ℕ) : Prop where
  band (j) : s.a j ∈ band (s.p j)
  large (j) : M ≤ s.k j
  sync (j) : s.d j = (2 : ℤ) * s.k j + s.p j
  gaps {i j} (h : i < j) :
    4 * ((s.p i).natAbs + (s.p j).natAbs + M + 1) + s.k i ≤ s.k j
  charge : Average fun j => s.a j ^ 2

lemma Valid.mono {s M} (h : Valid s M) : StrictMono s.k := by
  intro i j hij
  have := h.gaps hij
  omega

lemma Valid.windows {s M} (h : Valid s M) : StrictMono s.d := by
  intro i j hij
  have := h.gaps hij
  have := h.sync i
  have := h.sync j
  omega

/-- Place hit windows for every label close to a query viscosity.
The desired bounds follow even if a finite beginning is ignored;
our singular sites need only tend to zero, not be exactly zero. -/
def Covers (s : Schedule) (θ : ℝ) (L U : ℝ → ℝ) : Prop :=
  ∃ c > 0, ∀ A : ℝ → Set ℕ,
    (∀ᶠ j in atTop, ∀ ν > 0, |s.a j / ν - 1| < θ → s.d j ∈ A ν) →
    SharesUniform A c L U

end Schedule

end

namespace Timetable

section Count


def charge (x : ℝ) (p : ℕ) : ℝ := if 2 ^ p ≤ x then 4 ^ p else 0

lemma charge_nonneg {x : ℝ} {p : ℕ} : 0 ≤ charge x p := by
  unfold charge
  split <;> positivity

lemma charge_le (x : ℝ) (n : ℕ) :
    ∑ p ∈ range n, charge x p ≤ 4 ^ n ∧
      ∑ p ∈ range n, charge x p ≤ 2 * x ^ 2 := by
  induction n with
  | zero => rw [sum_range_zero]; constructor <;> positivity
  | succ n ih =>
    rw [sum_range_succ, charge, pow_succ']
    split
    · rename_i h
      have he : 4 ^ n ≤ x ^ 2 := by
        rw [← show (2 : ℝ) ^ 2 = 4 by norm_num, pow_right_comm]
        exact pow_le_pow_left₀ (by positivity) h 2
      have ht := add_le_add ih.1 (le_refl ((4 : ℝ) ^ n))
      rw [← two_mul] at ht
      exact ⟨ht.trans (by gcongr; norm_num), ht.trans (by gcongr)⟩
    · rw [add_zero]
      exact ⟨ih.1.trans (le_mul_of_one_le_left (by positivity) (by norm_num)), ih.2⟩

def budget (z : ℕ → ℝ) (N p : ℕ) : ℝ :=
  (2 * ∑ k ∈ range N, charge (z k) p) / N

lemma budget_nonneg {z : ℕ → ℝ} (N p : ℕ) : 0 ≤ budget z N p :=
  div_nonneg (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => charge_nonneg)) (by positivity)

lemma budget_sum {z : ℕ → ℝ} (hz : Average fun k => z k ^ 2) :
    ∃ C, ∀ N n, ∑ p ∈ range n, budget z N p ≤ C := by
  obtain ⟨B, hB⟩ := hz
  have hB0 : 0 ≤ B := by simpa using (sum_nonneg fun _ _ => sq_nonneg _).trans (hB 1)
  refine ⟨2 * (2 * B), fun N n => ?_⟩
  unfold budget
  simp only [div_eq_mul_inv]
  rw [← sum_mul, ← div_eq_mul_inv, ← mul_sum, sum_comm]
  obtain rfl | hN := N.eq_zero_or_pos
  · rw [Nat.cast_zero, div_zero]
    positivity
  rw [div_le_iff₀ (by positivity)]
  calc
    _ ≤ 2 * ∑ k ∈ range N, 2 * (z k) ^ 2 :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => (charge_le _ _).2) (by norm_num)
    _ ≤ _ := by rw [← mul_sum, mul_assoc, mul_assoc]; gcongr; exact hB N

/-- Each eligible scale accounts for at most two windows (outside
the discarded prefix). -/
lemma eligible {p : ℕ} {A : Set ℕ} {z : ℕ → ℝ}
    (h : ∀ n ∈ A, p ≤ n → 2 ^ p ≤ z ((n - p) / 2)) (N : ℕ) :
    4 ^ p * fraction A N ≤ (4 ^ p * p) / N + budget z N p := by
  classical
  let S := (range N).filter (· ∈ A)
  let R := (range N).filter fun k => 2 ^ p ≤ z k
  have hS : S ⊆ range p ∪ (range 2 ×ˢ R).image (fun i => p + (i.1 + 2 * i.2)) := by
    intro n hn
    rw [mem_union, mem_range]
    obtain hn | hn' := lt_or_ge n p
    · exact .inl hn
    obtain ⟨hnN, hA⟩ := mem_filter.mp hn
    rw [mem_range] at hnN
    right
    refine mem_image.mpr ⟨((n - p) % 2, (n - p) / 2), ?_,
      by rw [Nat.mod_add_div, Nat.add_sub_of_le hn']⟩
    exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by decide)),
      mem_filter.mpr ⟨mem_range.mpr (by omega), h _ hA hn'⟩⟩
  have hc : #S ≤ p + 2 * #R := calc
    _ ≤ #(range p) + #(range 2 ×ˢ R) :=
      (card_le_card hS).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
    _ = _ := by rw [card_product, card_range, card_range]
  unfold budget fraction charge
  rw [← add_div, ← mul_div_assoc, ← sum_filter, sum_const, nsmul_eq_mul]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ (4 : ℝ) ^ p * (p + 2 * #R) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact_mod_cast hc
    _ = _ := by rw [mul_add, mul_comm _ (2 * _), mul_assoc]

/-- Multiply a shares lower bound by a weight. -/
lemma weighted {w a y : ℝ} (hw : 0 < w) (h : ∀ v < a, w * v ≤ y) : w * a ≤ y := by
  rw [← le_div_iff₀' hw]
  exact le_of_forall_lt_imp_le_of_dense (fun v hv => (le_div_iff₀' hw).mpr (h v hv))

/-- Subsequential limit of the common budgets. -/
lemma extract {X : ℕ → ℕ → ℝ} (hX : ∀ N p, 0 ≤ X N p)
    {C} (hC : ∀ N n, ∑ p ∈ range n, X N p ≤ C) :
    (∀ N p, X N p ≤ C) ∧
    ∃ y, Summable y ∧ ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
      ∀ p, Tendsto (fun i => X (φ i) p) atTop (𝓝 (y p)) := by
  have hub N p : X N p ≤ C :=
    le_trans (single_le_sum (fun i _ => hX N i) (mem_range.mpr (Nat.lt_succ_self _)))
      (hC N _)
  have hc : IsCompact {y : ℕ → ℝ | ∀ p, y p ∈ Set.Icc 0 C} :=
    isCompact_pi_infinite fun _ => isCompact_Icc
  obtain ⟨y, hY, φ, hφ, ht⟩ := hc.tendsto_subseq (x := X)
    (fun _ _ => ⟨hX _ _, hub _ _⟩)
  rw [tendsto_pi_nhds] at ht
  refine ⟨hub, y, ?_, φ, hφ.tendsto_atTop, ht⟩
  apply summable_of_sum_range_le (fun p => (hY p).1)
  intro n
  exact le_of_tendsto' (tendsto_finsetSum _ (fun p _ => ht p)) (fun _ => hC _ _)

/-- A common scale budget for possible windows forces Costs. -/
public theorem count {L U : ℝ → ℝ} {c : ℝ} (hc : 0 < c) {A : ℝ → Set ℕ}
    (hA : ∀ ν ≥ 1, Shares (A ν) (c * L ν) (c * U ν))
    {z : ℕ → ℝ} (hz : Average (fun k => z k ^ 2))
    (test : ∀ p : ℕ, ∀ ν ∈ band p, ∀ n ∈ A ν, p ≤ n → ν ≤ z ((n - p) / 2)) :
    Costs L U := by
  obtain ⟨C, hC⟩ := budget_sum hz
  obtain ⟨hub, y, hy, φ, hφ, ht⟩ := extract budget_nonneg hC
  have both (p : ℕ) (ν : ℝ) (hν : ν ∈ band p) :
      4 ^ p * (c * L ν) ≤ y p ∧ 4 ^ p * (c * U ν) ≤ C := by
    have hl : 2 ^ p ≤ ν := by simpa using hν.1
    obtain ⟨hL, hU⟩ := hA ν ((one_le_pow₀ (by norm_num)).trans hl)
    have hb := eligible (fun n hn hn' => hl.trans (test p ν hν n hn hn'))
    have he := tendsto_const_div_atTop_nhds_zero_nat ((4 : ℝ) ^ p * p)
    have hw : 0 < (4 : ℝ) ^ p := by positivity
    constructor
    · apply weighted hw
      intro v hv
      rw [← zero_add (y p)]
      apply ge_of_tendsto ((he.comp hφ).add (ht p))
      exact (hφ.eventually (hL v hv)).mono fun _ hv' =>
        (mul_le_mul_of_nonneg_left hv' hw.le).trans (hb _)
    · apply weighted hw
      intro v hv
      rw [← zero_add C]
      apply ge_of_tendsto_of_frequently (he.add_const C)
      exact (hU v hv).mono fun N hv' =>
        (mul_le_mul_of_nonneg_left hv' hw.le).trans
          ((hb N).trans (add_le_add le_rfl (hub N p)))
  refine ⟨⟨fun p => y p / (4 ^ p * c), ?_, ?_⟩, C / c, ?_⟩
  · refine (hy.div_const c).congr (fun p => ?_)
    field_simp
  · intro p ν hν
    rw [le_div_iff₀' (by positivity), mul_assoc]
    exact (both p ν hν).1
  · intro p ν hν
    rw [le_div_iff₀' hc, mul_left_comm]
    exact (both p ν hν).2

end Count

section Blocks


def block (t : ℕ) : Finset ℕ := Ico (2 ^ t) (2 ^ (t + 1))

/-- Raw (before normalization) per-label target rates. -/
structure Rates (L U : ℝ → ℝ) (r : ℕ → ℕ → ℝ) : Prop where
  lower (n : ℕ) : ∀ ν ∈ band n, ∀ t, L ν ≤ r t n
  upper (n : ℕ) : ∀ ν ∈ band n, ∃ᶠ t in atTop, U ν ≤ r t n
  background (n : ℕ) : ∃ b > 0, ∀ t, b ≤ r t n

/-- One infinite list realizing the floor quotas stage by stage. -/
structure Meets (r : ℕ → ℕ → ℝ) (θ c : ℝ) (p : ℕ → ℤ) (a : ℕ → ℝ) : Prop where
  band_mem (j) : a j ∈ band (p j)
  price (n : ℕ) : ∑ j ∈ range n, (4 : ℝ) ^ (p j).natAbs ≤ 4 * n
  quota (t : ℕ) (q : ℤ) : q.natAbs ≤ t → ∀ ν ∈ band q,
    ⌊2 ^ t * c * r t q.natAbs⌋₊ ≤ #((block t).filter fun j => |a j / ν - 1| < θ)

variable {L U : ℝ → ℝ} {θ : ℝ}

/-- Geometric background + everywhere lower targets + visiting upper targets.
Choose raw rates under a uniform finite budget; later normalize by a small
constant accounting also for the number of mesh points per band. -/
lemma rates (h : Costs L U) :
    ∃ r, Rates L U r ∧ ∃ C > 0, ∀ t, ∑ n ∈ range (t + 1), r t n * 4 ^ n ≤ C := by
  obtain ⟨⟨l, hs, hl⟩, B, hB⟩ := h
  let base (n : ℕ) := |4 ^ n * l n| + (1 / 2) ^ n
  let bonus (t n : ℕ) := if n = t.unpair.1 then |B| else 0
  have hb n : 0 < base n := by unfold base; positivity
  have hb' t n : base n ≤ base n + bonus t n :=
    le_add_of_nonneg_right (by unfold bonus; split <;> positivity)
  refine ⟨fun t n => (base n + bonus t n) / 4 ^ n, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro n ν hν t
    rw [le_div_iff₀' (by positivity)]
    calc
      _ ≤ 4 ^ n * l n := mul_le_mul_of_nonneg_left (hl _ _ hν) (by positivity)
      _ ≤ base n := (le_abs_self _).trans (le_add_of_nonneg_right (by positivity))
      _ ≤ _ := hb' t n
  · intro n ν hν
    refine frequently_atTop.mpr fun i => ⟨n.pair i, Nat.right_le_pair _ _, ?_⟩
    rw [le_div_iff₀' (by positivity)]
    simp only [bonus, Nat.unpair_pair, ↓reduceIte]
    exact (hB n ν hν).trans ((le_abs_self _).trans (le_add_of_nonneg_left (hb n).le))
  · intro n
    exact ⟨base n / 4 ^ n, div_pos (hb n) (by positivity), fun t =>
      div_le_div_of_nonneg_right (hb' t n) (by positivity)⟩
  · have hs' : Summable base :=
      hs.abs.add (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    refine ⟨max ((∑' n, base n) + |B|) 1, by positivity, fun t => ?_⟩
    simp only [div_mul_cancel₀ _ (pow_ne_zero _ (show (4 : ℝ) ≠ 0 by norm_num))]
    rw [sum_add_distrib]
    apply le_max_of_le_left
    apply add_le_add (hs'.sum_le_tsum _ fun n _ => (hb n).le)
    simp only [bonus, sum_ite_eq']
    split
    · exact le_rfl
    · positivity

/-- Fill slots with prescribed lower multiplicities and pad the
rest by a cheap label. -/
lemma distribute {I : Type} [DecidableEq I] {w : I → ℝ} {b : I} (hb : w b = 1)
    (S : Finset I) (T : Finset ℕ) (m : I → ℕ) (h : ∑ i ∈ S, m i ≤ #T) :
    ∃ f : ℕ → I, (∑ j ∈ T, w (f j)) ≤ #T + ∑ i ∈ S, m i * w i ∧
      ∀ i ∈ S, m i ≤ #(T.filter fun j => f j = i) := by
  induction S using Finset.induction_on generalizing T with
  | empty => exact ⟨fun _ => b, by simp [hb], by simp⟩
  | @insert i S hi ih =>
    rw [sum_insert hi] at h ⊢
    obtain ⟨R, hR, hm⟩ := exists_subset_card_eq (show m i ≤ #T by omega)
    obtain ⟨f, hw, hc⟩ := ih (T \ R) (by rw [card_sdiff_of_subset hR, hm]; omega)
    refine ⟨fun j => if j ∈ R then i else f j, ?_, ?_⟩
    · rw [← sum_sdiff hR]
      calc
        _ = ∑ j ∈ T \ R, w (f j) + ∑ _j ∈ R, w i := by
          congr 1
          · exact sum_congr rfl fun j hj => by simp only [ite_eq_right (mem_sdiff.mp hj).2]
          · exact sum_congr rfl fun j hj => by simp only [ite_eq_left hj]
        _ ≤ _ := by
          have hRT : (#(T \ R) : ℝ) ≤ #T := by exact_mod_cast card_le_card sdiff_subset
          rw [sum_const, hm, nsmul_eq_mul]
          rw [add_comm (m i * w i), ← add_assoc]
          exact add_le_add (hw.trans (add_le_add hRT le_rfl)) le_rfl
    · intro k hk
      obtain rfl | hk' := mem_insert.mp hk
      · rw [← hm]
        exact card_le_card fun j hj => mem_filter.mpr ⟨hR hj, ite_eq_left hj⟩
      · apply (hc k hk').trans
        refine card_le_card fun j hj => ?_
        obtain ⟨hj, he⟩ := mem_filter.mp hj
        obtain ⟨ht, hr⟩ := mem_sdiff.mp hj
        exact mem_filter.mpr ⟨ht, by simp only [ite_eq_right hr, he]⟩

/-- Allocate floored quotas when price budget suffices. -/
lemma floors {I : Type} [DecidableEq I] {w : I → ℝ} (hw : ∀ i, 1 ≤ w i)
    {b : I} (hb : w b = 1) (S : Finset I) (T : Finset ℕ) (q : I → ℝ)
    (hq : ∀ i, 0 ≤ q i) (h : ∑ i ∈ S, q i * w i ≤ #T) :
    ∃ f : ℕ → I, (∑ j ∈ T, w (f j)) ≤ 2 * #T ∧
      ∀ i ∈ S, ⌊q i⌋₊ ≤ #(T.filter fun j => f j = i) := by
  have h' : ∑ i ∈ S, ⌊q i⌋₊ * w i ≤ #T :=
    le_trans (sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (Nat.floor_le (hq i)) (zero_le_one.trans (hw i))) h
  have h'' : ∑ i ∈ S, (⌊q i⌋₊ : ℝ) ≤ #T :=
    le_trans (sum_le_sum fun i _ => le_mul_of_one_le_right (by positivity) (hw i)) h'
  obtain ⟨f, hf, hc⟩ := distribute hb S T _ (by exact_mod_cast h'')
  exact ⟨f, by rw [two_mul]; exact hf.trans (add_le_add le_rfl h'), hc⟩

/-- Pair bands of the same absolute index. Use the same relative mesh
in each, so the number of labels doesn't depend on the band. -/
lemma mesh (hθ : 0 < θ) :
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I)
      (p : ℕ × I → ℤ) (a : ℕ × I → ℝ),
      (∀ i, (p i).natAbs = i.1) ∧ (∀ i, a i ∈ band (p i)) ∧
      ∀ q : ℤ, ∀ ν ∈ band q, ∃ i : I, |a (q.natAbs, i) / ν - 1| < θ := by
  have ht : TotallyBounded (Set.Ico (1 : ℝ) 2) :=
    isCompact_Icc.totallyBounded.subset Set.Ico_subset_Icc_self
  obtain ⟨S, hS, hf, hv⟩ := Metric.finite_approx_of_totallyBounded ht θ hθ
  have near x (hx : x ∈ Set.Ico (1 : ℝ) 2) : ∃ y : S, |y.val - x| < θ := by
    obtain ⟨y, hy, hd⟩ := Set.mem_iUnion₂.mp (hv hx)
    rw [Metric.mem_ball, dist_comm, Real.dist_eq] at hd
    exact ⟨⟨y, hy⟩, hd⟩
  have mem (q : ℤ) (ν : ℝ) : ν ∈ band q ↔ ν / 2 ^ q ∈ Set.Ico (1 : ℝ) 2 := by
    unfold band
    rw [Set.mem_Ico, Set.mem_Ico, le_div_iff₀ (by positivity),
      div_lt_iff₀' (by positivity), zpow_add_one₀ (by norm_num), one_mul]
  let := hf.fintype
  obtain ⟨y₀, -⟩ := near 1 ⟨le_rfl, by norm_num⟩
  let p (i : ℕ × Bool × S) : ℤ := if i.2.1 then i.1 else -i.1
  refine ⟨Bool × S, inferInstance, ⟨true, y₀⟩, p, fun i => i.2.2.val * 2 ^ (p i), ?_, ?_, ?_⟩
  · rintro ⟨n, _ | _, y⟩ <;> simp [p]
  · intro i
    rw [mem, mul_div_cancel_right₀ _ (by positivity)]
    exact hS i.2.2.property
  · intro q ν hν
    let x := ν / 2 ^ q
    have hx := (mem q ν).mp hν
    obtain ⟨y, hy⟩ := near x hx
    let i := (decide (0 ≤ q), y)
    refine ⟨i, ?_⟩
    have hp : p (q.natAbs, i) = q := by
      simp only [p, i, decide_eq_true_eq]
      split <;> omega
    beta_reduce
    rw [hp, ← div_div_eq_mul_div]
    have hx0 : 0 < x := zero_lt_one.trans_le hx.1
    change |y.val / x - 1| < θ
    rw [div_sub_one hx0.ne', abs_div, abs_of_pos hx0, div_lt_iff₀ hx0]
    exact hy.trans_le (le_mul_of_one_le_right hθ.le hx.1)

lemma card_block (t : ℕ) : (#(block t) : ℝ) = 2 ^ t := by
  exact_mod_cast show #(block t) = 2 ^ t by rw [block, Nat.card_Ico, pow_succ]; omega

lemma prefixes {w : ℕ → ℝ} (hw : ∀ j, 0 ≤ w j) (h0 : w 0 = 1)
    (hs : ∀ t, ∑ j ∈ block t, w j ≤ 2 * #(block t)) (n : ℕ) :
    ∑ j ∈ range n, w j ≤ 4 * n := by
  have stage (t : ℕ) : ∑ j ∈ range (2 ^ t), w j ≤ 2 * 2 ^ t := by
    induction t with
    | zero => simp [h0]
    | succ t ih =>
      have hle : 2 ^ t ≤ 2 ^ t.succ := by rw [pow_succ]; omega
      rw [← sum_range_add_sum_Ico _ hle]
      exact (add_le_add ih (hs t)).trans (by rw [card_block, pow_succ', ← two_mul])
  obtain rfl | hn := n.eq_zero_or_pos
  · simp
  have hn' : n ≤ 2 ^ (Nat.log 2 n).succ := (Nat.lt_pow_succ_log_self (by decide) _).le
  have hn'' : (2 : ℝ) ^ (Nat.log 2 n) ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 hn.ne'
  calc
    _ ≤ ∑ j ∈ range (2 ^ (Nat.log 2 n).succ), w j :=
      sum_le_sum_of_subset_of_nonneg (range_mono hn') (fun j _ _ => hw j)
    _ ≤ _ := (stage _).trans (by
      rw [pow_succ', ← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num]
      exact mul_le_mul_of_nonneg_left hn'' (by norm_num))

/-- Realize generic per-label quotas with finite multiplicity per n.
At stage t we only schedule the first t+1 groups of labels. -/
lemma blocks (I : Type) [Fintype I] [Nonempty I] [DecidableEq I]
    {r : ℕ → ℕ → ℝ} (hr : ∀ t n, 0 ≤ r t n) {C} (hC : 0 < C)
    (hs : ∀ t, ∑ n ∈ range (t + 1), r t n * 4 ^ n ≤ C) :
    ∃ c > 0, ∃ f : ℕ → ℕ × I, (∀ n, ∑ j ∈ range n, (4 : ℝ) ^ (f j).1 ≤ 4 * n) ∧
      ∀ (t n : ℕ) (i : I), n ≤ t →
        ⌊2 ^ t * c * r t n⌋₊ ≤ #((block t).filter fun j => f j = (n, i)) := by
  let D : ℝ := Fintype.card I
  have hD : 0 < D := Nat.cast_pos.mpr Fintype.card_pos
  let c := (D * C)⁻¹
  have hc : 0 < c := inv_pos.mpr (mul_pos hD hC)
  let b : ℕ × I := (0, Classical.ofNonempty)
  let w (i : ℕ × I) : ℝ := 4 ^ i.1
  have hw i : 1 ≤ w i := one_le_pow₀ (by norm_num)
  have hb : w b = 1 := pow_zero _
  let S (t : ℕ) := range (t + 1) ×ˢ (univ : Finset I)
  let q (t : ℕ) (i : ℕ × I) := 2 ^ t * c * r t i.1
  have hq t i : 0 ≤ q t i := mul_nonneg (by positivity) (hr _ _)
  have budget t : ∑ i ∈ S t, q t i * w i ≤ #(block t) := by
    rw [card_block, sum_product]
    calc
      _ = D * (2 ^ t * (c * ∑ n ∈ range (t + 1), r t n * 4 ^ n)) := by
        simp only [q, w, D, sum_const, card_univ, nsmul_eq_mul, mul_sum, mul_assoc]
      _ ≤ D * (2 ^ t * (c * C)) := by gcongr; exact hs t
      _ = _ := by unfold c; field_simp
  choose f hs' hquota using fun t => floors hw hb _ _ _ (hq t) (budget t)
  let g j := if j = 0 then b else f (Nat.log 2 j) j
  have agree t j (hj : j ∈ block t) : g j = f t j := by
    obtain ⟨hj, hj'⟩ := mem_Ico.mp hj
    have hpos : 0 < j := lt_of_lt_of_le (by positivity) hj
    rw [show g j = _ from ite_eq_right hpos.ne', Nat.log_eq_of_pow_le_of_lt_pow hj hj']
  refine ⟨c, hc, g, ?_, ?_⟩
  · apply prefixes (fun j => zero_le_one.trans (hw (g j)))
    · rw [show g 0 = b from ite_eq_left rfl, hb]
    · intro t
      exact le_of_eq_of_le (sum_congr rfl fun j hj =>
        congrArg w (agree t j hj)) (hs' t)
  · intro t n i hn
    have hi : (n, i) ∈ S t := by simp [S, Nat.lt_succ_of_le hn]
    apply (hquota t _ hi).trans
    refine card_le_card fun j hj => ?_
    obtain ⟨hj, he⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨hj, (agree t j hj).trans he⟩

theorem list (h : Costs L U) (hθ : 0 < θ) :
    ∃ r, Rates L U r ∧ ∃ c > 0, ∃ p a, Meets r θ c p a := by
  classical
  obtain ⟨r, hr, C, hC, hs⟩ := rates h
  obtain ⟨I, _, _, p, a, hp, ha, hv⟩ := mesh hθ
  have hpos t n : 0 ≤ r t n := by
    obtain ⟨b, hb, hl⟩ := hr.background n
    exact hb.le.trans (hl t)
  obtain ⟨c, hc, f, hf, hq⟩ := blocks I hpos hC hs
  refine ⟨r, hr, c, hc, p ∘ f, a ∘ f, fun _ => ha _, ?_, ?_⟩
  · simpa only [Function.comp_apply, hp] using hf
  · intro t q hqt ν hν
    obtain ⟨i, hi⟩ := hv q ν hν
    apply (hq t _ i hqt).trans
    refine card_le_card fun j hj => ?_
    obtain ⟨hj, he⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨hj, by simpa only [Function.comp_apply, he] using hi⟩

end Blocks

section Tours


variable {L U : ℝ → ℝ} {θ c : ℝ} {r : ℕ → ℕ → ℝ} {p : ℕ → ℤ} {a : ℕ → ℝ}

lemma price_sq {q : ℤ} {ν : ℝ} (hν : ν ∈ band q) :
    ν ^ 2 ≤ 4 * 4 ^ q.natAbs := by
  have he : ν ≤ (2 : ℝ) ^ ((q.natAbs : ℤ) + 1) :=
    hν.2.le.trans (zpow_right_mono₀ (by norm_num) (by omega))
  rw [zpow_add_one₀ (by norm_num), zpow_natCast] at he
  apply (pow_le_pow_left₀ (band_pos hν).le he 2).trans
  rw [mul_pow, pow_right_comm, mul_comm]
  norm_num

/-- Make a schedule from the list. The scale index is the center of a
wide slot; slot widths pay the fixed and both neighboring band gaps.
The price bound controls the running clock. -/
lemma stamp (h : Meets r θ c p a) (M : ℕ) :
    ∃ s : Schedule, s.Valid M ∧ Meets r θ c s.p s.a ∧
      ∃ D : ℕ, 0 < D ∧ ∀ t, ∀ j ∈ block t, s.d j < D * 2 ^ t := by
  let slot i := M + ((p i).natAbs + 1)
  let w j := ∑ i ∈ range j, slot i
  let k j := 4 * (w j + w (j + 1))
  let d j := (2 * (k j : ℤ) + p j).toNat
  have step j : w (j + 1) = w j + (M + ((p j).natAbs + 1)) := sum_range_succ ..
  have mono : Monotone w :=
    monotone_nat_of_le_succ (by intro j; rw [step]; exact Nat.le_add_right ..)
  have hav : Average (fun j => a j ^ 2) := by
    refine ⟨4 * 4, fun n => ?_⟩
    apply (sum_le_sum fun j _ => price_sq (h.band_mem j)).trans
    rw [← mul_sum, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.price n) (by norm_num)
  have bound n : w n ≤ (M + 4) * n := by
    unfold w slot
    rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_comm n M, add_mul]
    refine Nat.add_le_add_left ?_ _
    calc
      _ ≤ ∑ i ∈ range n, 4 ^ (p i).natAbs :=
        sum_le_sum fun _ _ => Nat.lt_pow_self (by decide)
      _ ≤ _ := by exact_mod_cast h.price n
  have center j : M ≤ k j ∧ (d j : ℤ) = 2 * (k j : ℤ) + p j ∧ d j < 16 * w (j + 1) := by
    unfold d k
    rw [step]
    omega
  refine ⟨⟨p, a, k, d⟩, ⟨h.band_mem, fun j => (center j).1, fun j => (center j).2.1,
    ?_, hav⟩, h, 16 * ((M + 4) * 2), by positivity, ?_⟩
  · intro i j hij
    change 4 * ((p i).natAbs + (p j).natAbs + M + 1) + k i ≤ k j
    unfold k
    have := mono (show i + 1 ≤ j from hij)
    have := step i
    have := step j
    omega
  · intro t j hj
    rw [mul_assoc, mul_assoc, ← pow_succ']
    exact (center j).2.2.trans_le (Nat.mul_le_mul_left _
      ((mono (mem_Ico.mp hj).2).trans (bound _)))

/-- Transfer eventual/frequent through blocks. -/
lemma transfer {b : ℕ → ℕ} (hb : StrictMono b) (P Q : ℕ → Prop)
    (h : ∀ᶠ t in atTop, P t → ∀ N, b t ≤ N → N < b (t + 1) → Q N) :
    ((∀ᶠ t in atTop, P t) → ∀ᶠ N in atTop, Q N) ∧
    ((∃ᶠ t in atTop, P t) → ∃ᶠ N in atTop, Q N) := by
  constructor
  · intro hp
    obtain ⟨t, ht⟩ := eventually_atTop.1 (hp.and h)
    filter_upwards [eventually_ge_atTop (b t)] with N hN
    let S := {s | b s ≤ N}
    have hS : BddAbove S := ⟨N, fun s hs => (hb.id_le s).trans hs⟩
    obtain ⟨hp', h'⟩ := ht (sSup S) (le_csSup hS hN)
    exact h' hp' N (Nat.sSup_mem ⟨t, hN⟩ hS)
      (lt_of_not_ge fun he => (Nat.not_succ_le_self _) (le_csSup hS he))
  · intro hp
    exact hb.tendsto_atTop.frequently ((hp.and_eventually h).mono fun t ⟨pt, ht⟩ =>
      ht pt _ le_rfl (hb (Nat.lt_succ_self _)))

lemma compact_lower (A : ℝ → Set ℕ)
    (h : ∀ p : ℤ, ∃ b > 0, ∀ᶠ N in atTop, ∀ ν ∈ band p, b ≤ fraction (A ν) N)
    (K : Set ℝ) (hK : IsCompact K) (hne : K.Nonempty) (hpos : K ⊆ Set.Ioi 0) :
    ∃ b > 0, ∀ᶠ N in atTop, ∀ ν ∈ K, b ≤ fraction (A ν) N := by
  obtain ⟨x, hx, hlo⟩ := hK.exists_isMinOn hne continuousOn_id
  obtain ⟨y, hy, hhi⟩ := hK.exists_isMaxOn hne continuousOn_id
  have banded {ν} (hν : ν ∈ K) : ∃ p, ν ∈ band p :=
    exists_mem_Ico_zpow (hpos hν) (by norm_num)
  have order {p q ν μ} (hp : ν ∈ band p) (hq : μ ∈ band q) (hle : ν ≤ μ) : p ≤ q := by
    by_contra! hqp
    exact ((hp.1.trans hle).trans_lt hq.2).not_ge
      (zpow_right_mono₀ (by norm_num) (by omega))
  obtain ⟨p, hp⟩ := banded hx
  obtain ⟨q, hq⟩ := banded hy
  choose b hb ht using h
  obtain ⟨i, -, hmin⟩ := (Icc p q).exists_min_image b
    (nonempty_Icc.mpr (order hp hq (hlo hy)))
  refine ⟨b i, hb i, ?_⟩
  filter_upwards [(eventually_all_finset (Icc p q)).mpr fun j _ => ht j] with N hN ν hν
  obtain ⟨j, hj⟩ := banded hν
  have hj' : j ∈ Icc p q := mem_Icc.mpr ⟨order hp hj (hlo hν), order hj hq (hhi hν)⟩
  exact (hmin j hj').trans (hN j hj' ν hj)

/-- Density guaranteed throughout a band when the rate reaches x.
We count matches in block t (list indices) for window prefixes between
D·2^t and D·2^(t+1): they already include *all* the corresponding
scheduled windows. Pay one floor error from the strict target margin. -/
lemma readout {s : Schedule} (h : Meets r θ c s.p s.a) (hc : 0 < c)
    (hm : StrictMono s.d) {D : ℕ} (hD : 0 < D)
    (hd : ∀ t, ∀ j ∈ block t, s.d j < D * 2 ^ t)
    {A : ℝ → Set ℕ}
    (hA : ∀ᶠ j in atTop, ∀ ν > 0, |s.a j / ν - 1| < θ → s.d j ∈ A ν)
    (q : ℤ) (x z : ℝ) (hz : z < c / (D * 2) * x) :
    ∀ᶠ t in atTop, x ≤ r t q.natAbs →
      ∀ N, D * 2 ^ t ≤ N → N < D * 2 ^ (t + 1) →
        ∀ ν ∈ band q, z ≤ fraction (A ν) N := by
  classical
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 hA
  rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)] at hz
  have hδ : 0 < c * x - z * (D * 2) := sub_pos.mpr hz
  have margin :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).atTop_mul_const hδ
  filter_upwards [eventually_ge_atTop j₀, eventually_ge_atTop q.natAbs,
    margin.eventually (eventually_ge_atTop 1)] with t ht₀ ht hmargin hx N hlo hhi ν hν
  have hN : 0 < N := lt_of_lt_of_le (by positivity) hlo
  have hN' : (N : ℝ) ≤ D * 2 ^ (t + 1) := by exact_mod_cast hhi.le
  unfold fraction
  apply le_trans _ (div_le_div_of_nonneg_left (by positivity) (by positivity) hN')
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ 2 ^ t * c * x - 1 := by
      rw [le_sub_comm, pow_succ, mul_left_comm (D : ℝ), mul_left_comm z, mul_assoc _ c, ← mul_sub]
      exact hmargin
    _ ≤ 2 ^ t * c * r t q.natAbs - 1 :=
      sub_le_sub (mul_le_mul_of_nonneg_left hx (by positivity)) le_rfl
    _ ≤ ⌊2 ^ t * c * r t q.natAbs⌋₊ := (Nat.sub_one_lt_floor _).le
    _ ≤ _ := by
      refine Nat.cast_le.mpr ((h.quota t q ht ν hν).trans ?_)
      refine card_le_card_of_injOn s.d (fun j hj => ?_) hm.injective.injOn
      obtain ⟨hjb, hnear⟩ := mem_filter.mp hj
      have hj' : j₀ ≤ j := ht₀.trans (Nat.lt_two_pow_self.le.trans (mem_Ico.mp hjb).1)
      exact mem_filter.mpr ⟨mem_range.mpr ((hd t j hjb).trans_le hlo),
        hj₀ j hj' ν (band_pos hν) hnear⟩

/-- Scheduling with target densities, given Costs. -/
public theorem allocate (h : Costs L U) (M) (hθ : 0 < θ) :
    ∃ s : Schedule, s.Valid M ∧ s.Covers θ L U := by
  obtain ⟨r, hr, c, hc, p, a, hl⟩ := list h hθ
  obtain ⟨s, hs, hl', D, hD, hd⟩ := stamp hl M
  refine ⟨s, hs, c / (D * 2), by positivity, ?_⟩
  intro A hA
  have hb : StrictMono (fun t : ℕ => D * 2 ^ t) := fun _ _ hij =>
    Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by decide) hij) hD
  have both q x z hz := transfer hb (fun t => x ≤ r t q.natAbs)
    (fun N => ∀ ν ∈ band q, z ≤ fraction (A ν) N) (readout hl' hc hs.windows hD hd hA q x z hz)
  refine ⟨?_, ?_, compact_lower A ?_⟩
  · intro n ν hν z hz
    exact (both n _ z hz).1 (.of_forall (hr.lower n ν hν))
  · intro n ν hν z hz
    exact (both n _ z hz).2 (hr.upper n ν hν)
  · intro q
    obtain ⟨b, hb, hpos⟩ := hr.background q.natAbs
    obtain ⟨z, hz, hz'⟩ := exists_between (show 0 < c / (D * 2) * b by positivity)
    exact ⟨z, hz, (both q b z hz').1 (.of_forall hpos)⟩

end Tours

end Timetable

end SingularTimeDensity

end

end OAI.MathematicalPhysics.NavierStokes
