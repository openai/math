module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Protocol.Fee
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Protocol.Bundle
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Protocol.Bucket
import Mathlib.Data.Fintype.Perm


noncomputable section


namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P2.Protocol.Dist

open Classical Finset Real

variable {α : Type} [Fintype α] (p : Dist α)

/-- The type class; for convenience use the empirical measure criterion. -/
abbrev Words (n : ℕ) :=
  { x : Fin n → α // ∀ f, ∑ j, f (x j) = n * p.avg f }

lemma writes (n : ℕ) (c : α → ℕ) (hc : ∀ a, (c a : ℝ) = n * p.mass a) :
    Nonempty (p.Words n) := by
  have e : Fin n ≃ (Σ a : α, Fin (c a)) := by
    refine Fintype.equivOfCardEq ?_
    simp only [Fintype.card_fin, Fintype.card_sigma]
    have h : (n : ℝ) = ∑ a, (c a : ℝ) := by simp [hc, ← mul_sum, total]
    exact_mod_cast h
  refine ⟨⟨fun j => (e j).1, fun f => ?_⟩⟩
  rw [e.sum_comp (fun a => f a.1), Fintype.sum_sigma]
  simp [hc, avg, mul_sum, mul_assoc]

variable {p} {n : ℕ}

def permute (σ : Equiv.Perm (Fin n)) (x : p.Words n) : p.Words n :=
  ⟨fun j => x.val (σ j), fun f => (Equiv.sum_comp σ (fun j => f (x.val j))).trans (x.property f)⟩

def weave (σ : Equiv.Perm (Fin n)) : Equiv.Perm (p.Words n) where
  toFun := permute σ
  invFun := permute σ.symm
  left_inv x := Subtype.ext (funext fun _ => congrArg x.val (σ.apply_symm_apply _))
  right_inv x := Subtype.ext (funext fun _ => congrArg x.val (σ.symm_apply_apply _))

abbrev At (x : p.Words n) (a : α) := { j // x.val j = a }

lemma here (x : p.Words n) (a : α) :
    (Fintype.card (At x a) : ℝ) = n * p.mass a := by
  rw [Fintype.card_subtype]
  simpa [avg] using x.property (fun b => if b = a then 1 else 0)

private lemma same (x y : p.Words n) (a : α) :
    Fintype.card (At x a) = Fintype.card (At y a) := by
  exact_mod_cast (here x a).trans (here y a).symm

private def sortPerm (x y : p.Words n) :
    (∀ a, At y a ≃ At x a) ≃ { σ // weave σ x = y } where
  toFun e := ⟨Equiv.ofFiberEquiv e, Subtype.ext (funext (Equiv.ofFiberEquiv_map e))⟩
  invFun σ a := σ.val.subtypeEquiv fun j => by
    have eq : x.val (σ.val j) = y.val j := congrArg (fun z => z.val j) σ.property
    rw [eq]
  left_inv e := by
    funext a
    apply Equiv.ext
    rintro ⟨j, rfl⟩
    exact Subtype.ext rfl
  right_inv σ := Subtype.ext (Equiv.ext fun _ => rfl)

lemma shuffled (x y : p.Words n) : ∃ σ, weave σ x = y := by
  let z := sortPerm x y (fun a => Fintype.equivOfCardEq (same y x a))
  exact ⟨z.val, z.property⟩

lemma multinomial (x : p.Words n) :
    n.factorial = Fintype.card (p.Words n) * ∏ a, (Fintype.card (At x a)).factorial := by
  let f : Equiv.Perm (Fin n) → p.Words n := fun σ => weave σ x
  calc
    _ = Fintype.card (Equiv.Perm (Fin n)) := by rw [Fintype.card_perm, Fintype.card_fin]
    _ = ∑ y, Fintype.card { σ // f σ = y } := by
      rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv f)]
    _ = _ := by
      rw [← card_univ, ← smul_eq_mul, ← sum_const]
      refine sum_congr rfl fun y _ => ?_
      rw [Fintype.card_congr (sortPerm x y).symm, Fintype.card_pi]
      refine prod_congr rfl fun a _ => ?_
      rw [Fintype.card_equiv (Fintype.equivOfCardEq (same y x a)), same y x a]

/-- The leading log-Stirling estimate, by increments. -/
private lemma stirling (hn : 0 < n) :
    n * (log n - 1) ≤ log n.factorial ∧
    log n.factorial ≤ n * (log n - 1) + (1 + log n) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have nh : 0 < n := hn
    have h (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
        (log y - log x) * x ≤ y - x := by
      rw [← log_div hy.ne' hx.ne', ← le_div_iff₀ hx, sub_div, div_self hx.ne']
      exact log_le_sub_one_of_pos (by positivity)
    rw [Nat.factorial_succ, Nat.cast_mul, log_mul (by positivity) (by positivity)]
    push_cast
    constructor
    · linarith [h n (n+1) (by positivity) (by positivity)]
    · linarith [h (n+1) n (by positivity) (by positivity)]

variable (p n)

lemma count_lower [Nonempty (p.Words n)] (hn : 0 < n) :
    n * p.cost ⊥ - Fintype.card α * (1 + log n) ≤ log (Fintype.card (p.Words n)) := by
  let x : p.Words n := Classical.ofNonempty
  let c a := Fintype.card (At x a)
  have local_est (a : α) :
      log (c a).factorial ≤
      n * (log n - 1) * p.mass a - n * (p.mass a * (-log (p.mass a))) + (1 + log n) := by
    have cm : (c a : ℝ) = n * p.mass a := here x a
    have cp : 0 < (c a : ℝ) := cm.symm ▸ mul_pos (by positivity) (p.pos a)
    have cl : log (c a) ≤ log n :=
      log_le_log cp (cm.trans_le (mul_le_of_le_one_right (by positivity) (p.mass_le_one a)))
    refine (stirling (Nat.cast_pos.mp cp)).2.trans (add_le_add ?_ (by linarith))
    rw [cm, log_mul (by positivity) (p.pos a).ne']
    exact (by ring : _ = _).le
  have est := sum_le_sum (s := univ) fun a _ => local_est a
  rw [sum_add_distrib, sum_sub_distrib, sum_const, ← mul_sum, total, ← mul_sum,
      card_univ, nsmul_eq_mul] at est
  have low := (stirling hn).1
  rw [multinomial x, Nat.cast_mul, Nat.cast_prod,
      log_mul (Nat.cast_pos.mpr Fintype.card_pos).ne' (prod_pos fun _ _ => by positivity).ne',
      log_prod (by intros; positivity)] at low
  rw [cost_bot, entropy]
  linarith

lemma count_upper [Nonempty (p.Words n)] :
    log (Fintype.card (p.Words n)) ≤ n * p.cost ⊥ := by
  let z := exp (-(n * p.cost ⊥))
  have h (x : p.Words n) : (p.block n).mass x.val = z := by
    rw [← log_injOn_pos.eq_iff ((p.block n).pos _) (exp_pos _)]
    rw [log_exp, cost_bot]
    change log (∏ i, p.mass (x.val i)) = _
    rw [log_prod (fun _ _ => (p.pos _).ne'), ← neg_inj, neg_neg, ← sum_neg_distrib]
    exact x.property (fun a => -log (p.mass a))
  have g : Fintype.card (p.Words n) * z ≤ 1 := calc
    _ = ∑ x ∈ univ.image (fun x : p.Words n => x.val), (p.block n).mass x := by
      rw [sum_image Subtype.val_injective.injOn]
      simp [h]
    _ ≤ 1 := (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => ((p.block n).pos _).le)).trans (p.block n).total.le
  rw [log_le_iff_le_exp (Nat.cast_pos.mpr Fintype.card_pos)]
  rwa [show z = exp _ from rfl, exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)] at g

end BSD.P2.Protocol.Dist


namespace BSD.P2.Protocol

open Classical Finset Real

/- A family of shuffles indexed by G. Symmetry: the list of destinations
is independent (up to permutation) of the starting point. -/

variable {G A T : Type} [Fintype G] [Nonempty G] [Fintype A] [Fintype T]
  (move : G → Equiv.Perm A)
  (symm : ∀ a b : A, ∃ e : Equiv.Perm G, ∀ g, (move g) a = (move (e g)) b)
  (f : T ↪ A)

include symm

private lemma chance (a : A) :
    (Dist.uniform G).pr (fun g => ∃ t, f t = (move g) a) =
    (Fintype.card T : ℝ) / Fintype.card A := by
  let r := Dist.uniform G
  generalize heq : (fun b => ∃ t, f t = b) = ok
  rw [show (fun g => ∃ t, f t = (move g) a) = (fun g => ok ((move g) a)) by rw [← heq]]
  have same b : r.pr (fun g => ok ((move g) a)) = r.pr (fun g => ok ((move g) b)) := by
    obtain ⟨e,he⟩ := symm a b
    unfold Dist.pr event
    exact Fintype.sum_equiv e _ _ fun g => by simp only [he g]; rfl
  have tally g :
      (∑ b, if ok ((move g) b) then r.mass g else 0) = Fintype.card T * r.mass g := by
    rw [Equiv.sum_comp (move g) (fun b => if ok b then r.mass g else 0)]
    rw [← sum_filter, show univ.filter ok = univ.map f by subst ok; ext; simp]
    rw [sum_const, card_map, card_univ, nsmul_eq_mul]
  have : Nonempty A := ⟨a⟩
  rw [eq_div_iff (Nat.cast_pos.mpr Fintype.card_pos).ne', mul_comm,
      ← nsmul_eq_mul, ← card_univ, ← sum_const]
  rw [sum_congr rfl (fun b _ => same b)]
  unfold Dist.pr event
  rw [sum_comm]
  refine (sum_congr rfl fun g _ => tally g).trans ?_
  rw [← mul_sum, Dist.total, mul_one]

/-- Cover by random independent trials indexed by K. -/
lemma random_cover (K : Type) [Fintype K] [Nonempty A]
    (bound : log (Fintype.card A) <
      Fintype.card K * ((Fintype.card T : ℝ) / Fintype.card A)) :
    ∃ list : K → G, ∀ a : A, ∃ k : K, ∃ t, f t = (move (list k)) a := by
  let p := Dist.uniform G
  let P := Dist.pi fun _ : K => p
  let s := (Fintype.card T : ℝ) / Fintype.card A
  let hit a g := ∃ t, f t = (move g) a
  let miss a (l : K → G) := ∀ k : K, ¬hit a (l k)
  have fail a : P.pr (miss a) ≤ exp (-(Fintype.card K * s)) := by
    have small : p.pr (fun g => ¬hit a g) ≤ exp (-s) := by
      refine le_trans ?_ (add_one_le_exp ..)
      rw [neg_add_eq_sub, le_sub_iff_add_le]
      have e : p.pr (hit a) = s := chance move symm f a
      rw [← e, Dist.pr, Dist.pr, event, event, ← sum_add_distrib, ← p.total]
      exact sum_le_sum fun g _ => by by_cases h : hit a g <;> simp [h]
    unfold P miss
    rw [Dist.pr_pi _ (fun _ g => ¬hit a g), ← mul_neg, exp_nat_mul]
    simpa using prod_le_prod₀ (s := (univ : Finset K))
      (fun _ _ => Dist.pr_nonneg ..) (fun _ _ => small)
  have low : P.pr (fun l => ∃ a, miss a l) < 1 := by
    refine lt_of_le_of_lt ((P.pr_exists miss).trans (sum_le_sum fun a _ => fail a)) ?_
    rw [sum_const, card_univ, nsmul_eq_mul, exp_neg, ← div_eq_mul_inv, div_lt_one (exp_pos _)]
    exact (log_lt_iff_lt_exp (Nat.cast_pos.mpr Fintype.card_pos)).mp bound
  change ∃ l : K → G, ∀ a, ∃ k, hit a (l k)
  by_contra! bad
  rw [P.pr_congr (fun l => iff_true_intro (bad l)), P.pr_true] at low
  exact lt_irrefl _ low

end BSD.P2.Protocol


namespace BSD.P2.Protocol.Dist

open Classical Finset Real

/-! ## Lengths in bits -/

section
variable {α : Type} [Fintype α] (p : Dist α) (n : ℕ)

def payload := ⌊log (Fintype.card (p.Words n)) / log 2⌋₊

def header :=
  ⌈((Fintype.card α + 2 : ℝ) * (1 + log n) + p.cost ⊥) / log 2⌉₊

def codeLen (H Y : Setoid α) := ⌈n * p.fee H Y / log 2⌉₊

private lemma embed [Nonempty (p.Words n)] :
    Nonempty (Bits (p.payload n) ↪ p.Words n) := by
  apply Function.Embedding.nonempty_of_card_le
  rw [card_bits, ← Nat.cast_le (α := ℝ), Nat.cast_pow, Nat.cast_ofNat,
    ← log_le_log_iff (by positivity) (Nat.cast_pos.mpr Fintype.card_pos), log_pow,
    ← le_div_iff₀ (log_pos (by norm_num : (1 : ℝ) < 2))]
  exact Nat.floor_le (div_nonneg (log_nonneg (by exact_mod_cast Fintype.card_pos))
    (log_nonneg (by norm_num)))

private lemma encode (H Y : Setoid α) :
    ∃ enc : p.Words n → Bits (p.codeLen n H Y), ∀ x z : p.Words n,
      (∀ j, H (x.val j) (z.val j)) →
      (enc x = enc z ↔ ∀ j, Y (x.val j) (z.val j)) := by
  obtain ⟨enc,h⟩ := (p.block n).bucket (many n H) (many n Y) (p.codeLen n H Y)
  have good (x : p.Words n) : (p.block n).info (many n H) (many n Y) x.val ≤
      p.codeLen n H Y * log 2 := by
    rw [info_block, x.property, avg_info]
    exact (div_le_iff₀ (log_pos (by norm_num))).mp (Nat.le_ceil _)
  exact ⟨fun x => enc x.val, fun x z => h _ _ (good x) (good z)⟩

private lemma trials (hn : 0 < n) [Nonempty (p.Words n)]
    {m : ℝ} (m0 : 0 < m) (mle : log m ≤ n * p.cost ⊥) :
    log m < Fintype.card (Bits (p.header n)) *
      ((Fintype.card (p.Words n) : ℝ) / m) := by
  have big : (Fintype.card α + 2 : ℝ) * (1 + log n) + p.cost ⊥ ≤ p.header n * log 2 :=
    (div_le_iff₀ (log_pos (by norm_num))).mp (Nat.le_ceil _)
  have low := p.count_lower n hn
  have nl : 0 ≤ log n := log_nonneg (by exact_mod_cast hn)
  rw [card_bits, Nat.cast_pow, Nat.cast_ofNat]
  calc
    _ ≤ n * p.cost ⊥ := mle
    _ < exp (log n + p.cost ⊥) := by
      rw [exp_add, exp_log (by positivity)]
      exact mul_lt_mul_of_pos_left (by linarith [add_one_le_exp (p.cost ⊥)]) (by positivity)
    _ ≤ _ := by
      have cx : (0 : ℝ) < Fintype.card (p.Words n) := Nat.cast_pos.mpr Fintype.card_pos
      rw [← log_le_log_iff (exp_pos _) (by positivity), log_exp,
          log_mul (by positivity) (by positivity), log_pow, log_div cx.ne' m0.ne']
      linarith

end

variable {I O : Type} [Fintype I] [DecidableEq I]
  {X : I → Type} [∀ i, Fintype (X i)] (P : ∀ i, Dist (X i)) (n : ℕ)

/-! ## Product of input type classes, and the joint type class -/

private abbrev Rows := ∀ i, (P i).Words n

private def rows : (pi P).Words n ↪ Rows P n where
  toFun x i := ⟨fun j => x.val j i, fun f => by
    rw [x.property (fun z => f (z i)), (pi P).avg_map (fun z => z i) (P i)
      (fun b => (pr_apply P i (· = b)).trans ((P i).pr_single _))]⟩
  inj' _ _ h := Subtype.ext (funext fun j => funext fun i =>
    congrArg (fun y : Rows P n => (y i).val j) h)

lemma has_column (h : Nonempty ((pi P).Words n)) (i : I) :
    Nonempty ((P i).Words n) := h.map (fun x => rows P n x i)

private abbrev Moves (I : Type) (n : ℕ) := I → Equiv.Perm (Fin n)

private def move (σ : Moves I n) : Equiv.Perm (Rows P n) :=
  Equiv.piCongrRight (fun i => weave (σ i))

omit [Fintype I] [DecidableEq I] in
private lemma shuffles (a b : Rows P n) :
    ∃ e : Equiv.Perm (Moves I n), ∀ g, move P n g a = move P n (e g) b := by
  choose σ hσ using fun i => shuffled (b i) (a i)
  refine ⟨Equiv.piCongrRight (fun i => Equiv.mulLeft (σ i)), fun g => ?_⟩
  funext i
  change weave (g i) (a i) = _
  rw [← hσ]
  rfl

private lemma log_rows [∀ i, Nonempty ((P i).Words n)] :
    log (Fintype.card (Rows P n)) ≤ n * (pi P).cost ⊥ := by
  rw [Fintype.card_pi, Nat.cast_prod,
      log_prod (fun _ _ => (Nat.cast_pos.mpr Fintype.card_pos).ne'),
      pi_cost, mul_sum]
  exact sum_le_sum fun i _ => (P i).count_upper n

/-! ## Perform the code on the successfully permuted rows -/

lemma exact_block (hn : 0 < n) (hw : Nonempty ((pi P).Words n))
    (H Y : O → Setoid (∀ i, X i)) :
    ∃ b : Block H Y,
      b.d = (pi P).header n ∧
      b.n = (fun i => (P i).payload n) ∧
      b.m = (fun o => (pi P).codeLen n (H o) (Y o)) := by
  have := has_column P n hw
  -- Repeated trials on the entire product type class
  obtain ⟨list,cover⟩ := random_cover (move P n) (shuffles P n) (rows P n)
    (Bits ((pi P).header n))
    ((pi P).trials n hn (Nat.cast_pos.mpr Fintype.card_pos) (log_rows P n))
  -- Embed the input bits into the rows
  let row i := ((P i).embed n).some
  let words (a : Msg (fun i => (P i).payload n)) : Rows P n := fun i => row i (a i)
  -- Announce a successful trial, giving a joint-type string
  choose start x h using fun a => cover (words a)
  -- Encode the output strings
  choose enc he using fun o => (pi P).encode n (H o) (Y o)
  refine ⟨{
    N := n
    d := _
    n := _
    m := _
    start := start
    sample a := (x a).val
    enc a o := enc o (x a)
    sample_iff := ?_
    enc_iff := fun a b o => he o (x a) (x b)
  }, rfl, rfl, rfl⟩
  intro a b i e
  change (∀ j, (rows P n (x a) i).val j = (rows P n (x b) i).val j) ↔ _
  rw [← funext_iff, Subtype.val_inj, h, h, e]
  exact ((weave _).injective.eq_iff).trans (row i).injective.eq_iff

end BSD.P2.Protocol.Dist


namespace BSD.P2.Protocol.Dist

open Classical Finset Real Filter Topology

/-! ## O(log n) errors in bit lengths -/

variable {α : Type} [Fintype α] (p : Dist α)

private lemma two : 0 < log 2 := log_pos (by norm_num)

private lemma rate (C D : ℝ) {N : ℕ → ℕ} (nt : Tendsto N atTop atTop)
    {x : ℕ → ℕ} {A : ℝ}
    (h : ∀ k, 0 < N k → |x k * log 2 - N k * A| ≤ C * (1 + log (N k)) + D) :
    Tendsto (fun k => (x k : ℝ) * log 2 / N k) atTop (𝓝 A) := by
  have nt' : Tendsto (fun k => (N k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp nt
  have low : Tendsto (fun k => log (N k) / N k) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp nt'
  have z : Tendsto (fun k => (C * (1 + log (N k)) + D) / N k) atTop (𝓝 0) := by
    simp only [add_div, mul_div_assoc]
    simpa using (((nt'.const_div_atTop 1).add low).const_mul C).add (nt'.const_div_atTop D)
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ z
  filter_upwards [nt.eventually (eventually_gt_atTop 0)] with k nk
  have pk : 0 < (N k : ℝ) := by positivity
  rw [Real.dist_eq, div_sub' pk.ne', abs_div, abs_of_pos pk]
  exact div_le_div_of_nonneg_right (h k nk) pk.le

variable {N : ℕ → ℕ}

private lemma payload_lim (nt : Tendsto N atTop atTop)
    (hn : ∀ k, Nonempty (p.Words (N k))) :
    Tendsto (fun k => p.payload (N k) * log 2 / N k) atTop (𝓝 (p.cost ⊥)) := by
  refine rate (Fintype.card α) (log 2) nt (fun k nk => abs_le.mpr ?_)
  have := hn k
  have non := mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card α))
    (add_nonneg zero_le_one (log_nonneg (show (1 : ℝ) ≤ N k by exact_mod_cast nk)))
  have hi : p.payload (N k) * log 2 ≤ log (Fintype.card (p.Words (N k))) :=
    (le_div_iff₀ two).mp (Nat.floor_le
      (div_nonneg (log_nonneg (by exact_mod_cast Fintype.card_pos)) two.le))
  have lo : log (Fintype.card (p.Words (N k))) < (p.payload (N k) + 1 : ℝ) * log 2 :=
    (div_lt_iff₀ two).mp (Nat.lt_floor_add_one _)
  constructor
  · linarith [p.count_lower _ nk]
  · linarith [two, p.count_upper (N k)]

private lemma ceil_err {u : ℝ} (hu : 0 ≤ u) :
    |⌈u / log 2⌉₊ * log 2 - u| ≤ log 2 := by
  have lo := (div_le_iff₀ two).mp (Nat.le_ceil (u / log 2))
  rw [abs_of_nonneg (sub_nonneg.mpr lo)]
  have hi := (lt_div_iff₀ two).mp (sub_lt_iff_lt_add.mpr
    (Nat.ceil_lt_add_one (div_nonneg hu two.le)))
  linarith

private lemma header_lim (nt : Tendsto N atTop atTop) :
    Tendsto (fun k => p.header (N k) * log 2 / N k) atTop (𝓝 0) := by
  refine rate (Fintype.card α + 2) (p.cost ⊥ + log 2) nt (fun k nk => ?_)
  rw [mul_zero, sub_zero, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) two.le),
    ← add_assoc, add_comm _ (log 2), ← sub_le_iff_le_add]
  have non : 0 ≤ log (N k) := log_nonneg (by exact_mod_cast nk)
  exact (abs_le.mp (ceil_err (add_nonneg (by positivity) (p.cost_nonneg _)))).2

private lemma code_lim (nt : Tendsto N atTop atTop) (H Y : Setoid α) :
    Tendsto (fun k => p.codeLen (N k) H Y * log 2 / N k) atTop (𝓝 (p.fee H Y)) := by
  refine rate 0 (log 2) nt (fun k _ => ?_)
  rw [zero_mul, zero_add]
  exact ceil_err (mul_nonneg (Nat.cast_nonneg _) (p.fee_nonneg ..))

/-! ## Rational inputs, in the form of counts with a common denominator -/

private def Counts (q : Dist α) : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∃ c : α → ℕ, ∀ x, (c x : ℝ) = d * q.mass x

variable {I O : Type} [Fintype I] [DecidableEq I]
  {X : I → Type} [∀ i, Fintype (X i)] (P : ∀ i, Dist (X i))

private lemma joint (h : ∀ i, Counts (P i)) : Counts (pi P) := by
  choose d hd c e using h
  refine ⟨∏ i, d i, prod_pos (fun i _ => hd i), fun x => ∏ i, c i (x i), fun x => ?_⟩
  simp only [Nat.cast_prod, e, prod_mul_distrib]
  rfl

variable [Fintype O] (G Y : O → Setoid (∀ i, X i)) (r : ℝ) (u : I → ℝ) (v : O → ℝ)

private lemma pass_counts
    (h : ∀ b : Block G Y, ∑ i, u i * b.n i ≤ r * b.d + ∑ o, v o * b.m o)
    (hc : ∀ i, Counts (P i)) :
    ∑ i, u i * (P i).cost ⊥ ≤ ∑ o, v o * (pi P).fee (G o) (Y o) := by
  obtain ⟨d,hd,c,e⟩ := joint P hc
  let n (k : ℕ) := k * d
  have nt : Tendsto n atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_right k hd) tendsto_id
  have hw k : Nonempty ((pi P).Words (n k)) :=
    writes _ _ (fun x => k * c x) (fun x => by simp [e,n,mul_assoc])
  rw [← zero_add (∑ o : O, _), ← mul_zero r]
  apply le_of_tendsto_of_tendsto
    (tendsto_finsetSum _ (fun i _ =>
      ((P i).payload_lim nt (fun k => has_column _ _ (hw k) i)).const_mul (u i)))
    ((((pi P).header_lim nt).const_mul r).add
      (tendsto_finsetSum _ (fun o _ => ((pi P).code_lim nt (G o) (Y o)).const_mul (v o))))
  filter_upwards [nt.eventually (eventually_gt_atTop 0)] with k nk
  obtain ⟨b,bd,bn,bm⟩ := exact_block P (n k) nk (hw k) G Y
  have ineq := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (h b) two.le) (Nat.cast_nonneg (n k))
  rw [bn,bd,bm] at ineq
  simpa only [div_eq_mul_inv, ← mul_assoc, ← sum_mul,
    ← add_mul] using ineq

/-! ## Real probabilities -/

private lemma dense :
    ∃ q : ℕ → Dist α, (∀ n, Counts (q n)) ∧
      ∀ x, Tendsto (fun n => (q n).mass x) atTop (𝓝 (p.mass x)) := by
  have := p.live
  let c (n : ℕ) x := ⌈p.mass x * (n + 1)⌉₊
  let d n := ∑ x, c n x
  have pc n x : 0 < c n x := Nat.ceil_pos.mpr (mul_pos (p.pos x) (by positivity))
  have pd n : 0 < d n := sum_pos (fun x _ => pc n x) univ_nonempty
  let q (n : ℕ) : Dist α := {
    mass x := c n x / (d n : ℝ)
    pos x := div_pos (Nat.cast_pos.mpr (pc n x)) (Nat.cast_pos.mpr (pd n))
    total := by
      simp only [div_eq_mul_inv, ← sum_mul, ← Nat.cast_sum]
      exact mul_inv_cancel₀ (Nat.cast_pos.mpr (pd n)).ne'
  }
  refine ⟨q, fun n => ⟨d n, pd n, c n, fun x =>
    (mul_div_cancel₀ _ (Nat.cast_pos.mpr (pd n)).ne').symm⟩, ?_⟩
  have ratio x : Tendsto (fun n => (c n x : ℝ) / (n + 1)) atTop (𝓝 (p.mass x)) := by
    have hi : Tendsto (fun n : ℕ => p.mass x + 1 / (n + 1)) atTop (𝓝 (p.mass x)) := by
      simpa using ((tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).const_div_atTop
        (1 : ℝ)).const_add (p.mass x)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hi
      (fun n => (le_div_iff₀ (by positivity)).mpr (Nat.le_ceil _)) ?_
    intro n
    rw [div_le_iff₀ (by positivity), add_mul, div_mul_cancel₀ _ (by positivity)]
    exact (Nat.ceil_lt_add_one (mul_nonneg (p.pos x).le (by positivity))).le
  have total : Tendsto (fun n => (d n : ℝ) / (n + 1)) atTop (𝓝 1) := by
    simpa only [d, Nat.cast_sum, div_eq_mul_inv, ← sum_mul, p.total] using
      tendsto_finsetSum univ (fun x _ => ratio x)
  intro x
  have t := (ratio x).div total one_ne_zero
  rw [div_one] at t
  refine t.congr (fun n => ?_)
  exact div_div_div_cancel_right₀ (by positivity : (n : ℝ) + 1 ≠ 0) ..

private lemma cost_lim (q : ℕ → Dist α)
    (h : ∀ x, Tendsto (fun n => (q n).mass x) atTop (𝓝 (p.mass x))) (H : Setoid α) :
    Tendsto (fun n => (q n).cost H) atTop (𝓝 (p.cost H)) := by
  have pr (S) : Tendsto (fun n => (q n).pr S) atTop (𝓝 (p.pr S)) := by
    refine tendsto_finsetSum _ (fun x _ => ?_)
    by_cases hx : S x
    · simpa only [hx, ↓reduceIte] using h x
    · simp only [hx, ↓reduceIte]
      exact tendsto_const_nhds
  exact tendsto_finsetSum _ (fun x _ => (h x).mul
    ((pr _).log (p.pr_class_pos _ x).ne').neg)

lemma pass
    (h : ∀ b : Block G Y, ∑ i, u i * b.n i ≤ r * b.d + ∑ o, v o * b.m o) :
    ∑ i, u i * (P i).cost ⊥ ≤ ∑ o, v o * (pi P).fee (G o) (Y o) := by
  choose q counts tend using fun i => dense (P i)
  have joint_cost (H) := (pi P).cost_lim (fun n => pi (fun i => q i n))
    (fun x => tendsto_finsetProd _ (fun i _ => tend i (x i))) H
  exact le_of_tendsto_of_tendsto'
    (tendsto_finsetSum _ (fun i _ => ((P i).cost_lim (q i) (tend i) ⊥).const_mul (u i)))
    (tendsto_finsetSum _ (fun o _ =>
      ((joint_cost (G o ⊓ Y o)).sub (joint_cost (G o))).const_mul (v o)))
    (fun n => pass_counts (fun i => q i n) G Y r u v h (fun i => counts i n))

end BSD.P2.Protocol.Dist

/-! ## Export -/

namespace BSD.P2.Protocol

public lemma block_rates {I O : Type} [Fintype I] [DecidableEq I] [Fintype O]
    {X : I → Type} [∀ i, Fintype (X i)]
    (P : ∀ i, Dist (X i)) (G Y : O → Setoid (∀ i, X i))
    (r : ℝ) (p : I → ℝ) (q : O → ℝ)
    (h : ∀ b : Block G Y, ∑ i, p i * b.n i ≤ r * b.d + ∑ o, q o * b.m o) :
    ∑ i, p i * (P i).cost ⊥ ≤ ∑ o, q o * (Dist.pi P).fee (G o) (Y o) := by
  exact Dist.pass P G Y r p q h

end BSD.P2.Protocol

end OAI.NumberTheory.BirchSwinnertonDyer
