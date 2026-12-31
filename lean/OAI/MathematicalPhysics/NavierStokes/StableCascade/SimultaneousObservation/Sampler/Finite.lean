module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.SimultaneousObservation.Statement
import OAI.MathematicalPhysics.NavierStokes.StableCascade.ResponseInvariance.Proof

/-!
# Two finite probability bounds and scalar calibration (§CA.4)

The matrix anti-concentration proof takes a shortcut through maximal
erasure sets (recoverable signs). The scalar calibration menu uses
dyadic truncation to stop the doubling at an exact zero.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.SimultaneousObservation.Sampler

variable {X : Type}

/-- Union bound: sample so that if any of the events happens then
it must have high density. -/
private theorem avoid {Ω : Type} [Fintype Ω] [Nonempty Ω] {L : ℝ}
    {pool : Finset X} (h : pool.card < Real.exp L) (event : X → Finset Ω) :
    ∃ ω : Ω, ∀ x ∈ pool, ω ∈ event x →
      Real.exp (-L) * Fintype.card Ω ≤ (event x).card := by
  obtain ⟨ω, h⟩ := ResponseInvariance.seed_of_few (fun x : pool => event x) (h := L)
    (by rwa [Fintype.card_coe])
  exact ⟨ω, fun x hx => h ⟨x, hx⟩⟩

/-! ## Menu sampling

An event specifies in each row a condition on that row's index.
High density of the product event forces *all* choices to meet their
condition except on a few rows.
-/

variable {R J : Type} [Fintype R] [Fintype J]

private theorem card_row [Nonempty J] (s : Finset J) (hne : s ≠ Finset.univ) :
    s.card ≤ Fintype.card J * Real.exp (-(Fintype.card J : ℝ)⁻¹) := by
  have hc : s.card + 1 ≤ Fintype.card J := s.card_lt_iff_ne_univ.mpr hne
  have : 0 < (Fintype.card J : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  calc
    _ ≤ (Fintype.card J : ℝ) - 1 := le_sub_iff_add_le.mpr (by exact_mod_cast hc)
    _ = Fintype.card J * (-(Fintype.card J : ℝ)⁻¹ + 1) := by field_simp; ring
    _ ≤ _ := by gcongr; exact Real.add_one_le_exp _

/-- Select a common menu index per row to test low-entropy data. -/
theorem menu [Nonempty J] {L : ℝ}
    {pool : Finset X} (h : pool.card < Real.exp L) (p : X → R → J → Prop) :
    ∃ c : R → J, ∀ x ∈ pool, (∀ r, p x r (c r)) →
      ∃ bad : Finset R, bad.card ≤ L * Fintype.card J ∧
        ∀ r ∉ bad, ∀ j, p x r j := by
  classical
  obtain ⟨c, hc⟩ := avoid h (fun x => Fintype.piFinset fun r => Finset.univ.filter (p x r))
  refine ⟨c, fun x hx hxc => ?_⟩
  let s (r : R) := Finset.univ.filter (p x r)
  have he := hc x hx (Fintype.mem_piFinset.mpr fun r =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxc r⟩)
  rw [Fintype.card_piFinset, Nat.cast_prod] at he
  let bad := Finset.univ.filter (fun r => s r ≠ Finset.univ)
  refine ⟨bad, ?_, fun r hr j => ?_⟩
  case refine_2 =>
    have heq : s r = Finset.univ := by simpa [bad] using hr
    have : j ∈ s r := heq.symm ▸ Finset.mem_univ j
    exact (Finset.mem_filter.mp this).2

  let cost (r : R) : ℝ := if s r ≠ Finset.univ then -(Fintype.card J : ℝ)⁻¹ else 0
  have hr (r : R) : (s r).card ≤ Fintype.card J * Real.exp (cost r) := by
    unfold cost
    split
    · exact card_row _ ‹_›
    · rw [Real.exp_zero, mul_one]
      exact Nat.cast_le.mpr (Finset.card_le_univ _)
  have hb : (∏ r, ((s r).card : ℝ)) ≤
      Fintype.card (R → J) * Real.exp (-(bad.card / (Fintype.card J : ℝ))) := by
    refine (Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun r _ => hr r)).trans_eq ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fun,
      Nat.cast_pow, ← Real.exp_sum]
    simp only [cost, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_neg,
      div_eq_mul_inv, bad]
  rw [mul_comm] at he
  have hh := le_of_mul_le_mul_left (he.trans hb) (Nat.cast_pos.mpr Fintype.card_pos)
  rwa [Real.exp_le_exp, neg_le_neg_iff, div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)] at hh

/-! ## Recoverable signs

Erase a maximal set of coordinates still permitting recovery on the
event of interest. Its cardinality is bounded by the event's information.
Every other coordinate has a collision off its one-point extension; this
will give a column approximation by the erased columns.
-/

private theorem erasure [DecidableEq J] (E : Finset (J → Bool)) :
    ∃ S : Finset J,
      E.card * 2 ^ S.card ≤ Fintype.card (J → Bool) ∧
      ∀ j ∉ S, ∃ a ∈ E, ∃ b ∈ E, a j = true ∧ b j = false ∧
        (∀ i ∉ insert j S, a i = b i) := by
  classical
  let ok (S : Finset J) :=
    ∀ a ∈ E, ∀ b ∈ E, (∀ i ∉ S, a i = b i) → a = b
  have hempty : ok ∅ :=
    fun _ _ _ _ h => funext fun i => h i (Finset.notMem_empty i)
  obtain ⟨S, h, hmax⟩ := (Set.toFinite {S | ok S}).exists_maximal ⟨∅, hempty⟩
  change ok S at h
  refine ⟨S, ?_, fun j hj => ?_⟩
  · have hi : Function.Injective
        (fun (a : E) (i : ↥(Sᶜ)) => a.1 i.1) := by
      intro a b hab
      exact Subtype.ext (h _ a.2 _ b.2 (fun i hi =>
        congrFun hab ⟨i, Finset.mem_compl.mpr hi⟩))
    have hc := Fintype.card_le_of_injective _ hi
    rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] at hc
    rw [Fintype.card_fun, Fintype.card_bool, ← S.card_compl_add_card, pow_add]
    exact Nat.mul_le_mul_right _ hc
  · have hfail : ¬ ok (insert j S) := by
      intro hins
      have : insert j S ⊆ S := hmax hins (Finset.subset_insert ..)
      exact hj (this (Finset.mem_insert_self ..))
    unfold ok at hfail
    push Not at hfail
    obtain ⟨a, ha, b, hb, heq, hne⟩ := hfail
    have hd : a j ≠ b j := by
      intro e
      apply hne (h _ ha _ hb fun i hi => ?_)
      by_cases hij : i = j
      · subst i; exact e
      · exact heq i (by simp [hij, hi])
    cases haj : a j <;> cases hbj : b j
    · exact (hd (haj.trans hbj.symm)).elim
    · exact ⟨b, hb, a, ha, hbj, haj, fun i hi => (heq i hi).symm⟩
    · exact ⟨a, ha, b, hb, haj, hbj, heq⟩
    · exact (hd (haj.trans hbj.symm)).elim

open ResponseSwitch (sign)

private theorem approx [DecidableEq J] {S : Finset J} {j : J} (hj : j ∉ S)
    {M : R → J → ℝ} {g : R → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    {a b : J → Bool} (ha : ‖applySign M a - g‖ ≤ δ)
    (hb : ‖applySign M b - g‖ ≤ δ)
    (haj : a j = true) (hbj : b j = false)
    (heq : ∀ i ∉ insert j S, a i = b i) :
    ∃ v : J → ℝ, ∀ r, |M r j - ∑ i ∈ S, M r i * v i| ≤ δ := by
  let v (i : J) := (sign (b i) - sign (a i)) / 2
  have hv : v j = -1 := by norm_num [v, haj, hbj, sign]
  refine ⟨v, fun r => ?_⟩
  have he : ∑ i ∈ insert j S, M r i * v i =
      (applySign M b r - applySign M a r) / 2 := by
    calc
      _ = ∑ i, M r i * v i := Finset.sum_subset (Finset.subset_univ _)
        (fun i _ hi => by simp [v, heq i hi])
      _ = _ := by
        rw [applySign, applySign, ← Finset.sum_sub_distrib,
          div_eq_mul_inv, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by dsimp [v]; ring
  rw [Finset.sum_insert hj, hv] at he
  have ha' := (pi_norm_le_iff_of_nonneg hδ).mp ha r
  have hb' := (pi_norm_le_iff_of_nonneg hδ).mp hb r
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le] at ha' hb'
  rw [abs_le]
  constructor <;> linarith only [ha', hb', he]

def LowApprox (M : R → J → ℝ) (L δ : ℝ) : Prop :=
  ∃ (k : ℕ) (A : R → Fin k → ℝ) (B : J → Fin k → ℝ),
    k ≤ L / Real.log 2 ∧ ‖M - fun r j => ∑ l, A r l * B j l‖ ≤ δ

/-- Simultaneous matrix sign lemma. -/
theorem matrix (M : X → R → J → ℝ) (g : X → R → ℝ) {δ L : ℝ} (hδ : 0 ≤ δ)
    {pool : Finset X} (h : pool.card < Real.exp L) :
    ∃ a : J → Bool, ∀ x ∈ pool, ‖applySign (M x) a - g x‖ ≤ δ →
      LowApprox (M x) L δ := by
  classical
  let E (x : X) := Finset.univ.filter (fun b => ‖applySign (M x) b - g x‖ ≤ δ)
  obtain ⟨a, ha⟩ := avoid h E
  refine ⟨a, fun x hx hxa => ?_⟩
  have hd := ha x hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxa⟩)
  obtain ⟨S, hc, hS⟩ := erasure (E x)
  have hk : S.card ≤ L / Real.log 2 := by
    rw [le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2)),
      ← Real.exp_le_exp, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    have hc' : (E x).card * (2 : ℝ) ^ S.card ≤ Fintype.card (J → Bool) := by
      exact_mod_cast hc
    have hpos := lt_of_lt_of_le
      (mul_pos (Real.exp_pos _) (Nat.cast_pos.mpr Fintype.card_pos)) hd
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_comm] at hd
    exact le_of_mul_le_mul_left (hc'.trans hd) hpos

  have happrox (j : J) :
      ∃ v : J → ℝ, ∀ r, |M x r j - ∑ i ∈ S, M x r i * v i| ≤ δ := by
    by_cases hj : j ∈ S
    · exact ⟨fun i => if i = j then 1 else 0, fun _ => by simp [hj, hδ]⟩
    obtain ⟨u, hu, v, hv, huj, hvj, heq⟩ := hS j hj
    exact approx hj hδ (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2 huj hvj heq
  choose v hv using happrox
  let e := (Fintype.equivFin ↥S).symm
  refine ⟨_, fun r l => M x r (e l), fun j l => v j (e l),
    by rwa [Fintype.card_coe], ?_⟩
  refine (pi_norm_le_iff_of_nonneg hδ).mpr fun r =>
    (pi_norm_le_iff_of_nonneg hδ).mpr fun j => ?_
  rw [Pi.sub_apply, Pi.sub_apply, Real.norm_eq_abs]
  have he := (e.sum_comp (fun i => M x r i * v j i)).trans
    (S.sum_attach (fun i => M x r i * v j i))
  rw [he]
  exact hv j r

/-! ## Scalar calibration -/

abbrev Slot (n : ℕ) := Fin (n + 1) × Fin 4

/-- A list of triples for calibrating variations. `f` can be **any**
response function. We assume a reset value and one anchor target.
Testing at just those triples predicts the response up to tolerance
(as in the conclusion of `recover`). -/
structure Calibrates {n : ℕ} (a b : ℝ) (v : Slot n → Fin 3 → ℝ) : Prop where
  reach : ∀ j k, |v j k| ≤ 2 * b
  sum : ∀ j, ∑ k, v j k = a
  recover (f : Fin 3 → ℝ → ℝ) (d α ε : ℝ)
    (reset : ∀ k, f k 0 = 0) (anchor : |f 0 b - α * b| ≤ ε)
    (test : ∀ j, |d + ∑ k, f k (v j k)| ≤ ε) :
      |d + α * a| ≤ 6 * ε

/-- Truncate to `n` binary places; choose the digits recursively. -/
private theorem halve (n : ℕ) {a b : ℝ} (ha : a ∈ Set.Icc 0 b) :
    ∃ x : ℕ → ℝ,
      |x 0 - a| ≤ b * (2 : ℝ)⁻¹ ^ n ∧
      x n = 0 ∧ (∀ i, 0 ≤ x i ∧ x i ≤ b) ∧
      ∀ i, 2 * x i - x (i + 1) = 0 ∨ 2 * x i - x (i + 1) = b := by
  have hb := ha.1.trans ha.2
  induction n generalizing a with
  | zero =>
    exact ⟨fun _ => 0, by simpa [abs_of_nonneg ha.1] using ha.2,
      rfl, fun _ => ⟨le_rfl, hb⟩, fun _ => .inl (by ring)⟩
  | succ n ih =>
    obtain ⟨t, ht, h⟩ : ∃ t, (t = 0 ∨ t = b) ∧ 2 * a - t ∈ Set.Icc 0 b := by
      rcases le_total (2 * a) b with h | h
      · exact ⟨0, .inl rfl, sub_nonneg.mpr (by linarith [ha.1]), by simpa using h⟩
      · exact ⟨b, .inr rfl, sub_nonneg.mpr h, by linarith [ha.2]⟩
    have htb : 0 ≤ t ∧ t ≤ b := by rcases ht with rfl | rfl <;> simp [hb]
    obtain ⟨x, he, hz, hx, hd⟩ := ih h
    refine ⟨fun i => Nat.casesOn i ((x 0 + t) / 2) x, ?_, hz, ?_, ?_⟩
    · change |(x 0 + t) / 2 - a| ≤ _
      rw [pow_succ, abs_le]
      constructor <;> linarith only [abs_le.mp he]
    · rintro (_ | i)
      · exact show 0 ≤ (x 0 + t) / 2 ∧ (x 0 + t) / 2 ≤ b from
          ⟨by linarith only [htb, hx 0], by linarith only [htb, hx 0]⟩
      · exact hx i
    · rintro (_ | i)
      · have heq : 2 * ((x 0 + t) / 2) - x 0 = t := by ring
        exact ht.imp (Eq.trans heq) (Eq.trans heq)
      · exact hd i

private def step (a x y : ℝ) : Fin 4 → Fin 3 → ℝ :=
  ![![x, x, a - 2 * x],
    ![2 * x - y, y, a - 2 * x],
    ![x, 0, a - x],
    ![0, x, a - x]]

private theorem step_reach {a b x y : ℝ}
    (ha : 0 ≤ a ∧ a ≤ b) (hx : 0 ≤ x ∧ x ≤ b) (hy : 0 ≤ y ∧ y ≤ b) :
    ∀ j k, |step a x y j k| ≤ 2 * b := by
  have hb := ha.1.trans ha.2
  have hb' : b ≤ 2 * b := by linarith only [hb]
  have hX := (abs_of_nonneg hx.1).trans_le (hx.2.trans hb')
  have hY := (abs_of_nonneg hy.1).trans_le (hy.2.trans hb')
  have hz : |(0 : ℝ)| ≤ 2 * b := abs_zero.trans_le (hb.trans hb')
  have h₁ : |a - 2 * x| ≤ 2 * b := by rw [abs_le]; constructor <;> linarith only [ha, hx]
  have h₂ : |a - x| ≤ 2 * b := by rw [abs_le]; constructor <;> linarith only [ha, hx]
  have h₃ : |2 * x - y| ≤ 2 * b := by rw [abs_le]; constructor <;> linarith only [hx, hy]
  intro j
  rw [Fin.forall_fin_succ, Fin.forall_fin_two]
  fin_cases j
  · exact ⟨hX, hX, h₁⟩
  · exact ⟨h₃, hY, h₁⟩
  · exact ⟨hX, hz, h₂⟩
  · exact ⟨hz, hX, h₂⟩

private theorem step_sum (a x y : ℝ) (j : Fin 4) :
    ∑ k, step a x y j k = a := by
  rw [Fin.sum_univ_three]
  fin_cases j <;> simp [step]
  ring

/-- Backwards recovery for one doubling (or doubling with carry).
The four tests, added with signs + − − +, give
`2 f₁(x) - f₁(y) - f₀(2x-y) ≈ 0`. -/
private theorem step_recover {a x y : ℝ} {f : Fin 3 → ℝ → ℝ} {d α ε : ℝ}
    (test : ∀ j, |d + ∑ k, f k (step a x y j k)| ≤ ε)
    (reset : ∀ k, f k 0 = 0)
    (anchor : |f 0 (2 * x - y) - α * (2 * x - y)| ≤ ε)
    (next : |f 1 y - α * y| ≤ 5 * ε) :
    |f 1 x - α * x| ≤ 5 * ε := by
  simp only [Fin.sum_univ_three] at test
  have h₀ : |d + (f 0 x + f 1 x + f 2 (a - 2 * x))| ≤ ε := test 0
  have h₁ : |d + (f 0 (2 * x - y) + f 1 y + f 2 (a - 2 * x))| ≤ ε := test 1
  have h₂ : |d + (f 0 x + f 1 0 + f 2 (a - x))| ≤ ε := test 2
  have h₃ : |d + (f 0 0 + f 1 x + f 2 (a - x))| ≤ ε := test 3
  rw [reset] at h₂ h₃
  rw [abs_le] at h₀ h₁ h₂ h₃ anchor next ⊢
  constructor
  · linear_combination (h₀.1 + h₁.2 + h₂.2 + h₃.1 + anchor.1 + next.1) / 2
  · linear_combination (h₀.2 + h₁.1 + h₂.1 + h₃.2 + anchor.2 + next.2) / 2

/-- Dyadic calibration menu (cf. lem:CA-menu). -/
theorem calibrate (n : ℕ) {a b : ℝ} (ha : a ∈ Set.Icc 0 b) :
    ∃ (u : ℝ) (v : Slot n → Fin 3 → ℝ),
      |u - a| ≤ b * (2 : ℝ)⁻¹ ^ n ∧ Calibrates u b v := by
  obtain ⟨x, he, hz, hx, hd⟩ := halve n ha
  refine ⟨x 0, fun j => step (x 0) (x j.1) (x (j.1.val + 1)) j.2, he,
    fun _ => step_reach (hx 0) (hx _) (hx _) _, fun _ => step_sum ..,
    fun f d α ε reset anchor test => ?_⟩

  have hε : 0 ≤ ε := (abs_nonneg _).trans anchor
  have h (i : ℕ) (hi : i ≤ n) : |f 1 (x i) - α * x i| ≤ 5 * ε := by
    induction hi using Nat.decreasingInduction with
    | self =>
      rw [hz, reset, mul_zero, sub_zero, abs_zero]
      positivity
    | of_succ i hi ih =>
      refine @step_recover (x 0) (x i) (x (i + 1)) f d α ε
        (fun j => test (⟨i, Nat.lt_succ_of_lt hi⟩, j)) reset ?_ ih
      rcases hd i with hi' | hi'
      · rw [hi', reset, mul_zero, sub_zero, abs_zero]; exact hε
      · rw [hi']; exact anchor
  have ht := test (0, 3)
  rw [Fin.sum_univ_three] at ht
  change |d + (f 0 0 + f 1 (x 0) + f 2 (x 0 - x 0))| ≤ ε at ht
  rw [sub_self, reset, reset, abs_le] at ht
  have h₁ := abs_le.mp (h 0 (Nat.zero_le _))
  rw [abs_le]
  constructor
  · linear_combination ht.1 + h₁.2
  · linear_combination ht.2 + h₁.1

end StableCascade.SimultaneousObservation.Sampler

end

end OAI.MathematicalPhysics.NavierStokes
