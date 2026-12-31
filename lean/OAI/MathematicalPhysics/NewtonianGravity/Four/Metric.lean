module

public import OAI.MathematicalPhysics.NewtonianGravity.Four.Real
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Topology.ContinuousMap.Compact

set_option backward.isDefEq.respectTransparency false

namespace OAI.MathematicalPhysics.NewtonianGravity.Four
public noncomputable section

open Set

section

private theorem pos (n : ℕ) : (0 : ℝ) < 2⁻¹ ^ n := pow_pos (inv_pos_of_pos zero_lt_two) n

theorem Dyadic.rational {x : ℝ} (h : Dyadic x) : ∃ q : ℚ, ↑q = x := by
  obtain ⟨n, z, h⟩ := h
  refine ⟨z / 2 ^ n, ?_⟩
  rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat]
  exact (div_eq_iff (pow_ne_zero _ two_ne_zero)).mpr h.symm

theorem countable_dyadic : Set.Countable {x | Dyadic x} :=
  (countable_range (Rat.cast : ℚ → ℝ)).mono (fun _ hx => Dyadic.rational hx)

/-! ### Nested intervals -/

theorem truncation_zero (t : ℕ → Bool) : truncation t 0 = 0 := by
  rw [truncation, Finset.range_zero, Finset.sum_empty]

theorem truncation_succ (t : ℕ → Bool) (n : ℕ) :
    (truncation t (n + 1) : ℝ) = truncation t n + if t n then 2⁻¹ ^ (n + 1) else 0 := by
  rw [truncation, Finset.sum_range_succ, Rat.cast_add, apply_ite Rat.cast, Rat.cast_pow,
    Rat.cast_inv, Rat.cast_ofNat, Rat.cast_zero]
  rfl

private theorem twice (n : ℕ) : (2⁻¹ : ℝ) ^ (n + 1) + 2⁻¹ ^ (n + 1) = 2⁻¹ ^ n := by
  rw [pow_succ, ← div_eq_mul_inv, add_halves]

theorem truncation_mono (t : ℕ → Bool) : Monotone (truncation t) := by
  refine monotone_nat_of_le_succ (fun n => (Rat.cast_le (K := ℝ)).mp ?_)
  rw [truncation_succ]
  exact le_add_of_nonneg_right (by split; exact (pos _).le; exact le_rfl)

private theorem right_anti (t : ℕ → Bool) :
    Antitone (fun n => (truncation t n : ℝ) + 2⁻¹ ^ n) := by
  refine antitone_nat_of_succ_le fun n => ?_
  rw [truncation_succ, add_assoc, ← twice n]
  exact add_le_add le_rfl (add_le_add (by split; exact le_rfl; exact (pos _).le) le_rfl)

theorem truncation_nonneg (t : ℕ → Bool) (n : ℕ) : 0 ≤ truncation t n :=
  (truncation_zero t).symm.trans_le (truncation_mono t (Nat.zero_le n))

theorem truncation_bound (t : ℕ → Bool) (n : ℕ) :
    (truncation t n : ℝ) + 2⁻¹ ^ n ≤ 1 := by
  simpa only [truncation_zero, Rat.cast_zero, pow_zero, zero_add] using right_anti t (Nat.zero_le n)

theorem truncation_fraction (t : ℕ → Bool) (n : ℕ) :
    fraction t ∈ Icc (truncation t n : ℝ) ((truncation t n : ℝ) + 2⁻¹ ^ n) := by
  have h (k) : (truncation t k : ℝ) ≤ truncation t n + 2⁻¹ ^ n := by
    rcases le_total k n with h | h
    · exact (Rat.cast_le.mpr (truncation_mono t h)).trans (le_add_of_nonneg_right (pos n).le)
    · exact le_trans (le_add_of_nonneg_right (pos k).le) (right_anti t h)
  exact ⟨le_ciSup ⟨_, forall_mem_range.mpr h⟩ n, ciSup_le h⟩

theorem fraction_mem (t : ℕ → Bool) : fraction t ∈ Icc (0 : ℝ) 1 := by
  simpa only [truncation_zero, Rat.cast_zero, pow_zero, zero_add] using truncation_fraction t 0

theorem fraction_eq {t : ℕ → Bool} {x : ℝ}
    (h : ∀ n, x ∈ Icc (truncation t n : ℝ) ((truncation t n : ℝ) + 2⁻¹ ^ n)) :
    fraction t = x := by
  refine le_antisymm (ciSup_le (fun n => (h n).1)) (le_of_not_gt fun h' => ?_)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr h') (inv_lt_one_of_one_lt₀ one_lt_two)
  exact (lt_sub_iff_add_lt'.mp hn).not_ge
    ((h n).2.trans (add_le_add (truncation_fraction t n).1 le_rfl))

/-! ### Integer grid indices -/

private def rank (z : ℤ) (t : ℕ → Bool) : ℕ → ℤ
  | 0 => z
  | n + 1 => rank z t n * 2 + if t n then 1 else 0

private theorem step_eq (x y : ℤ) (a b : Bool) :
    x * 2 + (if a then 1 else 0) = y * 2 + (if b then 1 else 0) ↔ x = y ∧ a = b := by
  cases a <;> cases b <;> simp <;> omega

private theorem rank_eq (z y : ℤ) (t u : ℕ → Bool) (n : ℕ) :
    rank z t n = rank y u n ↔ z = y ∧ ∀ k < n, t k = u k := by
  induction n with
  | zero => simp [rank]
  | succ n ih => rw [rank, rank, step_eq, ih, and_assoc, Nat.forall_lt_succ_right]

private theorem rank_grid (z : ℤ) (t : ℕ → Bool) (n : ℕ) :
    (rank z t n : ℝ) / 2 ^ n = z + truncation t n := by
  induction n with
  | zero => simp only [rank, pow_zero, div_one, truncation_zero, Rat.cast_zero, add_zero]
  | succ n ih =>
    have h : (rank z t n : ℝ) * 2 / 2 ^ (n + 1) = z + truncation t n := by
      rw [pow_succ, mul_div_mul_right _ _ two_ne_zero, ih]
    rw [rank, Int.cast_add, Int.cast_mul, Int.cast_ofNat, add_div, h, truncation_succ, add_assoc]
    split
    · rw [Int.cast_one, one_div, inv_pow]
    · rw [Int.cast_zero, zero_div]

private theorem rank_binary (x : ℝ) (n : ℕ) :
    rank ⌊x⌋ (binary x) n = ⌊x * 2 ^ n⌋ := by
  induction n with
  | zero => rw [rank, pow_zero, mul_one]
  | succ n ih =>
    have h : ⌊x * 2 ^ (n + 1)⌋ / 2 = ⌊x * 2 ^ n⌋ := by
      have h := Int.floor_div_natCast (x * 2 ^ (n + 1)) 2
      rw [Nat.cast_ofNat, Nat.cast_ofNat, pow_succ, ← mul_assoc,
        mul_div_cancel_right₀ _ two_ne_zero] at h
      rw [pow_succ, ← mul_assoc, ← h]
    rw [rank, ih, binary]
    simp only [decide_eq_true_eq]
    omega

theorem truncation_eq_iff (t u : ℕ → Bool) (n : ℕ) :
    truncation t n = truncation u n ↔ ∀ k < n, t k = u k := by
  have h : rank 0 t n = rank 0 u n ↔ ∀ k < n, t k = u k := by
    rw [rank_eq, and_iff_right rfl]
  rw [← h, ← Int.cast_inj (α := ℝ), ← div_left_inj' (pow_ne_zero n (two_ne_zero' ℝ)),
    rank_grid, rank_grid, add_right_inj, Rat.cast_inj]

theorem truncation_binary (x : ℝ) (n : ℕ) :
    (truncation (binary x) n : ℝ) = ⌊x * 2 ^ n⌋ * 2⁻¹ ^ n - ⌊x⌋ := by
  rw [← rank_binary, inv_pow, ← div_eq_mul_inv, rank_grid, add_sub_cancel_left]

theorem binary_floor_iff (x y : ℝ) (n : ℕ) :
    ⌊x * 2 ^ n⌋ = ⌊y * 2 ^ n⌋ ↔
      ⌊x⌋ = ⌊y⌋ ∧ ∀ k < n, binary x k = binary y k := by
  rw [← rank_binary, ← rank_binary, rank_eq]

private theorem binary_prefix' (x : ℝ) (t : ℕ → Bool) (n : ℕ) :
    (∀ k < n, binary x k = t k) ↔ Int.fract x ∈ Ico (truncation t n : ℝ)
      ((truncation t n : ℝ) + 2⁻¹ ^ n) := by
  have h : rank ⌊x⌋ (binary x) n = rank ⌊x⌋ t n ↔ ∀ k < n, binary x k = t k := by
    rw [rank_eq, and_iff_right rfl]
  have hp : (0 : ℝ) < 2 ^ n := pow_pos zero_lt_two n
  rw [← h, rank_binary, Int.floor_eq_iff, ← div_le_iff₀ hp, ← lt_div_iff₀ hp, add_div, rank_grid,
    one_div, ← inv_pow, add_assoc, ← le_sub_iff_add_le', ← sub_lt_iff_lt_add']
  exact Iff.rfl

theorem fraction_binary (x : ℝ) :
    fraction (binary x) = Int.fract x :=
  fraction_eq fun n => Ico_subset_Icc_self ((binary_prefix' x _ n).mp (fun _ _ => rfl))

theorem binary_prefix {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (t : ℕ → Bool) (n : ℕ) :
    (∀ k < n, binary x k = t k) ↔ x ∈ Ico (truncation t n : ℝ)
      ((truncation t n : ℝ) + 2⁻¹ ^ n) := by
  rw [binary_prefix', Int.fract_eq_self.mpr hx]

theorem binary_fraction {t : ℕ → Bool} (h : ¬Dyadic (fraction t)) :
    binary (fraction t) = t := by
  have hb (n) : fraction t ∈ Ico (truncation t n : ℝ) ((truncation t n : ℝ) + 2⁻¹ ^ n) := by
    refine ⟨(truncation_fraction t n).1, lt_of_le_of_ne (truncation_fraction t n).2 ?_⟩
    intro he
    refine h ⟨n, rank 0 t n + 1, ?_⟩
    rw [← eq_div_iff (pow_ne_zero _ two_ne_zero), Int.cast_add, Int.cast_one, add_div, rank_grid,
      Int.cast_zero, zero_add, one_div, he, inv_pow]
  have ht : fraction t ∈ Ico (0 : ℝ) 1 := by
    simpa only [truncation_zero, Rat.cast_zero, pow_zero, zero_add] using hb 0
  exact funext fun k => (binary_prefix ht t (k + 1)).mpr (hb _) k (Nat.lt_succ_self k)

theorem fraction_one : fraction (fun _ => true) = 1 := by
  let t : ℕ → Bool := fun _ => true
  have h (n : ℕ) : (truncation t n : ℝ) + 2⁻¹ ^ n = 1 := by
    induction n with
    | zero => rw [truncation_zero, Rat.cast_zero, pow_zero, zero_add]
    | succ n ih => rw [truncation_succ, ite_eq_left rfl, add_assoc, twice, ih]
  exact fraction_eq fun n => ⟨(le_add_of_nonneg_right (pos n).le).trans_eq (h n), (h n).ge⟩

/-! ### Effective conversions -/

variable {o : Oracle} {α : Type} [Rep α] {f : α → ℝ} {x : ℝ}

namespace Comp

@[effective] theorem comp_truncation : Comp o truncation := by
  unfold truncation
  effective

@[effective] theorem comp_fraction : Comp o fraction := by
  refine of_error (s := fun t n => truncation t n) (e := fun _ n => 2⁻¹ ^ n)
    (by effective) ?_ ?_ (fun _ _ h => exists_pow_lt_of_lt_one h (inv_lt_one_of_one_lt₀ one_lt_two))
  · effective
    exact fun _ => two_ne_zero
  · intro t n
    obtain ⟨hl, hu⟩ := truncation_fraction t n
    rw [abs_of_nonneg (sub_nonneg.mpr hl)]
    exact sub_le_iff_le_add'.mpr hu

@[effective low] theorem comp_floor (hf : Comp o f) (h : ∀ a z, f a ≠ (z : ℤ)) :
    Comp o (fun a => ⌊f a⌋) := by
  have hg (a) (z : ℤ) : ⌊f a⌋ = z ↔ ↑z < f a ∧ f a < z + 1 := by
    rw [Int.floor_eq_iff]
    exact and_congr ⟨fun le => lt_of_le_of_ne le (h a z).symm, le_of_lt⟩ Iff.rfl
  exact of_graph (of_iff₂ hg (by effective))

@[effective low] theorem comp_binary (hf : Comp o f) (h : ∀ a, ¬Dyadic (f a)) :
    Comp o (fun a => binary (f a)) := by
  unfold binary
  effective
  exact fun _ _ he => h _ ⟨_, _, he⟩

theorem realCode_iff : Comp o (fun a => realCode (f a)) ↔
    Comp o (fun a => ⌊f a⌋) ∧ Comp o (fun a => binary (f a)) := by
  constructor
  · intro hc
    have hi (a) : ⌊f a⌋ = (realCode (f a) 0 : ℤ) - (realCode (f a) 1 : ℤ) :=
      (Int.toNat_sub_toNat_neg _).symm
    have hb (a) (k) : binary (f a) k = decide (realCode (f a) (k + 2) = 1) := by
      rw [realCode]
      cases binary (f a) k <;> rfl
    constructor
    · rw [funext hi]; effective
    · rw [show (fun a => binary (f a)) = _ from funext fun a => funext (hb a)]
      effective
  · rintro ⟨hi, hb⟩
    have hc (a) : realCode (f a) = fun n =>
        if n = 0 then ⌊f a⌋.toNat else if n = 1 then (-⌊f a⌋).toNat else
        (binary (f a) (n - 2)).toNat := by
      funext n
      match n with
      | 0 => rfl
      | 1 => rfl
      | k + 2 => simp [realCode]
    rw [funext hc]
    effective

@[effective low] theorem comp_realCode (hf : Comp o f) (h : ∀ a, ¬Dyadic (f a)) :
    Comp o (fun a => realCode (f a)) := by
  refine realCode_iff.mpr ⟨comp_floor hf (fun a z he => h a ⟨0, z, ?_⟩), comp_binary hf h⟩
  rw [pow_zero, mul_one, he]

theorem of_realCode (hc : Comp o (fun a => realCode (f a))) : Comp o f := by
  obtain ⟨hi, hb⟩ := realCode_iff.mp hc
  have h : Comp o (fun a => (⌊f a⌋ : ℝ) + fraction (binary (f a))) := by effective
  simpa only [fraction_binary, Int.floor_add_fract] using h

private theorem binary_rat : Comp o (fun q : ℚ => binary q) := by
  have h (q : ℚ) : binary q = (fun k => decide (⌊q * 2 ^ (k + 1)⌋ % 2 = 1)) := by
    funext k
    rw [binary, ← Rat.floor_cast (α := ℝ), Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat]
  rw [funext h]
  effective

theorem binary_iff : Comp o (binary x) ↔ Comp o x := by
  constructor
  · intro hb
    exact (of_realCode (realCode_iff.mpr ⟨(Disc.comp _).const, hb.const⟩)).app (Disc.comp ())
  · intro hx
    by_cases h : Dyadic x
    · obtain ⟨q, rfl⟩ := h.rational
      exact binary_rat.app (Disc.comp q)
    · exact (comp_binary hx.const (fun _ => h)).app (Disc.comp ())

theorem realCode_iff' : Comp o (realCode x) ↔ Comp o x := by
  constructor
  · exact fun hc => (of_realCode hc.const).app (Disc.comp ())
  · intro hx
    exact (realCode_iff.mpr ⟨(Disc.comp _).const, (binary_iff.mpr hx).const⟩).app (Disc.comp ())

@[effective] theorem binary_of_real (hx : Comp o x) : Comp o (binary x) := binary_iff.mpr hx
@[effective] theorem realCode_of_real (hx : Comp o x) : Comp o (realCode x) := realCode_iff'.mpr hx

end Comp

end

open scoped unitInterval

section

/-- Effective universal quantification over a represented space. -/
class EffCompact (X : Type) [Rep X] : Prop where
  comp_forall : Comp 0 (fun p : X → Prop => ∀ x, p x)

/-- Effective existential quantification over a represented space. -/
class EffOvert (X : Type) [Rep X] : Prop where
  comp_exists : Comp 0 (@Exists X)

variable {α X Y : Type} [Rep α] [Rep X] [Rep Y] {o : Oracle}

@[effective 100] theorem Comp.forall_compact [EffCompact X] {p : α → X → Prop}
    (hp : Comp o p) : Comp o (fun a => ∀ x, p a x) :=
  EffCompact.comp_forall.lift.comp hp

@[effective 100] theorem Comp.exists_overt [EffOvert X] :
    Comp o (@Exists X) := EffOvert.comp_exists.lift

instance [EffCompact X] [EffCompact Y] : EffCompact (X × Y) :=
  ⟨Comp.of_iff (fun _ => Prod.forall) (by effective)⟩

instance [EffOvert X] [EffOvert Y] : EffOvert (X × Y) :=
  ⟨Comp.of_iff (fun _ => Prod.exists) (by effective)⟩

theorem EffCompact.of_surjective [EffCompact X] {f : X → Y} (hf : Comp 0 f)
    (h : Function.Surjective f) : EffCompact Y :=
  ⟨Comp.of_iff (fun _ => h.forall) (by effective)⟩

theorem EffOvert.of_surjective [EffOvert X] {f : X → Y} (hf : Comp 0 f)
    (h : Function.Surjective f) : EffOvert Y :=
  ⟨Comp.of_iff (fun _ => h.exists) (by effective)⟩

/-! ### Finite products -/

private theorem cempty : Comp o (Fin.elim0 : Fin 0 → X) :=
  Comp.pi_iff.mpr fun i => i.elim0

private theorem ccons {n : ℕ} : Comp o (@Fin.cons n (fun _ => X)) := by
  refine Comp.curry (Comp.pi_iff₂.mpr (Fin.cases ?_ (fun i => ?_)))
  · simp only [Fin.cons_zero]
    effective
  · simp only [Fin.cons_succ]
    effective

private theorem cforall_fin {n : ℕ} {s : α → Fin n → Set X}
    (hs : ∀ i, Comp o (fun a (p : X → Prop) => ∀ x ∈ s a i, p x)) :
    Comp o (fun a (p : (Fin n → X) → Prop) => ∀ f, (∀ i, f i ∈ s a i) → p f) := by
  induction n with
  | zero =>
    have h (a) (p : (Fin 0 → X) → Prop) :
        (∀ f, (∀ i, f i ∈ s a i) → p f) ↔ p Fin.elim0 :=
      ⟨fun h => h _ (fun i => i.elim0),
        fun h f _ => (Subsingleton.elim (Fin.elim0 : Fin 0 → X) f) ▸ h⟩
    have := cempty (X := X) (o := o)
    exact Comp.of_iff₂ h (by effective)
  | succ n ih =>
    -- Quantify successively over head and tail.
    let ball (a) (p : X → Prop) := ∀ x ∈ s a 0, p x
    let tail (a) (p : (Fin n → X) → Prop) := ∀ f, (∀ i, f i ∈ s a i.succ) → p f
    have cb : Comp o ball := hs 0
    have ct : Comp o tail := ih fun i => hs i.succ
    have h (a) (p : (Fin (n + 1) → X) → Prop) :
        (∀ f, (∀ i, f i ∈ s a i) → p f) ↔
          ball a (fun x => tail a fun t => p (Fin.cons x t)) := by
      constructor
      · exact fun h x hx t ht => h _ (Fin.forall_fin_succ.mpr ⟨hx, ht⟩)
      · intro h f hf
        rw [← Fin.cons_self_tail f]
        exact h _ (hf 0) _ (fun i => hf i.succ)
    have := ccons (X := X) (n := n) (o := o)
    exact Comp.of_iff₂ h (by effective)

/-- Finite product, with a parameter and varying subsets. -/
theorem Comp.forall_mem_pi {ι : Type} [Rep ι] [Disc ι] [Finite ι] {s : α → ι → Set X}
    (hs : ∀ i, Comp o (fun a (p : X → Prop) => ∀ x ∈ s a i, p x)) :
    Comp o (fun a (p : (ι → X) → Prop) => ∀ f, (∀ i, f i ∈ s a i) → p f) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  have ce : Comp o (e : ι → Fin n) := Comp.of_finite _
  let q (a) (p : (Fin n → X) → Prop) := ∀ f, (∀ i, f i ∈ s a (e.symm i)) → p f
  have cq : Comp o q := cforall_fin fun _ => hs _
  have h (a) (p : (ι → X) → Prop) :
      (∀ f, (∀ i, f i ∈ s a i) → p f) ↔ q a (fun f => p (fun i => f (e i))) := by
    constructor
    · intro h f hf
      exact h _ (fun i => by simpa only [Equiv.symm_apply_apply] using hf (e i))
    · intro h f hf
      simpa only [Equiv.symm_apply_apply] using h (fun i => f (e.symm i)) (fun _ => hf _)
  exact of_iff₂ h (by effective)

instance [Disc X] [Finite X] [EffCompact Y] : EffCompact (X → Y) := by
  have h := Comp.forall_mem_pi (o := 0) (s := fun _ : Unit => fun _ : X => (univ : Set Y))
    (by
      intro _
      simp only [mem_univ, true_implies]
      exact EffCompact.comp_forall.const)
  simp only [mem_univ, implies_true, true_implies] at h
  exact ⟨h.app (Disc.comp ())⟩

private theorem overt_fin [EffOvert X] (n : ℕ) : EffOvert (Fin n → X) := by
  induction n with
  | zero =>
    have h (p : (Fin 0 → X) → Prop) : (∃ f, p f) ↔ p Fin.elim0 :=
      ⟨fun ⟨f, h⟩ => Subsingleton.elim f Fin.elim0 ▸ h, fun h => ⟨_, h⟩⟩
    have := cempty (X := X) (o := 0)
    exact ⟨Comp.of_iff h (by effective)⟩
  | succ n ih =>
    exact EffOvert.of_surjective ccons.uncurry
      (fun f => ⟨(f 0, Fin.tail f), Fin.cons_self_tail f⟩)

instance [Disc X] [Finite X] [EffOvert Y] : EffOvert (X → Y) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin X
  have := overt_fin (X := Y) n
  have ce : Comp 0 (e : X → Fin n) := Comp.of_finite _
  exact EffOvert.of_surjective (f := fun g x => g (e x)) (by effective)
    (fun f => ⟨fun i => f (e.symm i), funext fun x => congrArg f (e.symm_apply_apply x)⟩)

/-! ### Cantor space -/

instance : EffCompact (ℕ → Bool) := by
  refine ⟨Comp.of_decomp Based.presents.post.uncurry ?_⟩
  -- Now an input predicate on tapes comes as a union of finite conjunctions of
  -- observations about individual bits; q indexes the conjunctions used.
  let P (q : List (ℕ × ℕ) → Prop) (n : ℕ) (t : ℕ → Bool) :=
    ∃ l, q l ∧ ∀ i ∈ l, i.1 < n ∧ obs (t i.1) i.2
  have c : Comp 0 P := by unfold P; effective
  -- Look for a uniform bound n on the bit positions needed. At each n we need
  -- only test representatives of the first n bits.
  have hc : Comp 0 (fun q => ∃ n, ∀ m < 2 ^ n, P q n (Nat.testBit m)) := by effective
  refine hc.congr_iff fun q => ⟨?_, ?_⟩
  · rintro ⟨n, hn⟩ t
    obtain ⟨l, hq, hl⟩ := hn _ (Nat.ofBits_lt_two_pow (fun i : Fin n => t i))
    refine ⟨l, hq, fun i hi => ?_⟩
    obtain ⟨hin, ho⟩ := hl i hi
    simpa only [Nat.testBit_ofBits, dite_eq_left hin] using ho
  · intro h
    -- If the predicate holds on all tapes there is a uniform bound, by compactness.
    let U (n) := {t | P q n t}
    obtain ⟨o, hq⟩ := Comp.exists_oracle q
    have ho (n) : IsOpen (U n) := ((c.lift.app hq).app (Disc.comp n)).isOpen_pred
    have hm : Monotone U := by
      rintro _ _ hnm t ⟨l, hql, hl⟩
      exact ⟨l, hql, fun i hi => ⟨(hl i hi).1.trans_le hnm, (hl i hi).2⟩⟩
    have hall : univ ⊆ ⋃ n, U n := by
      intro t _
      obtain ⟨l, hql, hl⟩ := h t
      obtain ⟨n, hn⟩ := (l.finite_toSet.image Prod.fst).bddAbove
      exact mem_iUnion.mpr ⟨n + 1, l, hql, fun i hi =>
        ⟨Nat.lt_succ_of_le (hn ⟨i, hi, rfl⟩), hl i hi⟩⟩
    obtain ⟨n, hn⟩ := isCompact_univ.elim_directed_cover U ho hall hm.directed_le
    exact ⟨n, fun _ _ => hn (mem_univ _)⟩

/-! ### Intervals -/

instance : EffCompact I := by
  refine EffCompact.of_surjective (f := fun t => ⟨fraction t, fraction_mem t⟩)
    (by effective) (fun x => ?_)
  rcases lt_or_eq_of_le x.property.2 with h | h
  · exact ⟨_, Subtype.ext ((fraction_binary x).trans (Int.fract_eq_self.mpr ⟨x.property.1, h⟩))⟩
  · exact ⟨_, Subtype.ext (fraction_one.trans h.symm)⟩

/-- A dense sequence of computable points (uniformly computable). -/
theorem EffOvert.of_denseRange [Disc X] [TopologicalSpace Y] [TopRep Y] {f : X → Y}
    (hf : Comp 0 f) (hd : DenseRange f) : EffOvert Y := by
  refine ⟨Comp.of_based ?_⟩
  intro δ _ _ p hp
  have h (a : δ) : (∃ y, p a y) ↔ ∃ x, p a (f x) := by
    obtain ⟨_, ha⟩ := Comp.exists_oracle a
    have ho := (hp.lift.app ha).isOpen_pred
    exact ⟨hd.exists_mem_open ho, fun ⟨_, h⟩ => ⟨_, h⟩⟩
  exact Comp.of_iff h (by effective)

instance : EffOvert ℝ :=
  EffOvert.of_denseRange EffReal.comp_ratCast Rat.denseRange_cast

instance : EffOvert I := by
  refine EffOvert.of_surjective ?_ (projIcc_surjective (zero_le_one' ℝ))
  unfold projIcc
  effective

private theorem uIcc_range (a b : ℝ) : uIcc a b = range (fun x : I => (x : ℝ) * (b - a) + a) := by
  change _ = range (unitInterval.domRestrict ((· + a) ∘ (· * (b - a))))
  rw [range_domRestrict, image_comp]
  rw [unitInterval, ← uIcc_of_le zero_le_one, image_mul_const_uIcc, image_add_const_uIcc,
    zero_mul, zero_add, one_mul, sub_add_cancel]

namespace Comp

@[effective] theorem forall_uIcc {a b : α → ℝ} {p : α → ℝ → Prop}
    (ha : Comp o a) (hb : Comp o b) (hp : Comp o p) :
    Comp o (fun x => ∀ y ∈ uIcc (a x) (b x), p x y) := by
  simp only [uIcc_range, forall_mem_range]
  effective

@[effective] theorem exists_uIcc {a b : α → ℝ} {p : α → ℝ → Prop}
    (ha : Comp o a) (hb : Comp o b) (hp : Comp o p) :
    Comp o (fun x => ∃ y ∈ uIcc (a x) (b x), p x y) := by
  simp only [uIcc_range, exists_range_iff]
  effective

@[effective] theorem forall_Icc {a b : α → ℝ} {p : α → ℝ → Prop}
    (ha : Comp o a) (hb : Comp o b) (hp : Comp o p) :
    Comp o (fun x => ∀ y ∈ Icc (a x) (b x), p x y) := by
  have h (x) : (∀ y ∈ Icc (a x) (b x), p x y) ↔
      b x < a x ∨ ∀ y ∈ uIcc (a x) (b x), p x y := by
    rcases le_or_gt (a x) (b x) with h | h
    · rw [uIcc_of_le h, or_iff_right h.not_gt]
    · exact iff_of_true (fun _ hy => (h.not_ge (hy.1.trans hy.2)).elim) (.inl h)
  exact of_iff h (by effective)

@[effective] theorem unitInterval_zero : Comp o (0 : I) :=
  EffReal.comp_zero

@[effective] theorem unitInterval_one : Comp o (1 : I) :=
  EffReal.comp_one

end Comp

/-! ### One-sided tapes -/

open Filter Topology

lemma tendsto_truncation (t : ℕ → Bool) :
    Tendsto (fun n => (truncation t n : ℝ)) atTop (𝓝 (fraction t)) :=
  tendsto_atTop_ciSup (fun _ _ h => Rat.cast_le.mpr (truncation_mono t h))
    ⟨fraction t, fun _ ⟨n, hn⟩ => hn ▸ (truncation_fraction t n).1⟩

/-- Strict monotonicity for the pointwise order: if a new bit is added,
the increase never disappears. -/
lemma strictMono_fraction : StrictMono fraction := by
  intro t u h
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h.ne
  have g (n : ℕ) : StrictMono (fun b : Bool => if b then (2:ℝ)⁻¹ ^ (n+1) else 0) := by
    rintro (_|_) (_|_) h <;> try exact absurd h (by decide)
    exact pow_pos (inv_pos.mpr zero_lt_two) _
  have gap_mono : Monotone (fun n => (truncation u n : ℝ) - truncation t n) := by
    apply monotone_nat_of_le_succ
    intro n
    rw [truncation_succ, truncation_succ, add_sub_add_comm]
    exact le_add_of_nonneg_right (sub_nonneg.mpr ((g n).monotone (h.le n)))
  refine sub_pos.mp (lt_of_lt_of_le ?_
    (gap_mono.ge_of_tendsto ((tendsto_truncation u).sub (tendsto_truncation t)) (i+1)))
  have h0 := gap_mono (Nat.zero_le i)
  simp only [truncation_zero, sub_self] at h0
  rw [truncation_succ, truncation_succ, add_sub_add_comm]
  exact add_pos_of_nonneg_of_pos h0 (sub_pos.mpr (g i ((h.le i).lt_of_ne hi)))


/-- Reading a monotone computable function on a tape with semidecidable bits,
we can compute lower bounds: verify them for *all* extensions of the set of bits. -/
theorem Comp.lower_tape {t : α → ℕ → Bool} {f : (ℕ → Bool) → ℝ}
    (cf : Comp o f) (hf : Monotone f) (ct : Comp o (fun a i => t a i = true)) :
    Comp o (fun a => lower (f (t a))) := by
  refine of_iff₂ (q := fun a q =>
    ∀ u, ↑q < f u ∨ ∃ i, t a i = true ∧ u i ≠ true) ?_ (by effective)
  intro a q
  rw [real_lower]
  refine ⟨fun h u => or_iff_not_imp_right.mpr fun hn => h.trans_le (hf ?_),
    fun g => (g (t a)).resolve_right fun ⟨_, p, q⟩ => q p⟩
  push Not at hn
  exact fun i => Bool.le_iff_imp.mpr (hn i)

end

/-- Effective universal quantification on closed balls. -/
class EffProper (E : Type) [PseudoMetricSpace E] [Rep E] : Prop where
  forall_closedBall : Comp 0 (fun (z : E) (r : ℝ) (p : E → Prop) =>
    ∀ x ∈ Metric.closedBall z r, p x)

variable {o : Oracle} {α E F ι : Type} [Rep α] [Rep E] [Rep F] [Rep ι]

namespace Comp

section Metric
variable [PseudoMetricSpace E]

@[effective] theorem forall_closedBall [EffProper E]
    {z : α → E} {r : α → ℝ} {p : α → E → Prop}
    (hz : Comp o z) (hr : Comp o r) (hp : Comp o p) :
    Comp o (fun a => ∀ x ∈ Metric.closedBall (z a) (r a), p a x) := by
  let q (z : E) (r : ℝ) (p : E → Prop) := ∀ x ∈ Metric.closedBall z r, p x
  have h : Comp o q := EffProper.forall_closedBall.lift
  show Comp o (fun a => q (z a) (r a) (p a))
  effective

variable [EffMetric E]

@[effective] theorem comp_dist : Comp o (@dist E _) :=
  EffMetric.comp_dist.lift

theorem of_approx [Disc ι] {f : α → E} {s : α → ι → E} {e : α → ι → ℝ}
    (hs : Comp o s) (he : Comp o e)
    (hb : ∀ a i, dist (f a) (s a i) ≤ e a i) (ht : ∀ a ε, 0 < ε → ∃ i, e a i < ε) :
    Comp o f := by
  let t := {x : α × ℚ × ι | e x.1 x.2.2 < x.2.1}
  refine EffMetric.approx (s := t) (g := fun x => s x.val.1 x.val.2.2)
    (by unfold t; effective) (by effective) ?_ ?_
  · exact fun x q hq => ht x q (Rat.cast_pos.mpr hq)
  · intro y
    have h : e y.val.1 y.val.2.2 < y.val.2.1 := y.property
    exact (hb _ _).trans h.le

end Metric

section Normed
variable [SeminormedAddCommGroup E] [NormedSpace ℝ E] [EffNormedSpace E]

@[effective 999] theorem comp_zero : Comp o (0 : E) :=
  EffNormedSpace.comp_zero.lift

@[effective 999] theorem comp_add : Comp o (HAdd.hAdd : E → E → E) :=
  EffNormedSpace.comp_add.lift

@[effective 999] theorem comp_smul : Comp o (HSMul.hSMul : ℝ → E → E) :=
  EffNormedSpace.comp_smul.lift

@[effective 999] theorem comp_neg : Comp o (Neg.neg : E → E) := by
  simp_rw [show (Neg.neg : E → E) = ((-1 : ℝ) • ·) from funext fun _ => (neg_one_smul ℝ _).symm]
  effective

@[effective 999] theorem comp_sub : Comp o (HSub.hSub : E → E → E) := by
  show Comp o (fun (x y : E) => x - y)
  simp_rw [sub_eq_add_neg]
  effective

@[effective 999] theorem comp_norm : Comp o (@norm E _) := by
  rw [show (@norm E _) = (dist · 0) from funext fun _ => (dist_zero_right _).symm]
  effective

end Normed

section WithLp
variable {p : ENNReal}

@[effective] theorem comp_ofLp : Comp o (WithLp.ofLp : WithLp p E → E) :=
  Comp.id (α := WithLp p E)

@[effective] theorem comp_toLp : Comp o (WithLp.toLp p : E → WithLp p E) :=
  Comp.id (α := E)

end WithLp

section ContinuousMap
variable [TopologicalSpace E] [TopologicalSpace F]

@[effective] theorem comp_continuous_coe :
    Comp o (DFunLike.coe : C(E, F) → E → F) :=
  Comp.id (α := C(E, F))

@[effective] theorem continuous_mk {f : α → E → F} {h : ∀ a, Continuous (f a)}
    (hf : Comp o f) : Comp o (fun a => (⟨f a, h a⟩ : C(E, F))) :=
  hf

end ContinuousMap

end Comp

instance : EffNormedSpace ℝ := by
  refine {
    comp_dist := ?_
    approx := ?_
    comp_zero := EffReal.comp_zero
    comp_add := by effective
    comp_smul := ?_ }
  · show Comp 0 (fun (x y : ℝ) => dist x y)
    simp_rw [Real.dist_eq]
    effective
  · intro α ι _ _ _ o f s g hs hg hex herr
    refine Comp.of_error_on (e := fun y => y.val.2.1) hs hg (by effective) ?_ ?_
    · simpa only [Real.dist_eq] using herr
    · intro a ε hε
      obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hε
      obtain ⟨i, hi⟩ := hex a q (Rat.cast_pos.mp hq)
      exact ⟨(q, i), hi, hq'⟩
  · simp_rw [smul_eq_mul]
    effective

instance : EffProper ℝ := by
  constructor
  simp_rw [Real.closedBall_eq_Icc]
  effective

section Lp
variable {p : ENNReal}

instance [Based E] : Based (WithLp p E) := Based.via WithLp.ofLp

instance [EffReg E] [Based E] : EffReg (WithLp p E) :=
  EffReg.of_presents (Presents.via WithLp.ofLp)

instance [EffOvert E] : EffOvert (WithLp p E) :=
  EffOvert.of_surjective Comp.comp_toLp (WithLp.toLp_surjective p)

instance [TopologicalSpace E] [Based E] [TopRep E] [Disc ι] :
    TopRep (WithLp p (ι → E)) :=
  TopRep.inducing ⟨rfl⟩ (Presents.via WithLp.ofLp)

end Lp

/-! ### Products and induced representations -/

section Metric
variable [PseudoMetricSpace E] [PseudoMetricSpace F]

/-- If a presenting map does not increase distance, we can pass the
approximation property back to the domain. -/
theorem EffMetric.of_presents [EffMetric F] (hd : Comp 0 (@dist E _))
    {h : E → F} (hp : Presents h) (hl : ∀ x y, dist (h x) (h y) ≤ dist x y) :
    EffMetric E := by
  refine ⟨hd, ?_⟩
  intro α ι _ _ _ o f s g hs hg hex herr
  exact hp.pull (EffMetric.approx hs (hp.comp.lift.comp hg) hex
    fun y => (hl _ _).trans (herr y))

instance [EffMetric E] {p : E → Prop} : EffMetric (Subtype p) :=
  EffMetric.of_presents
    (by
      show Comp 0 (fun x y : Subtype p => dist x.val y.val)
      effective)
    (Presents.via Subtype.val) (fun _ _ => le_rfl)

instance [EffMetric E] [EffMetric F] : EffMetric (E × F) := by
  constructor
  · show Comp 0 (fun x y : E × F => max (dist x.1 y.1) (dist x.2 y.2))
    effective
  · intro α ι _ _ _ o f s g hs hg hex herr
    have h₁ : Comp o (fun x => (f x).1) := EffMetric.approx hs (g := fun y => (g y).1)
      (by effective) hex fun y => (le_max_left ..).trans (herr y)
    have h₂ : Comp o (fun x => (f x).2) := EffMetric.approx hs (g := fun y => (g y).2)
      (by effective) hex fun y => (le_max_right ..).trans (herr y)
    show Comp o (fun x => ((f x).1, (f x).2))
    effective

/-- Uniform metric on a function space. -/
theorem EffMetric.of_uniform [EffMetric F] [EffCompact ι] [EffOvert ι]
    {ev : E → ι → F} (he : Presents ev)
    (hd : ∀ {x y : E} {r : ℝ}, 0 ≤ r →
      (dist x y ≤ r ↔ ∀ i, dist (ev x i) (ev y i) ≤ r)) :
    EffMetric E := by
  have le (x y) := (hd (dist_nonneg (x := x) (y := y))).mp (le_refl (dist x y))
  constructor
  · have hlo (x : E × E) (q : ℚ) :
        lower (dist x.1 x.2) q ↔ (q : ℝ) < 0 ∨ ∃ i, (q : ℝ) < dist (ev x.1 i) (ev x.2 i) := by
      rw [real_lower]
      rcases lt_or_ge (q : ℝ) 0 with h | h
      · exact iff_of_true (h.trans_le dist_nonneg) (.inl h)
      · rw [or_iff_right (not_lt.mpr h), ← not_le, hd h, not_forall]
        simp only [not_le]
    have hup (x : E × E) (q : ℚ) :
        upper (dist x.1 x.2) q ↔ ∃ t : ℚ, (0 : ℝ) < t ∧ (t : ℝ) < q ∧
          ∀ i, dist (ev x.1 i) (ev x.2 i) < t := by
      rw [real_upper]
      constructor
      · intro h
        obtain ⟨t, ht, ht'⟩ := exists_rat_btwn h
        exact ⟨t, dist_nonneg.trans_lt ht, ht', fun i => (le _ _ i).trans_lt ht⟩
      · rintro ⟨_, ht, ht', h⟩
        exact ((hd ht.le).mpr fun i => (h i).le).trans_lt ht'
    have := he.comp
    exact Comp.curry (Comp.of_cuts
      (Comp.of_iff₂ hlo (by effective)) (Comp.of_iff₂ hup (by effective)))
  · intro α κ _ _ _ o f s g hs hg hex herr
    let s' := {y : (α × ι) × ℚ × κ | (y.1.1, y.2) ∈ s}
    let Z (y : s') : s := ⟨(y.val.1.1, y.val.2), y.property⟩
    have hZ : Comp o Z := by unfold Z; effective
    have : Comp o ev := he.comp.lift
    exact he.pull (Comp.curry (EffMetric.approx
      (s := s') (g := fun y => ev (g (Z y)) y.val.1.2)
      (by unfold s'; effective) (by effective)
      (fun x => hex x.1) fun y => (le _ _ _).trans (herr (Z y))))

variable [Fintype ι]

instance [Disc ι] [EffMetric E] : EffMetric (ι → E) := by
  have : EffCompact ι := ⟨by effective⟩
  have : EffOvert ι := ⟨by effective⟩
  exact EffMetric.of_uniform Presents.id dist_pi_le_iff

instance [EffMetric E] : EffMetric C(I, E) :=
  EffMetric.of_uniform (Presents.via DFunLike.coe) ContinuousMap.dist_le

private theorem two_pos : 0 < (2 : ENNReal).toReal := by simp

omit [Rep ι] [Rep E] in
private theorem pi_dist_le (x y : WithLp 2 (ι → E)) : dist x.ofLp y.ofLp ≤ dist x y :=
  (dist_pi_le_iff dist_nonneg).mpr (PiLp.dist_apply_le x y)

instance [Disc ι] [EffMetric E] : EffMetric (WithLp 2 (ι → E)) := by
  refine EffMetric.of_presents ?_ (Presents.via WithLp.ofLp) pi_dist_le
  show Comp 0 (fun x y => dist x y)
  simp only [PiLp.dist_eq_sum two_pos, ENNReal.toReal_ofNat, Real.rpow_two,
    ← Real.sqrt_eq_rpow]
  effective

/-- To semidecide a universal on one ball, it suffices to semidecide on
a larger ball in another space and cut down effectively. -/
theorem EffProper.of_pull [EffMetric E] [EffProper F]
    {f : E → F} {g : F → E} (hf : Comp 0 f) (hg : Comp 0 g)
    (h : Function.LeftInverse g f) (hd : ∀ x y, dist (f x) (f y) ≤ dist x y) :
    EffProper E := by
  have hb (x : E × ℝ) (p : E → Prop) :
      (∀ y ∈ Metric.closedBall x.1 x.2, p y) ↔
      ∀ z ∈ Metric.closedBall (f x.1) x.2, x.2 < dist (g z) x.1 ∨ p (g z) := by
    constructor
    · exact fun h' z _ => or_iff_not_imp_left.mpr (fun hn => h' _ (not_lt.mp hn))
    · intro h' y hy
      have a := h' (f y) ((hd _ _).trans hy)
      rw [h] at a
      exact a.resolve_left (not_lt.mpr hy)
  exact ⟨Comp.curry (Comp.of_iff₂ hb (by effective))⟩

instance [EffProper E] [EffProper F] : EffProper (E × F) := by
  have h (x : (E × F) × ℝ) (p : E × F → Prop) :
      (∀ z ∈ Metric.closedBall x.1 x.2, p z) ↔
      ∀ y ∈ Metric.closedBall x.1.1 x.2, ∀ z ∈ Metric.closedBall x.1.2 x.2, p (y, z) := by
    simp only [Metric.mem_closedBall, Prod.dist_eq, max_le_iff]
    exact ⟨fun h y hy z hz => h _ ⟨hy, hz⟩, fun h z hz => h _ hz.1 _ hz.2⟩
  exact ⟨Comp.curry (Comp.of_iff₂ h (by effective))⟩

instance [Disc ι] [EffProper E] : EffProper (ι → E) := by
  let s (x : (ι → E) × ℝ) (i) := Metric.closedBall (x.1 i) x.2
  let q (x) (p : (ι → E) → Prop) := ∀ y, (∀ i, y i ∈ s x i) → p y
  have cq : Comp 0 q := Comp.forall_mem_pi (s := s) (by intro i; unfold s; effective)
  have h (x) (p) :
      (∀ y ∈ Metric.closedBall x.1 x.2, p y) ↔ x.2 < 0 ∨ q x p := by
    rcases lt_or_ge x.2 0 with h | h
    · exact iff_of_true (fun _ hy => (h.not_ge (dist_nonneg.trans hy)).elim) (.inl h)
    · simp_rw [or_iff_right (not_lt.mpr h), Metric.mem_closedBall, dist_pi_le_iff h]
      rfl
  exact ⟨Comp.curry (Comp.of_iff₂ h (by effective))⟩

instance [Disc ι] [EffMetric E] [EffProper E] : EffProper (WithLp 2 (ι → E)) :=
  EffProper.of_pull Comp.comp_ofLp Comp.comp_toLp (fun _ => rfl) pi_dist_le

end Metric

variable [Fintype ι]

section
variable [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]

instance [EffNormedSpace E] [EffNormedSpace F] : EffNormedSpace (E × F) := by
  refine { comp_zero := ?_, comp_add := ?_, comp_smul := ?_ }
  · show Comp 0 ((0 : E), (0 : F))
    effective
  · show Comp 0 (fun (x y : E × F) => (x.1 + y.1, x.2 + y.2))
    effective
  · show Comp 0 (fun (c : ℝ) (x : E × F) => (c • x.1, c • x.2))
    effective

instance [Disc ι] [EffNormedSpace E] : EffNormedSpace (ι → E) := by
  refine { comp_zero := ?_, comp_add := ?_, comp_smul := ?_ }
  · show Comp 0 (fun _ : ι => (0 : E))
    effective
  · show Comp 0 (fun (x y : ι → E) i => x i + y i)
    effective
  · show Comp 0 (fun (c : ℝ) (x : ι → E) i => c • x i)
    effective

instance [EffNormedSpace E] : EffNormedSpace C(I, E) := by
  refine { comp_zero := ?_, comp_add := ?_, comp_smul := ?_ }
  · exact (by effective : Comp 0 (fun _ : I => (0 : E)))
  · exact (by effective : Comp 0 (fun (x y : C(I, E)) i => x i + y i))
  · exact (by effective : Comp 0 (fun (c : ℝ) (x : C(I, E)) i => c • x i))

instance [Disc ι] [EffNormedSpace E] : EffNormedSpace (WithLp 2 (ι → E)) := by
  let X := WithLp 2 (ι → E)
  refine { comp_zero := ?_, comp_add := ?_, comp_smul := ?_ }
  · exact (by effective : Comp 0 (0 : ι → E))
  · exact (by effective : Comp 0 (fun (x y : X) => x.ofLp + y.ofLp))
  · exact (by effective : Comp 0 (fun (c : ℝ) (x : X) => c • x.ofLp))

end

end
end OAI.MathematicalPhysics.NewtonianGravity.Four
