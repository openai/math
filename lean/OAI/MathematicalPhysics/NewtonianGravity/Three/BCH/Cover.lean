module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.BCH.Terms

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.BCH

open Finset
variable {k n : ℕ}
variable {M : Type*} [AddCommGroup M] [Module ℚ M]

private theorem coeff_zero (x : ℕ → M)
    (h : ∀ t : ℕ, ∑ i ∈ range k, (t : ℚ) ^ i • x i = 0) (hn : n < k) :
    x n = 0 := by
  induction k generalizing x n with
  | zero => exact absurd hn (Nat.not_lt_zero n)
  | succ k ih =>
    -- Subtract the identity at 2t to eliminate the leading coefficient.
    let y := fun i => ((2 : ℚ) ^ k - 2 ^ i) • x i
    have hy (t : ℕ) : ∑ i ∈ range k, (t : ℚ) ^ i • y i = 0 := by
      have he : y k = 0 := by simp only [y, sub_self, zero_smul]
      have hs : ∑ i ∈ range (k + 1), (t : ℚ) ^ i • y i = 0 := by
        calc
          _ = (2 : ℚ) ^ k • (∑ i ∈ range (k + 1), (t : ℚ) ^ i • x i)
            - ∑ i ∈ range (k + 1), ((2 * t : ℕ) : ℚ) ^ i • x i := by
              rw [smul_sum, ← sum_sub_distrib]
              refine sum_congr rfl fun i _ => ?_
              rw [smul_comm, sub_smul, Nat.cast_mul, Nat.cast_ofNat, mul_pow, mul_smul]
          _ = 0 := by rw [h, h, smul_zero, sub_self]
      rwa [sum_range_succ, he, smul_zero, add_zero] at hs
    have hz {i} (hi : i < k) : x i = 0 := (smul_eq_zero.mp (ih y hy hi)).resolve_left
      (sub_ne_zero.mpr (ne_of_gt (pow_lt_pow_right₀ one_lt_two hi)))
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hn) with hl | rfl
    · exact hz hl
    · specialize h 1
      simp only [Nat.cast_one, one_pow, one_smul] at h
      rwa [sum_range_succ, sum_eq_zero (fun _ hi => hz (mem_range.mp hi)), zero_add] at h

/-- Vector-valued interpolation. -/
public theorem interpolate (x y : ℕ → M)
    (h : ∀ t : ℕ, ∑ i ∈ range k, (t : ℚ) ^ i • x i = ∑ i ∈ range k, (t : ℚ) ^ i • y i)
    (hn : n < k) : x n = y n :=
  sub_eq_zero.mp (coeff_zero (fun i => x i - y i)
    (fun _ => by simp only [smul_sub, sum_sub_distrib, h, sub_self]) hn)

end OAI.MathematicalPhysics.NewtonianGravity.Three.BCH

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.BCH.Assoc

noncomputable section

open Finset

public section

/-! ### Injectivity -/

variable {R S : Type*} {k n m : ℕ}

section

variable [Ring R] [Algebra ℚ R]

theorem exp_nsmul {x : R} (hx : IsNilpotent x) (t : ℕ) :
    IsNilpotent.exp ((t : ℚ) • x) = IsNilpotent.exp x ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.cast_succ, add_smul, one_smul, IsNilpotent.exp_add_of_commute
      ((Commute.refl x).smul_left _) (hx.smul _) hx, ih, pow_succ]

private theorem exp_poly {x : R} (hx : x ^ k = 0) (t : ℚ) :
    IsNilpotent.exp (t • x) =
      ∑ i ∈ range k, t ^ i • (i.factorial : ℚ)⁻¹ • x ^ i := by
  have hz : (t • x) ^ k = 0 := by rw [smul_pow, hx, smul_zero]
  rw [IsNilpotent.exp_eq_sum hz]
  exact sum_congr rfl fun _ _ => by rw [smul_pow, smul_comm]

theorem exp_inj {x y : R} (hx : IsNilpotent x) (hy : IsNilpotent y) :
    IsNilpotent.exp x = IsNilpotent.exp y ↔ x = y := by
  refine ⟨fun h => ?_, congrArg _⟩
  obtain ⟨m, hm⟩ := hx
  obtain ⟨n, hn⟩ := hy
  let k := m + n + 2
  have hx : x ^ k = 0 := pow_eq_zero_of_le (by omega) hm
  have hy : y ^ k = 0 := pow_eq_zero_of_le (by omega) hn
  have he := interpolate (fun i => (i.factorial : ℚ)⁻¹ • x ^ i)
    (fun i => (i.factorial : ℚ)⁻¹ • y ^ i) (fun t => by
      rw [← exp_poly hx, ← exp_poly hy, exp_nsmul ⟨k, hx⟩, exp_nsmul ⟨k, hy⟩, h])
    (show 1 < k by omega)
  simpa using he

theorem alog_exp {x : R} (hx : IsNilpotent x) : alog (IsNilpotent.exp x) = x := by
  obtain ⟨h₁, h₂⟩ := Classical.epsilon_spec
    (p := fun z => IsNilpotent z ∧ IsNilpotent.exp z = IsNilpotent.exp x) ⟨x, hx, rfl⟩
  exact (exp_inj h₁ hx).mp h₂

end

/-! ### Word filtration -/

variable {I J : Type*}

section

variable [Ring R]

/-- Evaluated word. -/
@[expose] def word (x : I → R) (w : List I) : R := (w.map x).prod

@[simp] theorem word_nil (x : I → R) : word x [] = 1 := rfl

theorem word_cons (x : I → R) (i : I) (w : List I) :
    word x (i :: w) = x i * word x w := rfl

theorem word_append (x : I → R) (w v : List I) :
    word x (w ++ v) = word x w * word x v := by
  simp only [word, List.map_append, List.prod_append]

/-- Nil condition: products of length longer than k vanish. -/
@[expose] def WordsZero (k : ℕ) (x : I → R) : Prop :=
  ∀ w, k < w.length → word x w = 0

variable {x : I → R}

variable [Algebra ℚ R]

theorem map_word [Ring S] [Algebra ℚ S] (f : R →ₐ[ℚ] S) {y : I → S}
    (hy : ∀ i, f (x i) = y i) (w : List I) : f (word x w) = word y w := by
  induction w with
  | nil => exact map_one f
  | cons i w ih => rw [word_cons, map_mul, hy, ih, word_cons]

/-- Space spanned by words of length at least n. -/
@[expose] def space (x : I → R) (n : ℕ) : Submodule ℚ R :=
  Submodule.span ℚ {z | ∃ w, n ≤ w.length ∧ word x w = z}

theorem word_mem (x : I → R) (w : List I) (h : n ≤ w.length) :
    word x w ∈ space x n := Submodule.subset_span ⟨w, h, rfl⟩

theorem one_mem_space (x : I → R) : (1 : R) ∈ space x 0 := word_mem x [] le_rfl

theorem space_mono (x : I → R) : Antitone (space x) := by
  intro m n h
  apply Submodule.span_mono
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨w, h.trans hw, rfl⟩

theorem letter_mem (x : I → R) (i : I) : x i ∈ space x 1 := by
  simpa only [word_cons, word_nil, mul_one] using word_mem (n := 1) x [i] le_rfl

variable {a b : R}

theorem mul_mem_space (ha : a ∈ space x m) (hb : b ∈ space x n) :
    a * b ∈ space x (m + n) := by
  induction ha, hb using Submodule.span_induction₂ with
  | mem_mem _ _ ha hb =>
    obtain ⟨w, h, rfl⟩ := ha
    obtain ⟨v, g, rfl⟩ := hb
    rw [← word_append]
    exact word_mem x _ (by rw [List.length_append]; exact Nat.add_le_add h g)
  | zero_left => rw [zero_mul]; exact zero_mem _
  | zero_right => rw [mul_zero]; exact zero_mem _
  | add_left _ _ _ _ _ _ p q => rw [add_mul]; exact add_mem p q
  | add_right _ _ _ _ _ _ p q => rw [mul_add]; exact add_mem p q
  | smul_left _ _ _ _ _ p => rw [smul_mul_assoc]; exact (space _ _).smul_mem _ p
  | smul_right _ _ _ _ _ p => rw [mul_smul_comm]; exact (space _ _).smul_mem _ p

theorem pow_mem_space (ha : a ∈ space x 1) (n : ℕ) : a ^ n ∈ space x n := by
  induction n with
  | zero => rw [pow_zero]; exact one_mem_space _
  | succ n ih => rw [pow_succ]; exact mul_mem_space ih ha

theorem word_mem_of_mem {y : J → R} (hy : ∀ j, y j ∈ space x 1) (w : List J) :
    word y w ∈ space x w.length := by
  induction w with
  | nil => exact one_mem_space _
  | cons i w ih =>
    rw [List.length_cons, Nat.add_comm]
    exact mul_mem_space (hy _) ih

theorem space_le {y : J → R} (hy : ∀ j, y j ∈ space x 1) (n : ℕ) :
    space y n ≤ space x n := by
  apply Submodule.span_le.mpr
  rintro _ ⟨w, hw, rfl⟩
  exact space_mono x hw (word_mem_of_mem hy w)

namespace WordsZero

variable (h : WordsZero k x)
include h

theorem eq_zero (hn : k < n) (ha : a ∈ space x n) : a = 0 := by
  have hle : space x n ≤ ⊥ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w, hw, rfl⟩
    exact (Submodule.mem_bot ℚ).mpr (h w (lt_of_lt_of_le hn hw))
  exact (Submodule.mem_bot ℚ).mp (hle ha)

theorem nil (ha : a ∈ space x 1) : IsNilpotent a :=
  ⟨_, h.eq_zero (Nat.lt_succ_self _) (pow_mem_space ha _)⟩

theorem of_mem {y : J → R} (hy : ∀ j, y j ∈ space x 1) : WordsZero k y :=
  fun w hl => h.eq_zero hl (word_mem_of_mem hy w)

end WordsZero

/-! ### Invert exp -/

private theorem pow_change (ha : a ∈ space x 1) (hb : b ∈ space x 1)
    (he : a - b ∈ space x n) (m : ℕ) :
    a ^ (m + 1) - b ^ (m + 1) ∈ space x (n + m) := by
  induction m with
  | zero => simpa only [Nat.add_zero, Nat.zero_add, pow_one]
  | succ m ih =>
    rw [pow_succ _ (m + 1), pow_succ b (m + 1), ← sub_add_sub_cancel _ (b ^ (m + 1) * a),
      ← sub_mul, ← mul_sub]
    apply add_mem
    · rw [← Nat.add_assoc]; exact mul_mem_space ih ha
    · rw [Nat.add_comm n]
      exact mul_mem_space (pow_mem_space hb _) he

namespace WordsZero

variable (h : WordsZero k x)
include h

private theorem exp_change (ha : a ∈ space x 1) (hb : b ∈ space x 1)
    (he : a - b ∈ space x n) :
    IsNilpotent.exp a - IsNilpotent.exp b - (a - b) ∈ space x (n + 1) := by
  have hk : k < k + 2 := by omega
  rw [IsNilpotent.exp_eq_sum (h.eq_zero hk (pow_mem_space ha _)),
    IsNilpotent.exp_eq_sum (h.eq_zero hk (pow_mem_space hb _)),
    ← sum_sub_distrib, sum_range_succ', sum_range_succ']
  simp only [pow_zero, sub_self, add_zero, Nat.zero_add, pow_one, Nat.factorial_one,
    Nat.cast_one, inv_one, one_smul, add_sub_cancel_right]
  refine sum_mem fun i _ => ?_
  rw [← smul_sub]
  exact (space _ _).smul_mem _ (space_mono x (by omega : n + 1 ≤ n + (i + 1))
    (pow_change ha hb he (i + 1)))

theorem exp_mem (ha : a ∈ space x 1) : IsNilpotent.exp a - 1 ∈ space x 1 := by
  have hm := h.exp_change ha (zero_mem _) (show a - 0 ∈ space x 0 from
    space_mono x (Nat.zero_le _) (sub_mem ha (zero_mem _)))
  rw [IsNilpotent.exp_zero, sub_zero] at hm
  exact sub_add_cancel (IsNilpotent.exp a - 1) a ▸ add_mem hm ha

theorem alog_mem (ha : a - 1 ∈ space x 1) :
    alog a ∈ space x 1 ∧ IsNilpotent.exp (alog a) = a := by
  have app (m : ℕ) : ∃ z ∈ space x 1, a - IsNilpotent.exp z ∈ space x (m + 1) := by
    induction m with
    | zero => exact ⟨0, zero_mem _, by rw [IsNilpotent.exp_zero]; exact ha⟩
    | succ m ih =>
      obtain ⟨z, hz, hd⟩ := ih
      let w := a - IsNilpotent.exp z + z
      have hw : w ∈ space x 1 := add_mem (space_mono x (Nat.succ_pos m) hd) hz
      have he : w - z = a - IsNilpotent.exp z := add_sub_cancel_right _ _
      refine ⟨w, hw, ?_⟩
      have hwd : w - z ∈ space x (m + 1) := by rwa [he]
      have happ := neg_mem (h.exp_change hw hz hwd)
      rwa [he, sub_sub_sub_cancel_right, neg_sub] at happ
  obtain ⟨z, hz, hd⟩ := app k
  rw [sub_eq_zero.mp (h.eq_zero (Nat.lt_succ_self _) hd), alog_exp (h.nil hz)]
  exact ⟨hz, rfl⟩

end WordsZero

theorem unipotent_mul (ha : a - 1 ∈ space x 1) (hb : b - 1 ∈ space x 1) :
    a * b - 1 ∈ space x 1 := by
  have h := add_mem (add_mem
    (space_mono x (show 1 ≤ 1 + 1 from Nat.le_succ _) (mul_mem_space ha hb)) hb) ha
  rwa [sub_mul, one_mul, sub_add_cancel, mul_sub, mul_one, sub_add_sub_cancel] at h

theorem WordsZero.exp_prod_mem (h : WordsZero k x) (xs : List R)
    (hx : ∀ a ∈ xs, a ∈ space x 1) :
    (xs.map IsNilpotent.exp).prod - 1 ∈ space x 1 := by
  induction xs with
  | nil =>
    rw [List.map_nil, List.prod_nil, sub_self]
    exact zero_mem _
  | cons a xs ih =>
    rw [List.map_cons, List.prod_cons]
    exact unipotent_mul (h.exp_mem (hx a (List.mem_cons_self ..)))
      (ih (fun _ h => hx _ (List.mem_cons_of_mem _ h)))

/-- Associative BCH: log of a product. -/
@[expose] def logProds (x : Fin m → R) : R :=
  alog ((List.ofFn x).map IsNilpotent.exp).prod

namespace WordsZero

variable {x : Fin m → R} (h : WordsZero k x)
include h

theorem logProds_spec : logProds x ∈ space x 1 ∧
    IsNilpotent.exp (logProds x) = ((List.ofFn x).map IsNilpotent.exp).prod := by
  refine h.alog_mem (h.exp_prod_mem _ (fun a ha => ?_))
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
  exact letter_mem x i

theorem map_logProds [Ring S] [Algebra ℚ S] (f : R →ₐ[ℚ] S) {y : Fin m → S}
    (hy : ∀ i, f (x i) = y i) :
    f (logProds x) = logProds y := by
  have hz := h.nil h.logProds_spec.1
  conv_rhs => rw [logProds]
  rw [← alog_exp (hz.map f), ← hz.map_exp, h.logProds_spec.2,
    map_list_prod, List.map_map, List.map_ofFn, List.map_ofFn]
  congr 3
  exact funext fun i => ((h.nil (letter_mem x i)).map_exp f).trans (congrArg _ (hy i))

end WordsZero
end

/-! ### Coefficient extraction on paths -/

local notation "EndQ" => Module.End ℚ (ℕ → ℚ)

private theorem path_apply (i : Fin n → Fin m) (a : Fin m) (f : ℕ → ℚ) (p : ℕ) :
    path i a f p =
      if hp : p < n then if i ⟨p, hp⟩ = a then f (p + 1) else 0 else 0 := by
  by_cases hp : p < n
  · by_cases hi : i ⟨p, hp⟩ = a <;> simp [path, step, hp, hi]
  · simp [path, step, hp]

private theorem path_zero (i : Fin n → Fin m) : WordsZero n (path i) := by
  have van (w : List (Fin m)) (f : ℕ → ℚ) (p : ℕ) (hpos : 0 < w.length)
      (h : n < p + w.length) : word (path i) w f p = 0 := by
    induction w generalizing p with
    | nil => exact absurd hpos (lt_irrefl _)
    | cons a w ih =>
      rw [word_cons, Module.End.mul_apply, path_apply]
      rw [List.length_cons] at h
      split_ifs
      · exact ih _ (by omega) (by omega)
      · rfl
      · rfl
  intro w h
  exact LinearMap.ext fun _ => funext fun _ => van _ _ _ (by omega) (by omega)

private theorem entry_word (i : Fin n → Fin m) (w : List (Fin m)) :
    entry n (word (path i) w) = if List.ofFn i = w then 1 else 0 := by
  let f : ℕ → ℚ := fun p => if p = n then 1 else 0
  suffices ∀ p ≤ n, word (path i) w f p =
      if (List.ofFn i).drop p = w then 1 else 0 by
    change word (path i) w f 0 = _
    have h := this 0 (Nat.zero_le n)
    rw [List.drop_zero] at h
    exact h
  induction w with
  | nil =>
    intro p hp
    change (if p = n then 1 else 0) = _
    simp only [List.drop_eq_nil_iff, List.length_ofFn, show p = n ↔ n ≤ p by omega]
  | cons a w ih =>
    intro p hp
    rw [word_cons, Module.End.mul_apply, path_apply]
    rcases Nat.lt_or_eq_of_le hp with hl | rfl
    · rw [dite_eq_left hl, ih _ hl, List.drop_eq_getElem_cons (l := List.ofFn i) (i := p)
        (by simpa using hl), List.getElem_ofFn]
      by_cases hi : i ⟨p, hl⟩ = a <;> simp [hi]
    · rw [dite_eq_right (lt_irrefl _), List.drop_eq_nil_iff.mpr (by simp)]
      simp

private theorem coeff_log (i : Fin n → Fin m) :
    assocCoeff i = entry n (logProds (path i)) := by
  rw [logProds, List.map_ofFn]
  rfl

theorem assocCoeff_zero (i : Fin 0 → Fin m) : assocCoeff i = 0 := by
  have h := path_zero i
  rw [coeff_log, h.eq_zero (Nat.zero_lt_one) h.logProds_spec.1, map_zero]

private theorem prod_single {M : Type*} [Monoid M] (a : Fin m) (x : Fin m → M)
    (h : ∀ b, b ≠ a → x b = 1) : (List.ofFn x).prod = x a := by
  induction m with
  | zero => exact Fin.elim0 a
  | succ m ih =>
    rw [List.ofFn_succ, List.prod_cons]
    refine Fin.cases ?_ (fun j => ?_) a h
    · intro h
      rw [List.prod_eq_one, mul_one]
      intro y hy
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy
      exact h _ (Fin.succ_ne_zero _)
    · intro h
      rw [h _ (Ne.symm (Fin.succ_ne_zero _)), one_mul]
      exact ih j _ (fun _ he => h _ (fun e => he (Fin.succ_inj.mp e)))

theorem assocCoeff_one (i : Fin 1 → Fin m) : assocCoeff i = 1 := by
  have hzero (a) (ha : a ≠ i 0) : path i a = 0 := by
    refine LinearMap.ext fun f => funext fun p => ?_
    change path i a f p = 0
    rw [path_apply]
    split
    · rw [ite_eq_right]
      rename_i hp
      rw [Subsingleton.elim (⟨p, hp⟩ : Fin 1) 0]
      exact Ne.symm ha
    · rfl
  have hn := (path_zero i).nil (letter_mem (path i) (i 0))
  rw [assocCoeff, prod_single (i 0), alog_exp hn]
  · simp [entry, path_apply]
  · exact fun _ ha => by rw [hzero _ ha, IsNilpotent.exp_zero]

/-! ### Associative expansion -/

variable [Ring R] [Algebra ℚ R]

/-- Homogeneous chunk of the associative expansion. -/
@[expose] def chunk (x : Fin m → R) (n : ℕ) : R :=
  ∑ i : Fin n → Fin m, assocCoeff i • word x (List.ofFn i)

theorem chunk_zero (x : Fin m → R) : chunk x 0 = 0 :=
  sum_eq_zero fun _ _ => by rw [assocCoeff_zero, zero_smul]

private theorem detect_len (x : Fin m → R) (w : List (Fin m)) (n : ℕ) :
    (∑ i : Fin n → Fin m, entry n (word (path i) w) • word x (List.ofFn i)) =
      if n = w.length then word x w else 0 := by
  split
  · subst n
    rw [sum_eq_single w.get, entry_word, ite_eq_left (List.ofFn_get _), List.ofFn_get, one_smul]
    · intro i _ hi
      rw [entry_word, ite_eq_right, zero_smul]
      exact fun e => hi (List.ofFn_injective (e.trans (List.ofFn_get _).symm))
    · exact fun h => (h (mem_univ _)).elim
  · rename_i h
    refine sum_eq_zero fun i _ => ?_
    rw [entry_word, ite_eq_right, zero_smul]
    rintro rfl
    exact h List.length_ofFn.symm

private theorem detect {x : Fin m → R} (hx : WordsZero k x) (w : List (Fin m)) :
    (∑ n : Fin (k + 1), ∑ i : Fin n.val → Fin m,
      entry n (word (path i) w) • word x (List.ofFn i)) = word x w := by
  simp only [detect_len]
  rw [Fin.sum_univ_eq_sum_range (fun n => if n = w.length then word x w else 0)]
  by_cases h : k < w.length
  · simp [hx w h]
  · simpa using (sum_ite_eq' (range (k + 1)) w.length (fun _ => word x w)).trans
      (ite_eq_left (mem_range.mpr (by omega)))

private theorem expansion_aux {x : Fin m → R} (hx : WordsZero k x)
    [Ring S] [Algebra ℚ S] (y : Fin m → S) (f : S →ₐ[ℚ] R)
    (p : (n : Fin (k + 1)) → (Fin n.val → Fin m) → S →ₐ[ℚ] EndQ)
    (hf : ∀ a, f (y a) = x a)
    (hp : ∀ n i a, p n i (y a) = path i a)
    (hext : ∀ z, f z = 0 → (∀ n i, p n i z = 0) → z = 0) :
    logProds x = ∑ n : Fin (k + 1), chunk x n := by
  have hy : WordsZero k y := by
    intro w hw
    apply hext
    · rw [map_word f hf, hx w hw]
    · intro n i
      rw [map_word _ (hp n i), path_zero i w (by omega)]
  have expand (z : S) (hz : z ∈ space y 1) : f z =
      ∑ n : Fin (k + 1), ∑ i : Fin n.val → Fin m,
        entry n (p n i z) • word x (List.ofFn i) := by
    induction hz using Submodule.span_induction with
    | mem _ hz =>
      obtain ⟨w, _, rfl⟩ := hz
      rw [map_word _ hf]
      simp_rw [map_word _ (hp _ _)]
      exact (detect hx w).symm
    | zero => simp only [map_zero, zero_smul, sum_const_zero]
    | add _ _ _ _ ha hb => simp only [map_add, add_smul, sum_add_distrib, ha, hb]
    | smul _ _ _ ha =>
      simp only [map_smul, ha, smul_sum, smul_assoc]
  rw [← hy.map_logProds f hf, expand _ hy.logProds_spec.1]
  exact sum_congr rfl fun n _ => sum_congr rfl fun i _ => by
    rw [hy.map_logProds _ (hp n i), coeff_log]

theorem logProds_eq_sum {x : Fin m → R} (hx : WordsZero k x) :
    logProds x = ∑ n ∈ range (k + 1), chunk x n := by
  rw [← Fin.sum_univ_eq_sum_range]
  let I := Σ n : Fin (k + 1), Fin n.val → Fin m
  let y : Fin m → R × (I → EndQ) := fun a => (x a, fun i => path i.2 a)
  exact expansion_aux hx y (AlgHom.fst ..)
    (fun n i => (Pi.evalAlgHom ℚ (fun _ : I => EndQ) ⟨n, i⟩).comp (AlgHom.snd ..))
    (fun _ => rfl) (fun _ _ _ => rfl)
    (fun _ h h' => Prod.ext h (funext (fun i => h' i.1 i.2)))

end
end
end OAI.MathematicalPhysics.NewtonianGravity.Three.BCH.Assoc

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.BCH.Assoc

noncomputable section

open LieAlgebra Finset

-- Associative algebras as Lie algebras.
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 100] LieAlgebra.ofAssociativeAlgebra

variable {R S : Type*} [Ring R] [Algebra ℚ R] [Ring S] [Algebra ℚ S]
  {I : Type*} {k m n : ℕ}

/-! ### Adjoint -/

theorem right_pow (x y : R) (n : ℕ) :
    ((LinearMap.mulRight ℚ x : Module.End ℚ R) ^ n) y = y * x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, LinearMap.mulRight_apply, pow_succ, mul_assoc]

theorem right_exp {x : R} (hx : IsNilpotent x) :
    IsNilpotent (LinearMap.mulRight ℚ x : Module.End ℚ R) ∧
    ∀ y, (IsNilpotent.exp (LinearMap.mulRight ℚ x : Module.End ℚ R)) y =
      y * IsNilpotent.exp x := by
  obtain ⟨n, hn⟩ := hx
  have h : (LinearMap.mulRight ℚ x : Module.End ℚ R) ^ n = 0 :=
    LinearMap.ext fun y => (right_pow x y n).trans (by rw [hn, mul_zero]; rfl)
  refine ⟨⟨n, h⟩, fun y => ?_⟩
  rw [IsNilpotent.exp_eq_sum h, LinearMap.sum_apply, IsNilpotent.exp_eq_sum hn, mul_sum]
  exact sum_congr rfl fun _ _ => by rw [LinearMap.smul_apply, right_pow, mul_smul_comm]

theorem ad_exp {x : R} (hx : IsNilpotent x) :
    IsNilpotent (ad ℚ R x) ∧
    ∀ y, IsNilpotent.exp x * y =
      ((IsNilpotent.exp (ad ℚ R x)) y) * IsNilpotent.exp x := by
  let L := Algebra.lmul ℚ R
  let r : Module.End ℚ R := LinearMap.mulRight ℚ (-x)
  have hc : Commute (L x) r := LinearMap.ext fun y => (mul_assoc x y (-x)).symm
  obtain ⟨hr, he⟩ := right_exp hx.neg
  have ha : ad ℚ R x = L x + r := LinearMap.ext fun y => by
    change x * y - y * x = x * y + y * (-x)
    rw [mul_neg, sub_eq_add_neg]
  rw [ha]
  refine ⟨hc.isNilpotent_add (hx.map L) hr, fun y => ?_⟩
  rw [IsNilpotent.exp_add_of_commute hc (hx.map L) hr, ← hx.map_exp, Module.End.mul_apply]
  change _ = IsNilpotent.exp x * ((IsNilpotent.exp r) y) * _
  rw [show (IsNilpotent.exp r) y = _ from he y, mul_assoc, mul_assoc,
    hx.exp_neg_mul_exp_self, mul_one]

theorem prod_ad_exp {xs : List R} (h : ∀ x ∈ xs, IsNilpotent x) (y : R) :
    (xs.map IsNilpotent.exp).prod * y =
      ((xs.map (IsNilpotent.exp ∘ ad ℚ R)).prod y) * (xs.map IsNilpotent.exp).prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, Function.comp_apply, Module.End.mul_apply]
    rw [mul_assoc, ih (fun _ hx => h _ (List.mem_cons_of_mem _ hx)),
      ← mul_assoc, (ad_exp (h _ (List.mem_cons_self ..))).2, mul_assoc]

/-- Adjoint words die at twice the length bound, by distributing letters to left and right. -/
theorem WordsZero.ad_map {x : I → R} (h : WordsZero k x) :
    WordsZero (2 * k) (ad ℚ R ∘ x) := by
  have aux (y : R) (w l r : List I) (hw : 2 * k < w.length + l.length + r.length) :
      word x l * (word (ad ℚ R ∘ x) w y) * word x r = 0 := by
    induction w generalizing l r with
    | nil =>
      rw [List.length_nil] at hw
      by_cases hl : k < l.length
      · rw [h l hl, zero_mul, zero_mul]
      · rw [h r (by omega), mul_zero]
    | cons i w ih =>
      rw [List.length_cons] at hw
      rw [word_cons, Module.End.mul_apply, Function.comp_apply, ad_apply,
        Ring.lie_def, mul_sub, sub_mul]
      have hl := ih (l ++ [i]) r (by rw [List.length_append, List.length_singleton]; omega)
      have hr := ih l (i :: r) (by rw [List.length_cons]; omega)
      rw [word_append, word_cons, word_nil, mul_one] at hl
      rw [word_cons] at hr
      rw [← mul_assoc _ (x i), hl, ← mul_assoc _ _ (x i), mul_assoc _ (x i), hr, sub_self]
  intro w hw
  exact LinearMap.ext fun y => by simpa using aux y w [] [] (by simpa)

/-- Adjoint respects log of product, even before we know this is a Lie polynomial. -/
theorem ad_logProds {x : Fin m → R} (h : WordsZero k x) :
    ad ℚ R (logProds x) = logProds (ad ℚ R ∘ x) := by
  obtain ⟨hz, he⟩ := h.logProds_spec
  obtain ⟨hn, ha⟩ := ad_exp (h.nil hz)
  obtain ⟨hz', he'⟩ := h.ad_map.logProds_spec
  apply (exp_inj hn (h.ad_map.nil hz')).mp
  rw [he']
  apply LinearMap.ext
  intro y
  apply (h.nil hz).isUnit_exp.mul_right_cancel
  rw [← ha, he, prod_ad_exp]
  · simp only [List.map_ofFn, Function.comp_assoc]
  · intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact h.nil (letter_mem x i)

/-! ### Dynkin projection in a grading -/

section

/-- Place degrees 0 through k in an auxiliary algebra S. -/
structure Grading (k : ℕ) (R S : Type*) [Ring R] [Algebra ℚ R] [Ring S] [Algebra ℚ S] where
  put : ℕ → R →ₗ[ℚ] S
  put_one : put 0 1 = 1
  mul_put : ∀ m n a b, put m a * put n b = put (m + n) (a * b)
  vanish : ∀ {n}, k < n → ∀ a, put n a = 0

namespace Grading

variable (g : Grading k R S)

theorem lie_put (m n : ℕ) (a b : R) : ⁅g.put m a, g.put n b⁆ = g.put (m + n) ⁅a, b⁆ := by
  rw [Ring.lie_def, mul_put, mul_put, Ring.lie_def, map_sub, Nat.add_comm m]

theorem word_put (x : I → R) (w : List I) :
    word (g.put 1 ∘ x) w = g.put w.length (word x w) := by
  induction w with
  | nil => exact g.put_one.symm
  | cons i w ih =>
    rw [word_cons, ih, Function.comp_apply, mul_put, word_cons, List.length_cons, Nat.add_comm]

theorem wordsZero (x : I → R) : WordsZero k (g.put 1 ∘ x) :=
  fun w hw => by rw [word_put, g.vanish hw]

end Grading
end

theorem coeff_mul (i : Fin n → Fin m) : (n : ℚ) * coeff i = assocCoeff i := by
  cases n with
  | zero => rw [Nat.cast_zero, zero_mul, assocCoeff_zero]
  | succ n =>
    by_cases h : n + 1 = 1
    · obtain rfl : n = 0 := Nat.succ.inj h
      rw [coeff_one, assocCoeff_one]; simp
    · rw [coeff_def, ite_eq_right h, mul_div_cancel₀]
      exact_mod_cast Nat.succ_ne_zero n

namespace Grading

variable (g : Grading k R S) (H : S)
  (euler : ∀ n a, ⁅g.put n a, H⁆ = (n : ℚ) • g.put n a)
include euler

theorem lhs (x : Fin m → R) (n : ℕ) :
    ⁅chunk (g.put 1 ∘ x) n, H⁆ = g.put n ((n : ℚ) • chunk x n) := by
  have ce : chunk (g.put 1 ∘ x) n = g.put n (chunk x n) := by
    simp only [chunk, word_put, List.length_ofFn, map_sum, map_smul]
  rw [ce, euler, map_smul]

theorem ad_word (x : Fin m → R) (i : Fin (n + 1) → Fin m) :
    word (ad ℚ S ∘ (g.put 1 ∘ x)) (List.ofFn i) H =
      g.put (n + 1) (nest (n + 1) (x ∘ i)) := by
  induction n with
  | zero =>
    rw [List.ofFn_succ, List.ofFn_zero, word_cons, word_nil, mul_one,
      Function.comp_apply, ad_apply, Function.comp_apply, euler, Nat.cast_one, one_smul]
    rfl
  | succ n ih =>
    rw [List.ofFn_succ, word_cons, Module.End.mul_apply, ih, Function.comp_apply,
      ad_apply, Function.comp_apply, lie_put, Nat.add_comm 1, nest]
    rfl

theorem rhs (x : Fin m → R) (n : ℕ) :
    chunk (ad ℚ S ∘ (g.put 1 ∘ x)) n H = g.put n ((n : ℚ) • term n (List.ofFn x)) := by
  cases n with
  | zero => rw [chunk_zero, term_zero, smul_zero, map_zero]; rfl
  | succ n =>
    rw [chunk, LinearMap.sum_apply, term_ofFn, smul_sum, map_sum]
    exact sum_congr rfl fun _ _ => by
      rw [LinearMap.smul_apply, g.ad_word H euler, smul_smul, coeff_mul, map_smul]

theorem dynkin (out : S →ₗ[ℚ] R)
    (readout : ∀ n a, out (g.put n a) = if n = k then a else 0)
    (x : Fin m → R) :
    chunk x k = term k (List.ofFn x) := by
  by_cases hk : k = 0
  · subst k
    rw [chunk_zero, term_zero]
  have hw := g.wordsZero x
  have h := LinearMap.congr_fun (ad_logProds hw) H
  rw [logProds_eq_sum hw, logProds_eq_sum hw.ad_map,
    map_sum, LinearMap.sum_apply, LinearMap.sum_apply] at h
  have he := congrArg out h
  simp only [map_sum, ad_apply, g.lhs H euler, g.rhs H euler, readout] at he
  rw [sum_ite_eq', sum_ite_eq', ite_eq_left (mem_range.mpr (by omega)),
    ite_eq_left (mem_range.mpr (by omega))] at he
  exact smul_right_injective _ (Nat.cast_ne_zero.mpr hk) he

end Grading

/-! ### Shift matrices -/

namespace Shifts

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

section

abbrev Seq (k : ℕ) (V : Type*) := Fin (k + 1) → V

def shift (k n : ℕ) (A : Module.End ℚ V) : Module.End ℚ (Seq k V) where
  toFun f i :=
    if h : i.val + n < k + 1 then A (f ⟨_, h⟩) else 0
  map_add' f g := funext fun i => by
    dsimp; split
    · rw [map_add]
    · simp
  map_smul' t f := funext fun i => by
    dsimp; split
    · rw [map_smul]
    · simp

theorem shift_apply (A : Module.End ℚ V) (f : Seq k V) (i) :
    shift k n A f i = if h : i.val + n < k + 1 then A (f ⟨_, h⟩) else 0 := by
  unfold shift; rfl

variable (ρ : R →ₐ[ℚ] Module.End ℚ V)

def grading (k : ℕ) : Grading k R (Module.End ℚ (Seq k V)) where
  put n :=
    { toFun := fun a => shift k n (ρ a)
      map_add' a b := LinearMap.ext fun f => funext fun i => by
        simp only [shift_apply, LinearMap.add_apply, Pi.add_apply]; split
        · rw [map_add, LinearMap.add_apply]
        · rw [add_zero]
      map_smul' t a := LinearMap.ext fun f => funext fun i => by
        simp only [shift_apply, LinearMap.smul_apply, Pi.smul_apply]; split
        · rw [map_smul, LinearMap.smul_apply, RingHom.id_apply]
        · rw [smul_zero] }
  put_one := by
    change shift k 0 (ρ 1) = 1
    exact LinearMap.ext fun f => funext fun i => by
      rw [map_one, shift_apply, dite_eq_left (by omega)]; rfl
  vanish := by
    intro n h a
    change shift k n (ρ a) = 0
    exact LinearMap.ext fun f => funext fun i => by
      rw [shift_apply, dite_eq_right (by omega)]; rfl
  mul_put m n a b := by
    change shift k m (ρ a) * shift k n (ρ b) = shift k (m + n) (ρ (a * b))
    refine LinearMap.ext fun f => funext fun i => ?_
    rw [Module.End.mul_apply, shift_apply, shift_apply]
    by_cases h : i.val + m < k + 1
    · rw [dite_eq_left h, shift_apply]
      by_cases h' : i.val + (m + n) < k + 1
      · have h'' : i.val + m + n < k + 1 := by omega
        have he : (⟨_, h''⟩ : Fin (k + 1)) = ⟨_, h'⟩ := Fin.ext (Nat.add_assoc ..)
        rw [dite_eq_left h', dite_eq_left h'', map_mul, ← he]
        rfl
      · rw [dite_eq_right h', dite_eq_right (by simp; omega), map_zero]
    · rw [dite_eq_right h, dite_eq_right (by omega)]

theorem put_apply (n) (a : R) (f : Seq k V) (i) :
    (grading ρ k).put n a f i =
      if h : i.val + n < k + 1 then ρ a (f ⟨_, h⟩) else 0 :=
  shift_apply _ _ _

theorem row (n) (hn : n ≤ k) (a : R) (f : Seq k V) :
    (grading ρ k).put n a f 0 = ρ a (f ⟨n, by omega⟩) := by
  simp [put_apply, Nat.lt_succ_of_le hn]

end

variable (ρ : R →ₐ[ℚ] Module.End ℚ V)

def euler : Module.End ℚ (Seq k V) where
  toFun f i := (i.val : ℚ) • f i
  map_add' _ _ := funext fun _ => smul_add _ _ _
  map_smul' _ _ := funext fun _ => smul_comm _ _ _

theorem lie_euler (n : ℕ) (a : R) :
    ⁅(grading ρ k).put n a, euler⁆ = (n : ℚ) • (grading ρ k).put n a := by
  let x := (grading ρ k).put n a
  refine LinearMap.ext fun f => funext fun i => ?_
  change x (euler f) i - (i.val : ℚ) • x f i = (n : ℚ) • x f i
  unfold x
  rw [put_apply, put_apply]
  split
  · rename_i h
    change ρ a (((i.val + n : ℕ) : ℚ) • f ⟨_, h⟩) - _ = _
    rw [map_smul, Nat.cast_add, add_smul, add_sub_cancel_left]
  · rw [smul_zero, smul_zero, sub_self]

def upperRight : Module.End ℚ (Seq k R) →ₗ[ℚ] R where
  toFun A := A (fun i => if i.val = k then 1 else 0) 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Shifts

open Shifts in
public theorem chunk_eq_term (x : Fin m → R) (n : ℕ) :
    chunk x n = term n (List.ofFn x) := by
  let ρ := Algebra.lmul ℚ R
  refine (grading ρ n).dynkin _ (lie_euler ρ) upperRight (fun j a => ?_) x
  by_cases hj : j ≤ n
  · simp [upperRight, row ρ j hj, ρ]
  · rw [ite_eq_right (by omega), Grading.vanish _ (by omega), map_zero]

/-! ### Associative BCH -/

public section

namespace WordsZero

theorem logProds_eq_trunc {x : Fin m → R} (h : WordsZero k x) :
    logProds x = trunc k (List.ofFn x) := by
  simp only [logProds_eq_sum h, chunk_eq_term, trunc]

variable {x : I → R} (h : WordsZero k x)
include h

theorem trunc_spec {xs : List R} (hx : ∀ a ∈ xs, a ∈ space x 1) :
    trunc k xs ∈ space x 1 ∧ IsNilpotent.exp (trunc k xs) = (xs.map IsNilpotent.exp).prod := by
  have hy (i) : xs.get i ∈ space x 1 := hx _ (List.get_mem _ _)
  have hw := h.of_mem hy
  rw [← List.ofFn_get xs, ← hw.logProds_eq_trunc]
  exact ⟨space_le hy 1 hw.logProds_spec.1, hw.logProds_spec.2⟩

theorem append {xs ys : List R}
    (hx : ∀ a ∈ xs, a ∈ space x 1) (hy : ∀ a ∈ ys, a ∈ space x 1) :
    trunc k (xs ++ ys) = trunc k [trunc k xs, trunc k ys] := by
  obtain ⟨ax, bx⟩ := h.trunc_spec hx
  obtain ⟨ay, by'⟩ := h.trunc_spec hy
  obtain ⟨al, bl⟩ := h.trunc_spec (xs := xs ++ ys)
    (fun a ha => (List.mem_append.mp ha).elim (hx a) (hy a))
  obtain ⟨ar, br⟩ := h.trunc_spec (xs := [_, _]) (by simpa using And.intro ax ay)
  apply (exp_inj (h.nil al) (h.nil ar)).mp
  rw [bl, br]
  simp only [List.map_append, List.prod_append, List.map_cons, List.prod_cons, bx, by']
  simp

variable {a b : R}

private theorem semiconj_exp {z : R} (ha : a ∈ space x 1) (hb : b ∈ space x 1)
    (hab : SemiconjBy z a b) : z * IsNilpotent.exp a = IsNilpotent.exp b * z := by
  rw [IsNilpotent.exp_eq_sum (h.eq_zero (Nat.lt_succ_self _) (pow_mem_space ha _)),
    IsNilpotent.exp_eq_sum (h.eq_zero (Nat.lt_succ_self _) (pow_mem_space hb _)),
    mul_sum, sum_mul]
  exact sum_congr rfl fun i _ => (hab.pow_right i).smul_right _

theorem conj (ha : a ∈ space x 1) (hb : b ∈ space x 1) :
    trunc k [a, b, -a] = cut k (ad ℚ R a) b := by
  obtain ⟨ht, he⟩ := h.trunc_spec (xs := [a, b, -a]) (by simp [ha, hb])
  have hp (n : ℕ) : (ad ℚ R a ^ n) b ∈ space x (n + 1) := by
    induction n with
    | zero => exact hb
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, ad_apply, Ring.lie_def]
      refine sub_mem ?_ (mul_mem_space ih ha)
      exact Nat.add_comm 1 _ ▸ mul_mem_space ha ih
  have hg : cut k (ad ℚ R a) b ∈ space x 1 := by
    rw [cut_apply]
    exact sum_mem fun i _ => (space _ _).smul_mem _ (space_mono x (Nat.succ_pos i) (hp i))
  obtain ⟨hn, hz⟩ := ad_exp (h.nil ha)
  have hc := (FinExp.exp hn).eq (h.eq_zero (Nat.lt_succ_self _) (hp k))
  specialize hz b
  rw [hc] at hz
  apply (exp_inj (h.nil ht) (h.nil hg)).mp
  rw [he, List.map_cons, List.map_cons, List.map_singleton, List.prod_cons, List.prod_cons,
    List.prod_singleton, ← mul_assoc, h.semiconj_exp hb hg hz,
    mul_assoc, (h.nil ha).exp_mul_exp_neg_self, mul_one]

end WordsZero

private theorem of_list (xs : List R) (h : ∀ l : List R, l ⊆ xs → k < l.length → l.prod = 0) :
    IsNilpotent (trunc k xs) ∧ IsNilpotent.exp (trunc k xs) = (xs.map IsNilpotent.exp).prod := by
  have hw : WordsZero k xs.get := by
    refine fun w hw => h (w.map xs.get) ?_ (by simpa)
    intro a ha
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    exact List.get_mem _ _
  rw [← List.ofFn_get xs, ← hw.logProds_eq_trunc]
  exact ⟨hw.nil hw.logProds_spec.1, hw.logProds_spec.2⟩

theorem isNilpotent_trunc (xs : List R)
    (h : ∀ l : List R, l ⊆ xs → k < l.length → l.prod = 0) :
    IsNilpotent (trunc k xs) := (of_list xs h).1

theorem exp_trunc (xs : List R)
    (h : ∀ l : List R, l ⊆ xs → k < l.length → l.prod = 0) :
    IsNilpotent.exp (trunc k xs) = (xs.map IsNilpotent.exp).prod := (of_list xs h).2

end
end
end OAI.MathematicalPhysics.NewtonianGravity.Three.BCH.Assoc

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.BCH

noncomputable section

open LieAlgebra Assoc

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 100] LieAlgebra.ofAssociativeAlgebra

universe u

/-- A degree-tagged associative cover. -/
public structure Cover (k : ℕ) (L R : Type*) [LieRing L] [LieAlgebra ℚ L]
    [Ring R] [Algebra ℚ R] where
  put : ℕ → L →ₗ[ℚ] R
  get : (ℕ → ℚ) → (R →ₗ[ℚ] L)
  lie_put : ∀ m n x y, ⁅put m x, put n y⁆ = put (m + n) ⁅x, y⁆
  vanish : ∀ {n}, k < n → ∀ x, put n x = 0
  wordsZero : WordsZero k (put 1)
  get_put : ∀ {n}, 0 < n → n ≤ k → ∀ t x, get t (put n x) = t n • x

variable {L : Type u} [LieRing L] [LieAlgebra ℚ L] {k : ℕ}

/-! ### Construction -/

namespace Cover

open Shifts

def act (n : ℕ) (x : L) : Module.End ℚ (ℚ × L) where
  toFun p := (0, (p.1 * (n : ℚ)) • x + ⁅x, p.2⁆)
  map_add' p q := by
    refine Prod.ext (zero_add _).symm ?_
    dsimp
    rw [add_mul, add_smul, lie_add, add_add_add_comm]
  map_smul' t p := by
    refine Prod.ext (smul_zero t).symm ?_
    dsimp
    rw [mul_assoc, mul_smul, lie_smul, smul_add]

theorem act_apply (n : ℕ) (x : L) (p : ℚ × L) :
    act n x p = (0, (p.1 * (n : ℚ)) • x + ⁅x, p.2⁆) := rfl

def actL (n : ℕ) : L →ₗ[ℚ] Module.End ℚ (ℚ × L) where
  toFun := act n
  map_add' x y := LinearMap.ext fun p => by
    refine Prod.ext (zero_add _).symm ?_
    rw [LinearMap.add_apply, act_apply, act_apply, act_apply, smul_add, add_lie,
      add_add_add_comm]
    rfl
  map_smul' t x := LinearMap.ext fun p => by
    refine Prod.ext (smul_zero t).symm ?_
    rw [LinearMap.smul_apply, act_apply, act_apply, smul_comm _ t, smul_lie, ← smul_add]
    rfl

theorem lie_act (m n : ℕ) (x y : L) : ⁅act m x, act n y⁆ = act (m + n) ⁅x, y⁆ := by
  refine LinearMap.ext fun p => Prod.ext (sub_self _) ?_
  rw [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply]
  simp only [act_apply, Prod.snd_sub, zero_mul, zero_smul, zero_add, lie_add,
    lie_smul, Nat.cast_add, mul_add, add_smul]
  rw [add_sub_add_comm, ← lie_lie, ← lie_skew y x, smul_neg, sub_neg_eq_add, add_comm (_ • _)]

def extract (t : ℕ → ℚ) : Module.End ℚ (Seq k (ℚ × L)) →ₗ[ℚ] L where
  toFun A := (A (fun i => (t i / (i.val : ℚ), 0)) 0).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem extract_put {n : ℕ} (hn : 0 < n) (hk : n ≤ k) (t : ℕ → ℚ) (x : L) :
    extract t ((grading (AlgHom.id ℚ (Module.End ℚ (ℚ × L))) k).put n (act n x)) = t n • x := by
  let f : Seq k (ℚ × L) := fun i => (t i / (i.val : ℚ), 0)
  change ((grading (AlgHom.id ℚ (Module.End ℚ (ℚ × L))) k).put n (act n x) f 0).2 = _
  rw [row _ _ hk, AlgHom.id_apply, act_apply]
  change (t n / (n : ℚ) * n) • x + ⁅x, 0⁆ = _
  rw [lie_zero, add_zero, div_mul_cancel₀]
  exact_mod_cast hn.ne'

end Cover

open Shifts Cover in
public theorem exists_cover (k : ℕ) (L : Type u) [LieRing L] [LieAlgebra ℚ L] :
    ∃ (R : Type u) (_ : Ring R) (_ : Algebra ℚ R), Nonempty (Cover k L R) := by
  let g := grading (AlgHom.id ℚ (Module.End ℚ (ℚ × L))) k
  refine ⟨Module.End ℚ (Seq k (ℚ × L)), inferInstance, inferInstance, ⟨{
    put := fun n => (g.put n).comp (actL n)
    get := extract
    lie_put := fun m n x y => ?_
    vanish := fun h x => g.vanish h _
    wordsZero := g.wordsZero (act 1)
    get_put := fun hn hk t x => extract_put hn hk t x
  }⟩⟩
  change ⁅g.put _ (act m x), g.put _ (act n y)⁆ = g.put _ (act _ _)
  rw [g.lie_put, lie_act]

end
end OAI.MathematicalPhysics.NewtonianGravity.Three.BCH
