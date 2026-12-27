module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Rational.Top

/-!
# Normalized point-count expansions for pure spectra

A total inverse-trace identity (duality) suffices to recover
degree-by-degree functional equations. Another use of the same
rigidity: an expansion from counting an AV via its Euler polynomial
will identify the degree-2 spectra.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tariff.Smooth

open Moon.Rational
open scoped ComplexConjugate

variable {q d : ℕ} {c : ℕ → ℤ} {L : ℤ → Multiset ℂ}

/-- Pure, dual and connected. -/
structure Album (q d : ℕ) (c : ℕ → ℤ) (L : ℤ → Multiset ℂ) : Prop extends Healthy q c L where
  zero : L 0 = {1}
  dual (n : ℕ) : 0 < n →
    (c n : ℂ) / (q : ℂ) ^ (n * d) = ∑ᶠ i, (-1)^i * ((L i).map (fun x => x⁻¹ ^ n)).sum

/-- Normalized point-count expansion. -/
structure Leaf (q d : ℕ) (c : ℕ → ℤ) (L : ℤ → Multiset ℂ) : Prop where
  many : 1 < q
  fin : (Function.support L).Finite
  norm (i) : ∀ x ∈ L i, ∀ σ : ℂ →+* ℂ, ‖σ x‖ = (q : ℝ) ^ ((i : ℝ) / 2)
  zero : L 0 = {1}
  lo (i) : i < 0 → L i = 0
  trace (n : ℕ) : 0 < n →
    (c n : ℂ) / (q : ℂ) ^ (n * d) =
    ∑ᶠ i, (-1)^i * ((L i).map (fun x => (x / (q : ℂ)^i)^n)).sum

/-- There cannot be roots in negative degree, since for any root,
the square of its norm is a positive integer. -/
lemma low (h : Healthy q c L) (i : ℤ) (hi : i < 0) : L i = 0 := by
  refine Multiset.eq_zero_iff_forall_notMem.mpr (fun x hx => ?_)
  have hxI := (h.isol i).integral (fun n hn => ⟨_, h.moment _ n hn⟩) x hx
  have hxN : conj x * x = (q : ℂ)^i := by
    rw [Complex.conj_mul', ← Complex.ofReal_pow,
      show ‖x‖ = _ from h.norm i x hx (.id ℂ),
      ← Real.rpow_mul_natCast (by positivity), Nat.cast_ofNat,
      div_mul_cancel₀ _ (by norm_num), Real.rpow_intCast]
    simp
  have : IsIntegral ℤ ((q : ℚ)^i) := by
    rw [← isIntegral_algebraMap_iff (A := ℚ) (B := ℂ), map_zpow₀, map_natCast, ← hxN]
    exact (hxI.map (starRingEnd ℂ).toIntAlgHom).mul hxI
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp this
  simp only [eq_intCast] at hy
  have hq : 1 < (q : ℚ) := by exact_mod_cast h.many
  have : y < 1 := by exact_mod_cast (show (y : ℚ) < 1 by rw [hy]; exact zpow_lt_one_of_neg₀ hq hi)
  have : 0 < y := by exact_mod_cast (show 0 < (y : ℚ) by rw [hy]; positivity)
  omega

lemma Album.leaf (h : Album q d c L) : Leaf q d c L where
  many := h.many
  fin := h.fin
  norm := h.norm
  zero := h.zero
  lo := low h.toHealthy
  trace n hn := by
    rw [h.dual _ hn]
    refine finsum_congr fun i => ?_
    rcases lt_or_ge i 0 with hi|hi
    · simp [low h.toHealthy i hi]
    obtain ⟨w, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    simp only [zpow_natCast]
    have p := h.pureAt w
    conv_rhs =>
      rw [← p.map_eq (starRingEnd ℂ) (by
        intro x hx; obtain ⟨_, rfl⟩ := IntermediateField.mem_bot.mp hx; simp), Multiset.map_map]
    have hq := h.many
    congr 2
    exact Multiset.map_congr rfl (fun x hx => by
      rw [Function.comp_apply, ← p.adj_eq (by positivity) x hx,
        mul_div_cancel_left₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by positivity)))])

/-- Reverse about d and twist. -/
def turn (q d : ℕ) (L : ℤ → Multiset ℂ) (j : ℤ) : Multiset ℂ :=
  (L (2*d - j)).map fun x => (q : ℂ)^(j - d) * x

lemma turn_turn (hq : 1 < q) : turn q d (turn q d L) = L := by
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  funext j
  simp [turn, ← mul_assoc, ← zpow_add₀ hq,
    show j - d + (2*d - j - d) = 0 by omega]

lemma Leaf.turn_healthy (h : Leaf q d c L) : Healthy q c (turn q d L) where
  many := h.many
  fin := (h.fin.preimage (Equiv.subLeft (2*d : ℤ)).injective.injOn).subset (by
    intro i hi hx
    apply hi
    simp [turn, show L (2*d - i) = 0 from hx])
  norm j y hy σ := by
    have hq := h.many
    have hq : 0 < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
    rw [map_mul, map_zpow₀, map_natCast, norm_mul, norm_zpow, Complex.norm_natCast,
        h.norm _ _ hx, ← Real.rpow_intCast, ← Real.rpow_add hq]
    push_cast; ring_nf
  trace n hn := by
    have hq := h.many
    have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [← finsum_comp_equiv (Equiv.subLeft (2*d : ℤ)),
      ← mul_div_cancel₀ (↑(c n)) (pow_ne_zero (n*d) hq)]
    rw [h.trace _ hn, mul_finsum]
    refine finsum_congr fun i => ?_
    have sign : (-1 : ℂ)^(2*d - i) = (-1)^i := by
      rw [show 2*d - i = 2*(d-i)+i by omega, zpow_add₀ (by norm_num), zpow_mul]
      norm_num
    rw [Equiv.subLeft_apply, sign, turn, sub_sub_cancel, Multiset.map_map,
      show 2*d - i - d = d - i by omega]
    simp [zpow_sub₀ hq, div_eq_mul_inv, mul_assoc, mul_pow,
      Multiset.sum_map_mul_left, Multiset.sum_map_mul_right, pow_mul']
    ac_rfl

lemma Leaf.top (h : Leaf q d c L) : turn q d L (2*d) = {(q : ℂ)^d} := by
  simp [turn, h.zero, two_mul]

lemma Leaf.hi (h : Leaf q d c L) (i : ℤ) (hi : 2*d < i) : turn q d L i = 0 := by
  simp [turn, h.lo _ (sub_neg.mpr hi)]

private lemma Leaf.dim_le (h : Leaf q d c L) {e : ℕ} {M : ℤ → Multiset ℂ}
    (h' : Leaf q e c M) : d ≤ e := by
  by_contra! he
  have := congrFun (h.turn_healthy.unique h'.turn_healthy) (2*d)
  rw [h.top, h'.hi _ (by omega)] at this
  simp at this

lemma Leaf.unique (h : Leaf q d c L) {e : ℕ} {M : ℤ → Multiset ℂ}
    (h' : Leaf q e c M) : d = e ∧ L = M := by
  obtain rfl := le_antisymm (h.dim_le h') (h'.dim_le h)
  refine ⟨rfl, ?_⟩
  simpa only [turn_turn h.many] using
    congrArg (turn q d) (h.turn_healthy.unique h'.turn_healthy)

lemma Album.turn_eq (h : Album q d c L) : turn q d L = L :=
  h.leaf.turn_healthy.unique h.toHealthy

lemma Album.top (h : Album q d c L) : L (2*d) = {(q : ℂ)^d} := by
  rw [← h.turn_eq, h.leaf.top]

lemma Album.hi (h : Album q d c L) (i : ℤ) (hi : 2*d < i) : L i = 0 := by
  rw [← h.turn_eq, h.leaf.hi _ hi]

lemma finsum_int_degree (f : ℤ → ℂ) (b : ℕ)
    (h : ∀ i : ℤ, i < 0 ∨ b ≤ i → f i = 0) :
    ∑ᶠ i, f i = ∑ j ∈ Finset.range b, f j := by
  rw [← Finset.sum_image Nat.cast_injective.injOn]
  refine finsum_eq_sum_of_support_subset _ (fun i hi => ?_)
  have : ¬(i < 0 ∨ b ≤ i) := fun hh => hi (h i hh)
  exact Finset.mem_image.mpr ⟨i.toNat, Finset.mem_range.mpr (by omega), by omega⟩

lemma Album.trace_one (h : Album q d c L) :
    (c 1 : ℂ) / (q : ℂ)^d =
    ∑ j ∈ Finset.range (2*d+3), (-1)^j * ((L j).sum / (q : ℂ)^j) := by
  have tr := h.leaf.trace 1 (by decide)
  rw [finsum_int_degree _ (2*d+3)] at tr
  · simpa [div_eq_mul_inv, Multiset.sum_map_mul_right] using tr
  · intro i hi
    rcases hi with hi|hi
    · simp [h.leaf.lo _ hi]
    · simp [h.hi i (by omega)]

/-- Uniform error beyond the weight-two term. -/
lemma Album.error (h : Album q d c L) :
    ‖(c 1 : ℂ) / (q : ℂ)^d - (1 - (L 1).sum / q + (L 2).sum / (q : ℂ)^2)‖ ≤
    (∑ j ∈ Finset.Ico 3 (2*d+3), ((L j).card : ℝ)) * (q : ℝ)^(-3/2 : ℝ) := by
  rw [h.trace_one, ← Finset.sum_range_add_sum_Ico _ (show 3 ≤ 2*d+3 by omega),
      add_sub_right_comm]
  rw [show (∑ j ∈ Finset.range 3, (-1)^j * ((L j).sum / (q : ℂ)^j)) =
    1 - (L 1).sum / q + (L 2).sum / (q : ℂ)^2 by
    simp [Finset.sum_range_succ, h.zero, sub_eq_add_neg], sub_self, zero_add, Finset.sum_mul]
  refine norm_sum_le_of_le _ (fun j hj => ?_)
  have hj : (3 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Ico.mp hj).1
  have hq : 1 < (q : ℝ) := by exact_mod_cast h.many
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, norm_div, Complex.norm_natCast, one_mul]
  calc
    _ ≤ (L j).card * (q : ℝ)^((j : ℝ)/2) / (q : ℝ)^j :=
        div_le_div_of_nonneg_right ((h.pureAt j).mixedAt.norm_sum_le (.id ℂ)) (by positivity)
    _ ≤ _ := by
      rw [mul_div_assoc, ← Real.rpow_natCast, ← Real.rpow_sub (by positivity)]
      gcongr
      · exact hq.le
      · linarith

/-! ### AV normalization via powersets -/

def bouquet (s : Multiset ℂ) (i : ℤ) : Multiset ℂ :=
  if i < 0 then 0 else (s.powersetCard i.toNat).map Multiset.prod

variable (s : Multiset ℂ)

lemma bouquet_nat (j : ℕ) :
    bouquet s j = (s.powersetCard j).map Multiset.prod := by
  simp [bouquet]

lemma bouquet_bound (i : ℤ) (hi : bouquet s i ≠ 0) : i ∈ Set.Icc (0 : ℤ) s.card := by
  rcases lt_or_ge i 0 with hi'|hi'
  · simp [bouquet, hi'] at hi
  obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hi'
  refine ⟨hi', ?_⟩
  by_contra! lt
  have : s.powersetCard j = 0 := by
    rw [← Multiset.card_eq_zero, Multiset.card_powersetCard]
    exact Nat.choose_eq_zero_of_lt (by omega)
  simp [bouquet_nat, this] at hi

lemma bouquet_two : (bouquet s 2).sum = (s.sum ^ 2 - (s.map (· ^ 2)).sum) / 2 := by
  rw [show (2 : ℤ) = ↑(2 : ℕ) by rfl, bouquet_nat]
  induction s using Multiset.induction with
  | empty => simp
  | cons x s ih =>
    rw [Multiset.powersetCard_cons 1, Multiset.map_add, Multiset.sum_add, ih]
    simp [Multiset.powersetCard_one]
    rw [Multiset.sum_map_mul_left (f := fun x => x), Multiset.map_id']
    ring

open Polynomial in
lemma bouquet_trace (q n : ℕ) :
    (s.map fun x => 1 - (x / (q : ℂ))^n).prod =
    ∑ᶠ i, (-1)^i * ((bouquet s i).map (fun x => (x / (q : ℂ)^i)^n)).sum := by
  rw [finsum_int_degree _ (s.card+1)]
  · let t := s.map fun x => (x / (q : ℂ))^n
    have viet : (t.map fun x => 1 - x).prod =
        ∑ j ∈ Finset.range (s.card+1), (-1)^j * t.esymm j := by
      simpa [map_multiset_prod, t] using
        congrArg (evalRingHom (1 : ℂ)) t.prod_X_sub_X_eq_sum_esymm
    simp only [t, Multiset.map_map, Function.comp_def] at viet
    rw [viet]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [bouquet_nat, zpow_natCast, Multiset.esymm, Multiset.powersetCard_map,
      Multiset.map_map, Function.comp_def]
    congr 2
    refine Multiset.map_congr rfl fun u hu => ?_
    rw [Multiset.prod_map_pow, Multiset.prod_map_div (f := fun x => x)]
    simp [(Multiset.mem_powersetCard.mp hu).2]
  · intro i hi
    have : bouquet s i = 0 := by
      by_contra h
      obtain ⟨_,_⟩ := bouquet_bound s i h
      omega
    simp [this]

lemma Leaf.bouquet_of_formula (hq : 1 < q)
    (hp : ∀ x ∈ s, ∀ σ : ℂ →+* ℂ, ‖σ x‖ = Real.sqrt q)
    (h : ∀ n : ℕ, 0 < n →
      (c n : ℂ) / (q : ℂ)^(n*d) = (s.map fun x : ℂ => 1 - (x/q)^n).prod) :
    Leaf q d c (bouquet s) where
  many := hq
  fin := (Set.finite_Icc _ _).subset (fun i hi => bouquet_bound s i hi)
  zero := by simp [bouquet]
  lo i hi := by simp [bouquet, hi]
  trace n hn := (h n hn).trans (bouquet_trace ..)
  norm i x hx σ := by
    rcases lt_or_ge i 0 with hi|hi
    · simp [bouquet, hi] at hx
    obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    rw [bouquet_nat] at hx
    obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp hx
    obtain ⟨hs, rfl⟩ := Multiset.mem_powersetCard.mp ht
    change normHom (σ t.prod) = _
    rw [map_multiset_prod, map_multiset_prod, Multiset.map_map]
    change (t.map (fun x => ‖σ x‖)).prod = _
    rw [Multiset.map_congr (g := fun _ => Real.sqrt q) rfl
      (fun x hx => hp x (Multiset.mem_of_le hs hx) σ)]
    simp [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (Nat.cast_nonneg q), div_eq_mul_inv, mul_comm]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tariff.Smooth
