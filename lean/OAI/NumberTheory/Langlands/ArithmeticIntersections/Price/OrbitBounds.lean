module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Contact
import OAI.NumberTheory.Langlands.Profile.Roll
import OAI.NumberTheory.Langlands.PrimeBasic

/-!
# Orbit finiteness and bounds

Any profile has a finite number of legs in each orbit, uniformly.
Also bounds the potential function (sum of contacts with a fixed profile),
even for source time tending to ±∞.
-/

public noncomputable section

open Real Set Multiplicative

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] (v : FinPlace K)
  {x y : TimeGroup Gal(K/ℚ)} {a b : Profile Gal(K/ℚ)}

local notation "G" => Gal(K/ℚ)

/-- Right translation by integer pitches and label. -/
@[expose] def hop (i : ℤ × G) : TimeGroup G := (ofAdd (i.1 * logPrime v.p), i.2)

omit [IsGalois ℚ K] in
lemma hop_injective : Function.Injective (hop v) := by
  intro i j h
  have h' := congrArg (fun x => toAdd x.1) h
  exact Prod.ext (Int.cast_injective (mul_right_cancel₀ (logPrime_pos v.p).ne' h')) (show (hop v i).2 = _
    from congrArg Prod.snd h)

omit [IsGalois ℚ K] in
lemma hop_inv (i : ℤ × G) : hop v (-i.1, i.2⁻¹) = (hop v i)⁻¹ :=
  Prod.ext (by simp [hop]) rfl

variable {v} in
lemma Orbit.exists_hop (ho : Orbit v x y) : ∃ i, y = x * hop v i :=
  let ⟨j, hj, _⟩ := ho
  ⟨(j, x.2⁻¹ * y.2), Prod.ext (toAdd.injective hj) (mul_inv_cancel_left ..).symm⟩

omit [IsGalois ℚ K] in
lemma exists_hops (a b : Profile G) : ∃ s : Finset (ℤ × G), ∀ i x,
    a x ≠ 0 → b (x * hop v i) ≠ 0 → i ∈ s := by
  obtain ⟨A, hA⟩ := a.exists_timeBound
  obtain ⟨B, hB⟩ := b.exists_timeBound
  refine ⟨(Finset.Icc ⌈(-B-A)/logPrime v.p⌉ ⌊(B+A)/logPrime v.p⌋) ×ˢ Finset.univ, ?_⟩
  intro i x ha hb
  have ⟨_, _⟩ := abs_le.mp (hA x ha)
  have h : |toAdd x.1 + i.1 * logPrime v.p| ≤ B := hB _ hb
  rw [abs_le] at h
  rw [Finset.mem_product, Finset.mem_Icc, Int.ceil_le, Int.le_floor,
    div_le_iff₀ (logPrime_pos _), le_div_iff₀ (logPrime_pos _)]
  exact ⟨⟨by linarith, by linarith⟩, Finset.mem_univ _⟩

lemma orbit_cover (a : Profile G) : ∃ n : ℕ, ∀ z, ∃ s : Finset (TimeGroup G),
    s.card ≤ n ∧ ∀ x, Orbit v z x → a x ≠ 0 → x ∈ s := by
  classical
  obtain ⟨t, ht⟩ := exists_hops v a a
  refine ⟨t.card, fun z => ?_⟩
  by_cases h : ∃ x, Orbit v z x ∧ a x ≠ 0
  · obtain ⟨y, hy, hne⟩ := h
    refine ⟨t.image (fun i => y * hop v i), Finset.card_image_le, ?_⟩
    intro x hx hne'
    obtain ⟨i, rfl⟩ := (hy.symm.trans hx).exists_hop
    exact Finset.mem_image.mpr ⟨i, ht _ _ hne hne', rfl⟩
  · exact ⟨∅, by simp, fun x hx hne => (h ⟨x, hx, hne⟩).elim⟩

lemma coeff_bounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ i g h, coeff v i g h ≤ C := by
  obtain ⟨C, hc⟩ := (finite_range (fun gh : G × G => coeff v 0 gh.1 gh.2)).bddAbove
  have hl := (logPrime_pos v.p).le
  have hl' : 0 ≤ logPrime v.p / (v.ramIdx ℚ : ℝ) := by positivity
  refine ⟨_, hl'.trans (le_max_right C _), ?_⟩
  intro i g h
  by_cases hi : i = 0
  · subst i
    exact (hc ⟨(g,h), rfl⟩).trans (le_max_left ..)
  apply le_trans _ (le_max_right ..)
  by_cases hm : Matched v i g h
  · rw [hm.coeff_nonzero_shift hi]
    gcongr
    exact mul_le_of_le_one_right hl (min_le_left ..)
  · rwa [coeff_off hm]

lemma weighted_contact_bounded (a : Profile G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, a y * contact v x y ≤ C := by
  obtain ⟨A, ha⟩ := (a.weight 1).bdd
  obtain ⟨B, hb, hc⟩ := coeff_bounded v
  refine ⟨_, mul_nonneg (le_trans (norm_nonneg _) (ha 1)) hb, ?_⟩
  intro x y
  rw [contact_comm]
  by_cases h : Orbit v y x
  · obtain ⟨i, hi, _⟩ := h
    rw [contact_eq hi, ← mul_assoc, mul_comm (a y)]
    have hw := ha y
    rw [Profile.norm_apply, Profile.weight_apply, one_mul] at hw
    exact mul_le_mul_of_nonneg hw (hc ..) (mul_nonneg (exp_pos _).le (a.nonneg y)) hb
  · rw [contact_off h, mul_zero]
    exact mul_nonneg (le_trans (norm_nonneg _) (ha 1)) hb

lemma exists_depthBound (a b : Profile G) : ∃ D, DepthBound v a b D := by
  obtain ⟨n, hn⟩ := orbit_cover v a
  obtain ⟨m, hm⟩ := orbit_cover v b
  obtain ⟨A, ha, hA⟩ := weighted_contact_bounded v a
  obtain ⟨B, hb, hB⟩ := weighted_contact_bounded v b
  refine ⟨n * (m * (A+B)), ?_⟩
  intro z s t hs ht
  obtain ⟨s', hn', hs'⟩ := hn z
  obtain ⟨t', hm', ht'⟩ := hm z
  have hsn := (Finset.card_le_card (show s ⊆ s' from
    fun x hx => hs' x (hs x hx).1 (hs x hx).2)).trans hn'
  have htm := (Finset.card_le_card (show t ⊆ t' from
    fun y hy => ht' y (ht y hy).1 (ht y hy).2)).trans hm'
  calc
    _ ≤ ∑ _x ∈ s, ∑ _y ∈ t, (A+B) := by
      gcongr with x y
      rw [add_mul]
      exact add_le_add (by rw [contact_comm]; exact hA ..) (hB ..)
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      gcongr

variable {v}

/-- Potential of a profile, the inner sum in overlap. -/
@[expose] def potential (v : FinPlace K) (b : Profile G) (x : TimeGroup G) : ℝ :=
  ∑' y, b y * contact v x y

lemma potential_eq_sum {s : Finset (TimeGroup G)}
    (hs : ∀ y, Orbit v x y → b y ≠ 0 → y ∈ s) :
    potential v b x = ∑ y ∈ s, b y * contact v x y := by
  refine tsum_eq_sum fun y hy => ?_
  by_cases h : Orbit v x y
  · rw [not_ne_iff.mp (mt (hs y h) hy), zero_mul]
  · rw [contact_off h, mul_zero]

lemma potential_bounded (v : FinPlace K) (b : Profile G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, potential v b x ≤ C := by
  obtain ⟨n, hn⟩ := orbit_cover v b
  obtain ⟨B, hb, hB⟩ := weighted_contact_bounded v b
  refine ⟨n * B, by positivity, fun x => ?_⟩
  obtain ⟨s, hn', hs⟩ := hn x
  rw [potential_eq_sum hs]
  apply le_trans (Finset.sum_le_sum (fun y _ => hB x y))
  rw [Finset.sum_const, nsmul_eq_mul]
  gcongr

lemma potential_nonneg (v : FinPlace K) (b : Profile G) (x) : 0 ≤ potential v b x :=
  tsum_nonneg fun y => mul_nonneg (b.nonneg y) (contact_nonneg ..)

lemma DepthBound.nonneg {D : ℝ} (h : DepthBound v a b D) : 0 ≤ D := by
  simpa using h 1 ∅ ∅ (by simp) (by simp)

lemma DepthBound.symm {D : ℝ} (h : DepthBound v a b D) : DepthBound v b a D := by
  intro z s t hs ht
  rw [Finset.sum_comm]
  apply le_trans _ (h z t s ht hs)
  refine Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => ?_
  rw [add_comm, contact_comm]

lemma DepthBound.mono {D D' : ℝ} {a' b' : Profile G} (h : DepthBound v a b D)
    (ha : a' ≤ a) (hb : b' ≤ b) (hd : D ≤ D') : DepthBound v a' b' D' := by
  intro z s t hs ht
  have hs' x hx := lt_of_lt_of_le ((a'.nonneg x).lt_of_ne' (hs x hx).2) (ha x)
  have ht' y hy := lt_of_lt_of_le ((b'.nonneg y).lt_of_ne' (ht y hy).2) (hb y)
  apply le_trans _ ((h z s t (fun x hx => ⟨(hs x hx).1, (hs' x hx).ne'⟩)
    (fun y hy => ⟨(ht y hy).1, (ht' y hy).ne'⟩)).trans hd)
  exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_right (add_le_add (ha x) (hb y)) (contact_nonneg ..)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
