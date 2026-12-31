module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Algebra.Polynomial.Roots

/-!
# Polynomiality by finite differences along meshes

Over a field of characteristic zero, a measurement with vanishing forward differences
of order `d + 1` is polynomial of degree `≤ d`. We give criteria including on the integers
and on rational intervals. For an iterated difference of order `n` expanded into
translated values, see Mathlib's `fwdDiff_iter_eq_sum_shift`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Euler

open Polynomial
open scoped fwdDiff

variable {k A : Type*} [Field k] {d : ℕ}

variable {f : A → k} {U : Set A}

/-- Polynomials fitting every finite subset with bounded degree globalize. -/
lemma fit_of_finite {ι : A → k} (hι : Function.Injective ι)
    (h : ∀ s : Finset A, (↑s : Set A) ⊆ U →
      ∃ p : k[X], p.natDegree ≤ d ∧ ∀ a ∈ s, f a = p.eval (ι a)) :
    ∃ p : k[X], p.natDegree ≤ d ∧ ∀ a ∈ U, f a = p.eval (ι a) := by
  classical
  obtain hf | hi := U.finite_or_infinite
  · simpa using h hf.toFinset (by simp)
  obtain ⟨s, hs, hc⟩ := hi.exists_subset_card_eq (d + 1)
  obtain ⟨p, hp, ep⟩ := h s hs
  refine ⟨p, hp, fun a ha ↦ ?_⟩
  obtain ⟨q, hq, eq⟩ := h (insert a s) (by rw [Finset.coe_insert]; exact Set.insert_subset ha hs)
  have : p = q := by
    refine eq_of_natDegree_lt_card_of_eval_eq' _ _ (s.image ι) ?_ ?_
    · intro b' hb'
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hb'
      rw [← ep b hb, ← eq b (Finset.mem_insert_of_mem hb)]
    rw [Finset.card_image_of_injective _ hι, hc]
    exact Nat.lt_succ_of_le (max_le hp hq)
  rw [this]
  exact eq a (Finset.mem_insert_self ..)

section Mesh
variable [AddCommMonoid A] [LinearOrder A] [IsOrderedAddMonoid A]

/-- Vanishing forward differences of order `d + 1` with step `t`. Used on intervals. -/
def Mesh (d : ℕ) (f : A → k) (U : Set A) (t : A) : Prop :=
  ∀ a ∈ U, a + (d + 1) • t ∈ U → Δ_[t]^[d + 1] f a = 0

variable {t a : A} (hU : U.OrdConnected) (ht : 0 ≤ t)

include hU ht

lemma mesh_mem (ha : a ∈ U) {m n : ℕ} (hn : a + n • t ∈ U) (hm : m ≤ n) :
    a + m • t ∈ U :=
  hU.out ha hn ⟨le_add_of_nonneg_right (nsmul_nonneg ht _),
    add_le_add_right (nsmul_le_nsmul_left ht hm) _⟩

lemma Mesh.higher (h : Mesh d f U t) {n : ℕ} (hd : d < n) (ha : a ∈ U) (hn : a + n • t ∈ U) :
    Δ_[t]^[n] f a = 0 := by
  induction n, hd using Nat.le_induction generalizing a with
  | base => exact h a ha hn
  | succ n _ ih =>
    have h1 : a + t ∈ U := by
      simpa using mesh_mem hU ht ha hn (Nat.succ_pos n)
    rw [Function.iterate_succ_apply', fwdDiff, ih ha (mesh_mem hU ht ha hn (Nat.le_succ _)),
      ih h1 (by rwa [add_assoc, ← succ_nsmul']), sub_self]

lemma Mesh.newton (h : Mesh d f U t) (ha : a ∈ U) {n : ℕ} (hn : a + n • t ∈ U) :
    f (a + n • t) = ∑ i ∈ Finset.range (d + 1), n.choose i • Δ_[t]^[i] f a := by
  rw [shift_eq_sum_fwdDiff_iter t f]
  rcases le_total (n + 1) (d + 1) with hd | hd
  · apply Finset.sum_subset (Finset.range_mono hd)
    intro i _ hi
    rw [Finset.mem_range, not_lt] at hi
    rw [Nat.choose_eq_zero_of_lt hi, zero_smul]
  · symm
    apply Finset.sum_subset (Finset.range_mono hd)
    intro i hi hdi
    rw [Finset.mem_range, not_lt] at hdi
    rw [Finset.mem_range, Nat.lt_succ_iff] at hi
    rw [h.higher hU ht hdi ha (mesh_mem hU ht ha hn hi), smul_zero]

variable [CharZero k]

lemma Mesh.fit (h : Mesh d f U t) (ha : a ∈ U)
    (ι : A →+ k) (ht' : ι t ≠ 0) :
    ∃ p : k[X], p.natDegree ≤ d ∧ ∀ n : ℕ, a + n • t ∈ U →
      f (a + n • t) = p.eval (ι (a + n • t)) := by
  let L := (X - C (ι a)) * C ((ι t)⁻¹)
  have hL : L.natDegree ≤ 1 := (natDegree_mul_C_le ..).trans_eq (natDegree_X_sub_C _)
  refine ⟨∑ i ∈ Finset.range (d + 1),
    (descPochhammer k i).comp L * C ((i.factorial : k)⁻¹ * Δ_[t]^[i] f a), ?_, ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ (fun i hi ↦ ?_)
    refine (natDegree_mul_C_le ..).trans (natDegree_comp_le.trans ?_)
    rw [descPochhammer_natDegree]
    rw [Finset.mem_range, Nat.lt_succ_iff] at hi
    simpa using Nat.mul_le_mul hi hL
  · intro n hn
    have : L.eval (ι (a + n • t)) = n := by
      simp [L, nsmul_eq_mul, mul_inv_cancel_right₀ ht']
    rw [h.newton hU ht ha hn, eval_finsetSum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [eval_mul, eval_comp, this, eval_C, nsmul_eq_mul,
      Nat.cast_choose_eq_descPochhammer_div, div_eq_mul_inv, mul_assoc]

omit ht

/-- Mesh criterion. Every finite sequence of differences must have a common positive
subdivision `t` for which the recurrence holds. -/
theorem mesh_generic (ι : A →+ k) (hι : Function.Injective ι)
    (h : ∀ (s : Finset A) (a : A), ∃ t > 0, Mesh d f U t ∧
      ∀ b ∈ s, a ≤ b → ∃ n : ℕ, b = a + n • t) :
    ∃ p : k[X], p.natDegree ≤ d ∧ ∀ b ∈ U, f b = p.eval (ι b) := by
  apply fit_of_finite hι
  intro s hs
  obtain rfl | hs' := s.eq_empty_or_nonempty
  · exact ⟨0, by simp, by simp⟩
  let a := s.min' hs'
  have ha : a ∈ U := hs (s.min'_mem hs')
  obtain ⟨t, ht, hm, hb⟩ := h s a
  have ht' : ι t ≠ 0 := fun e ↦ ht.ne' (hι (e.trans (map_zero ι).symm))
  obtain ⟨p, hp, ep⟩ := hm.fit hU ht.le ha ι ht'
  refine ⟨p, hp, fun b hb' ↦ ?_⟩
  obtain ⟨n, he⟩ := hb b hb' (s.min'_le b hb')
  rw [he]
  exact ep n (he ▸ hs hb')

end Mesh

variable [CharZero k]

theorem mesh_nat_interval {U : Set ℕ} (hU : U.OrdConnected) {f : ℕ → k}
    (h : Mesh d f U 1) :
    ∃ p : k[X], p.natDegree ≤ d ∧ ∀ n ∈ U, f n = p.eval (n : k) := by
  refine mesh_generic hU (Nat.castAddMonoidHom k) Nat.cast_injective
    (fun _ a ↦ ⟨1, zero_lt_one, h, fun b _ hb ↦ ⟨b - a, ?_⟩⟩)
  simp only [nsmul_eq_mul, mul_one, Nat.cast_id]
  omega

theorem mesh_nat {f : ℕ → k} (h : Δ_[1]^[d + 1] f = 0) :
    ∃ p : k[X], p.natDegree ≤ d ∧ ∀ n, f n = p.eval (n : k) := by
  have he : Mesh d f Set.univ 1 := fun n _ _ ↦ congrFun h n
  simpa using mesh_nat_interval Set.ordConnected_univ he

theorem mesh_int_interval {U : Set ℤ} (hU : U.OrdConnected) {f : ℤ → k}
    (h : Mesh d f U 1) :
    ∃ p : k[X], p.natDegree ≤ d ∧ ∀ n ∈ U, f n = p.eval (n : k) := by
  refine mesh_generic hU (Int.castAddHom k) Int.cast_injective
    (fun _ a ↦ ⟨1, zero_lt_one, h, fun b _ hb ↦ ⟨(b - a).toNat, ?_⟩⟩)
  simp only [nsmul_eq_mul, mul_one]
  omega

theorem mesh_int {f : ℤ → k} (h : Δ_[1]^[d + 1] f = 0) :
    ∃ p : k[X], p.natDegree ≤ d ∧ ∀ n, f n = p.eval (n : k) := by
  have he : Mesh d f Set.univ 1 := fun n _ _ ↦ congrFun h n
  simpa using mesh_int_interval Set.ordConnected_univ he

lemma rat_step {q : ℚ} (hq : 0 ≤ q) {n : ℕ} (hn : 0 < n) (hd : q.den ∣ n) :
    ∃ m : ℕ, q = m • (n : ℚ)⁻¹ := by
  have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  obtain ⟨m, rfl⟩ := hd
  refine ⟨q.num.toNat * m, ?_⟩
  rw [nsmul_eq_mul, ← div_eq_mul_inv, eq_div_iff hn', Nat.cast_mul, ← mul_assoc,
    Rat.mul_den_eq_num, Nat.cast_mul, ← Int.cast_natCast q.num.toNat,
    Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)]

theorem mesh_rat_cofinal {U : Set ℚ} (hU : U.OrdConnected) {f : ℚ → k}
    (h : ∀ n : ℕ, 0 < n → ∃ m : ℕ, 0 < m ∧ n ∣ m ∧ Mesh d f U (m : ℚ)⁻¹) :
    ∃ p : k[X], p.natDegree ≤ d ∧ ∀ q ∈ U, f q = p.eval (q : k) := by
  refine mesh_generic hU (Rat.castHom k).toAddMonoidHom Rat.cast_injective (fun s a ↦ ?_)
  let e (b : ℚ) := (b - a).den
  have hpos : 0 < ∏ b ∈ s, e b :=
    Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun b _ ↦ (b - a).den_pos.ne')
  obtain ⟨m, hm, hdiv, hf⟩ := h _ hpos
  refine ⟨_, inv_pos.mpr (Nat.cast_pos.mpr hm), hf, fun b hb hle ↦ ?_⟩
  obtain ⟨n, hn⟩ := rat_step (sub_nonneg.mpr hle) hm ((Finset.dvd_prod_of_mem e hb).trans hdiv)
  exact ⟨n, by rw [← hn, add_sub_cancel]⟩

theorem mesh_rat_interval {U : Set ℚ} (hU : U.OrdConnected) {f : ℚ → k}
    (h : ∀ t > 0, Mesh d f U t) :
    ∃ p : k[X], p.natDegree ≤ d ∧ ∀ q ∈ U, f q = p.eval (q : k) :=
  mesh_rat_cofinal hU fun n hn ↦ ⟨n, hn, dvd_refl _, h _ (inv_pos.mpr (Nat.cast_pos.mpr hn))⟩

theorem mesh_rat {f : ℚ → k} (h : ∀ t > 0, Δ_[t]^[d + 1] f = 0) :
    ∃ p : k[X], p.natDegree ≤ d ∧ ∀ q, f q = p.eval (q : k) := by
  have he : ∀ t > 0, Mesh d f Set.univ t := fun t ht q _ _ ↦ congrFun (h t ht) q
  simpa using mesh_rat_interval Set.ordConnected_univ he

end OAI.NumberTheory.Langlands.Euler
