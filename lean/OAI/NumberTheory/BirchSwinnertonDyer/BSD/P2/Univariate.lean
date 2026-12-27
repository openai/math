module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SecDefs
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.Data.Rat.Encodable

/-!
# Univariate monomial multiplication and elementary consequences of pencil data
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open scoped PowerSeries
local notation "𝕂" => AlgebraicClosure ℚ

namespace PencilMon

variable {G : Type}

@[expose] def shift (x y : ℕ) (m : PencilMon G) : PencilMon G :=
  ⟨m.gen, m.x + x, m.y + y⟩

lemma shift_injective (x y : ℕ) : Function.Injective (shift (G := G) x y) := by
  intro m n h
  simpa [shift, PencilMon.ext_iff] using h

@[simp] lemma shift_zero (m : PencilMon G) : m.shift 0 0 = m := rfl

end PencilMon

namespace PencilData

variable {P : PencilData} {d : ℕ}

variable {s t : P.Mon →₀ AlgebraicClosure ℚ}

lemma pure_iff : P.Pure s d ↔ ∀ m, P.weight m ≠ d → s m = 0 :=
  forall_congr' (fun _ => not_imp_comm)

lemma Pure.add (hs : P.Pure s d) (ht : P.Pure t d) : P.Pure (s + t) d := by
  rw [pure_iff] at *
  intro m hm; simp [hs m hm, ht m hm]

lemma Pure.sub (hs : P.Pure s d) (ht : P.Pure t d) : P.Pure (s - t) d := by
  rw [pure_iff] at *
  intro m hm; simp [hs m hm, ht m hm]

lemma Pure.smul (hs : P.Pure s d) (a : 𝕂) : P.Pure (a • s) d := by
  rw [pure_iff] at *
  intro m hm; simp [hs m hm]

lemma pure_zero : P.Pure 0 d := by simp [pure_iff]

lemma pure_single {m} (h : P.weight m = d) (a) : P.Pure (Finsupp.single m a) d := by
  classical
  rw [pure_iff]
  intro n hn
  have : m ≠ n := by rintro rfl; exact hn h
  rw [Finsupp.single_apply, _root_.ite_eq_right this]

variable (P)

lemma expansion_apply (p s) :
    P.expansion p s = ∑ m ∈ s.support, s m • P.term p m :=
  Finsupp.linearCombination_apply (v := P.term p) _ s

@[simp] lemma expansion_single (p m a) :
    P.expansion p (Finsupp.single m a) = a • P.term p m :=
  Finsupp.linearCombination_single ..

@[simp] lemma term_mGen (p g) : P.term p (P.mGen g) = P.tGen p g := by
  simp [term, mGen]

@[simp] lemma weight_shift (x y m) :
    P.weight (m.shift x y) = P.weight m + x + y := by
  simp only [weight, PencilMon.shift]
  omega

lemma term_shift (p x y m) :
    P.term p (m.shift x y) = P.term p m * P.tX p ^ x * P.tY p ^ y := by
  simp only [term, PencilMon.shift, pow_add]
  ac_rfl

/-- Multiplication table extended to monomials. -/
@[expose] def times (m n : P.Mon) : P.Mon →₀ 𝕂 :=
  (P.table m.gen n.gen).embDomain ⟨PencilMon.shift (m.x + n.x) (m.y + n.y),
      PencilMon.shift_injective _ _⟩

lemma times_shift (m n u) :
    P.times m n (u.shift (m.x + n.x) (m.y + n.y)) = P.table m.gen n.gen u := by
  unfold times
  exact Finsupp.embDomain_apply_self ..

lemma exists_shift_of_times_ne_zero {m n u} (h : P.times m n u ≠ 0) :
    ∃ v : P.Mon, v.shift (m.x + n.x) (m.y + n.y) = u := by
  by_contra hf
  apply h
  unfold times
  exact _root_.Finsupp.embDomain_of_notMem_range _ _ _ hf

@[simp] lemma times_mGen (g h) : P.times (P.mGen g) (P.mGen h) = P.table g h := by
  ext u
  exact times_shift P (P.mGen g) (P.mGen h) u

end PencilData

namespace Pencil

variable (P : Pencil)

@[simp] lemma term_mOne (p) : P.term p P.mOne = 1 := by
  rw [PencilData.mOne, PencilData.term_mGen, P.good.gen_unit]

@[simp] lemma term_mX (p) : P.term p P.mX = P.tX p := by
  simp [PencilData.term, PencilData.mX, P.good.gen_unit]

@[simp] lemma term_mY (p) : P.term p P.mY = P.tY p := by
  simp [PencilData.term, PencilData.mY, P.good.gen_unit]

lemma order_expansion_le {s d} (hs : P.Pure s d) (hs' : s ≠ 0) (p) :
    (P.expansion p s).order ≤ ((d * P.deg : ℕ) : ℕ∞) := by
  obtain ⟨D, hD, hsum⟩ := P.good.divisor _ _ hs hs'
  rw [← hsum, hD, _root_.ENat.natCast_le_natCast]
  by_cases h : D p = 0
  · simp [h]
  exact Finset.single_le_sum (f := fun q => D q) (fun _ _ => Nat.zero_le _)
    (Finsupp.mem_support_iff.mpr h)

lemma expansion_ne_zero {s d} (hs : P.Pure s d) (hs' : s ≠ 0) (p) :
    P.expansion p s ≠ 0 :=
  mt PowerSeries.order_eq_top.mpr (ne_top_of_le_ne_top (_root_.ENat.natCast_ne_top _)
    (P.order_expansion_le hs hs' p))

lemma expansion_inj {s t d p} (hs : P.Pure s d) (ht : P.Pure t d)
    (h : P.expansion p s = P.expansion p t) : s = t := by
  by_contra hf
  apply P.expansion_ne_zero (hs.sub ht) (sub_ne_zero.mpr hf) p
  rw [map_sub, h, sub_self]

lemma term_ne_zero (p m) : P.term p m ≠ 0 := by
  simpa using P.expansion_ne_zero (P.toPencilData.pure_single (m := m) rfl 1) (by simp) p

lemma tX_ne_zero (p) : P.tX p ≠ 0 := P.term_mX p ▸ P.term_ne_zero p P.mX
lemma tY_ne_zero (p) : P.tY p ≠ 0 := P.term_mY p ▸ P.term_ne_zero p P.mY

lemma pure_times (m n) :
    P.Pure (P.times m n) (P.weight m + P.weight n) := by
  intro u hu
  obtain ⟨v, rfl⟩ := P.exists_shift_of_times_ne_zero hu
  rw [P.times_shift] at hu
  rw [P.weight_shift, P.good.table_weight _ _ v hu]
  simp only [PencilData.weight]
  omega

lemma integral_times (m n u) : IsIntegral ℤ (P.times m n u) := by
  by_cases h : P.times m n u = 0
  · rw [h]; exact isIntegral_zero
  obtain ⟨v, rfl⟩ := P.exists_shift_of_times_ne_zero h
  rw [P.times_shift]
  exact P.good.table_integral ..

@[simp] lemma expansion_times (p m n) :
    P.expansion p (P.times m n) = P.term p m * P.term p n := by
  calc
    _ = P.expansion p (P.table m.gen n.gen) *
        P.tX p ^ (m.x + n.x) * P.tY p ^ (m.y + n.y) := by
      simp only [PencilData.expansion, PencilData.times, Finsupp.linearCombination_apply,
        Finsupp.sum_embDomain]
      simp only [Function.Embedding.coeFn_mk, P.toPencilData.term_shift,
        ← smul_mul_assoc, Finsupp.sum, Finset.sum_mul]
    _ = _ := by
      rw [P.good.expansion_table]
      simp only [PencilData.term, pow_add]
      ac_rfl

lemma times_comm (m n) : P.times m n = P.times n m := by
  obtain ⟨p⟩ := P.hasPoint
  apply P.expansion_inj (p := p) (P.pure_times _ _)
  · rw [add_comm]
    exact P.pure_times _ _
  · rw [P.expansion_times, P.expansion_times, mul_comm]

lemma times_mOne_shift (m x y) :
    P.times m (P.mOne.shift x y) = Finsupp.single (m.shift x y) 1 := by
  obtain ⟨p⟩ := P.hasPoint
  apply P.expansion_inj (p := p) (P.pure_times _ _)
  · apply P.pure_single
    simp [add_assoc]
  · simp [P.term_shift, mul_assoc]

@[simp] lemma times_mOne (m) : P.times m P.mOne = Finsupp.single m 1 :=
  P.times_mOne_shift m 0 0

@[simp] lemma mOne_times (m) : P.times P.mOne m = Finsupp.single m 1 :=
  (P.times_comm _ _).trans (P.times_mOne m)

lemma times_mX (m) : P.times m P.mX = Finsupp.single (m.shift 1 0) 1 :=
  P.times_mOne_shift m 1 0

lemma times_mY (m) : P.times m P.mY = Finsupp.single (m.shift 0 1) 1 :=
  P.times_mOne_shift m 0 1

lemma exists_zero {s d} (hs : P.Pure s d) (hd : 0 < d) :
    ∃ p, (P.expansion p s).constantCoeff = 0 := by
  by_cases hs' : s = 0
  · obtain ⟨p⟩ := P.hasPoint
    exact ⟨p, by simp [hs']⟩
  obtain ⟨D, hD, hf⟩ := P.good.divisor _ _ hs hs'
  by_contra! he
  apply (mul_pos hd P.deg_pos).ne'
  rw [← hf]
  apply Finset.sum_eq_zero
  intro p _
  have h := he p
  rw [Ne, ← PowerSeries.order_ne_zero_iff_constCoeff_eq_zero, hD] at h
  simpa using h

lemma finite_zeros {s d} (hs : P.Pure s d) (hs' : s ≠ 0) :
    {p | (P.expansion p s).constantCoeff = 0}.Finite := by
  obtain ⟨D, hD, _⟩ := P.good.divisor _ _ hs hs'
  refine D.support.finite_toSet.subset ?_
  intro p h
  simpa [← PowerSeries.order_ne_zero_iff_constCoeff_eq_zero, hD] using h

lemma exists_tX (a : 𝕂) : ∃ p, (P.tX p).constantCoeff = a ∧ P.tY p = 1 := by
  obtain ⟨p, h⟩ := P.exists_zero ((P.pure_single P.weight_mX 1).sub
    (P.pure_single P.weight_mY a)) (Nat.zero_lt_succ _)
  rcases P.good.frame p with hY | ⟨hX, hY⟩
  · exact ⟨p, by simpa [PowerSeries.constantCoeff_smul, hY, sub_eq_zero] using h, hY⟩
  · simp [PowerSeries.constantCoeff_smul, hX, hY] at h

instance : Infinite P.Point :=
  Infinite.of_surjective (fun p => (P.tX p).constantCoeff) fun a =>
    let ⟨p, h, _⟩ := P.exists_tX a
    ⟨p, h⟩

lemma finite_tY : {p | (P.tY p).constantCoeff = 0}.Finite := by
  simpa using P.finite_zeros (P.pure_single P.weight_mY 1) (by simp)

lemma finite_tX_sub (a : 𝕂) :
    {p | (P.tX p).constantCoeff = a * (P.tY p).constantCoeff}.Finite := by
  have h : P.mX ≠ P.mY := by simp [PencilData.mX, PencilData.mY]
  have h' : Finsupp.single P.mX 1 - Finsupp.single P.mY a ≠ 0 := by
    rw [sub_ne_zero]; intro hf
    have := congrArg (fun x : P.Mon →₀ 𝕂 => x P.mX) hf
    simp [Finsupp.single_eq_of_ne h] at this
  simpa [PowerSeries.constantCoeff_smul, sub_eq_zero] using P.finite_zeros
    ((P.pure_single P.weight_mX 1).sub (P.pure_single P.weight_mY a)) h'

instance : Countable P.Point := by
  have : Countable 𝕂 :=
    Cardinal.mk_le_aleph0_iff.mp ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ 𝕂).trans
      (max_le (Cardinal.mk_le_aleph0_iff.mpr inferInstance) le_rfl))
  apply Set.countable_univ_iff.mp
  refine (P.finite_tY.countable.union
    (Set.countable_iUnion fun a => (P.finite_tX_sub a).countable)).mono ?_
  intro p _
  rcases P.good.frame p with h | ⟨_, h⟩
  · exact Or.inr (Set.mem_iUnion.mpr ⟨(P.tX p).constantCoeff, by simp [h]⟩)
  · exact Or.inl h

end Pencil

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
