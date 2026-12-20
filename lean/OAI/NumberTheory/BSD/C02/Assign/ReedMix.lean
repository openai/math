module

public import OAI.NumberTheory.BSD.C02.Compare.Kit
public import OAI.NumberTheory.BSD.C02.Fence.Slots
public import OAI.NumberTheory.BSD.C02.Win.Defs
import OAI.NumberTheory.BSD.C02.Win.Matrix
import OAI.NumberTheory.BSD.C02.Compare.CombCard
import OAI.NumberTheory.BSD.C02.Compare.Slim
import OAI.NumberTheory.BSD.C02.Fixed.ColumnBasis

/-!
# Rational mixing of free reeds

A fixed rational mix acting on a copy slot sends an integrally unimodular
test to a **rational** scored basis. To encode this by a new free reed, we
need unimodular cleanup preserving score filtrations *and*
subexponential growth. Since both denominators are bounded by a fixed
common multiple, apply the column cleanup with polynomial cost
(`ColumnBasis.cleanup_square`). This file deduces `Reed.Neat.mix`
for a whole reed, including growth.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.C02

open Matrix Filter
open scoped Kronecker

namespace Reed

open ColumnBasis

private theorem denominator {ι : Type} [Fintype ι] (q : ι → ℚ) :
    ∃ c : ℕ, 0 < c ∧ ∀ i, ∃ z : ℤ, (z : ℚ) = c * q i := by
  refine ⟨∏ i, (q i).den, Finset.prod_pos (fun i _ => (q i).den_pos), ?_⟩
  intro i
  obtain ⟨d, hd⟩ := Finset.dvd_prod_of_mem (fun i => (q i).den) (Finset.mem_univ i)
  refine ⟨d * (q i).num, ?_⟩
  rw [hd, Nat.cast_mul, mul_comm ((q i).den : ℚ), mul_assoc, Rat.den_mul_eq_num,
    Int.cast_mul, Int.cast_natCast]

section bounds
variable {J J' J'' : Type}

private abbrev castZ (M : Matrix J J' ℤ) := M.map (Int.castRingHom ℚ)

private theorem int_mul [Fintype J'] {M : Matrix J J' ℚ} {N : Matrix J' J'' ℚ}
    (h : IntMat M) (h' : IntMat N) : IntMat (M * N) := by
  obtain ⟨_, rfl⟩ := h.lift
  obtain ⟨_, rfl⟩ := h'.lift
  rw [← Matrix.map_mul]
  exact IntMat.of_map _

private def Bound (M : Matrix J J' ℚ) (b : ℝ) := ∀ i j, |(M i j : ℝ)| ≤ b

private theorem Bound.mul [Fintype J'] {M : Matrix J J' ℚ} {N : Matrix J' J'' ℚ}
    {b b' : ℝ} (h : Bound M b) (h' : Bound N b') :
    Bound (M * N) (b * b' * Fintype.card J') := by
  intro i j
  rw [Matrix.mul_apply, Rat.cast_sum, mul_comm _ (Fintype.card J' : ℝ), ← Finset.card_univ]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  rw [← nsmul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro k _
  rw [Rat.cast_mul, abs_mul]
  exact mul_le_mul (h i k) (h' k j) (abs_nonneg _) ((abs_nonneg _).trans (h i k))

end bounds

variable (L : Slot)

open scoped Classical in
private def rotor (A : Slot) (g : L.GLQ) : Matrix (L * A : Slot) (L * A : Slot) ℚ :=
  Win.mat L.slots g ⊗ₖ (1 : Matrix A A ℚ)

private theorem rotor_inv (A : Slot) [DecidableEq (L * A : Slot)] (g : L.GLQ) :
    rotor L A g * rotor L A g.symm = 1 := by
  classical
  unfold rotor
  rw [← Matrix.mul_kronecker_mul, Win.mat_mul_symm, Matrix.mul_one]
  ext ⟨i,a⟩ ⟨j,b⟩
  rw [Matrix.kroneckerMap_apply]
  by_cases h : i = j <;> simp [h, Matrix.one_apply]

private theorem rotor_map (A : Slot) [DecidableEq A] (g : L.GLQ)
    (K : Type) [Field K] [CharZero K] :
    (rotor L A g).map (Rat.castHom K) =
      (Win.mat L.slots g).map (Rat.castHom K) ⊗ₖ (1 : Matrix A A K) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  by_cases h : a = b <;> simp [rotor, Matrix.kroneckerMap_apply, h]

/-- Common denominator and size bound for finitely many mixers over varying rows. -/
private theorem rotor_control {ι : Type} [Fintype ι] (g : ι → L.GLQ) :
    ∃ (c : ℕ) (b : ℝ), 0 < c ∧ 0 < b ∧ ∀ A k,
      IntMat ((c : ℚ) • rotor L A (g k)) ∧ Bound (rotor L A (g k)) b := by
  let q (t : ι × L × L) := Win.mat L.slots (g t.1) t.2.1 t.2.2
  obtain ⟨c,hc,h⟩ := denominator q
  obtain ⟨b,hb⟩ := (Set.finite_range (fun t => |(q t : ℝ)|)).bddAbove
  have pos : 0 < max b 1 := lt_of_lt_of_le one_pos (le_max_right ..)
  refine ⟨c, max b 1, hc, pos, fun A k => ⟨?_, ?_⟩⟩
  · rintro ⟨i,a⟩ ⟨j,d⟩
    rw [rotor, Matrix.smul_apply, Matrix.kroneckerMap_apply]
    by_cases he : a = d
    · subst d; simpa using h (k,i,j)
    · exact ⟨0, by simp [he]⟩
  · rintro ⟨i,a⟩ ⟨j,d⟩
    rw [rotor, Matrix.kroneckerMap_apply]
    by_cases he : a = d
    · have le : |(q (k,i,j) : ℝ)| ≤ b := hb (Set.mem_range_self _)
      subst d; simpa using le.trans (le_max_left _ 1)
    · simp [he]


/-- The score filtration on the mixed source maps into the target. -/
@[expose] public def MixLow (A : Slot) (g : L.GLQ) (x y : Comb ℤ (L * A)) : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [DecidableEq A] (i j),
    (y.inv.map (Int.castRingHom K) *
      ((Win.mat L.slots g).map (Rat.castHom K) ⊗ₖ (1 : Matrix A A K)) *
      x.mat.map (Int.castRingHom K)) i j ≠ 0 →
    x.score j ≤ y.score i

private theorem map_castZ {J J' : Type} (M : Matrix J J' ℤ) (K : Type) [Field K] [CharZero K] :
    (castZ M).map (Rat.castHom K) = M.map (Int.castRingHom K) := by
  ext
  simp [castZ]

private theorem low_of_rat (A : Slot) (g : L.GLQ) (x y : Comb ℤ (L * A))
    (h : ∀ i j, (castZ y.inv * rotor L A g * castZ x.mat) i j ≠ 0 →
      x.score j ≤ y.score i) : MixLow L A g x y := by
  intro K _ _ _ i j ne
  apply h
  contrapose! ne
  rw [← map_castZ, ← map_castZ x.mat, ← rotor_map, ← Matrix.map_mul, ← Matrix.map_mul,
    Matrix.map_apply, ne, map_zero]

private def Entries {A : Slot} (x : Comb ℤ A) (b : ℝ) : Prop :=
  Bound (castZ x.mat) b ∧ Bound (castZ x.inv) b

private theorem finite_mix (g : L.GLQ) :
    ∃ (C : ℝ) (k : ℕ), 0 < C ∧ ∀ (A : Slot) (x : Comb ℤ (L * A)),
      ∃ y : Comb ℤ (L * A), MixLow L A g x y ∧ MixLow L A g.symm y x ∧
        (∀ i, ∃ j, y.score i = x.score j) ∧
        ∀ b : ℝ, Entries x b →
          Entries y (C * b * (Fintype.card (L * A : Slot) : ℝ)^k) := by
  classical
  obtain ⟨c,D,hc,hD,hrot⟩ :=
    rotor_control L (fun | false => g | true => g.symm)
  obtain ⟨C,k,hC,clean⟩ := cleanup_square c hc
  refine ⟨D * C, k+2, mul_pos hD (by exact_mod_cast hC), ?_⟩
  intro A x
  obtain ⟨iD,bD⟩ : IntMat _ ∧ Bound (rotor L A g) D := hrot A false
  obtain ⟨iD',bD'⟩ : IntMat _ ∧ Bound (rotor L A g.symm) D := hrot A true
  let U := rotor L A g * castZ x.mat
  let V := castZ x.inv * rotor L A g.symm
  have right : U * V = 1 := by
    have hx : castZ x.mat * castZ x.inv = 1 := (x.map (Int.castRingHom ℚ)).right
    unfold U V
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (rotor L A g.symm), hx,
      Matrix.one_mul, rotor_inv]
  have left : V * U = 1 := by
    have hx : castZ x.inv * castZ x.mat = 1 := (x.map (Int.castRingHom ℚ)).left
    have hr : rotor L A g.symm * rotor L A g = 1 := rotor_inv L A g.symm
    unfold V U
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (castZ x.mat), hr, Matrix.one_mul, hx]
  have iu : IntMat ((c : ℚ) • U) := by
    unfold U
    rw [← Matrix.smul_mul]
    exact int_mul iD (IntMat.of_map _)
  have iv : IntMat ((c : ℚ) • V) := by
    unfold V
    rw [← Matrix.mul_smul]
    exact int_mul (IntMat.of_map _) iD'
  obtain ⟨M,N,mn,nm,H⟩ := clean x.score U V right left iu iv

  refine ⟨.of _ x.col M N mn nm x.score, low_of_rat L A g _ _ ?_,
    low_of_rat L A g.symm _ _ H.low, fun i => ⟨i,rfl⟩, ?_⟩
  · rw [Matrix.mul_assoc]
    exact H.low'

  intro b hx
  let d := (Fintype.card (L * A : Slot) : ℝ)
  change Bound (castZ M) (D * C * b * d ^ (k+2)) ∧ Bound (castZ N) _
  rw [x.card_col] at H
  have hb₁ : Bound (V * castZ M) (C * d ^ k) := by
    intro i j
    unfold d
    exact_mod_cast H.bound i j
  have hb₂ : Bound (castZ N * U) (C * d ^ k) := by
    intro i j
    unfold d
    exact_mod_cast H.bound' i j
  constructor
  · have h := (show Bound U (D*b*d) from bD.mul hx.1).mul hb₁
    rw [← Matrix.mul_assoc, right, Matrix.one_mul, x.card_col] at h
    convert h using 1
    unfold d
    ring
  · have h := hb₂.mul (show Bound V (b*D*d) from hx.2.mul bD')
    rw [Matrix.mul_assoc, right, Matrix.mul_one, x.card_col] at h
    convert h using 1
    unfold d
    ring

private theorem entries_iff {A : Slot} (x : Comb ℤ A) (b : ℝ) :
    Entries x b ↔ ∀ i j, |(x.mat i j : ℝ)| ≤ b ∧ |(x.inv j i : ℝ)| ≤ b := by
  simp only [Entries, Bound, castZ, Matrix.map_apply, Int.coe_castRingHom,
    Rat.cast_intCast, forall_and]
  exact and_congr Iff.rfl forall_comm

/-- A fixed rational slot mixer acts on neat reeds up to equality of score
filtrations. -/
public theorem Neat.mix {A : Row Time} (g : L.GLQ) {m : Reed (L.row * A)} (hm : m.Neat) :
    ∃ n : Reed (L.row * A), n.Neat ∧
      ∀ t, MixLow L (A t) g (m t) (n t) ∧ MixLow L (A t) g.symm (n t) (m t) := by
  obtain ⟨C,k,hC,clean⟩ := finite_mix L g
  choose n h₁ h₂ score growth using fun t => clean (A t) (m t)
  refine ⟨n, ⟨hm.slim, ?_, ?_⟩, fun t => ⟨h₁ t, h₂ t⟩⟩
  · obtain ⟨b,hb⟩ := hm.scores
    refine ⟨b, fun t i => ?_⟩
    obtain ⟨j,hj⟩ := score t i
    rw [hj]
    exact hb t j
  · filter_upwards [hm.entries, hm.slim.subexp] with p hp hs ε hε
    let δ : ℝ := ε / (k+2)
    have hδ : 0 < δ := by unfold δ; positivity
    have he : δ + δ + k * δ = ε := by unfold δ; field_simp; ring
    have big : ∀ᶠ t : ℕ+ in divF, C ≤ Real.exp (δ * t) :=
      (Real.tendsto_exp_atTop.comp (tendsto_real.const_mul_atTop hδ)).eventually
        (eventually_ge_atTop C)
    filter_upwards [hp _ hδ, hs _ hδ, big] with t entry card const i j
    obtain ⟨a,b⟩ := (entries_iff ..).mp
      (growth ⟨p,t⟩ _ ((entries_iff ..).mpr entry)) i j
    have e : Real.exp (ε * t) =
        Real.exp (δ * t) * Real.exp (δ * t) * Real.exp (δ * t)^k := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← mul_assoc, ← add_mul, ← add_mul, he]
    have le : C * Real.exp (δ * t) *
        (Fintype.card ((L.row * A : Row Time) ⟨p,t⟩) : ℝ)^k ≤ Real.exp (ε * t) := by
      rw [e]
      gcongr
    exact ⟨a.trans le, b.trans le⟩

end Reed
end OAI.NumberTheory.BSD.C02
