module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Tower


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open _root_.CategoryTheory CategoryTheory

/-- Lengths at all precisions in degrees one and two. -/
structure CompactLengths where
  one : ℕ → ℕ
  two : ℕ → ℕ

namespace CompactLengths

/-- The eventual slope (if existent, else 0). -/
def slope (h : ℕ → ℕ) : ℕ := by
  classical
  exact if H : ∃ s, ∀ᶠ n in Filter.atTop, h (n+1) = h n + s then H.choose else 0

lemma slope_eq (h : ℕ → ℕ) {s : ℕ}
    (hs : ∀ᶠ n in Filter.atTop, h (n+1) = h n + s) :
    slope h = s := by
  have H : ∃ s, ∀ᶠ n in Filter.atTop, h (n+1) = h n + s := ⟨s,hs⟩
  rw [slope, _root_.dite_eq_left H]
  obtain ⟨_,h₁,h₂⟩ := (H.choose_spec.and hs).exists
  exact Nat.add_left_cancel (h₁.symm.trans h₂)

/-- Negative second difference, clipped below by zero. -/
def drop (h : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => 2 * h (n+1) - (h n + h (n+2))

/-- Recovered free rank. -/
def rank (L : CompactLengths) (i : ℤ) : ℕ :=
  if i = 1 then slope L.one
  else if i = 2 then slope L.two
  else if i = 3 then slope L.two - slope L.one
  else 0

/-- Recovered torsion multiplicity (exponent 0 unused). -/
def mult (L : CompactLengths) (i : ℤ) (n : ℕ) : ℕ :=
  if i = 2 then drop L.one n
  else if i = 3 then drop L.two n - drop L.one n
  else 0

variable {p : Nat.Primes}

/-- The recovery statement for a complex. -/
structure Reads (L : CompactLengths) (A : CochainComplex (ModuleCat.{0} ℤ_[p]) ℤ) : Prop where
  finite (i : ℤ) : Module.Finite ℤ_[p] (A.homology i)
  rank_eq (i : ℤ) : L.rank i = Module.finrank ℤ_[p] (A.homology i)
  mult_eq (i : ℤ) : L.mult i = FGP.mult p (A.homology i)

lemma Reads.reconstruction {L : CompactLengths} {A : CochainComplex (ModuleCat.{0} ℤ_[p]) ℤ}
    (h : L.Reads A) (i : ℤ) :
    Nonempty (A.homology i ≃ₗ[ℤ_[p]]
      ((∀ n, Fin (L.mult i n) → FGP.cyc p n) × (Fin (L.rank i) → ℤ_[p]))) := by
  have := h.finite i
  rw [h.mult_eq, h.rank_eq]
  exact FGP.reconstruction p _

end CompactLengths

namespace FGP

variable (p : Nat.Primes) (A : Type*) [AddCommGroup A] [Module ℤ_[p] A]

lemma isTorsionFree [Module.Finite ℤ_[p] A]
    (h : ∀ n, Subsingleton (tors p n A)) :
    Module.IsTorsionFree ℤ_[p] A := by
  obtain ⟨n,hn⟩ := (eventually_tors p A).exists
  rw [Submodule.isTorsionFree_iff_torsion_eq_bot, ← hn, ← Submodule.subsingleton_iff_eq_bot]
  exact h n

variable [Module.IsTorsionFree ℤ_[p] A]

lemma subsingleton_tors (n : ℕ) : Subsingleton (tors p n A) := by
  rw [Submodule.subsingleton_iff_eq_bot]
  exact le_bot_iff.mp ((tors_le p n).trans
    (Submodule.isTorsionFree_iff_torsion_eq_bot.mp inferInstance).le)

lemma alog_tors_of_tf (n : ℕ) : alog p (tors p n A) = 0 :=
  letI := subsingleton_tors p A n
  alog_unique ..

lemma mult_of_tf (n : ℕ) : mult p A n = 0 := by
  cases n with
  | zero => rfl
  | succ n => rw [mult, alog_tors_of_tf, alog_tors_of_tf, alog_tors_of_tf]

end FGP

variable {p : Nat.Primes}
  {A : CochainComplex (ModuleCat.{0} ℤ_[p]) ℤ}
  {X : ℕ → CochainComplex (ModuleCat.{0} ℤ_[p]) ℤ}

/-- Complete reduction tower whose finite precisions have the finiteness,
support and Euler properties of compact cohomology. -/
structure IsCompactTower (t : ∀ n, X (n+1) ⟶ X n) (f : ∀ n, A ⟶ X n) : Prop
    extends IsReductionTower t f where
  finiteLevel (n) (i : ℤ) : Finite ((X n).homology i)
  supportLevel (n) (i : ℤ) (hi : i < 1 ∨ 3 < i) : Subsingleton ((X n).homology i)
  eulerLevel (n) :
    alog p ((X n).homology 2) =
      alog p ((X n).homology 1) + alog p ((X n).homology 3)

namespace IsCompactTower

variable {t : ∀ n, X (n+1) ⟶ X n} {f : ∀ n, A ⟶ X n}
  (h : IsCompactTower t f)

include h

lemma finite (i : ℤ) : Module.Finite ℤ_[p] (A.homology i) :=
  letI := h.finiteLevel
  h.toIsReductionTower.finite i

lemma support (i : ℤ) (hi : i < 1 ∨ 3 < i) : Subsingleton (A.homology i) :=
  letI := h.finiteLevel
  letI := fun n ↦ h.supportLevel n i hi
  h.toIsReductionTower.subsingleton i

lemma one_tf : Module.IsTorsionFree ℤ_[p] (A.homology 1) := by
  have := h.finite
  apply FGP.isTorsionFree
  intro n
  have := h.supportLevel n 0 (by decide)
  exact ((h.reduction n).proj_surjective 0).subsingleton

lemma incl_bijective_three (n : ℕ) : Function.Bijective ((h.reduction n).incl 3) :=
  letI := h.support (3+1) (by decide)
  (h.reduction n).incl_bijective 3

lemma card_three (n : ℕ) :
    Nat.card (ModPow p n (A.homology 3)) = Nat.card ((X n).homology 3) :=
  Nat.card_congr (Equiv.ofBijective _ (h.incl_bijective_three n))

lemma euler :
    Module.finrank ℤ_[p] (A.homology 2) =
      Module.finrank ℤ_[p] (A.homology 1) + Module.finrank ℤ_[p] (A.homology 3) := by
  have := h.finite
  have := h.one_tf
  have := h.support (3+1) (by decide)
  have e := h.eulerLevel 1
  rw [(h.reduction 1).alog 2, (h.reduction 1).alog 1, (h.reduction 1).alog 3,
    FGP.alog_tors_of_tf p (A.homology 1), alog_unique p (FGP.tors p 1 (A.homology (3+1)))] at e
  rw [show (1:ℤ)+1=2 by rfl, show (2:ℤ)+1=3 by rfl] at e
  omega

open CompactLengths

lemma slope_eq (i : ℤ) :
    slope (fun n ↦ alog p ((X n).homology i)) = Module.finrank ℤ_[p] (A.homology i) :=
  letI := h.finite
  CompactLengths.slope_eq _ (IsReduction.slope h.reduction i)

lemma drop_eq (i : ℤ) (n : ℕ) :
    drop (fun k ↦ alog p ((X k).homology i)) n =
      FGP.mult p (A.homology i) n + FGP.mult p (A.homology (i+1)) n := by
  have := h.finite
  cases n with
  | zero => rfl
  | succ n =>
    rw [drop, IsReduction.second_difference h.reduction i n]
    omega

/-- Lengths in degrees one and two read all ranks and multiplicities. -/
lemma reads (L : CompactLengths)
    (h₁ : ∀ n, L.one n = alog p ((X n).homology 1))
    (h₂ : ∀ n, L.two n = alog p ((X n).homology 2)) :
    L.Reads A where
  finite := h.finite
  rank_eq i := by
    rw [rank, funext h₁, funext h₂, h.slope_eq, h.slope_eq]
    split_ifs with h1 h2 h3
    · rw [h1]
    · rw [h2]
    · rw [h3,h.euler]; omega
    · have := h.support i (by omega)
      exact Module.finrank_zero_of_subsingleton.symm
  mult_eq i := by
    have := h.one_tf
    funext n
    rw [mult, funext h₁, funext h₂, h.drop_eq, h.drop_eq,
      FGP.mult_of_tf p (A.homology 1), zero_add, show (1:ℤ)+1=2 by rfl]
    split_ifs with h2 h3
    · rw [h2]
    · rw [h3, Nat.add_sub_cancel_left]
      rfl
    · by_cases h1 : i = 1
      · rw [h1, FGP.mult_of_tf]
      · have := h.support i (by omega)
        rw [FGP.mult_of_tf]

end IsCompactTower
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
