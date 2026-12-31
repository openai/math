module

public import Mathlib.Data.Prod.Lex
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith

/-!
# Packed states and numerical scales for the Cell argument

This series of files treats the finite Euler estimate from
Synthetic Arithmetic Cohomology II (II), `sec:tr-finite-euler`,
in the Sys setting for TP. Here we start the packing/eligibility
geometry (II `TR:state`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello

/-- Ordered deck of active labels (with an arbitrary enumeration implicit). -/
structure Deck where
  base : Finset ℕ
  many : 100 ≤ base.card

namespace Deck

variable (D : Deck)

def n := D.base.card

lemma many' : 100 ≤ (D.n : ℝ) := by exact_mod_cast D.many
lemma n_pos : 0 < (D.n : ℝ) := by linarith [D.many']
lemma n_sq : 100 ≤ (D.n : ℝ)^2 := by nlinarith [D.many']

def pitch : ℝ := 1 / (10 * D.n)
def δ : ℝ := D.pitch / (20 * D.n^2)
def ρ : ℝ := D.δ / 20
def η : ℝ := D.ρ / (100 * D.n^2)
def σ : ℝ := D.η / 100

lemma pitch_pos : 0 < D.pitch := div_pos zero_lt_one (by linarith [D.n_pos])
lemma δ_pos : 0 < D.δ := div_pos D.pitch_pos (by linarith [D.n_sq])
lemma ρ_pos : 0 < D.ρ := div_pos D.δ_pos (by norm_num)
lemma η_pos : 0 < D.η := div_pos D.ρ_pos (by linarith [D.n_sq])
lemma σ_pos : 0 < D.σ := div_pos D.η_pos (by norm_num)

lemma pitch_eq : D.pitch * D.n = 1/10 := by
  have e : D.pitch * (10 * D.n) = 1 :=
    div_mul_cancel₀ _ (by linarith [D.n_pos])
  linarith

lemma pitch_le : D.pitch ≤ 1/100 := by
  nlinarith [D.many', D.pitch_pos, D.pitch_eq]

lemma δ_eq : D.δ * D.n^2 = D.pitch/20 := by
  have e : D.δ * (20 * D.n^2) = D.pitch :=
    div_mul_cancel₀ _ (by linarith [D.n_sq])
  linarith

lemma η_eq : D.η * D.n^2 = D.ρ/100 := by
  have e : D.η * (100 * D.n^2) = D.ρ :=
    div_mul_cancel₀ _ (by linarith [D.n_sq])
  linarith

/-- Scale separation for `linarith [D.scales]`. -/
lemma scales :
    0 < D.σ ∧ D.σ = D.η/100 ∧ 10000 * D.η ≤ D.ρ ∧ D.ρ = D.δ/20 ∧
      100 * D.δ ≤ D.pitch ∧ D.pitch ≤ 1/100 := by
  refine ⟨D.σ_pos, rfl, ?_, rfl, ?_, D.pitch_le⟩
  · linarith [D.η_eq, mul_le_mul_of_nonneg_left D.n_sq D.η_pos.le]
  · linarith [D.δ_eq, mul_le_mul_of_nonneg_left D.n_sq D.δ_pos.le, D.pitch_pos]

end Deck

/-- A packing state: root r and packed set U. -/
@[ext]
structure Pack (D : Deck) where
  U : Finset ℕ
  r : ℕ
  sub : U ⊆ D.base
  root : r ∈ U

namespace Pack

variable {D : Deck} (A B : Pack D)

lemma mem : A.r ∈ D.base := A.sub A.root

def code : (D.base.powerset) × D.base :=
  (⟨A.U, Finset.mem_powerset.mpr A.sub⟩, ⟨A.r, A.mem⟩)

lemma inj : Function.Injective (@code D) := by
  intro a b e
  exact Pack.ext (congrArg (·.1.val) e) (congrArg (·.2.val) e)

instance : Fintype (Pack D) := Fintype.ofInjective _ inj

lemma card_bound (D : Deck) : Fintype.card (Pack D) ≤ 2^D.n * D.n := by
  simpa [Deck.n] using Fintype.card_le_of_injective (@code D) inj

lemma nonempty : A.U.Nonempty := ⟨_, A.root⟩

lemma card_pos : 0 < A.U.card := Finset.card_pos.mpr A.nonempty

lemma card_le : A.U.card ≤ D.n := Finset.card_le_card A.sub

def idx : Fin D.n := D.base.equivFin ⟨A.r, A.mem⟩

def q : ℕ := (A.U.card - 1) * D.n + A.idx.val + 1

lemma q_pos : 0 < A.q := Nat.succ_pos _

lemma q_bound : A.q ≤ A.U.card * D.n := by
  calc
    _ ≤ (A.U.card - 1) * D.n + D.n := by unfold q; omega
    _ = (A.U.card - 1 + 1) * D.n := by rw [Nat.succ_mul]
    _ = _ := by rw [Nat.sub_add_cancel A.card_pos]

lemma q_le : A.q ≤ D.n^2 := by
  rw [sq]
  exact A.q_bound.trans (Nat.mul_le_mul_right _ A.card_le)

variable {A B}

lemma q_lt (h : A.U.card < B.U.card) : A.q < B.q :=
  lt_of_le_of_lt (A.q_bound.trans
    (Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt h))) (by unfold q; omega)

lemma card_mono (h : A.q ≤ B.q) : A.U.card ≤ B.U.card :=
  le_of_not_gt fun h' => (q_lt h').not_ge h

lemma eq_of (h : A.U = B.U) (hq : A.q = B.q) : A = B := by
  unfold q at hq
  rw [h] at hq
  have : A.idx = B.idx := Fin.ext (by omega)
  exact Pack.ext h (congrArg Subtype.val (D.base.equivFin.injective this))

instance : LinearOrder (Pack D) := LinearOrder.lift'
  (fun A => toLex (A.q, Fintype.equivFin _ A))
  (fun _ _ h => (Fintype.equivFin _).injective
    (congrArg Prod.snd (toLex.injective h)))

lemma lt_of_q (h : A.q < B.q) : A < B :=
  Prod.Lex.left _ _ h

lemma q_mono : Monotone (@q D) :=
  fun _ _ h => le_of_not_gt fun h' => (lt_of_q h').not_ge h

variable (A)

/-- Reference time is root time minus this offset. -/
def offset : ℝ := D.δ * A.q

/-- Maximal time difference from root in packed set at zero score. -/
def rise : ℝ := D.pitch * A.U.card

lemma rise_lb : D.pitch ≤ A.rise :=
  le_mul_of_one_le_right D.pitch_pos.le (by exact_mod_cast A.card_pos)

lemma rise_ub : A.rise ≤ 1/10 :=
  (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr A.card_le) D.pitch_pos.le).trans_eq
    D.pitch_eq

lemma offset_lb : D.δ ≤ A.offset :=
  le_mul_of_one_le_right D.δ_pos.le (by exact_mod_cast A.q_pos)

lemma offset_ub : A.offset ≤ D.pitch/20 := by
  rw [← D.δ_eq]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast A.q_le) D.δ_pos.le

variable {A}

lemma offset_add_le (h : A.q < B.q) : A.offset + D.δ ≤ B.offset := by
  unfold offset
  rw [← mul_add_one]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) D.δ_pos.le

lemma rise_le (h : A.q ≤ B.q) : A.rise ≤ B.rise :=
  mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_mono h)) D.pitch_pos.le

end Pack

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello
