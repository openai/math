module
public import OAI.NumberTheory.HeckeWeil.T.Core
public import OAI.NumberTheory.HeckeWeil.T.Basic.Score

/-!
# Sector bids and their upper bounds
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (View scaleBot)
open scoped Classical

/-- Sum scores on words. -/
def tsumScore {X : Type} (s : X → ℝ) (n : ℕ) : (Fin n → X) → ℝ :=
  fun x => ∑ i, s (x i)

/-- Monochromatic (given score on support). -/
def Mono {X K : Type} [Zero K] (s : X → ℝ) (T : X → K) (b : ℝ) : Prop :=
  ∀ x, T x ≠ 0 → s x = b

@[simp] lemma mono_indicator {X K : Type} [Zero K] {s : X → ℝ} {T : X → K} {b : ℝ}
    {B : Set X} :
    Mono s (B.indicator T) b ↔ ∀ x ∈ B, T x ≠ 0 → s x = b := by
  simp [Mono, Set.indicator]

lemma nsmul_le {n : ℕ} (hn : 0 < n) {x y : WithBot ℝ} : n • x ≤ n • y ↔ x ≤ y := by
  simp only [nsmul_eq_scaleBot hn, OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_le_scaleBot (by positivity : (0 : ℝ) < n)]

lemma scale_inv_le {n : ℕ} (hn : 0 < n) {x y : WithBot ℝ} :
    scaleBot (n : ℝ)⁻¹ x ≤ y ↔ x ≤ n • y := by
  rw [nsmul_eq_scaleBot hn]
  cases x <;> cases y <;>
    simp [-WithBot.coe_mul, OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_coe, inv_mul_le_iff₀ (by positivity : (0 : ℝ) < n)]

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Field K]

variable {C : Tariff K}

namespace Price

variable (P : Price E C)
variable {X : Type} [Finite X]
variable {V : View E X} {s : X → ℝ}
variable {T : X → K} {n : ℕ}

lemma sc_le {r} (h : ∀ n : ℕ, 0 < n → ∀ B, Box (V.pow n) B → ∀ b,
    Mono (tsumScore s n) (B.indicator (tpow T n)) b →
    P.book.vval (V.pow n) (B.indicator (tpow T n)) + ↑b ≤ n • r) :
    P.score V s T ≤ r := by
  rw [score]
  apply csSup_le'
  rintro _ ⟨n, hn, B, hB, b, e, rfl⟩
  exact (scale_inv_le hn).mpr (h n hn B hB b (mono_indicator.mpr e))

lemma sc_cap_pow {c : ℝ} (hc : ∀ x, T x ≠ 0 → s x ≤ c)
    {B} (hB : Box (V.pow n) B) {b}
    (hm : Mono (tsumScore s n) (B.indicator (tpow T n)) b) :
    P.book.vval (V.pow n) (B.indicator (tpow T n)) + ↑b ≤ n • (P.book.vval V T + ↑c) := by
  by_cases hz : B.indicator (tpow T n) = 0
  · simp [hz, P.rules.vval_zero]
  rw [nsmul_add, ← P.rules.vval_pow]
  refine add_le_add (P.rules.vproject hB _) ?_
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hz
  rw [← WithBot.coe_nsmul, WithBot.coe_le_coe, ← hm x hx]
  simp [Set.indicator, tpow] at hx
  simpa [tsumScore] using Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => hc (x i) ((Finset.prod_ne_zero_iff.mp hx.2) i (Finset.mem_univ _)))

lemma sc_cap {c : ℝ} (hc : ∀ x, T x ≠ 0 → s x ≤ c) :
    P.score V s T ≤ P.book.vval V T + ↑c :=
  P.sc_le fun _ _ _ hB _ hm => P.sc_cap_pow hc hB hm

lemma sector (hn : 0 < n) {B} (hB : Box (V.pow n) B) {b}
    (hm : Mono (tsumScore s n) (B.indicator (tpow T n)) b) :
    P.book.vval (V.pow n) (B.indicator (tpow T n)) + ↑b ≤ n • P.score V s T := by
  rw [← scale_inv_le hn, score]
  refine le_csSup ?_ ⟨n, hn, B, hB, b, mono_indicator.mp hm, rfl⟩
  obtain ⟨c, hc⟩ := (Set.finite_range s).bddAbove
  refine ⟨P.book.vval V T + ↑c, ?_⟩
  rintro _ ⟨m, hpos, D, hD, d, e, rfl⟩
  exact (scale_inv_le hpos).mpr (P.sc_cap_pow (fun x _ => hc (Set.mem_range_self x))
    hD (mono_indicator.mpr e))

lemma sc_mono {c} (h : Mono s T c) : P.score V s T = P.book.vval V T + ↑c := by
  refine le_antisymm (P.sc_cap fun x hx => (h x hx).le) ?_
  simpa [P.rules.vval_pow] using P.sector (s := s) (T := T) (V := V) (b := c) Nat.one_pos
    (box_univ _) (by
      rw [mono_indicator]
      intro x _ hx
      simpa [tsumScore] using h (x 0) (by simpa using hx))

lemma sc_const (V : View E X) (c : ℝ) (T : X → K) :
    P.score V (fun _ => c) T = P.book.vval V T + ↑c := P.sc_mono fun _ _ => rfl

lemma sc_zero (V : View E X) (s : X → ℝ) : P.score V s 0 = ⊥ := by
  rw [P.sc_mono (c := 0) (by simp [Mono]), P.rules.vval_zero, WithBot.bot_add]

lemma sc_single [DecidableEq X] (V : View E X) (s : X → ℝ) (x : X) (a : K) :
    P.score V s (Pi.single x a) = C.scalar a + ↑(s x) := by
  rw [P.sc_mono (c := s x), P.rules.vval_single]
  intro y h; by_cases e : y = x
  · rw [e]
  · simp [e] at h

lemma sc_box {B} (hB : Box V B) (s : X → ℝ) (T : X → K) :
    P.score V s (B.indicator T) ≤ P.score V s T := by
  refine P.sc_le fun n hn D hD b hm => ?_
  let F : Set (Fin n → X) := {x | ∀ i, x i ∈ B}
  have hF : Box (V.pow n) F := by
    intro x h i
    refine hB _ fun a => ?_
    obtain ⟨y, hy, r⟩ := h a
    exact ⟨_, hy i, r i⟩
  have e : D.indicator (tpow (B.indicator T) n) = (D ∩ F).indicator (tpow T n) := by
    ext; simp [Set.indicator, tpow, Finset.prod_ite_zero, F, ite_and]
  rw [e] at hm ⊢
  exact P.sector hn (hD.inter hF) hm

lemma sc_entry (hv : V.Separates) (s : X → ℝ) (T : X → K) (x : X) :
    C.scalar (T x) + ↑(s x) ≤ P.score V s T := by
  have h := P.sc_box (box_singleton hv x) s T
  rw [show ({x} : Set X).indicator T = Pi.single x (T x) by
    ext y; by_cases e : y = x <;> simp [e], P.sc_single] at h
  exact h

lemma sc_eq_bot (hv : V.Separates) : P.score V s T = ⊥ ↔ T = 0 := by
  constructor
  · intro h
    ext x
    have g := P.sc_entry hv s T x
    rw [h] at g
    simpa using g
  · rintro rfl; exact P.sc_zero ..

lemma coe_sc (hv : V.Separates) (s : X → ℝ) (hn : T ≠ 0) :
    ↑(P.scoreReal V s T) = P.score V s T := by
  rw [scoreReal]
  cases h : P.score V s T with
  | bot => exact (hn ((P.sc_eq_bot hv).mp h)).elim
  | coe => rfl

lemma scoreReal_zero (V : View E X) (s : X → ℝ) :
    P.scoreReal V s 0 = 0 := by rw [scoreReal, P.sc_zero]; rfl

end Price

end OAI.NumberTheory.HeckeWeil.T
