module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.RankTests.Decoding.Letters
public import OAI.AlgebraicGeometry.FunctionFieldBSD.RankTests.Decoding.Numbers
public import OAI.AlgebraicGeometry.FunctionFieldBSD.RankTests.Decoding.Grid
public import OAI.AlgebraicGeometry.FunctionFieldBSD.RankTests.Decoding.Gang
public import Mathlib.FieldTheory.Finite.GaloisField

/-!
# No cheap test with a rank gap
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Coding
open Function
open Module (finrank)

variable {k : Type} [Field k]

namespace Decode
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.MatrixApprox
open Rectangle
open scoped Kronecker


variable {R : Type} [Fintype R] [DecidableEq R]
variable {n : ℕ} {α : ℝ} {s : R → ℤ}
variable {Λ W M : Type} [Fintype W] [Fintype M] [DecidableEq M]

/-- A rank test: a square program, on a fixed number of rows of integer
symbols, with a gap between row sums zero and row sums proportional to a
small nonzero integer. Ranks as fractions of register dimension. -/
structure Tester (α : ℝ) (s : R → ℤ)
    (g : Program k Λ (Pins R n) W) (L : ℤ → Λ → Matrix M M k) : Prop where
  zero (w : Pins R n → ℤ) (h : ∀ r, (∑ x, w (r,x)) = 0) :
    1 - 1/(n:ℝ)^10 ≤ frac (run g (L ∘ w))
  gap (w : Pins R n → ℤ) (d : ℤ) (ne : d ≠ 0) (small : |d| < 2^n)
      (h : ∀ r, (∑ x, w (r,x)) = s r * d) :
    frac (run g (L ∘ w)) ≤ α

variable [Nonempty W] [Nonempty M]
variable {g : Program k Λ (Pins R n) W} {L : ℤ → Λ → Matrix M M k}

open scoped Fin.CommRing

variable (F : Type) [Field F] [Fintype F] [DecidableEq F]

local notation "Pts" => F × F
local notation "Cells" => R × Book F
local notation "Messages" => (Pts) → Digit n


lemma Tester.protocol (h : Tester α s g L)
    (hn : 1 < n) (card : Fintype.card F = n^2) (σ : k ≃+* k) :
    ∃ (G : Pts × Digit n → Program k Λ Cells (F → W)) (enc : Messages → Cells → ℤ),
      ∀ x p, reads ((n:ℝ)^2 * (1/(n:ℝ)^10)) (α^(n^2))
        (fun j => run (G (p,j)) (fun c a => (L (enc x c) a).map σ)) (x p) := by
  obtain ⟨enc,henc⟩ := grid card hn s
  choose i hi using henc
  choose H hH using fun p j => gang (M := M) g (i p j)
  choose G hG using fun p j => twist (M := M) σ (H p j)
  refine ⟨uncurry G,enc,fun x p => ?_⟩
  have nn : (1:ℝ) ≤ n := by exact_mod_cast hn.le
  have eb : 1/(n:ℝ)^10 ≤ 1 := one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ nn) |>.trans (by norm_num)
  have eq j := (hG p j (L ∘ enc x)).trans (hH p j _)
  constructor
  · apply (le_div_iff₀ (by positivity)).mp
    change _ ≤ frac (run (G p (x p)) (fun c a => ((L ∘ enc x) c a).map σ))
    rw [eq]
    calc
      _ ≤ ∏ _m : F, (1 - 1/(n:ℝ)^10) := by
        rw [Finset.prod_const,Finset.card_univ,card,← Nat.cast_pow,
          sub_eq_add_neg,sub_eq_add_neg,← mul_neg]
        apply one_add_mul_le_pow
        linarith
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by linarith)
        (fun m _ => h.zero (fun q => enc x (i p (x p) (m,q))) (fun r => by rw [hi]; simp))
  · intro j ne
    apply (div_le_iff₀ (by positivity)).mp
    change frac (run (G p j) (fun c a => ((L ∘ enc x) c a).map σ)) ≤ _
    rw [eq]
    calc
      _ ≤ ∏ _m : F, α := Finset.prod_le_prod₀ (fun _ _ => by unfold frac; positivity)
        (fun m _ => h.gap (fun q => enc x (i p j (m,q))) _
          (sub_ne_zero.mpr (val_inj.ne ne.symm)) (val_diff _ _) (hi p j x m))
      _ = _ := by simp [card]

variable [Prices.Existence] [Fact (ringChar k).Prime] [Infinite k] [Fintype Λ]
variable {D K : ℕ}

lemma Tester.refute_field (h : Tester α s g L) (ha : 0 ≤ α)
    (scale : Large α D K (Fintype.card R) n) (card : Fintype.card F = n^2)
    (work : Fintype.card W ≤ n^D)
    (light : Light K n L) : False := by
  classical
  obtain ⟨C,σ,sz,app⟩ := light
  obtain ⟨G,enc,test⟩ := h.protocol F scale.lower card σ
  have points : Fintype.card Pts = n^4 := by rw [Fintype.card_prod, card]; ring
  have cells : Fintype.card Cells = 3 * Fintype.card R * n^4 := by
    unfold Book
    rw [Fintype.card_prod,Fintype.card_sum,points,Fintype.card_prod,points,Fintype.card_fin]
    ring
  have digits : Fintype.card (Digit n) = 2^n := by simp [Digit]
  have vol : bits Messages = (n:ℝ)^5 := by
    rw [bits_fun]
    unfold Digit
    rw [bits_fun,Nat.card_eq_fintype_card,points,Nat.card_fin,
      OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.bits_two, Nat.cast_pow]
    ring
  have hn : 0 < n := lt_trans zero_lt_one scale.lower
  refine no_letters (fun x pj => run (G pj) (fun c a => (L (enc x c) a).map σ))
    digit_add (by rw [vol]; exact scale.big) (pow_nonneg ha _) test ?_
    (show 0 < cap D K (Fintype.card R) n by unfold cap; positivity) ?_
    (by rw [vol]; exact scale.small)
    (fun x => Circuit.app G _ (fun _ => app _)) ?_
  · rw [points,digits]
    push_cast
    exact scale.errTest
  · rw [Circuit.size,cells,Fintype.card_fun,card,cap]
    gcongr
  · rw [points,cells]
    push_cast
    exact scale.errApp

theorem Tester.refute (h : Tester α s g L) (ha : 0 ≤ α)
    (scale : Large α D K (Fintype.card R) n) (prime : n.Prime)
    (work : Fintype.card W ≤ n^D)
    (light : Light K n L) : False := by
  classical
  let : Fact n.Prime := ⟨prime⟩
  let := Fintype.ofFinite (GaloisField n 2)
  apply h.refute_field (GaloisField n 2) ha scale _ work light
  rw [← Nat.card_eq_fintype_card,GaloisField.card _ _ (by decide)]

end Decode
end OAI.AlgebraicGeometry.FunctionFieldBSD.Coding
