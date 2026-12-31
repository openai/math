module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Shape.Consequence
import Mathlib.Tactic.Linarith

/-!
# Positive levels of a sound scalar-depth shape are determined by
the integer levels
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace Shape

variable [RadAPI]
variable {R U : Type} [CommRing R] [AddCommGroup U] [Lattice U] [Module ℝ U] [IsReduced R]
variable [IsOrderedAddMonoid U] [PosSMulMono ℝ U]
variable {B : Budget R U} {E : Point} [Module E.R R]
variable [B.toSpectrum.Resonates E] [B.FiniteLength E]

theorem Integral.inflate {A : Shape B ℕ} {D : Band → U → ℝ → ℝ}
    (h : A.Integral E D) (hr : B.Radial E) :
    A.Inflated E D :=
  hr.day.inflate h

namespace Sound

variable {X Y : Shape B ℝ} (h : X.Sound E) (hr : B.Radial E)
include h hr

theorem level_test {I : Band} (hi : I.Pos) (p : U) (t : ℝ) (x : R) :
    x ∈ X.level I p t ↔
      ∀ (n : ℕ) (hn : 0 < n) (k : ℕ), (k : ℝ) ≤ n • t⁺ →
        x ^ n ∈ X.level (I.stretch n hn) (n • p) k := by
  rw [← h.pos]
  constructor
  · intro hx n hn k hk
    exact h.mono le_rfl le_rfl hk (h.power_in_level hi hx n hn)
  · intro hx
    have hw := hx 1 one_pos 0 (by rw [Nat.cast_zero, one_smul]; exact posPart_nonneg _)
    rw [pow_one, Band.stretch_one, one_smul, Nat.cast_zero, h.zero] at hw
    refine h.closed (le_refl 0) zero_le_one fun ε he => ?_
    rw [smul_zero, add_zero, smul_eq_mul, mul_one]
    obtain ⟨n,hn⟩ := exists_nat_gt (1 / ε)
    have hn' : 0 < (n : ℝ) := (div_pos one_pos he).trans hn
    have hn'' := Nat.cast_pos.mp hn'
    refine ((h.level_pair hr hi p _ n hn'').pow_mem hw).mp ?_
    refine h.mono le_rfl le_rfl ?_ (hx n hn'' _ (Nat.floor_le (by
      rw [nsmul_eq_mul]; exact mul_nonneg hn'.le (posPart_nonneg _))))
    simp only [nsmul_eq_mul]
    linarith [Nat.lt_floor_add_one ((n : ℝ) * t⁺), (div_lt_iff₀ he).mp hn]

theorem level_ext (k : Y.Sound E)
    (he : ∀ {I : Band}, I.Pos → ∀ p (t : ℕ), X.level I p t = Y.level I p t)
    {I : Band} (hi : I.Pos) (p : U) (t : ℝ) :
    X.level I p t = Y.level I p t := by
  ext x
  rw [h.level_test hr hi, k.level_test hr hi]
  simp only [he (hi.stretch ..)]
theorem eq_inflate {A : Shape B ℕ}
    (he : ∀ {I : Band}, I.Pos → ∀ p (t : ℕ), X.level I p t = A.level I p t) :
    X.fill = A.inflate := by
  let Y : Shape B ℝ := {
    level := fun I p t => AddSubgroup.closure
      {x | ∀ (n : ℕ) (hn : 0 < n) (k : ℕ), (k : ℝ) ≤ n • t⁺ →
        x ^ n ∈ A.level (I.stretch n hn) (n • p) k} }
  have hy {I : Band} (hi : I.Pos) (p : U) (t : ℝ) :
      X.level I p t = Y.level I p t := by
    symm
    simp only [Y, ← he (hi.stretch ..), ← h.level_test hr hi]
    exact AddSubgroup.closure_eq _
  change X.fill = Y.fill
  ext I p t x
  rw [mem_fill, mem_fill]
  refine and_congr Iff.rfl (forall_congr' fun J => forall_congr' fun hj => ?_)
  rw [hy hj]

end Sound

theorem Inflated.fill {A : Shape B ℕ} {D : Band → U → ℝ → ℝ}
    (h : A.Inflated E D) (hr : B.Radial E) :
    A.inflate.fill = A.inflate :=
  h.sound.eq_inflate hr h.level

end Shape
end OAI.NumberTheory.Langlands.BlochKato.TP
