module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.GateAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Stock
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Tame
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Gauss

/-!
# Gate laws: polynomial signals
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open OC Oscillator Filter
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {N L : Type} [Finite L]
  {c : LocalScene p N} {P : Probe c.D.data L} {K : Kit c.s p N L}

variable [Nontrivial N] [GateStartAPI] {t : ℝ}

/-- Any polynomial of supplied live signals, with coefficients controlled
by the local records, is supplied at the Gauss intercept. -/
theorem supply_poly (good : K.Good) {J : Type} [Finite J]
    {Z : J → Signal p L} {d : J → ℝ}
    (supply : ∀ j, Supply c P K (0,t) (Z j) (d j))
    (live : ∀ j, K.Live t (Z j))
    {Q : L → Poly p J} {b : ℝ}
    (control : K.Control (0,t) Q)
    (gauss : ∀ l, Gauss d (Q l) b) :
    Supply c P K (0,t) (fun l ↦ bind₁ (fun j ↦ Z j l) (Q l)) b := by
  apply Supply.of_step
  intro q
  let R (l : L) (i : c.s.ι) := Q l ^ c.frame.len q i
  have hc : K.Control (0,t) R := by
    intro l l' he
    funext i
    simp [R,control he]
  have he (l i) : bind₁ (fun j ↦ Z j l) (R l i) =
      bind₁ (fun j ↦ Z j l) (Q l) ^ c.frame.len q i := map_pow ..
  unfold Offer.step power
  simp only [← he]
  refine (GateStartAPI.law c P K).available_poly good live supply hc ?_ ?_
  · intro l
    apply tame_pow
    obtain ⟨n, hn⟩ := exists_nat_gt q
    refine ⟨n, .of_forall fun i => (c.frame.len_mono hn.le i).trans ?_⟩
    rw [c.frame.len_natCast]
    exact Nat.mul_le_mul_left _ (c.frame.k_le i)
  · intro l b' hb'
    filter_upwards [c.frame.cast_len q] with i hi
    refine ((gauss l).pow _).mono ?_
    rw [hi,mul_right_comm _ _ b]
    exact mul_le_mul_of_nonneg_right hb'.le (Nat.cast_nonneg _)

namespace Supply

variable {Y Z : Signal p L} {b : ℝ}

private theorem pair (hY : Supply c P K (0,t) Y b) (hZ : Supply c P K (0,t) Z b)
    (y : K.Live t Y) (z : K.Live t Z)
    (Q : Poly p Bool) (hg : Gauss (fun _ ↦ b) Q b) :
    Supply c P K (0,t) (fun l ↦ bind₁ (fun j ↦ (if j then Z else Y) l) Q) b := by
  refine supply_poly (c := c) (P := P) (t := t) (J := Bool) (b := b)
    hY.good (Z := fun j ↦ if j then Z else Y)
    (Q := fun _ ↦ Q) (d := fun _ ↦ b) ?_ ?_ ?_ ?_
  · rintro (_|_)
    · exact hY
    · exact hZ
  · rintro (_|_)
    · exact y
    · exact z
  · exact fun _ _ _ ↦ rfl
  · exact fun _ ↦ hg

theorem add (hY : Supply c P K (0,t) Y b) (hZ : Supply c P K (0,t) Z b)
    (y : K.Live t Y) (z : K.Live t Z) :
    Supply c P K (0,t) (Y + Z) b := by
  change Supply c P K _ (fun l ↦ Y l + Z l) _
  simpa using pair hY hZ y z (X false + X true) ((gauss_X _).add (gauss_X _))

theorem sub (hY : Supply c P K (0,t) Y b) (hZ : Supply c P K (0,t) Z b)
    (y : K.Live t Y) (z : K.Live t Z) :
    Supply c P K (0,t) (Y - Z) b := by
  change Supply c P K _ (fun l ↦ Y l - Z l) _
  simpa using pair hY hZ y z (X false - X true) ((gauss_X _).sub (gauss_X _))

end Supply

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
