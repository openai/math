module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Realization
public import OAI.NumberTheory.Langlands.FiniteFrob
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Good reduction inputs: finite field statements

Always geometric Frobenius, i.e. the inverse of the `q`-power
automorphism, acting on cohomology of the geometric fibre by pullback.
Twisting by (the pullback of) any endomorphism is allowed in the trace.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var

open NumberTheory.Langlands

set_option autoImplicit false

open CategoryTheory Filter

variable [Cohomology] [FiniteDimensionality]

/-- Weight size at cardinality `q`. -/
def magnitude (q i : ℕ) : ℝ := (q : ℝ) ^ ((i : ℝ) / 2)

class WeilUpper : Prop where
  bound {k : Type} [Field k] [Finite k] (X : Var k)
      (l : ℕ) [Fact l.Prime] (i : ℕ) (Ω : Type) [Field Ω] [Algebra k Ω]
      [IsAlgClosed Ω] [IsAlgClosure k Ω] [NeZero (l : Ω)]
      (ι : QpBar l ≃+* ℂ) {z : QpBar l}
      (hz : z ∈ (X.bar l i Ω).roots (finiteFrob k Ω)⁻¹) :
    ‖ι z‖ ≤ magnitude (Nat.card k) i

class WeilDual : Prop where
  pair {k : Type} [Field k] [Finite k] (X : Var k)
      (l : ℕ) [Fact l.Prime] (i : ℕ) (Ω : Type) [Field Ω] [Algebra k Ω]
      [IsAlgClosed Ω] [IsAlgClosure k Ω] [NeZero (l : Ω)]
      {z : QpBar l}
      (hz : z ∈ (X.bar l i Ω).roots (finiteFrob k Ω)⁻¹) :
    ∃ d j, i + j = 2 * d ∧ ∃ w ∈ (X.bar l j Ω).roots (finiteFrob k Ω)⁻¹,
      z * w = (Nat.card k : QpBar l) ^ d

class WeilPure : Prop where
  pure {k : Type} [Field k] [Finite k] (X : Var k)
      (l : ℕ) [Fact l.Prime] (i : ℕ) (Ω : Type) [Field Ω] [Algebra k Ω]
      [IsAlgClosed Ω] [IsAlgClosure k Ω] [NeZero (l : Ω)]
      (ι : QpBar l ≃+* ℂ) {z : QpBar l}
      (hz : z ∈ (X.bar l i Ω).roots (finiteFrob k Ω)⁻¹) :
    ‖ι z‖ = magnitude (Nat.card k) i

class WeilAlternating : Prop where
  compatible {k : Type} [Field k] [Finite k] (X : Var k) (g : End X.obj)
      (l : ℕ) [Fact l.Prime] (l' : ℕ) [Fact l'.Prime]
      (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] [IsAlgClosure k Ω]
      [NeZero (l : Ω)] [NeZero (l' : Ω)] :
    ∀ᶠ s : Finset ℕ in atTop, ∀ n : ℕ, 0 < n → ∃ t : ℚ,
      (∑ i ∈ s, (-1)^i * X.twistTrace l i Ω g ((finiteFrob k Ω)⁻¹ ^ n)) = t ∧
      (∑ i ∈ s, (-1)^i * X.twistTrace l' i Ω g ((finiteFrob k Ω)⁻¹ ^ n)) = t

class WeilTrace : Prop where
  compatible {k : Type} [Field k] [Finite k] (X : Var k) (i : ℕ) (g : End X.obj)
      (l : ℕ) [Fact l.Prime] (l' : ℕ) [Fact l'.Prime]
      (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] [IsAlgClosure k Ω]
      [NeZero (l : Ω)] [NeZero (l' : Ω)] (n : ℕ) (hn : 0 < n) :
    ∃ t : ℚ,
      X.twistTrace l i Ω g ((finiteFrob k Ω)⁻¹ ^ n) = t ∧
      X.twistTrace l' i Ω g ((finiteFrob k Ω)⁻¹ ^ n) = t

omit [Cohomology] [FiniteDimensionality] in
lemma strictMono_magnitude {q : ℕ} (hq : 1 < q) : StrictMono (magnitude q) :=
  fun _ _ h => Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast hq)
    ((div_lt_div_iff_of_pos_right (by norm_num)).mpr (by exact_mod_cast h))

omit [Cohomology] [FiniteDimensionality] in
lemma magnitude_pair {q i j d : ℕ} (hq : 0 < q) (e : i + j = 2 * d) :
    magnitude q i * magnitude q j = (q : ℝ)^d := by
  rw [magnitude, magnitude, ← Real.rpow_add (by positivity), ← add_div,
    ← Nat.cast_add, e, Nat.cast_mul, Nat.cast_ofNat,
    mul_div_cancel_left₀ _ (by norm_num), Real.rpow_natCast]

theorem weilPure [WeilUpper] [WeilDual] : WeilPure where
  pure {k} _ _ X l _ i Ω _ _ _ _ _ ι {z} hz := by
    obtain ⟨d,j,h,w,hw,e⟩ := WeilDual.pair X l i Ω hz
    have qpos : 0 < Nat.card k := Nat.card_pos
    refine le_antisymm (WeilUpper.bound X l i Ω ι hz)
      ((mul_le_mul_iff_of_pos_right (show 0 < magnitude (Nat.card k) j by
        unfold magnitude
        positivity)).mp ?_)
    rw [magnitude_pair qpos h]
    calc
      _ = ‖ι z‖ * ‖ι w‖ := by
        rw [← norm_mul, ← map_mul, e, map_pow, map_natCast, norm_pow, Complex.norm_natCast]
      _ ≤ _ := mul_le_mul_of_nonneg_left (WeilUpper.bound X l j Ω ι hw) (norm_nonneg _)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var
