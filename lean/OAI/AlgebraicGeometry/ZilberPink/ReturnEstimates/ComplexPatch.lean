module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Sparse
public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.SectorCondition
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.RealPatch
import OAI.NumberTheory.Transcendence.Arith.Scl

/-!
# Complex patch

Real CAD patch lifted to complex polynomial tests by
Diophantine gap transfer.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open OAI.NumberTheory.Transcendence Arith Elim MvPolynomial Set

variable {ι : Type} {q : ℝ}

def blend (x : ι ⊕ ι → ℝ) (i : ι) : ℂ :=
  x (.inl i) + Complex.I * x (.inr i)

lemma blend_flatten (x : ι → ℂ) : blend (flatten x) = x := by
  funext i
  simp [blend, flatten, mul_comm Complex.I]

lemma flatten_blend (x : ι ⊕ ι → ℝ) : flatten (blend x) = x := by
  funext i
  cases i <;> simp [flatten, blend]

private lemma lift_blend (hq : 4 ≤ q) (x : ι ⊕ ι → ℝ) (i : ι) :
    ∃ A : MvPolynomial (Option (ι ⊕ ι)) qbar,
      MvSize q q q A ∧ Holds (fun j => (x j : ℂ)) A (blend x i) := by
  let I : qbar := ⟨_, Cost.I.alg⟩
  let A : MvPolynomial (Option (ι ⊕ ι)) qbar :=
    X none - X (some (.inl i)) - C I * X (some (.inr i))
  refine ⟨A, ?_, ?_⟩
  · exact (((MvSize.var _).sub (MvSize.var _)).sub (size_C_mul_X (z := I) Cost.I _)).mono
      (by linarith) (by linarith) (by linarith [Dioph.log2_le])
  · have he (y : ℂ) : (atTuple (fun j => (x j : ℂ)) A).eval y = y - blend x i := by
      rw [eval_atTuple]
      simp only [A, map_add, map_sub, map_mul, aeval_C, aeval_X, blend, ← sub_add_eq_sub_sub]
      rfl
    refine ⟨fun hz => ?_, (he _).trans (sub_self _)⟩
    specialize he (blend x i + 1)
    simp [hz] at he

def patchExponent (n : ℕ) : ℕ :=
  (12^n + 1) * (7056^(n+n) * 3)

/-- Through x a preconnected set, satisfying the same real sign tests and
complex polynomial tests, containing a cheap sample. -/
theorem complexPatch [Finite ι] (hq : 3 * (Nat.card ι : ℝ) + 4 ≤ q)
    (x : ι → ℂ) :
    ∃ S, IsPreconnected S ∧ x ∈ S ∧
      (∀ y ∈ S, SignEq q (flatten x) (flatten y)) ∧
      (∀ y ∈ S, ∀ p : MvPolynomial ι qbar, MvSize q q q p →
        (aeval x p = 0 ↔ aeval y p = 0)) ∧
      ∃ y ∈ S, ∀ i, Cost (q ^ patchExponent (Nat.card ι))
        (q ^ patchExponent (Nat.card ι)) (y i) := by
  have four : 4 ≤ q := by linarith
  have one : 1 ≤ q := by linarith
  let d := q^(12^Nat.card ι + 1 : ℕ)
  have le : q ≤ d := le_self_pow₀ one (by simp)
  obtain ⟨B,_,_,a,b,c,hb,ca,signs,soothe,h⟩ := realPatch (q := d)
    (by rw [Nat.card_sum, Nat.cast_add]; linarith) (flatten x)
  have cb : Continuous (fun t => blend (a t)) := by unfold blend; fun_prop
  have he : blend (a b) = x := hb ▸ blend_flatten x
  refine ⟨_, isPreconnected_range cb, ⟨b, he⟩, ?_, ?_, _, mem_range_self c, ?_⟩
  · rintro _ ⟨t, rfl⟩
    rw [flatten_blend]
    exact (signs t).mono le
  · rintro _ ⟨t, rfl⟩ p hp
    rw [← he]
    refine GapControlled.propagate ?_ cb b t hp
    intro z
    exact GapControlled.lift (by rw [Nat.card_sum, Nat.cast_add]; linarith) one
      ((soothe z).mono (pow_le_pow_right₀ one (by omega)) (by rw [← pow_succ]))
      (Filter.Eventually.of_forall fun _ => lift_blend four _)
  · intro i
    rw [Nat.card_sum] at h
    let r := d^(7056^(Nat.card ι + Nat.card ι) : ℕ)
    have hr : 4 ≤ r := (four.trans le).trans (le_self_pow₀ (one.trans le) (by positivity))
    rw [patchExponent, pow_mul, pow_mul]
    change Cost (r^3) (r^3) _
    exact ((h.entry _).add (Cost.I.mul (h.entry _))).mono
      (by change r * (2 * r) ≤ _; scl only [hr])
      (by change 1 + (r + (1+r)) ≤ _; scl only [hr])

end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
