module

public import OAI.NumberTheory.Langlands.Bose.MaskSheet
public import OAI.NumberTheory.Langlands.Bose.Stage
import OAI.NumberTheory.Langlands.Bose.Placements

/-! # Degree face of a mask -/

noncomputable section
namespace OAI.NumberTheory.Langlands.Bose

open Tensor Polynomial

private theorem tap_degree (b : ℝ) (l : List (AffineEnd Space)) :
    ∃ (α : Type) (_ : Countable α) (F : SFormat Space α) (d : α → ℕ),
      F.fmt.LocalSum (fun i => (d i : ℝ)) ∧
      ∀ {R} [CommRing R] (y : R), taps b l y = .mk F (fun i => y^d i) := by
  induction l with
  | nil =>
    refine ⟨Unit, inferInstance, .triv, fun _ => 0, .const _, ?_⟩
    simp [Sheet.one_def, Sheet.singleton]
  | cons a l ih =>
    obtain ⟨α, _, F, d, h, g⟩ := ih
    refine ⟨ℕ × α, inferInstance, (SFormat.single a.1 (fun n : ℕ => n*(a.2/b))).prod F,
      fun i => i.1 + d i.2, ?_, ?_⟩
    · exact ((Format.LocalSum.single _ (fun n : ℕ => (n : ℝ))).prod h).congr (by simp)
    · simp [g, tap, pow_add]

private def factor (n a b k : ℕ) :=
  if b ≤ k then n * a.choose (k-b) else 0

private theorem coeff_term {R} [CommRing R] (y : R) (n a b k : ℕ) :
    ((n : R[X]) * (C y + X)^a * X^b).coeff k = factor n a b k * y^(a-(k-b)) := by
  rw [coeff_mul_X_pow', ← map_natCast C n, coeff_C_mul, add_comm (C y), coeff_X_add_C_pow, factor]
  split
  · rw [Nat.cast_mul]; ring
  · simp

private theorem degree (m : Mask Space) (b : ℝ) :
    ∃ (α : Type) (_ : Countable α) (F : SFormat Space α)
      (n d : α → ℕ) (ψ : α → ℝ),
      F.fmt.LocalSum ψ ∧ (∀ i, n i ≠ 0 → ψ i = d i) ∧
      ∀ {R} [CommRing R] (y : R),
        m.sheet b y = .mk F (fun i => n i * y^d i) := by
  induction m with
  | base c =>
    obtain ⟨α, _, F, d, h, g⟩ := tap_degree b c.endpoints
    refine ⟨α, inferInstance, F, fun _ => 1, d, _, h, fun _ _ => rfl, ?_⟩
    simp [Mask.sheet_base, g]
  | clip m c ih =>
    obtain ⟨α, _, F, n, d, ψ, h, h', f⟩ := ih
    obtain ⟨β, _, G, e, hg, g⟩ := tap_degree b c.more
    let H := SFormat.single c.o.1 (fun k : ℕ => -(k*(c.o.2/b)))
    refine ⟨(α × β) × ℕ, inferInstance, ((F.prod G).prod H).shift
        (-(∫ z, maskKernel m c z ∂beta b)),
      fun i => factor (n i.1.1) (d i.1.1) (e i.1.2) i.2,
      fun i => d i.1.1 - (i.2 - e i.1.2), _,
      (h.prod hg).prod (.single _ (fun k : ℕ => -(k : ℝ))), ?_, ?_⟩
    · rintro ⟨⟨i, j⟩, k⟩
      dsimp [factor]
      split
      · rename_i le
        intro nz
        obtain ⟨nz, nz'⟩ := mul_ne_zero_iff.mp nz
        have le' : k - e j ≤ d i := le_of_not_gt fun u => nz' (Nat.choose_eq_zero_of_lt u)
        rw [h' i nz, Nat.cast_sub le', Nat.cast_sub le]
        ring
      · simp
    · intro R _ y
      rw [Mask.sheet_clip, f, g, Sheet.mk_mul, extract, rootLeg, Sheet.zipWith_mk, Sheet.shift_mk]
      exact congrArg _ (funext fun _ => coeff_term ..)

variable {K : Type} [Field K] {A : Type} [CommRing A] [Algebra K A]

private theorem lower (σ : Stage Space K) (s : Back Space K A)
    (m : Mask Space) (y : A) :
    bill σ.p s (m.sheet σ.b 0) ≤ bill σ.p s (m.sheet σ.b y) := by
  classical
  induction s using Sheet.inductionOn with | mk G g =>
    obtain ⟨α, _, F, n, d, ψ, h, h', f⟩ := degree m σ.b
    simp only [f, bill, Back.applyTo, Sheet.zipWith_mk, σ.sheet.cost_mk]
    refine le_trans ?_ (σ.sheet.face_le _ _ ((Format.LocalSum.const 0).prod h) 0 ?_)
    · apply le_of_eq; congr 1
      funext ⟨i, j⟩
      by_cases nz : n j = 0
      · simp [Set.indicator, nz]
      simp only [Set.indicator, Set.mem_ofPred_eq, zero_add, h' j nz, Nat.cast_eq_zero]
      split
      · rename_i e; rw [e, pow_zero, pow_zero]
      · rename_i e; rw [zero_pow e, mul_zero, map_zero]
    · rintro ⟨i, j⟩ h
      have nz : n j ≠ 0 := by intro hz; exact h (by simp [hz])
      simp [h' j nz]

public theorem Mask.face (σ : Stage Space K) (s : Back Space K A)
    (m : Mask Space) (y : A) :
    Under σ.p s (m.sheet σ.b 0) (m.sheet σ.b y) := by
  intro z
  rw [mul_comm, mul_comm _ z, ← bill_adjoin, ← bill_adjoin]
  exact lower ..

end OAI.NumberTheory.Langlands.Bose
