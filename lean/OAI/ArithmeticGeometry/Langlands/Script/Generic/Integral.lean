module

public import OAI.NumberTheory.Langlands.ED.Code.Shift

/-!
# Sections have integral multiplication
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Script.Generic

open NumberTheory.Langlands.ED Torsion Code
open scoped Matrix

variable [Division] [TorsionData] [TorsionLaws] [Phases] [UnaryLaws]

private theorem unary_zeros {q : ℚ} {f} (hf : f ∈ unary q) (hne : f ≠ 0) :
    Set.Finite (red '' {x | f x = 0}) := by
  obtain ⟨m, hm, n, _, hg⟩ := unary_iff.mp hf
  rw [← code_no_twist] at hg
  have m0 : (m : P) ≠ 0 := by exact_mod_cast hm.ne'
  by_contra! hi
  let c : Fin (n.toNat + 1) ↪ (red '' {x | f x = 0}) := ⟨_, (hi.natEmbedding _).injective.comp Fin.val_injective⟩
  choose x hx ex using fun i => (c i).2
  let t i := (x i) / m
  have ht i : m * t i = x i := mul_div_cancel₀ _ m0
  have inj : Function.Injective (red ∘ t) := by
    intro i j e
    apply c.injective
    apply Subtype.ext
    rw [← ex, ← ex, ← ht, ← ht]
    simpa only [← nsmul_eq_mul, map_nsmul, Function.comp_apply] using congrArg (m • ·) e
  have z : (⟨_, hg⟩ : code n 0) = 0 := by
    apply eval_injective 0 inj (by rw [Fintype.card_fin]; omega)
    rw [map_zero]
    funext i
    change f (m * t i) = 0
    rw [ht]
    exact hx i
  apply hne
  funext y
  have : f (m * (y / m)) = 0 := congrArg (fun a : code n 0 => a.val (y / m)) z
  rwa [mul_div_cancel₀ _ m0] at this

omit [Division] [TorsionData] [TorsionLaws] [Phases] [UnaryLaws] in
-- Calculation as in Shift.gamma_shift_nonnull.
private theorem unit_width (D : Width Unit) :
    ∃ q : ℚ, D = q • (1 : Width Unit) := by
  have e : D.val () () = (D.val () ()).re := by
    have h := congrArg QuadraticAlgebra.im (D.hermitian.apply () ())
    ext <;> simp at h ⊢
    linarith
  refine ⟨(D.val () ()).re, Width.ext (fun _ _ => ?_)⟩
  simpa [Rat.smul_def] using e

variable [Division.Laws] [PhaseLaws] {d : Type} [Fintype d]

private theorem line_zeros {W : Width d} {f} (hf : f ∈ gamma W)
    (x v : d → P) (t₀ : P) (hn : f (t₀ • v + x) ≠ 0) :
    Set.Finite (red '' {t : P | f (t • v + x) = 0}) := by
  let T : Matrix d Unit P := Matrix.of (fun i _ => v i)
  have he (z : Unit → P) : T *ᵥ z = z () • v := by
    funext i
    simp [Matrix.mulVec, dotProduct, T, mul_comm]
  obtain ⟨q, hq⟩ := unit_width (W.pull T)
  have h := gamma_pull (gamma_shift hf x) T
  simp only [hq, he] at h
  have hy : (fun t : P => shift W x f (t • v)) ∈ unary q := h
  have hz : (fun t : P => shift W x f (t • v)) ≠ 0 := fun e =>
    (div_ne_zero hn (hol_ne W x _)) (congrFun e t₀)
  simpa [shift_apply, hol_ne] using unary_zeros hy hz

theorem gamma_mul_ne {W V : Width d} {f g} (hf : f ∈ gamma W) (hg : g ∈ gamma V)
    (nf : f ≠ 0) (ng : g ≠ 0) : f * g ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp nf
  obtain ⟨y, hy⟩ := Function.ne_iff.mp ng
  have a := line_zeros hf x (y-x) 0 (by simpa using hx)
  have b := line_zeros hg x (y-x) 1 (by simpa using hy)
  obtain ⟨z, hz⟩ := (a.union b).exists_notMem
  obtain ⟨t, rfl⟩ := red_surjective z
  have h : (f*g) (t • (y-x) + x) ≠ 0 :=
    mul_ne_zero (fun e => hz (.inl ⟨t, e, rfl⟩)) (fun e => hz (.inr ⟨t, e, rfl⟩))
  exact fun e => h (congrFun e _)

end OAI.ArithmeticGeometry.Langlands.Script.Generic
