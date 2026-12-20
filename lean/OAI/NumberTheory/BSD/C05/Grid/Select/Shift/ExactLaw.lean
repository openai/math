module

public import OAI.NumberTheory.BSD.C05.Grid.Select.Loeb.Weight
public import OAI.NumberTheory.BSD.C04.Herm.Norm
import OAI.NumberTheory.BSD.C04.Herm.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter MeasureTheory Topology
open scoped Matrix
namespace OAI.NumberTheory.BSD.C05.Select
/-- Pair of shifts. -/
abbrev Sh (ι : Type) := Bool → Herm ι ℝ

variable {ι : Type} [Fintype ι]

omit [Fintype ι] in
structure Disc (P : Bool → OpenProb) (g : ∀ b, (P b).Ω → Sh ι)
    (f : Sh ι → ℝ) (x : ℝ) : Prop where
  integrable (b) : Integrable (fun w => f (g b w)) (P b).μ
  eq : ∫ w, f (g true w) ∂(P true).μ - ∫ w, f (g false w) ∂(P false).μ = x

/-- Explicit dimension-dependent moment bound. -/
def allowance (ι : Type) [Fintype ι] (C : ℝ) (k : ℕ) :=
  (Fintype.card (Bool × ι × ι) : ℝ) * (Fintype.card ι * C * (k : ℝ)) ^ k

/-- Exact shift laws on a pair of limit sample spaces. -/
structure ExactLaw (P : Bool → OpenProb) (g : ∀ b, (P b).Ω → Sh ι)
    (β C : ℝ) : Prop where
  continuous (b) : Continuous (g b)
  allPow (b) : (P b).AllPow (g b)
  moment (b) (k : ℕ) (hk : 2 ≤ k) : ∫ w, ‖g b w‖ ^ k ∂(P b).μ ≤ allowance ι C k
  ortho (S : Bool → Set (ι → ℝ)) (h : ∀ v ∈ S false, ∀ w ∈ S true, v ⬝ᵥ w = 0)
      {f : Sh ι → ℝ} (hf : Continuous f)
      (hinv : ∀ x y : Sh ι,
        (∀ b, ∀ v ∈ S b, (x b).quad v = (y b).quad v) → f x = f y) :
    ∫ w, f (g true w) ∂(P true).μ = ∫ w, f (g false w) ∂(P false).μ
  mixed (v w : ι → ℝ) :
    Disc P g (fun x => (x false).quad v * (x true).quad w) (β * (v ⬝ᵥ w)^2)

end OAI.NumberTheory.BSD.C05.Select

/-!
# Discrepancy of tests and one-color invariance
-/

namespace OAI.NumberTheory.BSD.C05.Select
variable {ι : Type}
variable {P : Bool → OpenProb} {g : ∀ b, (P b).Ω → Sh ι} {β C : ℝ}

namespace Disc
variable {f f' : Sh ι → ℝ} {x x' : ℝ}
lemma congr (h : Disc P g f x) (hf : ∀ z, f z = f' z) (hx : x = x') :
    Disc P g f' x' := by
  rwa [← funext hf, ← hx]

lemma add (h : Disc P g f x) (h' : Disc P g f' x') :
    Disc P g (fun z => f z + f' z) (x + x') where
  integrable b := (h.integrable b).add (h'.integrable b)
  eq := by
    rw [integral_add (h.integrable _) (h'.integrable _),
      integral_add (h.integrable _) (h'.integrable _), ← h.eq, ← h'.eq]
    abel

lemma sub (h : Disc P g f x) (h' : Disc P g f' x') :
    Disc P g (fun z => f z - f' z) (x - x') where
  integrable b := (h.integrable b).sub (h'.integrable b)
  eq := by
    rw [integral_sub (h.integrable _) (h'.integrable _),
      integral_sub (h.integrable _) (h'.integrable _), ← h.eq, ← h'.eq]
    abel

lemma mul (h : Disc P g f x) (c : ℝ) :
    Disc P g (fun z => c * f z) (c*x) where
  integrable b := (h.integrable b).const_mul c
  eq := by rw [integral_const_mul, integral_const_mul, ← mul_sub, h.eq]

lemma const (c : ℝ) : Disc P g (fun _ => c) 0 where
  integrable _ := integrable_const _
  eq := by simp

end Disc

variable [Fintype ι]

private lemma le_of_quad_eq {A B : Herm ι ℝ} (h : ∀ v, A.quad v = B.quad v) : A ≤ B :=
  sub_nonneg.mp (Herm.nonneg_iff_quad.mpr fun v => by rw [Herm.quad_sub, h, sub_self])

/-- Expectations of tests depending only on one color agree. -/
lemma ExactLaw.color (h : ExactLaw P g β C) (b : Bool) {f : Sh ι → ℝ}
    (hf : Continuous f) (hinv : ∀ x y : Sh ι, x b = y b → f x = f y) :
    ∫ w, f (g true w) ∂(P true).μ = ∫ w, f (g false w) ∂(P false).μ := by
  refine h.ortho (fun c => { _v | c = b }) ?_ hf ?_
  · cases b <;> simp
  · intro x y eq
    exact hinv x y (le_antisymm (le_of_quad_eq fun v => eq b v rfl)
      (le_of_quad_eq fun v => (eq b v rfl).symm))

end OAI.NumberTheory.BSD.C05.Select
