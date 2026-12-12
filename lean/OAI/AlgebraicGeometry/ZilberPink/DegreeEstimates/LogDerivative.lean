module

public import OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.Trace
public import OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.Impulse
public import OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.Reach
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.GL
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.TransportLaws

/-!
# External logarithmic derivative
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates

open Period OAI.NumberTheory.Transcendence
open Groups PeriodBounds MarkedSystems Matrix

open Nonstandard ReturnEstimates
open scoped Matrix.Norms.Elementwise

section

variable {K : Type} [Field K] [CharZero K] {n : Type} [Fintype n] [DecidableEq n]

lemma d_inverse {D : Derivation ℚ K K} {g : GL n K} {A}
    (h : g.val.map D = A * g.val) :
    g⁻¹.val.map D = g⁻¹.val * -A := by
  have e := Panel.Roll.dprod D g.val g⁻¹.val
  rw [h,Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one] at e
  have z : (1 : Matrix n n K).map D = 0 := by
    ext
    simp [one_apply,apply_ite D]
  rw [z,eq_comm,add_eq_zero_iff_neg_eq] at e
  rw [e, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

end

@[expose] def Tracks [M : World] [Arith M] {i : Ix} (D : Delta)
    (A : iMat ℂ i.E i.E) (g : iGL ℂ i.E) : Prop :=
  ∀ {f : ★(ℂ → ℂ)}, ☆(f ∈ alphabet (impulseDirection A g)) → Reads D f

lemma exists_tracks : ∀ᵂ M, ∀ (D : Delta) {i : Ix} [Finite i.E] (g : iGL ℂ i.E),
    ∃ A, Tracks D A g := by
  eventually M =>
  intro D i _ g
  obtain ⟨A,e⟩ := ‡(asMat_surjective ℂ) i.E i.E
    ((asGL ℂ _ g).val.map D * (asGL ℂ _ g)⁻¹.val)
  have h : (asGL ℂ _ g).val.map D = asMat ℂ _ _ A * (asGL ℂ _ g).val := by
    rw [e,Matrix.mul_assoc,Units.inv_mul,Matrix.mul_one]
  refine ⟨A, fun {f} k => ?_⟩
  have cases : f = ✧0 ∨ f = ✧1 ∨
      ∃ r c : i.E, ☆(f = fun z => (impulseDirection A g z).val r c) ∨
        ☆(f = fun z => (impulseDirection A g z)⁻¹.val r c) := by
    transfer [k]
    rcases k with k|k|⟨⟨b,r,c⟩,rfl⟩
    · exact .inl k
    · exact .inr (.inl k)
    · refine .inr (.inr ⟨r,c,?_⟩)
      cases b
      · exact .inl rfl
      · exact .inr rfl
  rcases cases with rfl|rfl|⟨r,c,k|k⟩
  · exact ‡reads_zero D
  · exact ‡reads_one D
  · apply ‡reads_of (congrFun (congrFun h r) c)
    lin_transfer [k]
    rintro rfl; exact ⟨by simp only [spurt_zero], spurt_deriv_entry ..⟩
  · apply ‡reads_of (congrFun (congrFun (d_inverse h) r) c)
    lin_transfer [k]
    rintro rfl; exact ⟨by simp only [spurt_zero], spurt_inv_deriv_entry ..⟩

open scoped Pointwise

lemma derivative_log : ∀ᵂ M, ∀ (D : Delta) {i : Ix} [Finite i.E] (g : iGL ℂ i.E),
    ∃ A : iMat ℂ i.E i.E, ∀ {e : ★TensorExpr}, Standard ☆(stock e) →
      ∀ z w : ★ ℂ, ☆(∃ r c, z = (e.eval g).val r c ∧
        w = (lieAction e A * (e.eval g).val) r c) → D z = w := by
  eventually M =>
  intro D i _ g
  obtain ⟨A,h⟩ := ‡exists_tracks D g
  refine ⟨A,fun {e} he z w k => ?_⟩
  obtain ⟨f,mem,x⟩ : ∃ f : ★(ℂ → ℂ),
      ☆(f ∈ alphabet (impulseDirection A g) ^ cost e) ∧ ☆(f 0 = z ∧ HasDerivAt f w 0) := by
    transfer [k]
    obtain ⟨r,c,rfl,rfl⟩ := k
    refine ⟨_, reach _ e (false,r,c), ?_⟩
    simp_rw [glEntries_false, spurt_eval, spurt_zero]
    exact ⟨trivial,spurt_deriv_entry ..⟩
  have n : Standard ☆(cost e) := he.of_le (by transfer; exact cost_le_stock _)
  refine ‡Reads.unique (f := f) ?_ (by transfer [x]; exact x)
  refine ‡reads_pow ☆(alphabet (impulseDirection A g)) ?_ n (by transfer [mem]; exact mem)
  exact fun {_} a => h (by transfer [a]; exact a)

end OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates
