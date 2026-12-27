module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Euler

/-!
# Trace and weight conventions for regrouping Euler products

Given a family of local roots Λ on X of weight w and g : X → B, one
step in the analytic continuation asks for data M on B. For some d
(relative dimension), require the fiber trace formula in degrees
0 to 2d; lower terms controlled in weight w + 2d − 1; 2d-th term
controlled in weight w + 2d.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory

namespace BSDSpec.Moon

variable {X B : Scheme.{0}} [FiniteTypeZ X] [FiniteTypeZ B]

/-- Trace at a point valued in a finite field; `CP.pow_atPt` characterizes the exponent. -/
def tracePt {K : Type} [Field K] [Finite K]
    (Λ : Factors X) (t : Spec (.of K) ⟶ X) : ℂ :=
  ((Λ (CP.atPt t)).map (· ^ CP.degPt t)).sum

/-- Trace formula for a system Λ on X with pushforward M to B in degrees 0 to 2d. -/
def Pushes (d : ℕ) (g : X ⟶ B) (Λ : Factors X) (M : ℕ → Factors B) : Prop :=
  ∀ (K : Type) [Field K] [Finite K] (p : Spec (.of K) ⟶ B),
    (∑ᶠ t : {t : Spec (.of K) ⟶ X // t ≫ g = p}, tracePt Λ t.1) =
      ∑ i ∈ Finset.range (2*d+1), (-1)^i * tracePt (M i) p

/-- Bounds for the lower terms of a pushforward. -/
abbrev Lower (w d : ℕ) (M : ℕ → Factors B) : Prop :=
  ∀ i, i < 2*d → Tame (M i) (↑(w+2*d : ℕ) / 2 - 1/2)

lemma Tame.shrink {Λ : Factors X} {a : ℝ} (h : Tame Λ a)
    (j : B ⟶ X) [IsOpenImmersion j] :
    Tame (Λ ∘ CP.map j) a where
  bound := by obtain ⟨N, hN⟩ := h.bound; exact ⟨N, fun _ => hN _⟩
  norm_le y z hz := by
    rw [← y.q_open j]
    exact h.norm_le _ _ hz

omit [FiniteTypeZ X] [FiniteTypeZ B] in
lemma edge_shift (w : ℕ) {d : ℕ} (hd : dim X = d + dim B) :
    edge X w = edge B (w+2*d) := by
  unfold edge; rw [hd]; push_cast; ring

end BSDSpec.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
