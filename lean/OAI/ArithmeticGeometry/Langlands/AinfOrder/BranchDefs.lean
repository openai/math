module

public import OAI.ArithmeticGeometry.Langlands.AinfOrder.Order

/-!
# Branch equations and sheets

* A **branch** is specified by an embedding `σ` into Cp and a twist `j : ℤ`.
  Evaluation on coefficients is `θ ∘ φ^j`, i.e. positive `j` means increasing
  depth. `branch` chooses a principal generator of the kernel of evaluation.
* Evaluation induces a maximal ideal, the **sheet**. Different sheets
  give comaximal branches. Each sheet is cut out by an idempotent; equivalently
  it is a residue embedding of the integers into the residue field.
* In the local factor for a sheet we move a chosen uniformizer according to
  an arbitrary Ainf element (`motion`).

Choices are totalized; theorems will guarantee the specifications.
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands

namespace AinfOrder

open NumberTheory.Langlands

open NumberField
open scoped Polynomial

variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K]

-- Opaque epsilon to keep comparisons of generators cheap
opaque pickAux {α : Type*} [Nonempty α] (P : α → Prop) :
    {x : α // (∃ y, P y) → P x} :=
  ⟨Classical.epsilon P, fun h ↦ Classical.epsilon_spec h⟩

def eval (σ : K →+* Cp p) (j : ℤ) : AinfOrder p K →+* Cp p :=
  lift ((unitBall _).subtype.comp (Ainf.thetaIterate p (Cp p) j))
    (σ.comp (algebraMap (𝓞 K) K))

theorem eval_left (σ : K →+* Cp p) (j : ℤ) (a : AinfC p) :
    eval p σ j (algebraMap _ _ a) = Ainf.thetaIterate p (Cp p) j a := by
  rw [eval, lift_left]
  rfl

theorem eval_right (σ : K →+* Cp p) (j : ℤ) (x : 𝓞 K) :
    eval p σ j (algebraMap _ _ x) = σ x := by
  rw [eval, lift_right]
  rfl

/-- Chosen generator of the evaluation kernel. -/
def branch (σ : K →+* Cp p) (j : ℤ) : AinfOrder p K :=
  (pickAux fun X ↦ ∀ t, eval p σ j t = 0 ↔ X ∣ t).1

/-- The sheet of the branch (specified by its maximal ideal). -/
def sheet (σ : K →+* Cp p) (j : ℤ) : Set (AinfOrder p K) :=
  {t | ‖eval p σ j t‖ < 1}

/-- Idempotent isolating a sheet. Used with `S = sheet p σ j`. -/
def sheetIdem (S : Set (AinfOrder p K)) : AinfOrder p K :=
  (pickAux fun e ↦ IsIdempotentElem e ∧
    ∀ I : Ideal _, I.IsMaximal → (e ∉ I ↔ (I : Set _) = S)).1

/-- Guarded equation on the specified sheet; 1 on all others. -/
def motion (S : Set (AinfOrder p K)) (π : 𝓞 K) (y : AinfC p) : AinfOrder p K :=
  (1 - sheetIdem p S) +
    sheetIdem p S * (algebraMap _ _ π - algebraMap _ _ y)

/-- Monic defining equation of the uniformizer on the specified sheet. -/
def sheetPoly (S : Set (AinfOrder p K)) (π : 𝓞 K) : (AinfC p)[X] :=
  (pickAux fun E : (AinfC p)[X] ↦ E.Monic ∧
    ∀ P, sheetIdem p S * Polynomial.aeval (algebraMap (𝓞 K) _ π) P = 0 ↔ E ∣ P).1

variable {p}

/-- Integral uniformizer and ramification index at the embedding's place. -/
structure Uniform (σ : K →+* Cp p) (π : 𝓞 K) (e : ℕ) : Prop where
  pos : 0 < e
  norm : ‖σ π‖ = pRad p (1 / e)
  maximal (x : 𝓞 K) : ‖σ x‖ < 1 → ‖σ x‖ ≤ ‖σ π‖

end AinfOrder
end OAI.ArithmeticGeometry.Langlands
