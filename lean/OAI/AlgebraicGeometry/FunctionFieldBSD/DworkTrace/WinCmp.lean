module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.Square
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentSeries.WDefs

/-!
# The window comparison predicate

Shared interface. Given a geometric complex X with geometric Frobenius,
compare it on cohomology with a window square complex. This predicate
is used for X = geometric Selmer taken derived p-power torsion (mf).

Terms indexed by an auxiliary finite type I; the horizontal arrows
are truncated Laurent semilinear matrices.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Index

open OAI.NumberTheory.Transcendence Syn La

universe u
variable (p : ℕ) [Fact p.Prime]

abbrev Slot (I : Type) (n m : ℕ) := (I × win m) → Wn p n

variable {I : Type} [Fintype I]

/-- The window row formula: diagonal minus matrix times Frobenius. -/
def Slot.Rule (P : I → I → ℤ → ℤ_[p]) (diag : I → ℕ) {n m : ℕ}
    (h : Slot p I n m →+ Slot p I n m) : Prop :=
  ∀ x i j, h x (i,j) = diag i • x (i,j) -
    ∑ i', ∑ j' : win m,
      zWn p n (P i i' (j.val - p * j'.val)) * aWn p n (x (i',j'))

def WinCmp (P V : I → I → ℤ → ℤ_[p]) (diag : I → ℕ)
    (n m : ℕ) (X : Cx.{u}) (Φ : X ⟶ₖ X) : Prop :=
  ∃ S : Square (Slot p I n m) (Slot p I n (m/2)),
    Slot.Rule p P diag S.top ∧
    Slot.Rule p V (fun _ => 1) S.bot ∧
    ∃ φ : S.Hom S,
      (∀ x i, φ.top x i = φWn p n (x i)) ∧
      (∀ x i, φ.bot x i = φWn p n (x i)) ∧
      ∀ i, ∃ e : X.H i ≃+ S.cx.H (i-1),
        ∀ x, e (Φ.H i x) = φ.cx.H (i-1) (e x)

end OAI.AlgebraicGeometry.FunctionFieldBSD.Index
