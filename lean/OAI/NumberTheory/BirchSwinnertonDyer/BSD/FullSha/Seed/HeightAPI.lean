module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed.Batch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Surface.Height
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed.Height.Bounds

/-!
# Macaulay, Hilbert and height bounds

Used by the switching construction.
For fixed `Surface` and varying homogeneous equations of common degree d over Qbar,
if finitely many simultaneous zeros (on the AV), their number is `O((d+1)^g)`.
Furthermore, fix a `Projection`. For g equations with integral coefficients of
house ≤ exp(H), H ≥ d > 0, if the zeros avoid the projection's first hyperplane,
their **sum** of heights is `O(d^g H/d)`.
Both bounds count distinct zeros without multiplicity. The height in
`batch_bounds` is the canonical height, and the constant can be chosen
independently of the field of definition of the equations.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed

open Common P2
open MvPolynomial

-- `hd` convenient in this API; in fact not needed.
lemma macaulay {I : Type} [Fintype I] [Nonempty I] {S : ℕ → Poly I → Prop} {d D : ℕ} :
    (hd : 0 < d) → (hD : Fintype.card I * d ≤ D) →
    (hom : ∀ n f, S n f → f.IsHomogeneous n ∧ n ≤ d) →
    (hne : ∀ z, z ≠ 0 → ∃ n f, S n f ∧ f.eval z ≠ 0) →
    homogeneousSubmodule I Qbar D ≤ Submodule.span Qbar { g | ∃ n f, S n f ∧
      ∃ m : I →₀ ℕ, m.sum (fun _ l => l) + n = D ∧ g = monomial m 1 * f } :=
  fun _ hD hom hne => Seed.Height.macaulay hD hom hne

lemma cut_size (X : Surface) : ∃ C : ℕ, ∀ (d : ℕ) Z,
    Cut X d Z → Z.Finite → Z.ncard ≤ C * (d + 1)^X.g := by
  exact Seed.Height.cut_size X

lemma cut_finite {X : Surface} {d : ℕ} {Z : Set X.Pt} (h : Cut X d Z)
    (L : Poly X.I) (hL : L.IsHomogeneous 1)
    (hne : ∀ x ∈ Z, L.eval (X.coords x) ≠ 0) : Z.Finite := by
  exact Seed.Height.cut_finite h L hL hne

lemma batch_bounds (X : Surface) (P : Projection X) :
    ∃ C : ℕ, ∀ d : ℕ, 0 < d → ∀ b : Batch X d, b.Regular P →
      b.roots.Finite ∧ b.roots.ncard ≤ C * d^X.g ∧
      ∀ H : ℝ, (d : ℝ) ≤ H → (∀ i, Small H (b.f i)) →
        (d : ℝ) * ∑ᶠ x : b.roots, X.ht x ≤ (C : ℝ) * (d : ℝ)^X.g * H := by
  exact Seed.Height.batch_bounds X P

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed
