module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Signal.Visibility

/-!
# Finding a good prefix: interface

P5 vert:reseed, quantified. Also P5 detec:alternatives (lists, using same
phase band throughout). Uses the visibility estimate at each prefix length
directly.

The input list may have different mass-bounded readings (e.g. due to tags).
Chosen prefix length is common, conclusions largely per-item.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Signal

open CategoryTheory

variable {C : TriCat.{0}}

/-- Hypotheses on a reading. -/
structure Quick (P : Price C) (a : Bow C) (δ c : ℝ) (k : ℕ) (f : C → ℝ) : Prop where
  charge : IsCharge f
  unit (X) : |f X| ≤ P.mass X
  drift (X) : |f (a.T.obj X) - f X| ≤ δ * P.mass X
  signal (j : ℕ) : 0 < j → j ≤ k → Estimate P (a^j) f (1/8) c 0

/-- Conclusions per item after restricting to a good prefix. -/
structure Good (P : Price C) (a : Bow C) (φ E p c : ℝ) (j : ℕ) (f : C → ℝ) (X Y : C) : Prop where
  image : ∃ (K Q : C) (i : K ⟶ (a^j).A.obj X) (e : (a^j).A.obj X ⟶ Y)
    (u : Y ⟶ (a^j).T.obj X) (v : (a^j).T.obj X ⟶ Q),
    e ≫ u = (a^j).β.app X ∧ C.tri i e ∧ C.tri u v ∧ P.High p K ∧ P.Low (p+1) Q
  band : P.Icc (φ-E) (φ+E) Y
  lower : f X ≤ c * P.mass Y
  upper : P.mass Y ≤ 2 * P.mass X
  deficit : P.mass Y - f Y ≤ (P.mass X - f X) + 1000 * E * P.mass X

def Reseed : Prop :=
  ∀ ⦃C : TriCat.{0}⦄ ⦃P : Price C⦄ ⦃a : Bow C⦄ ⦃δ c E φ p : ℝ⦄ ⦃k : ℕ⦄,
    0 ≤ δ → 0 < k → k*δ ≤ E/2 → 0 < E → E ≤ 1/1000 →
    16 ≤ c → p + 1/4 ≤ φ → φ ≤ p + 3/4 →
    P.Sends P a.A 0 → Loss P a.T δ →
    (∀ X, ‖P.Z (a.T.obj X) - P.Z X‖ ≤ δ * P.mass X) →
    ∀ {ι : Type} [Fintype ι] {f : ι → C → ℝ} {X : ι → C},
      (∀ i, Quick P a δ c k (f i)) →
      (∀ i, P.Icc (φ-E/2) (φ+E/2) (X i)) →
      ∃ j < k, ∃ Y : ι → C,
        (∀ i, Good P a φ E p c j (f i) (X i) (Y i)) ∧
        ∑ i, (P.r p (a.T.obj (Y i)) - P.rk p (a.β.app (Y i))) ≤
          (2 / k) * ∑ i, P.mass (X i)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Signal
