module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Stage


set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim

open Choir Matrix Set Filter
open scoped Topology

variable {n : ℕ}

abbrev Uni (n : ℕ) := ↥(Matrix.unitaryGroup (Fin n) ℂ)

def withDiag (U V : Uni n) (s : Fin n → ℝ) : Sq n :=
  (U : Sq n) * diagonal (fun i => (s i : ℂ)) * (V : Sq n)ᴴ

structure SVD (A : Sq n) where
  U : Uni n
  V : Uni n
  s : Fin n → ℝ
  nonneg (i) : 0 ≤ s i
  sorted : Antitone s
  eqn : withDiag U V s = A

/-- Drop first k, retain rest. -/
def retain (s : Fin n → ℝ) (k : ℕ) (i : Fin n) : ℝ :=
  if k ≤ i.val then s i else 0

def Pass (C : ℝ) (t : Fin n → ℝ) : Prop :=
  (∑ i, (t i)^4) / n ≤ (4*C)^4 * ((∑ i, (t i)^2) / n)^2

/-- Given A, output B via trimming with parameter C. Drop as
few large singular values as possible while keeping the fourth
moment under control. Arbitrary tie-breaking. -/
def _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim (C : ℝ) (A B : Sq n) : Prop :=
  ∃ D : SVD A, ∃ k : ℕ,
    IsLeast {j | Pass C (retain D.s j)} k ∧
    B = withDiag D.U D.V (retain D.s k)

/-- The norm of the output; independent of tie-breaking. -/
def reading (C : ℝ) (A : Sq n) : ℝ :=
  sSup {r | ∃ B, Sonar.Trim C A B ∧ r = hs B}

/-- Trimming is well-defined (up to tie-breaking); Borel properties. -/
structure Trimming : Prop where
  exists_measurable {n : ℕ} {C : ℝ} (hC : 1 ≤ C) :
    ∃ f : Sq n → Sq n, @Measurable _ _ (borel _) (borel _) f ∧
      ∀ A, Sonar.Trim C A (f A)
  reading_eq {n : ℕ} {C : ℝ} (hC : 1 ≤ C) {A B : Sq n} :
    Sonar.Trim C A B → reading C A = hs B
  measurable_reading {n : ℕ} {C : ℝ} (hC : 1 ≤ C) :
    @Measurable _ _ (borel (Sq n)) (borel ℝ) (reading C)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim
