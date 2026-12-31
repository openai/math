module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Machine.Fuel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Bench.Gear

/-!
# Moving a site

Fuel for the extra search axes at a fixed payload scale.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Bench
open Search First

variable {g n : ℕ} {S : Type}

/-- Score for the reserve: a single site marked at nearly full aperture. -/
def mask {L : Type} [CompleteLattice L] (b : Bench g n S L) (p : Cfg g n)
    (X : ℝ) (i : Fin g) (s : Fin g → S) : Score L :=
  b.P.simplex (inner p X) s (Pi.single i (1 - p.v i.succ)⁻¹)

variable {o : OrdFrame} {T : PlaceTower} {M : Machine o T} {Y : o.plan.rows}
  (b : Bench g n S (Sb (M.gen Y))) (p : Cfg g n) (w r : ℝ) (V : Ax g → ℝ)

structure Hop (X : ℝ) (i : Fin g) (s : Fin g → S) (l : Finset (Fin g → S)) (c : ℝ) (a : S) : Prop where
  fresh : s i ≠ a
  cheap (t) : t ∈ l → ∀ k,
    M.Priced (b.spike p w X (Function.update t i a) k) (c * (1 + tolerance n))
  marker (t) : t ∈ l → ∀ k,
    M.Trades (b.spike p w X t k) (b.spike p w X (Function.update t i a) k)
      (c * p.v i.succ * (1 - r))
  pivot : M.Trades (b.onward p V X s) (b.onward p V X (Function.update s i a))
      (c * (V i.succ - r))
  reserve : M.Trades (b.mask p X i s) (b.mask p X i (Function.update s i a))
      (c * (1 - tolerance n))

def JetFuel : Prop :=
  ∀ X i s l, ∀ C, ∃ c > C, ∃ a, b.Hop p w r V X i s l c a

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Bench
