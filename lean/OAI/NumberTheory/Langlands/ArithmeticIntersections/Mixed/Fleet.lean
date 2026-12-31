module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Pool
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Assemble
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.FlowTrial
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Scope
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking.Canopy

/-!
# Averaging grid with trials
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Filter

def goalFee (n : ℕ) : ℝ := 1 / (n+1 : ℝ)

theorem goalFee_pos (n : ℕ) : 0 < goalFee n := by unfold goalFee; positivity

variable [LMS.RevalueAPI.{0}] {I : Type}

structure Fleet (B : Base) (J : I → Type) where
  splice : Splice (fun _ : I => B.R) J
  ink : I → Marking B
  aux : I → Marking B
  fields : I → Set GField
  goal : I → ℕ

variable {B : Base} {J : I → Type}

structure Fleet.Valid (f : Fleet B J) (U : UFrame I) (P : Pool B) (T : PlaceTower) :
    Prop extends f.splice.Valid U (fun _ => B.pal) f.fields 1 where
  live (i) {w} : 0 < w → ∃ v, 0 < v ∧ ∀ j,
    (f.splice.grid w i j).Works B.pal (f.fields i) 1 v
  bot i : ⊥ ∈ f.fields i
  cofinal F : ∀ᶠ i in U.f, F ∈ f.fields i
  canopy i : (f.ink i).Canopy
  le i : f.aux i ≤ f.ink i
  mem i : f.aux i ∈ P
  tends : Tendsto f.goal U.f atTop
  supply {p : Nat.Primes} {F : GField} {ι : F →+* Cp p} {r : Request F} {w} :
    r.Fits p w → r.Local ι → ∀ᶠ i in U.f, ∀ j,
      Offers (f.ink i) T ι r ((f.splice.grid w i j).target p r)
        (.horizon (f.goal i)) (goalFee (f.goal i))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
