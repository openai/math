module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.DetResult
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Placement
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.OrbitModel
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Intertwines

/-! Producing states in turn configurations. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic

open LatticeModifications Step
open scoped Matrix

universe u

section

variable {n : ℕ} {E R : Type} [CommRing R] [Algebra ℂ R]
variable {d : Lists n E} {θ : Equiv.Perm E} {roots : E → Fin n → ℂˣ}
variable {S : Cycles.{u} n E θ} {Φ : S.space []} {x : D n E R}
variable (s : States S Φ x)

private lemma T_transfer {A B} (h : A = B) (w : Vec A R) :
    S.transfer h (s.T A w) = s.T B (ident (R := R) h * w) := by
  cases h
  rw [ident_rfl, Matrix.one_mul]
  rfl

variable [NeZero n] (A : List (Letter E)) (a b : Letter E) (B : List (Letter E))

private lemma T_rotate (w) :
    S.turnSpaces.rotate A a (s.T (steps n (A ++ [a])) w) =
      s.T _ (placeTurn θ x A a * w) := by
  have h : steps n (A ++ [a]) = steps n A ++ [a.toStep n] := steps_app n A [a]
  change S.rotate (steps n A) [a.toStep n] (S.transfer h _) = _
  rw [T_transfer s h, s.T_rotate, ← Matrix.mul_assoc, placeTurn]
  rfl

private lemma T_swap (w) :
    S.turnSpaces.swap A a b B (s.T (steps n (A ++ a :: b :: B)) w) =
      s.T _ (placeCross (R := R) n A a b B * w) := by
  let f := crossing' (R := ℂ) (steps n A) (a.toStep n) (b.toStep n) (steps n B)
  have hf : Intertwines f :=
    intertwines_one.tensor (intertwines_swap.tensor intertwines_one)
  have ef : extend R f = crossing' _ _ _ _ := by
    unfold extend f crossing'
    rw [map_tensor, map_tensor, map_swap, Matrix.map_one _ (map_zero _) (map_one _),
      Matrix.map_one _ (map_zero _) (map_one _)]
  change S.transfer (cross_app n A b a B).symm
    (S.act f (S.transfer (cross_app n A a b B) _)) = _
  rw [T_transfer s (cross_app _ _ a b _), s.T_mul hf, T_transfer s, ef, placeCross,
    Matrix.mul_assoc, Matrix.mul_assoc]

include s in
private lemma assemble (o : DetOrbit d roots)
    (F : o.V →ₗ[ℂ] Vec (initialWord d) R)
    (hz : F o.z = creator d R)
    (hm : ∀ k v, F (o.move k v) = motion d θ x k * F v)
    (hp : ∀ v, (creator d R)ᵀ * F v = ((mass d : ℂ) * o.row v) • 1) :
    ∃ t : TurnStates d roots S.turnSpaces,
      t.state (d.initial θ) t.orbit.z = S.act (creator d ℂ) Φ ∧
      ∀ v, S.act (creator d ℂ)ᵀ (t.state (d.initial θ) v) =
        ((mass d : ℂ) * t.orbit.row v) • Φ := by
  let state {A} (t : TurnConfig d θ A) : o.V →ₗ[ℂ] S.space (steps n A) := {
    toFun v := s.T _ (placement x t * F v)
    map_add' _ _ := by rw [map_add, Matrix.mul_add, map_add]
    map_smul' _ _ := by rw [map_smul, Matrix.mul_smul, map_smul]; rfl
  }
  let t : TurnStates d roots S.turnSpaces := {
    orbit := o
    state := state
    state_rotate := by
      intro a u p q l i h₁ h₂ h₃ v
      change S.turnSpaces.rotate _ _ (s.T _ (placement x p * F v)) =
        s.T _ (placement x q * F v)
      rw [T_rotate, ← Matrix.mul_assoc, placement_turn x p q l i h₁ h₂ h₃]
    state_swap := by
      intro a u w b p q l i j r hl h₁ h₂ h₃ v
      change S.turnSpaces.swap _ _ _ _ (s.T _ (placement x p * F v)) =
        s.T _ (placement x q * F v)
      rw [T_swap, ← Matrix.mul_assoc, placement_cross x p q l i j r hl h₁ h₂ h₃]
    state_move := by
      intro a p q k h₁ h₂ v
      change s.T _ (placement x p * F (o.move k v)) = s.T _ (placement x q * F v)
      rw [hm, ← Matrix.mul_assoc, placement_move x p q k h₁ h₂]
  }
  have e : extend R (creator d ℂ) = creator d R := map_creator d _
  refine ⟨t, ?_, ?_⟩
  · change s.T _ (placement x _ * F o.z) = _
    rw [placement_initial, hz, Matrix.one_mul, ← e, s.T_extend (intertwines_creator d)]
  · intro v
    change S.act (creator d ℂ)ᵀ (s.T _ (placement x _ * F v)) = ((mass d : ℂ) * o.row v) • Φ
    have et : extend R (creator d ℂ)ᵀ = (creator d R)ᵀ := congrArg Matrix.transpose e
    rw [placement_initial, Matrix.one_mul, s.T_mul (intertwines_creator d).transpose, et,
      hp, map_smul, s.T_one]

end

public theorem determinantStates : DeterminantStates.{u} := by
  intro n _ E _ θ d s roots hs O S Φ t
  obtain ⟨o, F, hz, hm, hp⟩ := orbitModel d O hs
  exact assemble t o F hz hm hp

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
