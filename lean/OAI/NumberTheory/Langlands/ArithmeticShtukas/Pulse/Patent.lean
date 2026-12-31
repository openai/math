module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Celluloid
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Film
public import OAI.NumberTheory.Langlands.Fr.Twin

/-!
# Patent: local block enlargement of a film
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open LatticeModifications Fr

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {E : GField}

def blockGL {R : Type} [Semiring R] (x : GL ι R) (y : GL κ R) : GL (ι ⊕ κ) R where
  val := Matrix.fromBlocks x.val 0 0 y.val
  inv := Matrix.fromBlocks x⁻¹.val 0 0 y⁻¹.val
  val_inv := by simp [Matrix.fromBlocks_multiply]
  inv_val := by simp [Matrix.fromBlocks_multiply]

namespace Celluloid

variable (F : Celluloid ι E)

structure Eye (P : PlaceTower) where
  p : Nat.Primes
  v : AbovePrime E p
  l : P.Lens E v
  good : F.Good v

variable {P : PlaceTower} {F}
namespace Eye

def Centered (e : F.Eye P) (Λ : Period κ) : Prop :=
  Period.lat (Λ.fin e.p.val) = Period.lat 1

def Admits (e : F.Eye P) (z : FilmStrip (ι ⊕ κ) E) : Prop :=
  Inside (F.Λ.fin e.p.val) (F.path e.l) ∧ z.Good e.v ∧
    ∃ y : ℝ → Fr e.p.val κ, Inside 1 y ∧ ∀ u d,
      let b := blockGL (F.path e.l u) (y u)
      SubAt d (z.path e.l u) b ∧ SubAt d b (z.path e.l u)

end Eye
end Celluloid

class Patent : Prop where
  develop {ι : Type} [Fintype ι] [DecidableEq ι] {E : GField} {P : PlaceTower}
      {F : Celluloid ι E} (hf : F.Valid) (e e' : F.Eye P) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ),
      ∀ Λ : Period (ι ⊕ κ), e.Centered Λ → e'.Centered Λ →
        ∃ z, z.Λ = Λ ∧ z.Valid ∧ e.Admits z ∧ e'.Admits z

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
