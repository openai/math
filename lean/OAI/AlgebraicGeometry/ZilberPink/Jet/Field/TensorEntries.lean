module

public import OAI.AlgebraicGeometry.ZilberPink.Jet.Field.PairedMotion
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Main

/-!
# Tensor entry decomposition
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jet

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Grid
open Nonstandard Period Matrix
open scoped Matrix.Norms.Elementwise
namespace FieldMotion
open Availability IntermediateField

section
variable {n : Type} [DecidableEq n] [Fintype n]

def TensorEntry (g h : GL n ℂ) (d : ℕ) (x y : ℂ) : Prop :=
  x = 1 ∧ y = 1 ∨
    ∃ e, stock e ≤ d ∧ ∃ i j,
      (e.eval g).val i j = x ∧ (e.eval h).val i j = y

lemma descend (g h : GL n ℂ) (d : ℕ) {x y : ℂ} (s : TensorEntry g h (d+1) x y) :
    x = 0 ∧ y = 0 ∨
    (∃ i j, g.val i j = x ∧ h.val i j = y) ∨
    TensorEntry g⁻¹ h⁻¹ d x y ∨
    ∃ a b c t, TensorEntry g h d a c ∧ TensorEntry g h d b t ∧ x = a*b ∧ y = c*t := by
  rcases s with h|⟨e,s,i,j,rfl,rfl⟩
  · exact .inr (.inr (.inl (.inl h)))
  cases e with
  | x => right; left; exact ⟨i,j,rfl,rfl⟩
  | one => right; right; left; left; cases i; cases j; exact ⟨rfl,rfl⟩
  | dual e =>
    rw [stock] at s
    right; right; left; right
    refine ⟨e, by omega,j,i,?_,?_⟩ <;> rw [_root_.map_inv] <;> rfl
  | tens e f =>
    rw [stock] at s
    right; right; right
    exact ⟨_,_,_,_, .inr ⟨e, by omega,i.1,j.1,rfl,rfl⟩,
      .inr ⟨f, by omega,i.2,j.2,rfl,rfl⟩,rfl,rfl⟩
  | plus e f =>
    rw [stock] at s
    rcases i with i|i <;> rcases j with j|j
    · right; right; right
      refine ⟨_,_,_,_, .inr ⟨e, by omega,i,j,rfl,rfl⟩,.inl ⟨rfl,rfl⟩,?_⟩
      rw [mul_one,mul_one]; exact ⟨rfl,rfl⟩
    · exact .inl ⟨rfl,rfl⟩
    · exact .inl ⟨rfl,rfl⟩
    · right; right; right
      refine ⟨_,_,_,_, .inr ⟨f, by omega,i,j,rfl,rfl⟩,.inl ⟨rfl,rfl⟩,?_⟩
      rw [mul_one,mul_one]; exact ⟨rfl,rfl⟩
end

abbrev mote [M : World] {n : Ix} (g h : iGL ℂ n.E) (d : ★ ℕ) (x y : ★ ℂ) :=
  ☆(TensorEntry g h d x y)

lemma mote_duo : ∀ᵂ M, ∀ {p : (★ ℝ) → Prop} [Alcove p]
    {n : Ix} [Finite n.E] (d : ℕ) {g h : iGL ℂ n.E},
    MatrixPair p (asGL ℂ n.E g) (asGL ℂ n.E h) →
    ∀ x y, mote g h d x y → Duo p x y := by
  eventually M =>
  intro p _ n _ d
  induction d with
  | zero =>
    intro g h _ x y s
    obtain ⟨rfl,rfl⟩ : x = 1 ∧ y = 1 := by
      transfer [s]
      rcases s with h|⟨e,s,-⟩
      · exact h
      · cases e <;> simp [stock] at s
    exact .refl .one
  | succ d ih =>
    intro g h a x y s
    rw [Nat.cast_succ] at s
    have step : x = 0 ∧ y = 0 ∨
        (∃ i j : n.E,
          (asGL ℂ n.E g).val i j = x ∧ (asGL ℂ n.E h).val i j = y) ∨
        mote (n := n) ✧(g⁻¹) ✧(h⁻¹) d x y ∨
        ∃ r b c t, mote g h d r c ∧ mote g h d b t ∧ x = r*b ∧ y = c*t := by
      lin_transfer [s]
      intro s; exact descend _ _ _ s
    rcases step with ⟨rfl,rfl⟩ | ⟨i,j,rfl,rfl⟩ | back | ⟨r,b,c,t,m,n,rfl,rfl⟩
    · exact .refl .zero
    · exact a.entry i j
    · refine ih ?_ x y back
      have eq (k : iGL ℂ n.E) : asGL ℂ n.E ✧(k⁻¹) = (asGL ℂ n.E k)⁻¹ := by
        lin_transfer; rfl
      rw [eq,eq]
      exact a.inv
    · exact (ih a _ _ m).mul (ih a _ _ n)

abbrev dial [M : World] [Arith M] {X : InternalSystem} [Finite X.rank.E]
    (g : PRoot X) :=
  asGL ℂ X.rank.E ✧g

lemma mote_val : ∀ᵂ M, ∀ {p : (★ ℝ) → Prop} [Alcove p]
    {X : InternalSystem} [Finite X.rank.E] {g h : PRoot X},
    MatrixPair p (dial g) (dial h) →
    ∀ {e} [Finite (IxOf X e)], FinStock e →
      MaxEntry (Availability.Mist p) ((center g e).val - (center h e).val) := by
  eventually M =>
  intro p _ X _ g h a e _ se i j
  obtain ⟨d,hd⟩ := se
  refine (‡mote_duo d a _ _ ?_).err
  unfold center
  lin_transfer [hd]
  intro hd
  exact .inr ⟨e,hd.symm.le,_,_,rfl,rfl⟩

end FieldMotion
end OAI.AlgebraicGeometry.ZilberPink.Jet
