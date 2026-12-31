module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Focus
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Ink
import OAI.NumberTheory.Langlands.AG.Finite

/-!
# Compatible cocycles supported on closed subscheme
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory NumberTheory.Langlands.AG Space Sh
set_option autoImplicit false

variable {X Z P W Y : Spc}

structure Palette (ℓ : ℕ) [Fact ℓ.Prime] (i : Z ⟶ X) where
  closed : ClosedImm i
  inv : InvertibleOn X ℓ
  z (n : ℕ) : (Mu X (ℓ^(n+1))).R.cycles 2
  step (n : ℕ) :
    (Mu.down X (pow_dvd_pow ℓ (Nat.le_succ _))).R.cycles 2 (z (n+1)) = z n
  off : ∃ (U : Spc) (j : U ⟶ X), OpenImm j ∧
    (∀ x, x ∈ Set.range (ptMap i) ∨ x ∈ Set.range (ptMap j)) ∧
    ∀ n, ((Mu X (ℓ^(n+1))).pullR j).f 2 (z n) = 0

variable {ℓ : ℕ} [Fact ℓ.Prime] {i : Z ⟶ X}

namespace Palette

open NumberTheory.Langlands

variable (a : Palette ℓ i)

def tint (f : P ⟶ X) (n : ℕ) : (Mu P (ℓ^(n+1))).R.cycles 2 :=
  ((Mu X (ℓ^(n+1))).pullR f).cycles 2 (a.z n)

lemma stable (f : P ⟶ X) (g : Y ⟶ P) {h} (e : g ≫ f = h) (n) :
    ((Mu P _).pullR g).cycles 2 (a.tint f n) = a.tint h n := by
  subst h
  exact Subtype.ext ((Mu X (ℓ^(n+1))).pullR_pullR f g 2 (a.z n))

lemma down (f : P ⟶ X) (n) :
    (Mu.down P (pow_dvd_pow ℓ (Nat.le_succ _))).R.cycles 2 (a.tint f (n+1)) =
      a.tint f n := by
  unfold tint
  rw [← a.step n]
  exact Subtype.ext (((Mu.down X (pow_dvd_pow ℓ (Nat.le_succ (n+1)))).pullR f 2 (a.z (n+1))).symm)

variable [IntegralBC] [IsScheme P]
variable {f : P ⟶ X} {g : W ⟶ Z} {k : W ⟶ P}

def ink (sq : IsPullback g k i f) (n : ℕ) : Ink k (ℓ^(n+1)) where
  inv := (a.inv.pull f).pow _
  z := a.tint f n
  stencil := by
    obtain ⟨_,j,hj,c,z⟩ := a.off
    have t := pb.isPullback j f
    refine stencil_closed (a.closed.base sq) (hj.base t) (fun x => ?_) _ ?_
    · rw [sq.flip.range_ptMap,t.flip.range_ptMap]
      exact c _
    · suffices h : ((Mu _ (ℓ^(n+1))).pullR (pb.fst j f)).f 2 (a.tint j n) = 0 by
        exact (congrArg Subtype.val ((a.stable f _ t.w.symm n).trans
          (a.stable j (pb.fst j f) rfl n).symm)).trans h
      have : (a.tint j n).val = 0 := z n
      rw [this,map_zero]

end Palette

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
