module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Refine.Iteration

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.GridRefinement
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard PadCalculus ValuedLattice
variable [Nonempty Arena]

namespace Base
variable [M : World] [Arith M] [BandRules M] {e : ★ Engine}

structure Stitch (b : Base e) : Prop where
  low (p q : ℤ) (h : p + q ≤ 0) : b.N (p+1) q ⊓ b.N p (q+1) = b.N p q
  high (p q : ℤ) (h : 0 ≤ p + q) : b.N (p+1) q ⊔ b.N p (q+1) = b.N (p+1) (q+1)

end Base

open Tuning

theorem stitch : ∀ᵂ M, ∀ [BandRules M] {e} (b : Base e), b.Stitch := by
  eventually M =>
  intro _ e b
  have c := b.cert
  constructor
  · intro p q h
    have f := (b.rep p (q+1)).low (b.rep (p+1) q)
    have g : (b.S p (q+1)).low (b.S (p+1) q) = b.S p q := by
      have i : (p:★ ℤ) + q ≤ 0 := by exact_mod_cast h
      unfold Base.S
      push_cast
      transfer [i,c]
      obtain ⟨_,_,rfl⟩ := c
      exact (tile_low _ (by omega)).symm
    rw [g] at f
    rw [inf_comm,f.uniq (b.rep ..)]
  · intro p q h
    have f := (b.rep p (q+1)).high (b.rep (p+1) q)
    have g : (b.S p (q+1)).high (b.S (p+1) q) = b.S (p+1) (q+1) := by
      have i : 0 ≤ (p:★ ℤ) + q := by exact_mod_cast h
      suffices ∀ (u v : ★ ℤ), 0 ≤ u+v →
          (cell b.W u (v+1)).high (cell b.W (u+1) v) = cell b.W (u+1) (v+1) by
        simpa [Base.S] using this _ _ i
      transfer [c]
      obtain ⟨x,_,rfl⟩ := c
      intro u v w
      dsimp only [wave]
      rw [tile_high x (show u+1+(v+1)>1 by omega),add_sub_cancel_right,add_sub_cancel_right]
    rw [g] at f
    rw [sup_comm,f.uniq (b.rep ..)]

omit [Nonempty Arena] in
theorem along {X : Type*} (f : ℤ → X) (h : ∀ i, f i = f (i+1)) (a b : ℤ) : f a = f b := by
  have t : Function.Periodic f 1 := fun i => (h i).symm
  simpa using t.zsmul (a-b) b

end OAI.AlgebraicGeometry.ZilberPink.Grid.GridRefinement
