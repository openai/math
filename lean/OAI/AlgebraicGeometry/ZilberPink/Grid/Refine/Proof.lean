module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Refine.Blocks
public import OAI.AlgebraicGeometry.ZilberPink.Grid.Refine.Segments

/-!
Square induction inspired by PeriodBounds.HodgeGrids.Proof.RecursionProof.

This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.GridRefinement
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard PadCalculus ValuedLattice
variable [Nonempty Arena]

namespace Base.Block

variable [M : World] [Arith M] [BandRules M] {e : ★ Engine} {b : Base e} {p q : ℤ}

theorem edges (t : b.Block p q) :
    let d := pathWidth p q
    let A := b.N p q
    let B := b.N (p+1) q
    let C := b.N p (q+1)
    let D := b.N (p+1) (q+1)
    Segment d A B ∧ Segment d A C ∧ Segment d B D ∧ Segment d C D := by
  intro d A B C D
  have x : A ≤ B := t.inf.ge.trans inf_le_left
  have y : A ≤ C := t.inf.ge.trans inf_le_right
  have u : B ≤ D := le_sup_left.trans t.sup.le
  have v : C ≤ D := le_sup_right.trans t.sup.le
  have l := t.low.between t.high x u
  have r := t.low.between t.high y v
  refine ⟨⟨x,?_,t.low,l⟩,⟨y,?_,t.low,r⟩,⟨u,?_,l,t.high⟩,⟨v,?_,r,t.high⟩⟩
  all_goals
    dsimp only [A,B,C,D]
    simp only [t.bottom,t.right,t.left,t.top]
    push_cast
    ring

theorem up (tr : b.Forks) (s : b.Stitch) (hp : 0 < p+q)
    (l : b.Block p (q-1)) (r : b.Block (p-1) q) : b.Block p q := by
  have f := l.edges.2.2.2
  have g := r.edges.2.2.1
  rw [sub_add_cancel] at f g
  rw [show pathWidth (p-1) q = pathWidth p (q-1) by unfold pathWidth; omega] at g
  obtain ⟨i,t,h⟩ := ((tr _ _ _ _ _ f g).1 rfl).leaving f g
  have u := s.high p q hp.le
  rw [u] at t h
  have w : (pathWidth p q : ★ ℝ) = pathWidth p (q-1) + 8 := by
    exact_mod_cast (show pathWidth p q = pathWidth p (q-1)+8 by unfold pathWidth; omega)
  have ht := l.left
  rw [sub_add_cancel, show p+(q-1)+1 = p+q by omega] at ht
  refine ⟨i,u,ht,?_,?_,?_, f.lo.mono (by rw [w]; simp), w.symm ▸ h⟩
  · rw [f.len,ht]; push_cast; ring
  · rw [g.len,ht]; push_cast; ring
  · rw [t,g.len,ht]; push_cast; ring

theorem down (tr : b.Forks) (s : b.Stitch) (hp : p+q < 0)
    (l : b.Block p (q+1)) (r : b.Block (p+1) q) : b.Block p q := by
  have f := l.edges.1
  have g := r.edges.2.1
  rw [show pathWidth (p+1) q = pathWidth p (q+1) by unfold pathWidth; omega] at g
  obtain ⟨u,t,h⟩ := ((tr _ _ _ _ _ f g).2 rfl).arriving f g
  have i := s.low p q hp.le
  rw [i] at t h
  have w : (pathWidth p q : ★ ℝ) = pathWidth p (q+1) + 8 := by
    exact_mod_cast (show pathWidth p q = pathWidth p (q+1)+8 by unfold pathWidth; omega)
  refine ⟨i,u,?_,?_,?_,?_, w.symm ▸ h,f.hi.mono (by rw [w]; simp)⟩
  · rw [t,l.bottom]; push_cast; ring
  · rw [r.bottom]; congr 1; omega
  · rw [l.bottom]; congr 1; omega
  · rw [f.len,l.bottom]; push_cast; ring

end Base.Block

theorem build : ∀ᵂ M, ∀ [BandRules M] {e} (b : Base e), b.Forks → ∀ p q, b.Block p q := by
  eventually M =>
  intro _ e b tr p q
  have s := ‡stitch b
  induction d : (p+q).natAbs using Nat.strong_induction_on generalizing p q with
  | h d ih =>
    rcases lt_trichotomy (p+q) 0 with l|eq|g
    · exact Base.Block.down tr s l (ih _ (by omega) _ _ rfl) (ih _ (by omega) _ _ rfl)
    · exact ‡core b eq
    · exact Base.Block.up tr s g (ih _ (by omega) _ _ rfl) (ih _ (by omega) _ _ rfl)

end OAI.AlgebraicGeometry.ZilberPink.Grid.GridRefinement
