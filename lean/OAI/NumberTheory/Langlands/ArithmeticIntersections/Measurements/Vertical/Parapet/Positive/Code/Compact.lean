module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Positive.Semantics
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.WorldCost
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Diagonal

/-!
# Compactness: free realizability from finite fragments
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Parapet.Positive

open Oscillator Filter
open scoped NNRat
open MvPolynomial (aeval)
variable {p : ℕ} [Fact p.Prime] {N L : Type} [Finite L] {I J : Type}
variable {Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L} [∀ n, Finite (Ls n)]

variable {D : Stage p N κ} {w v : World D} {X Y : I → Raw p Ls}
variable {B : Kind N} {A : Atom N I} {F : Code N I}

namespace Code

/-- Componentwise criterion to realize a finite fragment at a given price. -/
def Fragment (F : Code N I) (w : World D) (X : I → Raw p Ls) (s : Finset F.H) (ε : ℝ) (n : Ω) :=
  ∃ K Z, Spend (D.c n) (D.bg n) (w.k n) K ε ∧
  ∀ h ∈ s, (F.check h).Test (D.c n) (D.bg n) K (Sum.elim (fun i => X i n) Z)

omit [∀ n, Finite (Ls n)] in
private lemma elim (Y : F.J → Raw p Ls) (n) :
    (fun i => Sum.elim X Y i n) =
      Sum.elim (fun i => X i n) (fun j => Y j n) := by
  funext i; cases i <;> rfl

/-- A positive diagram is realizable (in a free extension) iff
each finite fragment is realizable at arbitrarily small positive price,
componentwise. -/
theorem compact :
    F.Poss w X ↔ ∀ s ε, 0 < ε → ∀ᶠ n in D.U, F.Fragment w X s ε n := by
  constructor
  · rintro ⟨v,k,Y,z⟩ s ε hε
    simp only [Atom.holds_iff, elim] at z
    filter_upwards [k ε hε, (eventually_all_finset s).mpr (fun h _ => z h)]
      with _ k z using ⟨_,_,k,z⟩
  · intro h
    obtain ⟨s,hs⟩ := exists_seq_tendsto (atTop (α := Finset F.H))
    obtain ⟨ε,-,hpos,he⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
    let := slow_neBot D.tail
    obtain ⟨g,hg,z⟩ := (tendsto_slow.and (eventually_slow
      (.of_forall fun i => h (s i) _ (hpos i)))).exists
    unfold Fragment at z
    obtain ⟨S,hS,z⟩ := eventually_iff_exists_mem.mp z
    let ne (n) : Nonempty (Kit (D.c n).s p N (Ls n)) := ⟨w.k n⟩
    choose! K Y k r using z

    refine ⟨⟨K, mem_of_superset hS (fun n hn => (k n hn).target)⟩, ?_, (fun j n => Y n j), ?_⟩
    · intro b hb
      filter_upwards [hS,(he.comp hg).eventually (gt_mem_nhds hb)] with n hn l
      exact (k n hn).mono l.le
    · intro j
      rw [Atom.holds_iff]
      filter_upwards [hS,(hs.comp hg).eventually (eventually_ge_atTop {j})] with n hn l
      rw [elim]
      exact r n hn j (Finset.singleton_subset_iff.mp l)

end Code

end Parapet.Positive

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
