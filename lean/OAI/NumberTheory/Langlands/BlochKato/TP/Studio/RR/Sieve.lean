module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Pane

/-!
Sieving by a test strategy.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR

variable {P : Type*} [AddCommGroup P]
variable {L M : Type*} [ConditionallyCompleteLattice L] [OrderBot L]

def sieve (W : Box P → L) (i j : ℕ) (te : P → P → Prop) (B : Box P) :=
  ⨅ o : Option {p : P × P // te p.1 p.2}, Option.elim o (W B)
    (fun p => pane W B i j p.val.1 p.val.2)

variable {W : Box P → L} {i j k : ℕ} {B C : Box P} {te te' : P → P → Prop} {x y : P}

theorem le_sieve {z} :
    z ≤ sieve W i j te B ↔ z ≤ W B ∧ ∀ x y, te x y → z ≤ pane W B i j x y := by
  refine ⟨fun h => ⟨h.trans (meet_le _ none), fun x y t =>
    h.trans (meet_le _ (some (⟨(x,y), t⟩ : {p : P × P // te p.1 p.2})))⟩, ?_⟩
  rintro ⟨l,r⟩
  apply le_ciInf
  rintro (_|⟨⟨x,y⟩,t⟩)
  · exact l
  · exact r _ _ t

theorem sieve_le : sieve W i j te B ≤ W B := (le_sieve.mp le_rfl).1

theorem sieve_hit (t : te x y) : sieve W i j te B ≤ pane W B i j x y :=
  (le_sieve.mp le_rfl).2 _ _ t

theorem sieve_inc (inc : ∀ x y, te' x y → te x y) :
    sieve W i j te B ≤ sieve W i j te' B :=
  le_sieve.mpr ⟨sieve_le, fun _ _ t => sieve_hit (inc _ _ t)⟩

theorem sieve_swap (e : ∀ x y, te x y ↔ te' y x) :
    sieve W i j te = sieve W j i te' := by
  funext B
  refine le_antisymm (le_sieve.mpr ⟨sieve_le, fun _ _ t => ?_⟩)
    (le_sieve.mpr ⟨sieve_le, fun _ _ t => ?_⟩)
  · rw [pane_swap]; exact sieve_hit ((e ..).mpr t)
  · rw [pane_swap]; exact sieve_hit ((e ..).mp t)

omit [OrderBot L] in
theorem sieve_add (W : Box P → L) (i j te A B) :
    sieve (fun C => W (A+C)) i j te B = sieve W i j te (A+B) := by
  simp only [sieve, pane, add_cut]

variable [Ranked L]

section
variable [Valley L] [ConditionallyCompleteLattice M] [OrderBot M] [Ranked M] [Valley M]
variable {V : Box P → M}

theorem match_sieve :
    Match W V (sieve W i j te B) (sieve V i j te B) := by
  apply Match.meet
  rintro (_|⟨⟨x,y⟩,t⟩)
  · exact .atom B
  · exact (Match.atom _).sup (.atom _)

theorem Twin.sieved (h : Twin W V) (i j te) :
    Twin (sieve W i j te) (sieve V i j te) :=
  h.more (fun _ => match_sieve)

end

namespace Rect
variable [Fuel P] [Lattice P] [IsOrderedAddMonoid P] {t : Weight} (h : Rect t W)
include h

theorem sieve_mono : Monotone (sieve W i j te) :=
  fun _ _ le => le_sieve.mpr
    ⟨sieve_le.trans (h.mono le), fun _ _ r => (sieve_hit r).trans (h.pane_mono le)⟩

variable [Valley L] [Flowing P]

theorem sieve_trace (ne : i ≠ j) (le : B ≤ C)
    (d : ∀ x y, te x y → Apart (C i-B i) x ∧ Apart (C j-B j) y) :
    W B ⊓ sieve W i j te C = sieve W i j te B := by
  refine le_antisymm (le_sieve.mpr ⟨inf_le_left, fun x y r => ?_⟩)
    (le_inf sieve_le (h.sieve_mono le))
  rw [← h.pane_trace ne le (d x y r).1 (d x y r).2]
  exact inf_le_inf_left _ (sieve_hit r)

theorem showsSieve {z u} (ik : i ≠ k) (jk : j ≠ k)
    (g : Glass ((t.atBox C).w k) z u) (le : B ≤ C) (e : B k = C k)
    (nn : ∀ x y, te x y → 0 ≤ x ∧ 0 ≤ y) :
    Shows (W (cut C k z)) (W (cut C k u))
      (sieve W i j te B) (sieve W i j te (cut B k u)) := by
  apply Shows.meet
  rintro (_|⟨⟨x,y⟩,r⟩)
  · exact h.shows g le e
  · exact h.showsPane ik jk g le e (nn x y r).1 (nn x y r).2

end Rect

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR
