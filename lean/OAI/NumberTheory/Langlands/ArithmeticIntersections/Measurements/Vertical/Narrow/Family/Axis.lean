module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Family
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.WorldCost

/-!
# Helpers: sectionwise uniformity and diagonal
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Narrow

open Oscillator Literal OC Filter
open scoped NNRat

variable {p : ℕ} [Fact p.Prime] {N M L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}
variable [Finite L] [∀ n, Finite (Ls n)]

namespace Family

lemma uniform {A : Family p N κ} {P : ∀ n, A.group n → Prop}
    (h : ∀ r : A.Route, ∀ᶠ n in A.U, P n (r n)) :
    ∀ᶠ n in A.U, ∀ i, P n i := by
  classical
  choose r k using show ∀ n, ∃ i, P n i → ∀ i, P n i by
    intro n
    by_cases f : ∃ i, ¬ P n i
    · exact ⟨_, fun h => (f.choose_spec h).elim⟩
    · exact ⟨Classical.choice (inferInstance : Nonempty A.Route) n,
        fun _ i => not_not.mp fun h => f ⟨i, h⟩⟩
  exact (h r).mono k

abbrev diagonal (A : Family p N κ) := slow A.U.toFilter

instance (A : Family p N κ) : A.diagonal.NeBot := slow_neBot A.tail

variable {A : Family p N κ} {u v w : A.World}

namespace World

lemma sub (h : u ≤ v) : ∀ᶠ n in A.U, (u.k n).Sub (v.k n) := h

lemma via_le (h : u ≤ v) (r) : u.via r ≤ v.via r := h

open Classical in
private def make (k : ∀ n, Kit (A.s n) p N (Ls n))
    (fallback : A.World) : A.World :=
  if h : ∀ᶠ n in A.U, (k n).Good ∧ A.pins n ⊆ (k n).osc.dom
  then ⟨k, h.mono (fun _ h => h.1), h.mono fun _ h => h.2⟩
  else fallback

private lemma make_k {k : ∀ n, Kit (A.s n) p N (Ls n)} (w)
    (h : ∀ᶠ n in A.U, (k n).Good ∧ A.pins n ⊆ (k n).osc.dom) :
    (make k w).k = k := by
  unfold make; rw [dite_eq_left h]

/-- Diagonal world. -/
@[no_expose] def diag (g : Ω → ℕ) (w : ℕ → A.World) : A.World :=
  make (splice g (fun i => (w i).k)) (w 0)

lemma diag_k (w : ℕ → A.World) :
    ∀ᶠ g in A.diagonal, (diag g w).k = splice g (fun i => (w i).k) :=
  (eventually_slow (.of_forall fun i => (w i).good.and (w i).safe)).mono
    fun _ h => make_k _ h

@[simp] lemma diag_const (g) (w : A.World) : diag g (fun _ => w) = w :=
  World.ext (make_k _ (w.good.and w.safe))

end World

end Family

end Narrow

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
