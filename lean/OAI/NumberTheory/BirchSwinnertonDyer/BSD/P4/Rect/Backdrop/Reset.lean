module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Tab
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Cold
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Reset.ResetImpl

/-!
# Resetting after activation

Reversible here means the scalar dial has a retraction. We can reset after
a fresh sufficiently long activation. The choice works through any
specified sufficiently long sub-band and uses a spare pool as auxiliary
support. These retractions commute with other activations, slab narrowings
and thickness reductions; they also satisfy the price bounds in the
frozen regime.

To construct the retraction, use the comb tensor decomposition to
separate out the activated axis. Restrict its factor to the distinguished
leg and apply the chosen unary retraction there.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop

open _root_.CategoryTheory CategoryTheory Log

variable {C : Context}

noncomputable def reset (D : Backdrop C) (Q : Pool C) (i : ℝ) (I : Slab)
    (a b : Seat) (j : ℕ) : D.tabQ b j ⟶ D.tabQ a j := by
  exact Reset.arrow D Q i I a b j

section
variable {D : Backdrop C} {P Q : Pool C} {i : ℝ} {I : Slab} {a b a' b' : Seat} {j j' : ℕ}

theorem reset_over (d : Drop i I a b) (ok : D.Span P Q i I b) (hj : 0 < j) :
    (D.reset Q i I a b j).over (C.inBlockQ (D.foot b.face ∪ Q.active)) := by
  exact Reset.over d ok hj

theorem dial_reset (d : Drop i I a b) (ok : D.Span P Q i I b) (hj : 0 < j) :
    D.dial a j D b j ≫ D.reset Q i I a b j = 𝟙 _ := by
  exact Reset.retract d ok hj

theorem reset_dial (d : Drop i I a b) (e : Drop i I a' b') (h : a ≤ a') (k : b ≤ b')
    (ok : D.Span P Q i I b') (hj : 0 < j') (le : j' ≤ j) :
    D.reset Q i I a b j ≫ D.dial a j D a' j' =
    D.dial b j D b' j' ≫ D.reset Q i I a' b' j' := by
  exact Reset.natural d e h k ok hj le

end

variable {ι : Type} {u : ι → ℝ} {D : ι → Backdrop C} {a b : ι → Seat}
variable {P Q : ι → Pool C} {x : ι → ℝ} {I : ι → Slab} {j : ℕ}

theorem Frozen.fare_reset (h : Frozen u D) (g : Seat.Frozen C u b)
    (d : ∀ i, Drop (x i) (I i) (a i) (b i)) (finite : (Set.range I).Finite)
    (ok : ∀ i, (D i).Span (P i) (Q i) (x i) (I i) (b i)) (hj : 0 < j) :
    (cold C).Good (.basic u)
      (VP.matrices fun i => (D i).reset (Q i) (x i) (I i) (a i) (b i) j) := by
  exact Reset.fare h g d finite ok hj

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop
