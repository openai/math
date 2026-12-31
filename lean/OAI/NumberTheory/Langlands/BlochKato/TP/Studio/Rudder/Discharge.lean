module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
import Mathlib.Tactic.Abel

/-!
# Guard logic for notch splicing

Guards are transitive, and a guard sum C+D can dispense with D when
D is epic on the slot in question.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

namespace Rudder

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {F : Fabric R D} {K : Set D}
  {a b c d p : D}

omit [IsOrderedAddMonoid D] in
lemma via (h : F.Guard K b) (ha : a ∈ K) (g : F.Guard {a,b} c) :
    F.Guard K c := by
  refine ⟨g.nonneg, fun x => (g.le x).trans ?_⟩
  apply F.den_le
  rintro _ (rfl|rfl) hn
  · exact F.le_den ha hn _
  · exact (h.le _).trans (le_of_eq (congrArg (F.den K) (sub_add_cancel _ _)))

lemma via_add (hd : 0 ≤ d) (h : F.Guard K (b+d)) (ha : a ∈ K) (g : F.Guard {a,b} c) :
    F.Guard K (c+d) := by
  refine ⟨add_nonneg g.nonneg hd, fun x => (g.le x).trans ?_⟩
  apply F.den_le
  rintro _ (rfl|rfl) hn
  · exact (F.le_den ha hn _).trans
      (F.den_mono K (by rw [← add_assoc]; exact le_add_of_nonneg_right hd))
  · refine (h.le _).trans (le_of_eq (congrArg (F.den K) ?_))
    abel

omit [IsOrderedAddMonoid D] in
lemma cut {L : Set D} (h : F.Guard K b) (g : K ⊆ L) : F.Guard L b :=
  ⟨h.nonneg, fun x => (h.le x).trans (F.den_subset g _)⟩

lemma epic (hc : 0 ≤ c) (hd : 0 ≤ d) (h : F.Guard K (c+d)) (g : F.Guard (insert d K) 0) :
    F.Guard K c := by
  refine ⟨hc, fun x => ?_⟩
  have e := g.le x
  rw [add_zero, F.den_insert hd] at e
  refine e.trans (sup_le ?_ (F.den_mono K (le_add_of_nonneg_right hc)))
  simpa only [show x-d+(c+d) = x+c by abel] using h.le (x-d)

lemma splice {B : D} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (eg : F.Guard {B,a} b) (cd : F.Guard {a,b} (c+d)) (off : F.Guard {B,d} p)
    (crt : F.CRT a p) : F.Guard {B,a} c :=
  epic hc hd (via eg (by simp) cd)
    (via (cut off (by rintro _ (rfl|rfl) <;> simp)) (by simp) crt.guard)

end Rudder

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
