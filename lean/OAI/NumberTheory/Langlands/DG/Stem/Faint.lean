module
public import Mathlib.Basic.Real.Basic

public import OAI.NumberTheory.Langlands.DG.Stem.Phase
public import OAI.NumberTheory.Langlands.TriCat.Stable
public import OAI.NumberTheory.Langlands.TriCat.TriShift

/-!
# Two-level infinitesimal criteria
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG.Stem

open CategoryTheory DGCat Filter


open Limits
open scoped ZeroObject

variable {I T : Type} {C : I → DGCat.{0}} (l : Filter I) [∀ i, Stable (C i)]

abbrev Emission (T : Type) (C : I → DGCat.{0}) :=
  T → ∀ i, (C i).Obj → ℝ

variable (m : Filter T) (w : Emission T C)

structure Dimmer {D : TriCat.{0}} (v : D → ℝ) : Prop where
  zero {X} : IsZero X → v X ≤ 0
  mid {X Y Z} : D.ext X Y Z → v Y ≤ v X + v Z

def Faint (X : (Stem l C).Obj) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ t in m, ∀ᶠ i in l, w t i (X i) ≤ ε

def Dims : Prop :=
  ∀ᶠ t in m, ∀ᶠ i in l, Dimmer (D := (C i).triCat) (w t i)

variable {l m w}

namespace Dims

variable (h : Dims l m w) {X Y Z : (Stem l C).Obj}
include h

lemma zero (x : IsZero X) : Faint l m w X := by
  intro ε e
  filter_upwards [h] with t d
  filter_upwards [d, (zero_iff _).mp x] with i a z using (a.zero z).trans e.le

lemma mid (t : (Stem l C).triCat.ext X Y Z)
    (x : Faint l m w X) (z : Faint l m w Z) : Faint l m w Y := by
  intro ε e
  filter_upwards [h,x _ (half_pos e),z _ (half_pos e)] with _ a b c
  filter_upwards [a,b,c,ext_year t] with _ a b c t
  exact (a.mid t).trans ((add_le_add b c).trans_eq (add_halves _))

lemma susp_stable (k : ∀ᶠ t in m, ∀ᶠ i in l, ∀ {X Y},
    (C i).triCat.susp X Y → w t i X = w t i Y) :
    (Stem l C).triCat.Stable (Faint l m w) := by
  have s {X Y} (e : (Stem l C).triCat.susp X Y) :
      Faint l m w X ↔ Faint l m w Y := by
    constructor <;> intro x ε f <;>
      filter_upwards [k,x _ f] with _ a b <;>
      filter_upwards [a,b,susp_year e] with _ a b g
    · exact (a g).symm.le.trans b
    · exact (a g).le.trans b
  refine ⟨h.zero (isZero_zero _), ?_, h.mid, ?_⟩
  · intro _ _ Z g y z
    have e := (Stem l C).triCat.shift_neg_one Z
    exact h.mid (g.rot' e) ((s e).mpr z) y
  · intro X _ _ g x y
    have e := (Stem l C).triCat.shift_one X
    exact h.mid (g.rot e) y ((s e).mp x)

lemma all_stable :
    (Stem l C).triCat.Stable (fun X => ∀ n, Faint l m w ((Stem l C).triCat.shift X n)) where
  zero n := h.zero (by
    induction n using TriCat.shift_ind
    · rw [TriCat.shift_zero]; exact isZero_zero _
    · exact (TriCat.susp_shift _ _ _).isZero_iff.symm)
  left {_ _ Z} t y z n := h.mid ((t.shift n).rot' ((Stem l C).triCat.susp_shift' Z n))
    (z _) (y _)
  mid t x z n := h.mid (t.shift n) (x _) (z _)
  right {X _ _} t x y n := h.mid ((t.shift n).rot ((Stem l C).triCat.susp_shift X n))
    (y _) (x _)

end Dims
end OAI.NumberTheory.Langlands.DG.Stem
