module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Family.World.Across
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Cell.SubdivisionExists

/-!
Lifting projection identities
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

variable {A : Family p N κ} {u v w : A.World}
variable {X Y Z : Raw p Ls} {x : Book N} {S : A.Basket} {t a b : ℝ}

namespace World

open Assembly Model
variable [Sound A]
variable {U : Model A.data} [Good U] {α : Apt N} {C : Cell Plane}

lemma future_word (x : U.A w t) :
    ∀ᶠ v in w.future, ∀ d : w ≤ v, ∃ X, Word X (U.map d x) := by
  refine future_iff.mpr fun u c => ?_
  obtain ⟨_, k, X, l, e⟩ := Good.represent (U.map c.le x)
  refine ⟨_, k, fun _ m d => ⟨X, ?_⟩⟩
  rw [← Good.map_trans (c.le.trans (BaseLaw.cost_le k)) m.le,
    ← Good.map_trans c.le (BaseLaw.cost_le k)]
  exact Word.extend ⟨l, e.symm⟩ m.le

variable [Engine] [Nontrivial N]

lemma project_across {x : U.A w t} (hx : Word X x)
    (hy : Word Y ((U.cuts w t α).proj C x)) :
    ∀ᶠ v in w.future, ∀ s : A.View, Word Y
      ((s.stage.model.cuts (seat v s) t α).proj C (s.stage.model.val (seat v s) t X)) := by
  classical
  obtain ⟨S, hs, hC⟩ := Cell.exists_isSubdivision_mem (le_top (a := C))
  refine seed fun u c => ?_
  let p D := (U.cuts w t α).proj D x
  obtain ⟨v, k, g⟩ := attained (eventually_countable_forall.mpr
    fun D : S => future_word (U.map c.le (p D)))
  have d := c.le.trans k.le
  let z := U.map d x
  have all (D) (hD : D ∈ S) : ∃ Z, Word Z ((U.cuts v t α).proj D z) := by
    rw [show z = _ from (Good.map_trans c.le k.le x).symm,
      ← Good.map_cuts, ← Good.map_cuts]
    exact g ⟨D, hD⟩ k.le
  choose! f hf using all
  have hy := hy.extend d
  rw [Good.map_cuts] at hy
  have nx := Word.sum hf
  rw [CellCuts.sum_proj (f := fun i => i) _ hs, CellCuts.proj_top] at nx
  have nx := ((hx.extend d).eq_iff nx).mp rfl
  have ny := (hy.eq_iff (hf C hC)).mp rfl
  have lift (D) (hD : D ∈ S) :
      ∀ᶠ a in v.future, ∀ s, (a.seat s).Live t (f D) ∧ a.On s α t (f D) D := by
    have h : (U.cuts v t α).On D (U.val v t (f D)) := by
      rw [(hf D hD).eq]; exact CellCuts.on_proj ..
    filter_upwards [Live.future (hf D hD).live, Live.on (hf D hD).live h] with _ l h s
    exact ⟨s.live (l _), h s⟩
  refine ⟨v, k, ?_⟩
  filter_upwards [eventually_countable_forall.mpr (fun D : S => lift D D.property),
    Null.across nx, Null.across ny] with a g ex ey s
  let V D := s.stage.model.val (a.seat s) t (f D)
  have hD (D) (i : D ∈ S) : Word (U := s.stage.model) (f D) (V D) := ⟨(g ⟨D, i⟩ s).1, rfl⟩

  have on (D) (i : D ∈ S) : (s.stage.model.cuts (a.seat s) t α).On D (V D) :=
    (g ⟨D, i⟩ s).2
  rw [((Word.sum hD).change (ex s)).eq, map_sum, Finset.sum_eq_single_of_mem C hC]
  · rw [(on C hC).proj_eq]
    exact (hD C hC).change (ey s)
  · exact fun D i j => (on D i).disjoint (hs.disjoint i hC j)

end World

end Family

end Narrow

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
