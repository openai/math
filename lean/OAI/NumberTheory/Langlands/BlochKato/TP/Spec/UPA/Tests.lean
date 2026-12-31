module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.UPA.Trial
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Engine
import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.UPA.Run.RunReady
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# From finite trials to solvability
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec.UPA

open Filter

variable {ι C T : Type} [AddCommGroup C] [Lattice C] [Module ℝ C] [IsOrderedAddMonoid C]
    [Fintype ι] {F : Frame ι C} {charge : T → C} {raw : T → Plain ι} {E : Set (Word T)}

theorem tests {O : Output (Frame.plain ι) raw E False}
    (up : Upgrade F charge O) (h : ∀ D, Success O.M D) :
    CanTest F charge E True := by
  classical
  intro D E' he _
  let I := Finset (Request T D.s.index) × OrderDual {c : ℝ // 0 < c}
  choose t ht using fun i : I => h D i.1 i.2.val i.2.property
  have : Nonempty I := ⟨(∅,⟨1,one_pos⟩)⟩
  let s : Run ι C T := {
    F := F
    charge := charge
    raw := raw
    E := E
    O := O
    up := up
    D := D
    I := I
    l := atTop
    J := Prod.fst
    t := t
    small := fun c pos => eventually_atTop.mpr
      ⟨(∅, ⟨c,pos⟩), fun i hi => (ht i).trans hi.2⟩
    demand := fun r => eventually_atTop.mpr
      ⟨({r}, ⟨1,one_pos⟩), fun _ hi => hi.1 (Finset.mem_singleton_self _)⟩ }
  obtain ⟨X,_,M,v,w⟩ := solve s.ready
  exact ⟨X,_,M,{ v with solves := fun _ hw => v.solves _ (he hw) },w⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Spec.UPA
