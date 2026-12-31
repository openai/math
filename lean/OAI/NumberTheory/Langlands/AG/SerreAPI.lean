module

public import OAI.NumberTheory.Langlands.AG.QC.CohomologyDefs
public import OAI.NumberTheory.Langlands.AG.FTSep
public import Mathlib.RingTheory.Noetherian.Basic

/-!
# Coherence and vanishing theorems

Interfaces for proof blocks. We only state these for the settings needed here:
* projective coherence and vanishing for schemes separated of finite type
  over Noetherian `k`;
* proper coherence for schemes separated of finite type over a field.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Space QC Filter

/-- Projective coherence and vanishing. -/
class SerreAPI : Prop where
  coherence {k : Type} [CommRing k] [IsNoetherianRing k]
    {X Y : Space k} [FTSep X] [FTSep Y] {f : X ⟶ Y} {M : QC X}
    (hf : ProjMap f) (hM : M.IsFinite) (i : ℕ) :
    ((rpush f i).obj M).IsFinite
  vanishing {k : Type} [CommRing k] [IsNoetherianRing k]
    {X Y : Space k} [FTSep X] [FTSep Y] {f : X ⟶ Y} {M : QC X} {L : Line X}
    (hf : Proper f) (hM : M.IsFinite) (hL : RelAmple f L) :
    ∀ᶠ n : ℤ in atTop, (M.twist L n).AcyclicOver f
  /-- Simultaneous vanishing with two twists. -/
  combined {k : Type} [CommRing k] [IsNoetherianRing k]
    {X Y : Space k} [FTSep X] [FTSep Y] {f : X ⟶ Y} {M : QC X} {L L' : Line X}
    (hf : Proper f) (hM : M.IsFinite) (hL : RelAmple f L) (hL' : RelAmple f L') :
    ∀ᶠ n : ℤ in atTop, ∀ m : ℤ, 0 ≤ m → ((M.twist L n).twist L' m).AcyclicOver f

/-- Proper coherence. -/
class ProperAPI : Prop where
  coherence {k : Type} [Field k]
    {X Y : Space k} [FTSep X] [FTSep Y] {f : X ⟶ Y} {M : QC X}
    (hf : Proper f) (hM : M.IsFinite) (i : ℕ) :
    ((rpush f i).obj M).IsFinite

alias ProjMap.coherence := SerreAPI.coherence
alias Proper.coherence := ProperAPI.coherence

lemma Proper.finite_H [ProperAPI] {k : Type} [Field k] [FTSep (pt k)]
    {X : Space k} [FTSep X] {M : QC X} (h : Proper (toPt X)) (hM : M.IsFinite) (i : ℕ) :
    Module.Finite k (M.H i) :=
  h.coherence hM i (A := CommAlgCat.of k k) ()

end OAI.NumberTheory.Langlands.AG
