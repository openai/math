module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Screen.Ribbon
public import OAI.NumberTheory.Langlands.BlochKato.SR.PressureBand
public import OAI.NumberTheory.Langlands.BlochKato.SR.Lease
import OAI.NumberTheory.Langlands.BlochKato.InkAPI

/-!
# Price of several relative slots

Ribbon-coded masked readings on one side can be charged the face value
using the rig and assembly. Also a version using full readings without
masks and with no rig: the price is paid by short-lived catalysts one
slot at a time, charging a fee, and removing masks by a single kernel
argument for the assembled chord.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Analysis.Langlands

open Cal EN Lab Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K} {T : Screen B S} {a : T.R}

/-- Disjoint patch family. -/
structure Rally (T : Screen B S) {J : Type} (f : J → Age B.C.base.G) : Prop where
  patch j : Patch T (f j)
  apart : Pairwise fun j k => f j ⊓ f k = 0

variable {J : Type} [Fintype J] {i : T.I} {Y Z C : ALab finiteKit}

/-- Ink a ribbon on each patch. -/
def postal (f : J → Age B.C.base.G) (p : J → T.Ribbon i Y Z) :=
  ∑ j, T.ink i (f j) (p j).tone

namespace Rally

variable {f : J → Age B.C.base.G} (h : Rally T f) (p : J → T.Ribbon i Y Z)

include h

theorem valid : (postal f p).Valid :=
  T.inks_valid i _ _ (fun j => (h.patch j).nonneg) (fun j => (h.patch j).short)
    h.apart (fun j g => ((p j).chime g).good)

omit [Fintype J] in
theorem chord : (T.stencil i).Chord (fun j => (p j).pulse (f j)) where
  slot j := (h.patch j).slot i
  aligned j k := by
    by_cases e : j = k
    · exact .inr ⟨1,zero_lt_one, by subst j; rw [one_smul]⟩
    · exact .inl (T.pull_apart i (h.apart e))

omit [Fintype J] in
private theorem here (z) :
    (∀ j, f j z = 0) ∨ (∃ j, ∀ k ≠ j, f k z = 0) := by
  refine or_iff_not_imp_left.mpr ?_
  push Not
  rintro ⟨j,hj⟩
  refine ⟨j,fun k ne => ?_⟩
  have mn : min (f k z) (f j z) = 0 := congrArg (fun g : Age _ => g z) (h.apart ne)
  rcases min_choice (f k z) (f j z) with e|e <;> rw [e] at mn
  · exact mn
  · exact (hj mn).elim

theorem chord_eq :
    (T.stencil i).chord (T.surface i) (fun j => (p j).pulse (f j)) = postal f p := by
  refine only_ext (Stencil.relOnly_chord ..) (T.inks_only ..) fun z => ?_
  rw [Stencil.rel_chord, postal, T.inks_rel]
  let a j := f j (T.blur i z) • (p j).tone (T.record i z)
  have ha j : 0 ≤ a j :=
    fun _ _ => mul_nonneg ((h.patch j).nonneg _) ((p j).chime _ |>.nonneg _ _)
  change Stencil.peak a = ∑ j, a j
  refine le_antisymm (Stencil.peak_le.mpr ⟨Finset.sum_nonneg (fun j _ => ha j),
    fun j => Finset.single_le_sum (fun k _ => ha k) (Finset.mem_univ j)⟩) ?_
  rcases h.here (T.blur i z) with off|⟨j,off⟩
  · rw [Finset.sum_eq_zero (fun j _ => by simp [a,off])]
    exact Stencil.peak_nonneg _
  · rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)
      (fun k _ ne => by simp [a,off _ ne])]
    exact Stencil.le_peak a j

theorem positive : (postal f p).Positive Y := by
  rw [← h.chord_eq]
  exact Stencil.positive_chord _ _ _ (fun j => T.pull_pos i (h.patch j).nonneg)

variable (ν : J → C →+ Z)

theorem clean (full : ∀ j, (p j).Full) (z : TimeGroup (T.Gr i)) (c : C) :
    ∃ y : Y,
      (postal f (fun j => (p j).shade (ν j))).rel z (0,0) (y,c) = 0 := by
  rw [postal,T.inks_rel]
  rcases h.here (T.blur i z) with off|⟨j,off⟩
  · exact ⟨0, by simp [off]⟩
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)
    (fun k _ ne => by simp [off _ ne])]
  obtain ⟨y,e⟩ := full j (T.record i z) (-(ν j c))
  exact ⟨y, by simp [Screen.Ribbon.tone,Tone.single,e]⟩

set_option backward.isDefEq.respectTransparency.types false in
omit h in
theorem pull :
    (postal f (fun j => (p j).shade (ν j))).pull
      (A := Y.lab) (fun y => (y,0)) = postal f p := by
  let s := postal f (fun j => (p j).shade (ν j))
  have hs : s.relOnly = s := T.inks_only ..
  refine only_ext ?_ (T.inks_only ..) ?_
  · exact congrArg (Script.pull (A := Y.lab) (fun y => (y,0))) hs
  intro z
  funext a b
  change (postal f (fun j => (p j).shade (ν j))).rel z (a,0) (b,0) = _
  simp [postal,T.inks_rel,Screen.Ribbon.tone,Tone.single]
  classical
  exact Finset.sum_congr rfl (fun _ _ => if_congr (add_left_inj _) rfl rfl)

variable {o : Bool}

theorem shade
    (hy : (T.view o i).YieldLaw (T.stencil i))
    (onto : Function.Surjective (fun c j => ν j c)) (v : Bool)
    {q} (hq : (T.view o i).remote.Positive Y q)
    {b : J → ℝ}
    (low : ∀ j, b j ≤ (T.view o i).priceMask (T.stencil i)
      ((p j).pulse (f j)) ((T.view o i).remote.slice v q)) :
    ∑ j, b j ≤ (T.view o i).pay
      ⟨postal f (fun j => (p j).shade (ν j)), (T.view o i).remote.tens (A' := C.lab) q 0⟩ := by
  rw [← h.chord_eq]
  exact (Finset.sum_le_sum (fun j _ => low j)).trans
    (hy.assemble (h.chord p) (fun _ => v) onto hq)

theorem naked
    (hy : (T.view o i).YieldLaw (T.stencil i)) (full : ∀ j, (p j).Full) (v : Bool)
    {q} (hq : (T.view o i).remote.Positive Y q)
    {b : J → ℝ}
    (low : ∀ j, b j ≤ (T.view o i).priceMask (T.stencil i)
      ((p j).pulse (f j)) ((T.view o i).remote.slice v q)) :
    ∑ j, b j ≤ (T.view o i).pay ⟨postal f p, q⟩ := by
  let X := ALab.ofFinite (J → Z)
  let t (j : J) : X →+ Z := combine (fun x => x j) fun _ _ => rfl
  have onto : Function.Surjective (fun c j => t j c) := fun z => ⟨z,rfl⟩
  apply (h.shade p t hy onto v hq low).trans
  rw [← pull p t]
  exact hy.kernel (h.valid _) (h.positive _) (T.inks_only ..) (h.clean p t full) q

end Rally
end OAI.NumberTheory.Langlands.BlochKato.SR
