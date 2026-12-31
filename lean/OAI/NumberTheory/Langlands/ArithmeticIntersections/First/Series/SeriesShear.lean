module

public import OAI.NumberTheory.Langlands.SeriesHeight

/-!
# Detecting repeated cuts

A cut invariant under all symmetries preserving repeated cuts
(even requiring those symmetries to come from integral symmetries)
is itself repeated.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Series

open scoped Ac

variable {I : Type*} [Finite I] {C D : Ac} {X Y : C} (S : Series I X Y)

private theorem turn_turn {i j : I} (hij : i ≠ j) :
    (S.proj i ≫ₐ S.incl j) ≫ₐ S.proj i ≫ₐ S.incl j = 0 := by
  rw [Mor.seq_assoc,← Mor.seq_assoc (S.incl j), S.incl_proj_other hij.symm]
  simp

def roll {i j : I} (hij : i ≠ j) : IsoA Y Y where
  hom := aid Y + S.proj i ≫ₐ S.incl j
  inv := aid Y - S.proj i ≫ₐ S.incl j
  hom_inv := by
    rw [Mor.seq_sub,Mor.add_seq,Mor.add_seq,S.turn_turn hij]
    simp
  inv_hom := by
    rw [Mor.sub_seq,Mor.seq_add,Mor.seq_add,S.turn_turn hij]
    simp

variable (F : AF C D) [Abel D] [Measured D]

lemma roll_invariant {i j : I} (hij : i ≠ j) (u : Sb (F X)) :
    (F.map (S.roll hij).hom).push ((S.map F).up u) = (S.map F).up u := by
  have off : ((F.map (S.proj i ≫ₐ S.incl j)).push ((S.map F).up u)) ≤ (S.map F).up u := by
    rw [F.map_seq,← incl_map, ← proj_map,Mor.seq_push]
    exact (Mor.push_mono _ (le_up.mp le_rfl i)).trans (up_le.mp le_rfl j)
  apply eq_of_le_of_rk_ge
  · rw [roll, Mor.push_le_iff]
    intro x hx
    rw [Mor.mem_pull, F.map_add, F.map_aid, Mor.add_apply, Mor.aid_apply]
    exact Sb.add_mem _ hx (Mor.mem_pull.mp ((Mor.push_le_iff.mp off) hx))
  exact ((len D).sb_push_monic (F.iso (S.roll hij)).hom_monic _).ge

private lemma rolled_other (A : Sb (F Y))
    (h : ∀ (e : IsoA Y Y), (∀ u, (F.map e.hom).push ((S.map F).up u) = (S.map F).up u) →
        (F.map e.hom).push A = A) {i j : I} (hij : i ≠ j) :
    (F.map (S.proj i ≫ₐ S.incl j)).push A ≤ A := by
  rw [Mor.push_le_iff]
  intro x hx
  rw [Mor.mem_pull]
  have hv := Mor.mem_pull.mp ((Mor.push_le_iff.mp (h _ (S.roll_invariant F hij)).le) hx)
  change (F.map (aid Y + _)).act x ∈ A at hv
  rw [F.map_add, F.map_aid, Mor.add_apply, Mor.aid_apply] at hv
  simpa using A.sub_mem hv hx

private lemma proj_incl_single [Subsingleton I] (i : I) :
    S.proj i ≫ₐ S.incl i = aid Y := by
  suffices (S.proj i ≫ₐ S.incl i) ≫ₐ S.iso.hom = aid Y ≫ₐ S.iso.hom from by
    simpa using congrArg (· ≫ₐ S.iso.inv) this
  apply bipro.ext_in
  intro j
  cases Subsingleton.elim i j
  rw [Mor.seq_assoc]
  simp [incl,proj]

theorem range_up_of_invariant [LengthComplete D] (A : Sb (F Y))
    (h : ∀ (e : IsoA Y Y), (∀ u, (F.map e.hom).push ((S.map F).up u) = (S.map F).up u) →
        (F.map e.hom).push A = A) :
    A ∈ Set.range (S.map F).up := by
  refine ⟨⨆ i, ((S.map F).proj i).push A, le_antisymm (up_le.mpr fun j => ?_)
    (le_up.mpr fun i => le_iSup (fun i => ((S.map F).proj i).push A) i)⟩
  rw [Mor.push_le_iff, iSup_le_iff]
  intro i
  rw [← Mor.push_le_iff, ← Mor.seq_push, proj_map, incl_map, ← F.map_seq]
  by_cases hij : i = j
  · subst j
    rcases subsingleton_or_nontrivial I with _ | _
    · rw [proj_incl_single, F.map_aid, Mor.aid_push]
    obtain ⟨j,hj⟩ := exists_ne i
    have e := (Mor.push_mono _ (S.rolled_other F A h hj.symm)).trans (S.rolled_other F A h hj)
    rwa [← Mor.seq_push, ← F.map_seq, Mor.seq_assoc, ← Mor.seq_assoc (S.incl j),
      incl_proj_self, Mor.aid_seq] at e
  exact S.rolled_other F A h hij

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Series
