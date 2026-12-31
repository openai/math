module

public import OAI.NumberTheory.Langlands.Mor.SatMono
public import OAI.NumberTheory.Langlands.BiproDefs
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.SbFactor

/-!
# Copying strict maps

For any functorial family of subobjects of an additive functor, strict
pushforward or pullback identities pass to finite direct sums. Biadditivity
of composition suffices to detect inclusions projectively.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Junction

open scoped Ac
open Arith

namespace Copy

variable {C D : Ac.{0}} [Abel D] {I : Type} [Fintype I]

def Fan (F : AF C D) (S : ∀ X, Sb (F X)) : Prop :=
  ∀ ⦃X Y⦄ (f : Mor X Y), (F.map f).push (S X) ≤ S Y

omit [Abel D] in
theorem total (F : AF C D) (X : I → C) :
    ∑ i, F.map (bipro.proj X i) ≫ₐ F.map (bipro.incl X i) = aid _ := by
  simp only [← F.map_seq, ← F.map_sum, bipro.total, F.map_aid]

theorem detect {Z : D} (S T : Sb Z) (p : I → Mor Z Z) (e : ∑ i, p i = aid Z)
    (h : ∀ i, (p i).push S ≤ T) : S ≤ T := by
  rw [← T.ker_proj, Mor.le_ker_iff]
  rw [← Mor.aid_seq T.proj, ← e, Mor.sum_seq, Mor.seq_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [← Mor.le_ker_iff, Mor.ker_seq, Sb.ker_proj]
  exact Mor.push_le_iff.mp (h i)

theorem Fan.le {F : AF C D} {S T : ∀ X, Sb (F X)} (hS : Fan F S) (hT : Fan F T)
    (X : I → C) (h : ∀ i, S (X i) ≤ T (X i)) :
    S (bipro X) ≤ T (bipro X) := by
  apply detect _ _ _ (total F X)
  intro i
  rw [Mor.seq_push]
  exact ((F.map _).push_mono ((hS _).trans (h i))).trans (hT _)

variable {F : AF C D} {S : ∀ X, Sb (F X)} {X Y : I → C}

theorem Fan.push (H : Fan F S) (f : ∀ i, Mor (X i) (Y i))
    (h : ∀ i, (F.map (f i)).push (S (X i)) = S (Y i)) :
    (F.map (bipro.map f)).push (S (bipro X)) = S (bipro Y) := by
  refine le_antisymm (H _) (detect _ _ _ (total F Y) ?_)
  intro i
  rw [Mor.seq_push]
  refine ((F.map _).push_mono (H _)).trans ?_
  rw [← h i, ← Mor.seq_push, ← F.map_seq, ← bipro.incl_map, F.map_seq, Mor.seq_push]
  exact (F.map _).push_mono (H _)

theorem Fan.pull (H : Fan F S) (f : ∀ i, Mor (X i) (Y i))
    (h : ∀ i, (F.map (f i)).pull (S (Y i)) = S (X i)) :
    (F.map (bipro.map f)).pull (S (bipro Y)) = S (bipro X) := by
  refine le_antisymm (detect _ _ _ (total F X) ?_) (Mor.push_le_iff.mp (H _))
  intro i
  rw [Mor.seq_push]
  refine ((F.map _).push_mono ?_).trans (H _)
  rw [← h i, Mor.push_le_iff, ← Mor.seq_pull, ← F.map_seq, ← bipro.map_proj, F.map_seq,
    Mor.seq_pull]
  exact (F.map _).pull_mono (Mor.push_le_iff.mp (H _))

theorem fan_top : Fan F (fun _ => ⊤) := fun _ _ _ => le_top

theorem fan_bot : Fan F (fun _ => ⊥) := fun _ _ _ => by simp

theorem epic (f : ∀ i, Mor (X i) (Y i)) (h : ∀ i, (F.map (f i)).Epic) :
    (F.map (bipro.map f)).Epic := by
  simpa only [Mor.push_top, ← Mor.epic_iff_range] using
    (fan_top (F := F)).push f (by simpa only [Mor.push_top, ← Mor.epic_iff_range])

theorem monic (f : ∀ i, Mor (X i) (Y i)) (h : ∀ i, (F.map (f i)).Monic) :
    (F.map (bipro.map f)).Monic := by
  simpa only [Mor.pull_bot, ← Mor.monic_iff_ker] using
    (fan_bot (F := F)).pull f (by simpa only [Mor.pull_bot, ← Mor.monic_iff_ker])

theorem factorQuot {A B A' B' : D} {f : Mor A B} {g : Mor A' B'}
    {a : Mor A A'} {b : Mor B B'} (h : f ≫ₐ b = a ≫ₐ g) :
    ∃ k, f.range.proj ≫ₐ k = b ≫ₐ g.range.proj := by
  refine ⟨_, f.exact_range.seq_desc f.range.proj_epic _ ?_⟩
  rw [← Mor.seq_assoc, h, Mor.seq_assoc, g.exact_range.seq_eq_zero, Mor.seq_zero]

variable {R : Arith}

theorem bundle {Z : R.C} {A : I → R.C} (h : ∀ i, IsBundle (A i))
    (p : ∀ i, Mor Z (A i)) (j : ∀ i, Mor (A i) Z)
    (eq : ∑ i, p i ≫ₐ j i = aid Z) : IsBundle Z := by
  constructor
  intro T g hg
  rw [← Mor.seq_aid g, ← eq, Mor.seq_sum]
  apply Finset.sum_eq_zero
  intro i _
  have hi : g ≫ₐ p i = 0 := (h i).detectInto (by rw [AF.map_seq, hg, Mor.zero_seq])
  rw [← Mor.seq_assoc, hi, Mor.zero_seq]

theorem sat {G : AF C R.C} (f : ∀ i, Mor (X i) (Y i))
    (h : ∀ i, (G.map (f i)).SatMono) : (G.map (bipro.map f)).SatMono := by
  refine ⟨monic f (fun i => (h i).monic), ?_⟩
  let g := G.map (bipro.map f)
  change IsBundle g.range.quot
  have sq (i) : g ≫ₐ G.map (bipro.proj _ i) =
      G.map (bipro.proj _ i) ≫ₐ G.map (f i) := by
    unfold g
    rw [← G.map_seq, bipro.map_proj, G.map_seq]
  have sq' (i) : G.map (f i) ≫ₐ G.map (bipro.incl _ i) =
      G.map (bipro.incl _ i) ≫ₐ g := by
    unfold g
    rw [← G.map_seq, ← G.map_seq, bipro.incl_map]
  choose p hp using fun i => factorQuot (sq i)
  choose j hj using fun i => factorQuot (sq' i)
  refine bundle (fun i => (h i).bundle) p j ?_
  apply g.range.proj_epic.cancel.mp
  rw [Mor.seq_sum]
  simp_rw [← Mor.seq_assoc, hp]
  simp_rw [Mor.seq_assoc, hj]
  simp only [← Mor.seq_assoc, ← Mor.sum_seq, total, Mor.aid_seq, Mor.seq_aid]

theorem map_seq {Z : I → C} (f : ∀ i, Mor (X i) (Y i)) (g : ∀ i, Mor (Y i) (Z i)) :
    bipro.map (fun i => f i ≫ₐ g i) = bipro.map f ≫ₐ bipro.map g := by
  apply bipro.ext_in
  intro
  simp

end Copy

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Junction
