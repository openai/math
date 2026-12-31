module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spectrum.Tracks.Mesh
public import OAI.NumberTheory.Langlands.BlochKato.TP.MeasuredOps
import Mathlib.Topology.Algebra.Order.Field

/-!
# Mesh convergence and lattice operations

If Y tracks X, gathered samples converge to X in gap. We show
stability under lattice operations, transfer of inclusions
and convergence of lengths.
-/

@[expose] public section
noncomputable section
open Filter Topology
namespace OAI.NumberTheory.Langlands.BlochKato.TP

variable {R : Type} [CommRing R] {A : Spectrum R} {E : Point} [Module E.R R]
variable {I : Band}
variable {X X' : AddSubgroup R} {Y Y' : Band → AddSubgroup R}

namespace Band.Tree

theorem tidy_gather {t : Tree I} (h : t.Every (fun J => E.Tidy (Y J))) :
    E.Tidy (t.gather Y) := by
  induction t with
  | tip => exact h
  | fork _ _ _ ih jh => exact (ih h.1).sup (jh h.2)

theorem dime_gather {t : Tree I} (h : t.Every (fun J => E.Tidy (Y J)))
    (p : t.Every (fun J => Y J ≤ A.part J)) :
    E.dime (t.gather Y) = t.total (fun J => E.dime (Y J)) := by
  induction t with
  | tip => rfl
  | fork s _ _ ih jh =>
    rw [gather, total, ← ih h.1 p.1, ← jh h.2 p.2]
    exact Spectrum.dime_sup (tidy_gather h.1) (tidy_gather h.2)
      (gather_part p.1) (gather_part p.2) s.mid.le

end Band.Tree

namespace Spectrum.Tracks

private theorem squeeze {ι : Type} {l : Filter ι} {f g h : ι → ℝ}
    (hf : Tendsto f l (𝓝 0)) (hg : Tendsto g l (𝓝 0))
    (hh : ∀ i, 0 ≤ h i) (hfg : ∀ i, h i ≤ f i + g i) :
    Tendsto h l (𝓝 0) := by
  have ht := hf.add hg
  rw [add_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht hh hfg

variable (h : A.Tracks E I X Y)
include h

theorem tidy_gather (t : I.Tree) : E.Tidy (t.gather Y) :=
  Band.Tree.tidy_gather (t.every h.sample)

theorem dime_gather (t : I.Tree) :
    E.dime (t.gather Y) = t.total (fun J => E.dime (Y J)) :=
  Band.Tree.dime_gather (t.every h.sample) (t.every h.part)

theorem inf (k : A.Tracks E I X' Y') :
    A.Tracks E I (X ⊓ X') (fun J => Y J ⊓ Y' J) where
  tidy := h.tidy.inf k.tidy
  sample _ hj := (h.sample _ hj).inf (k.sample _ hj)
  part _ hj := inf_le_left.trans (h.part _ hj)
  lower := by
    refine squeeze h.lower k.lower (fun _ => E.loss_nonneg ..) (fun t => ?_)
    rw [Band.Tree.gather_inf (t.every h.part) (t.every k.part)]
    exact h.tidy.loss_inf_le k.tidy (h.tidy_gather _) _
  upper := by
    refine squeeze h.upper k.upper (fun _ => E.loss_nonneg ..) (fun t => ?_)
    rw [Band.Tree.gather_inf (t.every h.part) (t.every k.part)]
    exact (h.tidy_gather _).loss_inf_le (k.tidy_gather _) h.tidy _

theorem sup (k : A.Tracks E I X' Y') :
    A.Tracks E I (X ⊔ X') (fun J => Y J ⊔ Y' J) where
  tidy := h.tidy.sup k.tidy
  sample _ hj := (h.sample _ hj).sup (k.sample _ hj)
  part _ hj := sup_le (h.part _ hj) (k.part _ hj)
  lower := by
    refine squeeze h.lower k.lower (fun _ => E.loss_nonneg ..) (fun t => ?_)
    rw [Band.Tree.gather_sup]
    exact h.tidy.loss_sup_le k.tidy (h.tidy_gather _) (k.tidy_gather _)
  upper := by
    refine squeeze h.upper k.upper (fun _ => E.loss_nonneg ..) (fun t => ?_)
    rw [Band.Tree.gather_sup]
    exact (h.tidy_gather _).loss_sup_le (k.tidy_gather _) h.tidy k.tidy

theorem le (k : A.Tracks E I X' Y') (le : ∀ J ≤ I, Y J ≤ Y' J) : X ≤ X' := by
  apply h.tidy.of_loss_le k.tidy
  rw [← add_zero (0 : ℝ)]
  refine ge_of_tendsto (h.lower.add k.upper) (Eventually.of_forall fun t => ?_)
  exact (h.tidy.triangle (h.tidy_gather t) _).trans (add_le_add le_rfl
    ((k.tidy_gather t).loss_mono (Band.Tree.gather_mono (t.every le)) le_rfl))

theorem eq (k : A.Tracks E I X' Y') (e : ∀ J ≤ I, Y J = Y' J) : X = X' :=
  le_antisymm (h.le k fun _ hj => (e _ hj).le) (k.le h fun _ hj => (e _ hj).ge)

theorem tendsto_gather :
    Tendsto (fun t : I.Tree => E.dime (t.gather Y)) I.fine (𝓝 (E.dime X)) := by
  have hs := (h.upper.sub h.lower).add_const (E.dime X)
  rw [sub_zero, zero_add] at hs
  exact hs.congr' (Eventually.of_forall fun t => by
    rw [(h.tidy_gather t).loss_two h.tidy, sub_add_cancel])

theorem tendsto_total :
    Tendsto (fun t : I.Tree => t.total (fun J => E.dime (Y J))) I.fine (𝓝 (E.dime X)) :=
  h.tendsto_gather.congr' (Eventually.of_forall h.dime_gather)

omit h

theorem bot (A : Spectrum R) (x : E.Stone R) (I : Band) :
    A.Tracks E I ⊥ (fun _ => ⊥) := by
  have eq (t : I.Tree) : t.gather (fun _ => (⊥ : AddSubgroup R)) = ⊥ :=
    le_bot_iff.mp (Band.Tree.gather_le (t.every fun _ _ => le_rfl))
  refine ⟨x.tidy_bot, fun _ _ => x.tidy_bot, fun _ _ => bot_le, ?_, ?_⟩ <;>
    simp_rw [eq, x.tidy_bot.loss_zero le_rfl] <;> exact tendsto_const_nhds

include h in
theorem inf_iInf {ι : Type*} {F : ι → AddSubgroup R} {G : ι → Band → AddSubgroup R}
    (f : ∀ i, A.Tracks E I (F i) (G i)) (s : Finset ι) :
    A.Tracks E I (X ⊓ ⨅ i ∈ s, F i) (fun J => Y J ⊓ ⨅ i ∈ s, G i J) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert i s _ ih =>
    simp_rw [Finset.iInf_insert, inf_left_comm X, inf_left_comm (Y _)]
    exact (f i).inf ih

end Spectrum.Tracks
end OAI.NumberTheory.Langlands.BlochKato.TP
