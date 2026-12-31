module

public import OAI.NumberTheory.Langlands.AG.MorphismsDefs
public import OAI.NumberTheory.Langlands.AG.SmoothDefs
import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.PointPullback
import OAI.NumberTheory.Langlands.AG.SpaceOpen
import OAI.NumberTheory.Langlands.AG.UnramDiag

/-!
# Relatively clopen markers

A closed part of a palette is relatively clopen over a closed locus,
as soon as the markers over that locus project étale. We only need
the palette to have open diagonal over the base.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AG

open Space _root_.CategoryTheory Set

variable {k : Type} [CommRing k]
variable {P X C S B : Space k}

/-- Relative patch in P lying over i. -/
structure PortPatch (π : P ⟶ X) (i : C ⟶ X) (μ : S ⟶ P) (l : S ⟶ C) : Prop where
  eye : ClosedImm i
  diag : OpenImm (diagonal π)
  eqn : μ ≫ π = l ≫ i
  closed : ClosedImm μ
  etale : Etale l

namespace PortPatch

open Langlands

variable {π : P ⟶ X} {i : C ⟶ X} {μ : S ⟶ P} {l : S ⟶ C}
variable (h : PortPatch π i μ l)
include h

private lemma openLift : OpenImm (pb.lift μ l h.eqn) := by
  have : Mono μ := h.closed.mono
  have : Mono (pb.lift μ l h.eqn ≫ pb.fst _ _) := inferInstanceAs (Mono μ)
  have : Mono (pb.lift μ l h.eqn) := mono_of_mono _ (pb.fst ..)
  have d : OpenImm (diagonal (pb.snd π i)) :=
    Diag.base _ h.diag (pb.isPullback ..)
  exact (Diag.cancel Etale h.etale d.etale).etale_openImm

private lemma fstClosed : ClosedImm (pb.fst π i) := h.eye.pb_fst _

private lemma membership (x : (pb π i).Pt) :
    ptMap (pb.fst _ _) x ∈ range (ptMap μ) ↔
      x ∈ range (ptMap (pb.lift μ l h.eqn)) :=
  exists_congr fun _ => by
    rw [← h.fstClosed.pt.injective.eq_iff, ← ptMap_comp]
    rfl

/-- Closed complement inside the locus. -/
lemma shade :
    IsClosed ((ptMap π ⁻¹' range (ptMap i)) \ range (ptMap μ)) := by
  have q := h.fstClosed.pt.isClosedMap _ h.openLift.isOpen.isClosed_compl
  convert q using 1
  rw [← (pb.isPullback ..).range_ptMap]
  ext x
  exact ⟨by rintro ⟨⟨y,rfl⟩,n⟩; exact ⟨y,fun e => n ((h.membership y).mpr e),rfl⟩,
    by rintro ⟨y,n,rfl⟩; exact ⟨⟨y,rfl⟩, fun e => n ((h.membership y).mp e)⟩⟩

lemma lift {g : B ⟶ P} {c : B ⟶ C}
    (eq : g ≫ π = c ≫ i)
    (hit : ∀ b, ptMap g b ∈ range (ptMap μ)) :
    ∃ a : B ⟶ S, a ≫ μ = g ∧ a ≫ l = c := by
  obtain ⟨a,u⟩ := h.openLift.exists_lift (pb.lift g c eq) (by
    rintro _ ⟨x,rfl⟩
    exact (h.membership _).mp (by rw [← ptMap_comp]; exact hit x))
  exact ⟨a, congrArg (· ≫ pb.fst ..) u, congrArg (· ≫ pb.snd ..) u⟩

end OAI.NumberTheory.Langlands.AG.PortPatch
