module

public import OAI.NumberTheory.BSD.C14.DCut
public import OAI.NumberTheory.BSD.Prob.Label.Proj

/-!
# Cells in the dual lattice

Switch sides so as to keep the projection.
-/

@[expose] public section
noncomputable section

open OrderDual OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen

namespace OAI.NumberTheory.BSD.Cell

variable {L : Type*} [RankLat L]

def dual (p : Cell L) : Cell Lᵒᵈ where
  yes := toDual p.no
  no := toDual p.yes
  inf_eq_bot := (inf_comm ..).trans (congrArg toDual p.sup_eq_top)
  sup_eq_top := (sup_comm ..).trans (congrArg toDual p.inf_eq_bot)

def undual (p : Cell Lᵒᵈ) : Cell L where
  yes := ofDual p.no
  no := ofDual p.yes
  inf_eq_bot := (inf_comm ..).trans (congrArg ofDual p.sup_eq_top)
  sup_eq_top := (sup_comm ..).trans (congrArg ofDual p.inf_eq_bot)

@[simp] lemma yes_dual (p : Cell L) : p.dual.yes = toDual p.no := rfl
@[simp] lemma no_dual (p : Cell L) : p.dual.no = toDual p.yes := rfl
@[simp] lemma yes_undual (p : Cell Lᵒᵈ) : p.undual.yes = ofDual p.no := rfl
@[simp] lemma no_undual (p : Cell Lᵒᵈ) : p.undual.no = ofDual p.yes := rfl

@[simp] lemma dual_undual (p : Cell Lᵒᵈ) : p.undual.dual = p := rfl
@[simp] lemma undual_dual (p : Cell L) : p.dual.undual = p := rfl

@[simp] lemma dual_compl (p : Cell L) : pᶜ.dual = p.dualᶜ := rfl
@[simp] lemma undual_compl (p : Cell Lᵒᵈ) : pᶜ.undual = p.undualᶜ := rfl

@[simp] lemma dual_preserves (p : Cell L) (u : Lᵒᵈ) :
    p.dual.Preserves u ↔ p.Preserves (ofDual u) := by
  rw [preserves_iff_image, preserves_iff_image]
  exact image_le_iff.symm

@[simp] lemma undual_preserves (p : Cell Lᵒᵈ) (u : L) :
    p.undual.Preserves u ↔ p.Preserves (toDual u) :=
  (dual_preserves ..).symm

@[simp] lemma dual_comm (p q : Cell L) : p.dual.Comm q.dual ↔ p.Comm q := by
  rw [Comm, dual_preserves, dual_preserves]
  exact and_comm

@[simp] lemma undual_comm (p q : Cell Lᵒᵈ) : p.undual.Comm q.undual ↔ p.Comm q :=
  (dual_comm ..).symm

variable {C : Stage} [C.Full] {X Y : C.Obj}

lemma drange_proj (p : Cell X.Cut) : p.proj.drange = p.dual.yes :=
  congrArg toDual p.ker_proj

lemma dker_proj (p : Cell X.Cut) : p.proj.dker = p.dual.no :=
  congrArg toDual p.range_proj

lemma dmap_proj (p : Cell X.Cut) (u : X.DCut) :
    p.proj.dmap u = p.dual.image u :=
  congrArg toDual (p.comap_proj (ofDual u))

lemma dual_preserves_iff_dmap (p : Cell X.Cut) (u : X.DCut) :
    p.dual.Preserves u ↔ p.proj.dmap u ≤ u := by rw [preserves_iff_image, dmap_proj]

lemma preserves_iff_dmap (p : Cell X.DCut) (u : X.DCut) :
    p.Preserves u ↔ p.undual.proj.dmap u ≤ u :=
  dual_preserves_iff_dmap p.undual _

lemma undual_intertwines (p : Cell X.DCut) (q : Cell Y.DCut) (f : X ⟶ₒ Y) :
    p.undual.Intertwines f q.undual ↔ f.dmap q.yes ≤ p.yes ∧ f.dmap q.no ≤ p.no := by
  rw [Hom.dmap_le_iff_le_dcomap, Hom.dmap_le_iff_le_dcomap]
  exact and_comm

lemma undual_preserves_drange (p : Cell X.DCut) (q : Cell Y.DCut) (f : X ⟶ₒ Y)
    (h : p.undual.Intertwines f q.undual) : p.Preserves f.drange :=
  (p.undual_preserves _).mp h.preserves_ker

end OAI.NumberTheory.BSD.Cell
