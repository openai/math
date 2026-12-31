module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Catalog.SeamDefs
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Coin
public import Mathlib.LinearAlgebra.Span.Defs

/-!
# Submodule version of sharpness
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Catalog

open Pad

section
variable {R X : Type} [Ring R] [AddCommGroup X] [Module R X]

theorem inf_toAddSubgroup (a b : Submodule R X) :
    (a ⊓ b).toAddSubgroup = a.toAddSubgroup ⊓ b.toAddSubgroup := rfl

theorem iInf_toAddSubgroup {ι : Sort*} (f : ι → Submodule R X) :
    (⨅ i, f i).toAddSubgroup = ⨅ i, (f i).toAddSubgroup := by
  ext x
  simp

end

variable {D P : Type} [AddCommGroup P]
variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X]
variable (c : Catalog D P)

theorem z_toAddSubgroup (W : (Bool → P) → Submodule E.R X) (d : D) (p : Bool → P) :
    (c.z W d p).toAddSubgroup = c.z (fun p => (W p).toAddSubgroup) d p := by
  simp only [z, inf_toAddSubgroup, iInf_toAddSubgroup, Submodule.sup_toAddSubgroup]

variable [Module ℝ P]

theorem seam_toAddSubgroup (W : Cost P → Submodule E.R X) (x y : ℕ) (d : D) (p : Cost P) :
    (c.seam W x y d p).toAddSubgroup = c.seam (fun p => (W p).toAddSubgroup) x y d p := by
  simp only [seam, inf_toAddSubgroup, iInf_toAddSubgroup, Submodule.sup_toAddSubgroup]

variable {c} [Lattice P] {A : Chart P} {w : Widths} {f : ℝ}
variable {W : Cost P → Submodule E.R X}

theorem Front.onSubmodules
    (h : c.Front (fun p => (W p).toAddSubgroup) A w E.dime f) :
    c.Front W A w E.coin f := by
  intro i s hs
  have k := h i s hs
  constructor
  · intro _ _ _ hd hle
    apply Submodule.toAddSubgroup_injective
    rw [inf_toAddSubgroup, z_toAddSubgroup, z_toAddSubgroup]
    exact k.pull hd hle
  · intro _ _ _ _ _ _ hd hr hx hy
    rw [Point.coin, z_toAddSubgroup]
    exact k.lower hd hr hx hy
  · intro _ _ _ _ _ _ hd hr
    rw [Point.coin, z_toAddSubgroup]
    exact k.upper hd hr
  · intro _ _ _ _ _ _ hd hr hx hy
    rw [Point.coin, z_toAddSubgroup]
    exact k.high hd hr hx hy
  · intro _ _ _ _ _ hg ha hb hc hx hy
    rw [← Submodule.toAddSubgroup_le, Submodule.sup_toAddSubgroup, z_toAddSubgroup,
      z_toAddSubgroup, z_toAddSubgroup]
    exact k.guard hg ha hb hc hx hy

end OAI.NumberTheory.Langlands.BlochKato.TP.Catalog
