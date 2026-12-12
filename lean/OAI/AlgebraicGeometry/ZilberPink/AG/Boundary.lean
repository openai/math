module

public import OAI.AlgebraicGeometry.ZilberPink.AG.EtaleCoord
import OAI.AlgebraicGeometry.ZilberPink.AG.SmoothPt
import OAI.AlgebraicGeometry.ZilberPink.AG.QLocal

/-!
# Strict normal crossings boundary in étale coordinates
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

open Filter

variable {X : Type} [Var X] {U : Set X}

/-- Étale charts in which the complement of U is a union of coordinate hyperplanes. -/
def SNBoundary (U : Set X) : Prop :=
  ∀ x : X, ∃ (I : Type) (_ : Fintype I) (z : X → I → ℂ) (b : Finset I),
    EtaleCoord z x ∧ (∀ i ∈ b, z x i = 0) ∧
    ∀ᶠ y in znhds x, y ∈ U ↔ ∀ i ∈ b, z y i ≠ 0

lemma SNBoundary.smooth (h : SNBoundary U) : Smooth (model X).π :=
  smooth_iff.mpr fun x => by
    obtain ⟨_,_,_,_,c,_⟩ := h x
    exact c.smoothPt

lemma SNBoundary.dense (h : SNBoundary U) : Dense U := by
  intro x
  obtain ⟨I,_,z,b,c,_,e⟩ := h x
  have d := mem_closure_iff_frequently.mp
    (dense_pi (b : Set I) (fun _ _ => dense_compl_singleton 0) (z x))
  rw [← c.holIsoAt.map_nhds_eq, frequently_map] at d
  exact mem_closure_iff_frequently.mpr
    (d.mp ((e.filter_mono nhds_le_znhds).mono fun _ k l => k.mpr l))

variable [QForm X]

/-- Arithmetic variant. -/
def QSNBoundary (U : Set X) : Prop :=
  ∀ x : X, ∃ (I : Type) (_ : Fintype I) (z : X → I → ℂ) (b : Finset I),
    EtaleCoord z x ∧ QMorphAt z x ∧ (∀ i ∈ b, z x i = 0) ∧
    ∀ᶠ y in qnhds x, y ∈ U ↔ ∀ i ∈ b, z y i ≠ 0

lemma QSNBoundary.boundary (h : QSNBoundary U) : SNBoundary U := by
  intro x
  obtain ⟨_,_,_,_,c,_,k,e⟩ := h x
  exact ⟨_,inferInstance,_,_,c,k,e.filter_mono znhds_le_qnhds⟩

end OAI.AlgebraicGeometry.ZilberPink.AG
