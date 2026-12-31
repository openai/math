module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.ProlongDefs
import OAI.NumberTheory.Langlands.BlochKato.GCC.Prolongation.Tabs
import OAI.NumberTheory.Langlands.BlochKato.GCC.Prolongation.Component

/-!
# Projecting realizations
-/

public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Prolongation

open WeilDegree _root_.NumberField

open Function
variable {W : Type} [Group W] [TopologicalSpace W] [GalCompact W]
    [PeriodRings] [LocalWDData]
    {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ} {A : Label p W}
    {v : FinPlace ℚ} {l : ClosureHom ℚ v.Comp}
    {L : Source v →ₜ* W}
    {G : Type} [Group G] [TopologicalSpace G]

lemma Compatible.project
    (h : Compatible ι A (.id W) l L) (r : W →ₜ* G) :
    Compatible ι A r l (r.comp L) where
  component y w hw := by
    simpa using r.continuous.mapsTo_connectedComponent 1 (h.component y w hw)
  realization {_ _ _ e} s X _ hg hs hf := by
    have hk (w : W) (h : ContinuousMonoidHom.id W w = 1) : w ∈ KF W e :=
      show w ∈ _ from (show w = 1 from h).symm ▸ (KF W e).one_mem
    obtain ⟨E, hE⟩ := h.realization s X hk hg hs
      (fun z hz => hf z (by rw [show (z : W) = 1 from hz, map_one]))
    refine ⟨E, fun y z hz => ?_⟩
    obtain ⟨b, hb⟩ := (h.lands surjective_id hk s _).mpr ⟨y, rfl⟩
    have he : r z = r b := hz.trans (congrArg r hb.symm)
    have hu := hf (z * b⁻¹) (by simp [he])
    have ha : (A.row e X).ρ z = (A.row e X).ρ b := by
      rw [← one_mul ((A.row e X).ρ b), ← hu, ← map_mul, inv_mul_cancel_right]
    rw [ha]
    exact hE y b hb


open _root_.Topology
variable [IsCompactLie G] {H : Type} [Group H] [TopologicalSpace H] [IsCompactLie H]

omit [PeriodRings] [LocalWDData]
lemma connectedConj_projection (f : G →ₜ* H) (hf : Surjective f)
    (y : H) (x : G) :
    ConnectedConj y (f x) ↔ ∃ z, ConnectedConj z x ∧ f z = y := by
  constructor
  · intro h
    obtain ⟨u, hu, rfl⟩ := h.symm
    let C := Subgroup.connectedComponentOfOne G
    let D := C.map f.toMonoidHom
    have hd : IsOpen (D : Set H) := by
      apply (f.continuous.isClosedMap.isQuotientMap f.continuous hf).isOpen_preimage.mp
      apply (D.comap f.toMonoidHom).isOpen_of_mem_nhds
      have hc : (C : Set G) ∈ 𝓝 1 := component_isOpen.mem_nhds C.one_mem
      exact Filter.mem_of_superset hc (fun g hg => ⟨g,hg,rfl⟩)
    obtain ⟨z,hz,rfl⟩ := component_le_open D hd hu
    exact ⟨z * x * z⁻¹, ConnectedConj.symm ⟨z,hz,rfl⟩, by simp⟩
  · rintro ⟨z,⟨u,hu,rfl⟩,rfl⟩
    exact ⟨f u, by simpa using f.continuous.mapsTo_connectedComponent 1 hu, by simp⟩

end OAI.NumberTheory.Langlands.BlochKato.GCC.Prolongation
