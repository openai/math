module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Artin.Tower
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GeometryQP
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Topology
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalLift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Artin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.RET
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Erasing neighborhoods

Projection to iterated towers converts the topological erasing
theorem into effaceability on affine Artin neighborhoods. RET
realizes the finite covers that witness erasing.

Then étale-locally we kill cohomology; the given point can even be
observed at a different embedding (specialize to a closed point,
kill cohomology near that point over the first embedding; étale
images are open).
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory BSD Common Sch
open scoped Analytic

namespace BSD.Plate.Artin

open Sing

section

variable {K : Type} [Field K] [IsAlgClosed K]

theorem neighborhood (X : QP K) (σ : K →+* ℂ) (x : X.space.pt σ) :
    ∃ (Y : QP K) (j : Y ⟶ X),
      Etale j.hom.scheme.left ∧ x ∈ Set.range (j.hom.app σ) ∧
      IsAffine Y.space.scheme.left ∧ Erases (Y.space.pt σ) := by
  have : CharZero K := σ.charZero
  obtain ⟨Y,j,_,h,_,e⟩ := X.space.exists_artin (X.space.support x)
  exact ⟨QP.ofAffine Y ‹_› (by rw [← Over.w j.scheme]; infer_instance),
    ⟨j⟩, (inferInstance : Etale j.scheme.left), (j.range_app_local x).mpr h, ‹_›, tower (e σ)⟩

theorem realize (X : QP K) [IsAffine X.space.scheme.left] (σ : K →+* ℂ)
    {T : Type} [TopologicalSpace T] {p : T → X.space.pt σ} (hp : IsFiniteCover p) :
    ∃ (Y : QP K) (j : Y ⟶ X) (e : Y.space.pt σ ≃ₜ T),
      Etale j.hom.scheme.left ∧ p ∘ e = j.hom.app σ := by
  obtain ⟨Y,j,⟨_,_⟩,e,he⟩ := X.space.exists_etCover σ p hp
  have : IsAffine Y.scheme.left := isAffine_of_isAffineHom j.scheme.left
  exact ⟨QP.ofAffine Y this (by rw [← Over.w j.scheme]; infer_instance),⟨j⟩,e,‹_›,he⟩

lemma via (X : QP K) (σ τ : K →+* ℂ) (x : X.space.pt τ) :
    ∃ z : X.space.pt σ, ∀ {Y : QP K} (f : Y ⟶ X), Etale f.hom.scheme.left →
      z ∈ Set.range (f.hom.app σ) → x ∈ Set.range (f.hom.app τ) := by
  obtain ⟨z,hz⟩ : ∃ z : X.space.pt σ, X.space.support x ⤳ X.space.support z := by
    have := LocallyOfFiniteType.jacobsonSpace X.space.scheme.hom
    obtain ⟨p,hp,h⟩ := nonempty_inter_closedPoints
      (Set.singleton_nonempty (X.space.support x)).closure isClosed_closure.isLocallyClosed
    rw [← range_support] at h
    obtain ⟨y,rfl⟩ := h
    exact ⟨X.space.map σ rfl y, by rw [support_map]; exact specializes_iff_mem_closure.mpr hp⟩
  refine ⟨z,?_⟩
  intro Y f _
  rw [range_app_ac, range_app_ac]
  exact hz.mem_open f.hom.scheme.left.isOpenMap.isOpen_range

omit [IsAlgClosed K] in
lemma et {X Y Z : QP K} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : Etale f.hom.scheme.left) (hg : Etale g.hom.scheme.left) :
    Etale (f ≫ g).hom.scheme.left := by
  rw [QP.comp_hom, scheme_comp, Over.comp_left]; infer_instance

end

variable {K : Type} [Field K] [IsAlgClosed K]
  {M : Type} [AddCommGroup M] [Finite M]

/-- Positive cohomology observed at σ vanishes étale locally at every point,
even observed at τ. -/
theorem erase (X : QP K) (σ τ : K →+* ℂ) (x : X.space.pt τ)
    (c : Betti (X.space.pt σ) M)
    {n : ℤ} (hn : 0 < n) (hc : (Betti (X.space.pt σ) M).Deg n c) :
    ∃ (Y : QP K) (f : Y ⟶ X), Etale f.hom.scheme.left ∧
      x ∈ Set.range (f.hom.app τ) ∧ bPull (f.hom.continuous_app σ) M c = 0 := by
  obtain ⟨z,hz⟩ := via X σ τ x
  obtain ⟨Y,j,hj,⟨y,rfl⟩,_,h⟩ := neighborhood X σ z
  obtain ⟨T,_,p,hp,⟨t,rfl⟩,hc⟩ :=
    h.kill_pos y _ hn ((bPull (j.hom.continuous_app σ) M).deg₀ hc)
  obtain ⟨Z,f,e,hf,he⟩ := realize Y σ hp
  obtain ⟨w,rfl⟩ := e.surjective t
  refine ⟨Z,f ≫ j, et hf hj,
    hz _ (et hf hj) ⟨w,congrArg (j.hom.app σ) (congrFun he.symm w)⟩,?_⟩
  rw [bPull_bPull] at hc
  rw [bPull_congr _ (((j.hom.continuous_app σ).comp hp.continuous).comp e.continuous) M
    (fun v => congrArg (j.hom.app σ) (congrFun he.symm v)),
    ← bPull_bPull e.continuous ((j.hom.continuous_app σ).comp hp.continuous),hc,map_zero]

end BSD.Plate.Artin

end OAI.NumberTheory.BirchSwinnertonDyer
