module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage.SpaceCast
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Space.Analytic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Scene
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.SmoothCube

/-!
# Analytic test on points
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage


open BSDSpec.RegImage BSD.Common BSD.Plate
open AlgebraicGeometry Filter
open scoped BSD.Common.Analytic

variable {R : Type} [CommRing R]

variable (X : Sch R) [Smooth X.scheme.hom]
  [IsSeparated X.scheme.hom] [QuasiCompact X.scheme.hom]
  (r : R →+* ℂ) {m n : ℕ}

theorem plot_iff (φ : (Fin n → ℂ) → X.pt r) (x) :
    (space X).Plot r φ x ↔ (Salon _).HolAt (X.scene r) φ x := by
  rw [X.holAt_iff_analytic]
  constructor
  · rintro ⟨A,k,a,p,i,h,ha,hφ⟩
    exact (Sch.analyticPtAt_family p i h ha).congr (.symm hφ)
  · rintro ⟨p,hp⟩
    exact ⟨_,_,_,p,Sch.analyticEval x,fun _ => rfl,fun f => f.property,hp.symm⟩

theorem smoothPlot_iff (g : (Fin n → ℝ) → X.pt r) :
    (space X).SmoothPlot r g ↔ (Sing.boxRoom n).Smooth (X.scene r) g := by
  constructor
  · intro h x
    obtain ⟨m,f,φ,hφ,hf⟩ := h x
    have hs : (Sing.boxRoom n).SmoothAt (Salon (Fin m → ℂ)) f x :=
      Stage.smoothAt_room_iff.mpr (hf.mono (fun _ h => h.1))
    exact (hs.trans ((plot_iff X r _ _).mp hφ).smooth).congr
      (hf.mono (fun _ h => h.2.symm))

  · intro h x
    obtain ⟨ψ,φ,hc,-⟩ := (X.scene r).exists_chart (g x)
    refine ⟨_,ψ ∘ g,φ,(plot_iff X r _ _).mpr hc.hol_inv, ?_⟩
    exact (Stage.smoothAt_room_iff.mp ((h x).trans hc.smooth)).and
      ((h x).continuousAt.eventually (hc.left.mono (fun _ h => h.symm)))

theorem smoothCube_iff (c : Sing.Box n → X.pt r) :
    (space X).SmoothCube r c ↔ Sing.SmoothCube (X.scene r) c :=
  exists_congr (fun _ =>
    and_congr (smoothPlot_iff X r _) (Iff.intro (fun h x => congrFun h x) funext))

theorem analyticOpen {U : Set (X.pt r)} (h : IsOpen U) :
    (space X).AnalyticOpen r U := by
  intro _ φ y hy hφ
  exact ((plot_iff X r _ _).mp hφ).smooth.continuousAt.eventually (h.mem_nhds hy)

theorem witness_of_bc (p : ℤ) (v : (Sing.Box n → X.pt r) → ℂ)
    (w : (space (X.bc r)).FWitness (.id ℂ) p v) :
    (space X).FWitness r p v := by
  obtain ⟨Y,hY,j,w⟩ := w
  refine ⟨Y,hY,j,fun y => ?_⟩
  obtain ⟨U,hy,hu,L,hl,h⟩ := w y
  have : Smooth (X.bc r).scheme.hom :=
    CategoryTheory.MorphismProperty.of_isPullback (P := @Smooth) (X.isPullback_bc r) inferInstance
  have : IsSeparated (X.bc r).scheme.hom :=
    CategoryTheory.MorphismProperty.of_isPullback (P := @IsSeparated) (X.isPullback_bc r) inferInstance
  have : QuasiCompact (X.bc r).scheme.hom :=
    CategoryTheory.MorphismProperty.of_isPullback (P := @QuasiCompact) (X.isPullback_bc r) inferInstance
  exact ⟨U,hy,hu,L,hl,fun g hg => h g ((smoothPlot_iff _ _ _).mpr
    ((smoothPlot_iff X r g).mp hg))⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage
