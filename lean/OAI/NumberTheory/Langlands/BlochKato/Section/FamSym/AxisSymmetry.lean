module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Symmetry
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.AxisAPI
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Regular
public import OAI.NumberTheory.Langlands.Degree.EnergyAPI

/-!
# Axis degrees and symmetry
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

namespace FamSym

open Filter Topology

variable {D : DivSys} {F : Fam D} (σ : F.Aut)

@[simp] theorem good_generic (x) : F.Good (σ.generic x) ↔ F.Good x := by
  rw [Fam.Good,Fam.Good,actual_generic]
  refine and_congr Iff.rfl (forall_congr' fun i => ?_)
  rw [← σ.charge _ _ x,model_free]

@[simp] theorem axisLimit (M i x) :
    (σ.model M).axisLimit i (σ.generic x) = M.axisLimit i x := by
  have e : σ.generic '' {z | F.Good z} = {z | F.Good z} := by
    ext z
    obtain ⟨y,rfl⟩ := σ.generic.surjective z
    rw [σ.generic.injective.mem_set_image, Set.mem_ofPred, Set.mem_ofPred,good_generic]
  have h := σ.isometry_generic.isEmbedding.map_nhdsWithin_eq {z | F.Good z} x
  rw [e] at h
  rw [Fam.Model.axisLimit, ← h]
  rw [← limsup_comp]
  simp [Fam.Model.axisLimit, Function.comp_def]

variable [Fam.AxisAPI] [F.Sound]

theorem axis (M i x) :
    (σ.model M).axis i (σ.generic x) = M.axis i x := by
  rw [F.ax.axis_limit,F.ax.axis_limit,axisLimit]

theorem regular_generic [Degree.EnergyAPI.{0}] (x) :
    F.Regular (σ.generic x) ↔ F.Regular x :=
  forall_congr' fun i =>
    Degree.regular_iso _ _ _ σ.rk_generic (by simpa using σ.axis F.free i) x

end FamSym

end OAI.NumberTheory.Langlands.BlochKato.Section
