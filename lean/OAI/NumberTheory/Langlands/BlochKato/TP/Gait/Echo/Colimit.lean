module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.CadreRect
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Signed

/-!
# The unbounded Grip kernel
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo

open Studio

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

/-- Rectangular formula for the unbounded ideal of a seam. -/
def colimitKernel (D : Cadre K) (U : Coef) (i j : ℕ) (e : Seam K) :
    Submodule D.E.R (D.M U) :=
  ⨆ d, (D.rect U).J i j e.Grip d

variable {D : Cadre K} {U : Coef} {i j : ℕ} {e : Seam K}

lemma J_mono {E : Point} {X : Rectangular K E} (h : X.Rect)
    {te : Pole K → Pole K → Prop} : Monotone (X.J i j te) := by
  intro d d' le
  exact inf_le_inf (h.mono le) (iInf_mono fun _ => iInf_mono fun _ => iInf_mono fun _ =>
    sup_le_sup (h.mono (sub_le_sub_right le _)) (h.mono (sub_le_sub_right le _)))

lemma mem_colimitKernel (h : (D.rect U).Rect) {z : D.M U} :
    z ∈ colimitKernel D U i j e ↔ ∃ d, z ∈ (D.rect U).J i j e.Grip d :=
  Submodule.mem_iSup_of_directed _ (J_mono h).directed_le

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo
