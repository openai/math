module

public import OAI.Geometry.Langlands.Belt.Station
public import OAI.Geometry.Langlands.Belt.Wire
public import OAI.Geometry.Langlands.Belt.RaySends

/-!
# Intertwining the directional meters
-/

@[expose] public noncomputable section

namespace OAI.Geometry.Langlands.Belt

open CategoryTheory.Langlands NumberTheory.Langlands

open scoped Ac
open EBT Finish

universe u
variable [GenericKit.{u}] [VelocityKit.{u}]
variable {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable {P Q : FG C}


variable [RealizationKit.{u}] [LocalCore C] [SemTensor C] [TailTensor C]

namespace Affine
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable {L : LForm P} {M : LForm Q}
variable {f : E → L.Cell} {g : E → M.Cell} (hf : Affine f) (hg : Affine g)

theorem wire_dir (v : E) {j : Mor P Q}
    (h : ∀ x, CForm.Integral (f x).val (g x).val j) :
    Wire j (hf.meter v) (hg.meter v) := by
  have k (w : E) (t : ℝ) (ht : 0 < t) :
      CForm.Integral (CForm.advance (f 0).val ((hf.vector w).scale t))
        (CForm.advance (g 0).val ((hg.vector w).scale t)) j := by
    rw [hf.advance _ _ ht.le, hg.advance _ _ ht.le]
    exact h _
  apply Wire.of_gen (borel_eq_generateFrom_Ici ℝ).symm
  rintro _ ⟨a,rfl⟩
  constructor
  · rw [← Meter.ge_score, ← Meter.ge_score, score_meter, score_meter]
    exact ray_sends (k v) a
  · rw [Set.compl_Ici, ← neg_neg a, ← Meter.gt_negScore, ← Meter.gt_negScore,
      negScore_meter, negScore_meter]
    exact ray_sends_gt (k (-v)) (-a)

theorem dir_commute (v w : E)
    (hv : ∀ x s, CForm.Integral (f x).val (f x).val ((hf.meter v).proj s)) :
    (hf.meter v).Commute (hf.meter w) := by
  intro t _
  refine ((hf.meter v).splits_iff_proj_sends _).mpr fun s ↦ ?_
  exact Mor.sends_iff_push.mpr (hf.wire_dir hf w (fun x ↦ hv x s) t)

end Affine

end OAI.Geometry.Langlands.Belt
