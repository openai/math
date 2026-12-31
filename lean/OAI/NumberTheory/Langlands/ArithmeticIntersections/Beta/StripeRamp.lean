module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Localized
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Loomed
public import OAI.NumberTheory.Langlands.STFun.LocalTensor.SampleEmbedding
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.LayerRamp.Good.RampOrd
public import OAI.NumberTheory.Langlands.FBLMSCell
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.StripTensor

/-!
# Ordinary and sampled ramps are striped
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta

open CategoryTheory.Langlands Geometry.Langlands

open Arith Mixed
open scoped Ac

variable [GenericKit.{0}] {R : Arith} [Full R] [HaveCanSpec]
  (v : R.Place) [v.Central] [LengthComplete v.Tors] {X : R.Bundle} {t : ℝ}

private lemma stripe_strip (w : X.Cut) (ht : 0 ≤ t) :
    v.formalLat X (v.canSpec.strip 0 t X w) =
      swatch (localize v.canSpec X w) t := by
  have e := v.canSpec.move_strip (-t) 0 t X w
  rw [neg_add_cancel, zero_add] at e
  rw [← e, v.formalLat_move, Specialization.strip, v.formalLat_grow ht,
    swatch, red_localize]
  rfl

variable {u : LayerRamp X}

lemma stripes_ramp (hu : u.Good) (ht : 0 ≤ t) :
    Stripes (fun s => localize v.canSpec X (u.level s)) t
      (Finish.mk (LForm.base (v.formal X))) (spot (v.formalLat X (u.lat v t))) := by
  apply stripes ht (fun _ h₁ _ h₂ k => localize_mono _ _ (hu.anti h₁ h₂ k))
  intro y
  obtain ⟨z,rfl⟩ := (v.formalLat X).surjective y
  rw [OrderIso.le_iff_le, hu.lat_le_iff _ ht]
  exact forall₂_congr (fun s hs => by
    rw [← stripe_strip _ _ (mul_nonneg hs.1.le ht), OrderIso.le_iff_le])

variable [SlopeTensor R] [LMS.CompletionTheory.{0}]

omit [Full R] [HaveCanSpec] in
lemma asCell_ordinary (A : Row R.B) (y : v.Lat A.bdl) :
    ((v.formalRows.row A).asCell (v.formalEmbedding y.pt)).val =
      spot (v.formalLat _ y) := by
  rw [v.formalEmbedding_pt, Row.asCell_point, spot_eq]
  rfl

lemma stripes_ordinary (hu : u.Good) (ht : 0 ≤ t) (hx : 0 < X.rank) :
    Stripes (fun s => localize v.canSpec X (u.level s)) t
      (Finish.mk (LForm.base (v.formal X)))
      ((v.formalRows.row (X.row hx)).asCell (v.formalEmbedding (u.lat v t).pt)).val := by
  rw [asCell_ordinary]
  exact stripes_ramp v hu ht

variable [LMS.RevalueAPI.{0}] {v}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C] [LengthComplete C]
  [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
  {F : STFun v.Tors C} (h : F.LocalTensor)
  (e : v.Eval) (k : ∀ Y, len C (F Y) = e.length Y)

omit [Full R] [HaveCanSpec] [LengthComplete v.Tors] in
lemma asCell_sample (A : Row R.B) (y : v.Lat A.bdl) :
    (((h.rows e k).row A).asCell (h.emb e k (e.pt y))).val =
      spot (h.bl (v.formalLat _ y)) := by
  rw [h.emb_pt, Row.asCell_point, spot_eq]
  rfl

lemma stripes_sample (hu : u.Good) (ht : 0 ≤ t) (hx : 0 < X.rank) :
    Stripes (fun s => v.canSpec.spGen h.toLocalExact X (u.level s)) t
      (Finish.mk (LForm.base (h.fb (v.formal X))))
      (((h.rows e k).row (X.row hx)).asCell (h.emb e k (u.pt e hx t))).val := by
  rw [LayerRamp.pt, asCell_sample]
  simpa only [sample_localize] using! (stripes_ramp v hu ht).sample h.toLocalExact

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta
