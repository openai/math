module

public import OAI.NumberTheory.Langlands.EN.Print
public import OAI.Geometry.Langlands.SimilarSq
public import OAI.NumberTheory.Langlands.RayDefs
import OAI.NumberTheory.Langlands.SlideLimit
import OAI.NumberTheory.Langlands.EntropyGeoMetric
import OAI.NumberTheory.Langlands.CAT0Basic

/-! # Geometry of prints -/

public section
namespace OAI.NumberTheory.Langlands.EN.Print

open Geometry.Langlands Langlands

open _root_.Filter

variable {K : LabelKit} {C : Ac} [Tensor C] [Rows C]
    {G : Geo K} {S : LMS C} {F : SGFun K.groupoid (Row.core C)} {t : PosReal}
    (P : Print G S F t) {A : Lab K}

theorem similar (A) : SimilarSq t (P.app (A := A)) := P.dist_sq

@[simp] theorem inj (x y : State G A) : P x = P y ↔ x = y :=
  (P.similar A).injective.eq_iff

theorem continuous (A) : Continuous (P.app (A := A)) := (P.similar A).continuous

theorem closed (A) : IsClosed (Set.range (P.app (A := A))) := (P.similar A).isClosed_range

theorem convex (A) : GeoConvex (Set.range (P.app (A := A))) := (P.similar A).convex_range

theorem dist_eq (x y : State G A) : dist (P x) (P y) = √t.val * dist x y :=
  (P.similar A).dist_eq x y

theorem norm_sq (x : State G A) : dist (P x) 0 ^ 2 = t.val * dist x 0 ^ 2 := by
  simpa using P.dist_sq x 0

theorem map_interp (x y : State G A) (r) : P (interp x y r) = interp (P x) (P y) r :=
  (P.similar A).interp ..

theorem map_dilate [IsCone G] [S.Cone] (r) (x : State G A) :
    P (dilate r x) = dilate r (P x) :=
  (P.similar A).dilate (P.map_zero A) ..

theorem map_coneAdd [IsCone G] [S.Cone] (x y : State G A) :
    P (coneAdd x y) = coneAdd (P x) (P y) :=
  (P.similar A).coneAdd (P.map_zero A) ..

@[simp] theorem line_zero (A) : P.line A 0 = 0 := by simp [line]

theorem line_sq (A) : dist (P.line A 1) 0 ^ 2 = t.val * rate G A := by
  rw [line, P.norm_sq, ← rate_eq]

theorem isLine (A) : IsGeoLine (P.line A) := by
  refine .of_dist (√t.val * √(rate G A)) ?_
  intro r s; rw [line, line, P.dist_eq, dist_anchor, mul_left_comm]

theorem map_warm (x : State G A) (r) :
    P (warm x r) = slide (P.line A) (P x) r := by
  refine tendsto_nhds_unique ?_ ((P.isLine A).tendsto_interp_slide (P x) r)
  have h := (tendsto_const_nhds (x := x)).interp (tendsto_const_nhds (x := 0))
    tendsto_inv_atTop_zero
  rw [interp_zero] at h
  refine (((P.continuous A).tendsto _).comp (h.warm (tendsto_const_nhds (x := r)))).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with R hR
  have hp := zero_lt_one.trans_le hR
  have he := interp_warm x 0 0 (r*R) (inv_nonneg.mpr hp.le) (inv_le_one_of_one_le₀ hR)
  rw [warm_zero, mul_zero, zero_add, mul_left_comm R⁻¹ r,
      inv_mul_cancel₀ hp.ne', mul_one, zero_warm] at he
  rw [line, ← P.map_interp, he]; rfl

theorem parallel (x : State G A) : GeoParallel (P.line A) (P x) := by
  rw [(P.isLine A).parallel_iff zero_lt_one, ← map_warm, ← map_warm, warm_neg]

theorem pairing_map (x y : State G A) :
    pairing (P x) (P y) = t.val * pairing x y := by
  rw [pairing, pairing, P.norm_sq, P.norm_sq, P.dist_sq]
  ring

theorem pairing_line (x : State G A) (r) :
    pairing (P x) (P.line A r) = t.val * (r * lon x) := by
  rw [line, P.pairing_map, pairing_anchor]

theorem lon_busemann (x : State G A) :
    (titsEnd (P.line A)).busemann (P x) 0 = t.val * lon x := by
  have h := (P.isLine A).dist_slide_sq (P.parallel x) (P.parallel 0) 1
  rw [← P.map_warm, P.map_zero, P.norm_sq, dist_warm_zero_sq, P.norm_sq,
    P.line_zero, P.line_sq] at h
  linarith

end OAI.NumberTheory.Langlands.EN.Print
