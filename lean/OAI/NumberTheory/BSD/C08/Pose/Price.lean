module

public import OAI.NumberTheory.BSD.C08.Pose.Root
import OAI.NumberTheory.BSD.C03.Strict

/-!
# Charging a pose

Interval identification preserves degrees (relative to the lower endpoint,
with its **ambient** price). The real price identity is stated on good cuts.
Also the correspondence between generic and arithmetic preimages.
-/

public section

open OAI.NumberTheory.ShaFiniteness Stage Obj Function

namespace OAI.NumberTheory.BSD.AC.Bundle.Pose

variable {A : AC} {B X : A.Bundle} (P : B.Pose X)

@[simp] theorem good_pre (U : X.Cut) : B.Good (P.pre U) ↔ X.Good U := by
  rw [pre, P.π.good_comap_iff P.fiber_surjective, P.ι.good_map_iff P.fiber_injective]

theorem good_lo : B.Good P.lo := (P.good_pre ⊥).mpr X.good_bot

theorem good_hi : B.Good P.hi := (P.good_pre ⊤).mpr X.good_top

theorem good_part {V : B.Cut} (h : B.Good V) : X.Good (P.part V) :=
  (h.map P.π).comap P.ι

theorem price_pre {U : X.Cut} (h : X.Good U) :
    B.price (P.pre U) = B.price P.lo + X.price U := by
  rw [pre, P.π.price_comap P.surjective (h.map P.ι), ker_π,
      P.ι.price_map P.strict P.injective]

theorem price_hi : B.price P.hi = B.price P.lo + X.mass := by
  rw [hi, P.price_pre X.good_top, X.price_top]

theorem deg_pre (U : X.Cut) :
    B.deg (P.pre U) = B.deg P.lo + X.deg U := by
  rw [pre, P.π.deg_comap P.surjective, ker_π, P.ι.deg_map P.strict P.injective]

theorem deg_pre' (U : X.Cut) :
    B.deg (P.pre U) = ↑(B.price P.lo) + X.deg U := by
  rw [deg_pre, P.good_lo.deg_eq]

theorem generic_pre (U : X.obj.Cut) :
    B.generic (P.obj.pre U) = P.pre (X.generic U) := by
  rw [pre, ← P.ι.generic_map, ← P.π.generic_comap]
  rfl

theorem generic_part (V : B.obj.Cut) :
    X.generic (P.obj.part V) = P.part (B.generic V) := by
  change _ = P.ι.fiber.comap (P.π.fiber.map _)
  rw [← P.π.generic_map, ← P.ι.generic_comap]
  rfl

theorem generic_lo : B.generic P.obj.lo = P.lo := by
  rw [Obj.Pose.lo, generic_pre, X.generic_bot, pre_bot]

theorem generic_hi : B.generic P.obj.hi = P.hi := by
  rw [Obj.Pose.hi, generic_pre, X.generic_top, pre_top]

theorem sat_pre {U : X.Cut} (h : X.Good U) :
    B.sat (P.pre U) = P.obj.pre (X.sat U) := by
  rw [pre, P.π.sat_comap (h.map P.ι), P.ι.sat_map P.strict P.injective]
  rfl

theorem sat_lo : B.sat P.lo = P.obj.lo := by
  rw [lo, P.sat_pre X.good_bot, X.sat_bot, Obj.Pose.pre_bot]

theorem sat_hi : B.sat P.hi = P.obj.hi := by
  rw [hi, P.sat_pre X.good_top, X.sat_top, Obj.Pose.pre_top]

end OAI.NumberTheory.BSD.AC.Bundle.Pose
