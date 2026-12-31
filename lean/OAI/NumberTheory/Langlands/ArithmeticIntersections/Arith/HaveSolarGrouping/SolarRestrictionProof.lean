module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SolarGrouping
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SystemRestrictionProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.CanSpecGroups
import OAI.NumberTheory.Langlands.PrismSandwich
import OAI.NumberTheory.Langlands.BTIntervalCompleteness

/-!
# Solar specialization and grouping

Restriction to a sector intertwines specialization on strips. The sandwich
description of specialization uses only order/lattice operations with strips,
all of which descend to sectors.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
open scoped Ac

public theorem HaveSolarGrouping.proved : HaveSolarGrouping where
  groups R _ _ _ := by
    let : SystemGrouping R := SystemGrouping.of_grouping
    refine { res_canSun := ?_ }
    intro u v h A x
    suffices z : (v.canSpec.prismSystem A).Sandwich (A.toScore x).toScore
        ⟨u.res v (u.canSpec.app x)⟩ from
      congrArg Weight.val (z.sends.unique (v.canSpec.sends_app x))
    have strip {a b : ℝ} (hab : a ≤ b) (y) :
        u.res v ((u.canSpec.prismSystem A).strip a b y).val =
          ((v.canSpec.prismSystem A).strip a b y).val := by
      rw [u.canSpec.strip_prismSystem A hab, v.canSpec.strip_prismSystem A hab,
        h.system.res_pt, Specialization.strip, Specialization.strip,
        h.system.resLat_grow, h.canSpec]
    have mono : Monotone (u.res v (A := A)) :=
      fun p q pq => sup_eq_right.mp (by rw [← h.system.res_sup, sup_eq_right.mpr pq])
    have := BTMetric.rankCC (u.Total A)
    have san := (u.canSpec.sends_app x).sandwich
    constructor
    · intro a b hab
      have k := mono (Weight.val_le.mpr (san.lo hab))
      rw [strip hab.le, Weight.val_sup, Weight.val_shift, Weight.val_zero, h.system.res_sup,
        h.system.res_shift, h.system.res_zero] at k
      exact k
    · intro a b hab
      have k := mono (Weight.val_le.mpr (san.hi hab))
      rw [strip hab.le, Weight.val_inf, Weight.val_sup, Weight.val_shift, Weight.val_shift,
        Weight.val_zero, h.system.res_inf, h.system.res_sup, h.system.res_shift, h.system.res_shift,
        h.system.res_zero] at k
      exact k

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
