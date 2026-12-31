module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Local
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.PlaceLen
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Deg
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.Sb.Prod

/-!
# Windows and lengths under basic combinations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Arith
open scoped Ac

variable {R : Arith} (v : R.Place) (a b : ℝ)

namespace Win

variable {X : R.Bundle}

theorem strict :
    StrictMono (fun s : Win v a b X => v.len s.obj) :=
  fun _ _ h => (div_lt_div_iff_of_pos_right v.weight_pos).mpr (R.deg_strictMono h)

theorem le (s : Win v a b X) : v.len s.obj ≤ width a b * X.rank := by
  refine ((strict v a b).monotone (le_top (a := s))).trans_eq ?_
  rw [show X.rank = R.rk X.obj from (R.rank_iso X.iso).symm, ← v.len_reduce,
    Place.len, R.deg_top]
  rfl

theorem nonneg (s : Win v a b X) : 0 ≤ v.len s.obj :=
  v.len_nonneg _

end Win

private theorem push {X Y : R.C} (e : IsoA X Y) (s : Sb Y) :
    v.len (e.inv.push s).obj = v.len s.obj :=
  congrArg (· / _) (R.deg_push_of_monic e.inv_monic s)

namespace ampWin

variable (Z X : R.Bundle)

theorem length (s) :
    v.len (ampWin v a b Z X s).obj = Z.rank * v.len s.obj := by
  rw [ampWin, push, show Z.rank = R.rk Z.obj from (R.rank_iso Z.iso).symm, ← v.len_tensor]
  exact congrArg (· / _) (R.deg_range_of_monic ((R.exact_left _).map_monic s.incl_monic))

theorem top :
    ampWin v a b Z X ⊤ = ⊤ := by
  unfold ampWin
  rw [AF.sub_top, Mor.push_top, (IsoA.inv_epic _).range]

theorem bot :
    ampWin v a b Z X ⊥ = ⊥ := by
  unfold ampWin
  rw [AF.sub_bot, Mor.push_bot]

theorem inf (s s') :
    ampWin v a b Z X (s ⊓ s') =
      ampWin v a b Z X s ⊓ ampWin v a b Z X s' := by
  unfold ampWin
  rw [(R.exact_left _).sub_inf, (IsoA.inv_monic _).push_inf]

theorem sup (s s') :
    ampWin v a b Z X (s ⊔ s') =
      ampWin v a b Z X s ⊔ ampWin v a b Z X s' := by
  unfold ampWin
  rw [(R.exact_left _).sub_sup, Mor.push_sup]

end ampWin

namespace bipWin

variable (X Y : R.Bundle)

theorem length (s t) :
    v.len (bipWin v a b X Y s t).obj = v.len s.obj + v.len t.obj := by
  rw [bipWin, push, ← v.len_bip]
  have h := R.deg_range_of_monic (bip.monic_map s.incl_monic t.incl_monic)
  rw [bip.range_map, Sb.range_incl, Sb.range_incl] at h
  exact congrArg (· / _) h

theorem top :
    bipWin v a b X Y ⊤ ⊤ = ⊤ := by
  unfold bipWin
  rw [Sb.prod_top_top, Mor.push_top, (IsoA.inv_epic _).range]

theorem bot :
    bipWin v a b X Y ⊥ ⊥ = ⊥ := by
  unfold bipWin
  rw [Sb.prod_bot_bot, Mor.push_bot]

theorem inf (s s' t t') :
    bipWin v a b X Y (s ⊓ s') (t ⊓ t') =
      bipWin v a b X Y s t ⊓ bipWin v a b X Y s' t' := by
  unfold bipWin
  rw [Sb.prod_inf, (IsoA.inv_monic _).push_inf]

theorem sup (s s' t t') :
    bipWin v a b X Y (s ⊔ s') (t ⊔ t') =
      bipWin v a b X Y s t ⊔ bipWin v a b X Y s' t' := by
  unfold bipWin
  rw [Sb.prod_sup, Mor.push_sup]

end bipWin

/-- Specialization commutes with left amplification and binary sum. -/
structure SpecWin (m : Specialization v) : Prop where
  amp (Z X : R.Bundle) c :
    m.sp a b (Z.tensor X) ((tLeft Z.gen).sub c) =
      ampWin v a b Z X (m.sp a b X c)
  bip (X Y : R.Bundle) c d :
    m.sp a b (X.bip Y) (c.prod d) =
      bipWin v a b X Y (m.sp a b X c) (m.sp a b Y d)

class HaveSpecWin : Prop where
  laws {R : Arith} (v : R.Place) {a b : ℝ} (m : Specialization v) [m.Good] :
    a ≤ b → SpecWin v a b m

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
