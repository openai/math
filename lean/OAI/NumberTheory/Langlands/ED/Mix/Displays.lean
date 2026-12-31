module

public import OAI.NumberTheory.Langlands.ED.Mix.Elevates
import OAI.NumberTheory.Langlands.SatArrow

/-! # Displaying intervals in new coordinates -/

public section

namespace OAI.NumberTheory.Langlands.ED.Mix
open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith}

structure Displays (Y : Patch R) (x : Y.V.Cut) (V : R.Bundle) (L H : V.Cut) : Prop where
  rank : R.rank H.obj = Y.rank
  degree : V.d H = Y.d
  le : x ≤ Y.u → L ≤ H
  budget {p h f} : IntervalBudget Y.V x Y.u p h f → IntervalBudget V L H p h f

namespace Displays

variable {Y : Patch R} {x : Y.V.Cut} {V W : R.Bundle} {L H : V.Cut}

theorem refl : Displays Y x Y.V x Y.u :=
  ⟨rfl,rfl,id,id⟩

theorem transport (d : Displays Y x V L H) (i : IsoA V.obj W.obj) :
    Displays Y x W ((V.mapIso W i).hom.push L) ((V.mapIso W i).hom.push H) := by
  let g := (V.mapIso W i).hom
  have im : g.Monic := (V.mapIso W i).hom_monic
  have ip : g.Epic := (V.mapIso W i).hom_epic
  have r U : R.rank (g.push U).obj = R.rank U.obj := (len _).sb_push_monic im _
  have e U : W.d (g.push U) = V.d U := V.d_push_sat W i.hom_isIso.satMono _
  have rat U (hr : V.Rational U) : W.Rational (g.push U) :=
    Bundle.d_ne_bot.mp (by rw [e]; exact Bundle.d_ne_bot.mpr hr)
  refine ⟨(r _).trans d.rank, (e _).trans d.degree, fun h => g.push_mono (d.le h), ?_⟩
  intro p h f k
  have t := d.budget k
  refine ⟨g.push_mono t.le, rat _ t.low, rat _ t.high, (r _).trans_le t.rank, ?_⟩
  intro U h₁ h₂
  rw [← ip.push_pull U, e, r]
  exact t.cost _ (g.push_le_iff.mp h₁) ((g.pull_mono h₂).trans_eq (im.pull_push _))

end Displays
end OAI.NumberTheory.Langlands.ED.Mix
