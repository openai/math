module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Film.Loom

/-!
# All four corners
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cohom

open scoped Ac Topology ENNReal
open CategoryTheory.Langlands.Arrow CategoryTheory.Langlands.Prolongation Filter

namespace Film

namespace Loom

open Page Shot ArithmeticIntersections Arith

variable [Serre.Available.{0}]
  {H : Ac.{0}} [Abel H] [Measured H] [Tensor H] [TensorMeasured H]
  {R : Arith}
  {i : TFun H R.C} {t : CohomTape H} {k : Film i t}
    {d : Anchor} (L : k.Loom d) {X : H}

structure Firm where
  D : k.Node d
  l : Strut D L.A
  r : Strut D L.B
  lp : l.p = L.b.p
  rp : r.p = L.a.p
  equal (n) : D.span n + L.C.span n = L.A.span n + L.B.span n

namespace Firm
variable {L} (g : L.Firm)

theorem start (n) : L.start n = g.D.span n :=
  sub_eq_iff_eq_add.mpr (g.equal n).symm

abbrev join : AT g.D.c.F L.F :=
  AT.bipTwo g.l.f g.r.f

theorem zero (Y) : g.join.app Y ≫ₐ L.diff.app Y = 0 := by
  have hl := g.l.passes
  have hr := g.r.passes
  rw [g.lp] at hl
  rw [g.rp] at hr
  change bip.lift _ _ ≫ₐ bip.desc _ (-_) = _
  rw [bip.lift_desc,Mor.seq_neg,
    hl.compare L.a.passes hr L.b.passes g.l.le g.r.le g.equal Y, add_neg_cancel]

abbrev inj (X n) := bip.lift (g.l.run X n) (g.r.run X n)

theorem monic (X n) : (g.inj X n).Monic := by
  apply Mor.Monic.of_seq (g := bip.fst)
  rw [inj,bip.lift_fst]
  exact g.l.monic X n

theorem pose (X) :
    (g.D.c.shot X).Pose (L.shot X) (g.join.app (i X)) (g.inj X) :=
  (g.l.pose X).lift (g.r.pose X)


theorem run_zero (X n) : g.inj X n ≫ₐ L.run X n = 0 := by
  rw [inj,run,bip.lift_desc,Mor.seq_neg]
  unfold Strut.run
  rw [g.lp,g.rp,← wr_seq,← wr_seq,
    k.step_comm L.b.p L.a.p _ _ (L.B.slot n) _ (g.l.le n) (g.r.le n) (g.equal n),
    add_neg_cancel]

theorem le (S T : Sb (i X)) (n) :
    (g.inj X n).push (g.D.val S n) ≤ L.catchment S T n := by
  apply le_inf
  · rw [Mor.push_le_iff]
    intro x hx
    change bip.fst.act ((g.inj X n).act x) ∈ L.A.val S n ∧
      bip.snd.act ((g.inj X n).act x) ∈ L.B.val S n
    rw [← Mor.seq_apply, ← Mor.seq_apply,inj,bip.lift_fst,bip.lift_snd]
    exact ⟨g.l.sends S n hx,g.r.sends S n hx⟩
  · rw [← Mor.push_le_iff,← Mor.seq_push,g.run_zero]
    simp

end Firm
end Loom
end Film
end OAI.NumberTheory.Langlands.FundamentalCurve.Cohom
