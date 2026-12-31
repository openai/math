module

import OAI.NumberTheory.Langlands.BaseAmbient

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Shoot.Image
public import OAI.NumberTheory.Langlands.FundamentalCurve.UnaryPage
public import OAI.NumberTheory.Langlands.BraidDepth
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Regular
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid.Generic

/-!
# Diagonal slit criterion for smooth Lie profiles
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Shoot

open scoped Ac

open ArithmeticIntersections Arith Tower.Level
open scoped NNReal

variable [Projector] {B : Base} [B.Valid] {T : Tower B} [T.Valid] {L : T.Level}
    (m : Shoot L) (i j : ℝ)

attribute [local implicit_reducible] NNReal.toReal

variable [WindowCore]

open IsTape

lemma port_kernel {w w'} (hw : w ≤ w') (F : Profile L.K) :
    L.unary.pre (m.port i w w') ((m.hl i).kernel w' F) = (m.hl i).kernel w F := by
  apply L.D.sub.incl.injective
  rw [inclPre, (m.hl i).onWires.incl_kernel,(m.hl i).onWires.incl_kernel]
  exact (m.hl i).label.kernel_rad_pull (m.hl i).tape (m.uses i false) w.property hw _

lemma port_frame (F) {w w'} (hw : w ≤ w') (u : ℝ≥0) :
    L.unary.pre (m.port i w w' ▷ₐ _) (m.frame i j F (w',u)) = m.frame i j F (w,u) := by
  simp only [frame]
  apply L.D.sub.incl.injective
  rw [inclPre, generic_right,
    (m.hl j).onWires.incl_sections, (m.hl j).onWires.incl_sections, ← m.port_kernel i hw, inclPre]
  exact ((m.hl j).source_good.sectionLaws.sections_pull u.property (wire_core _)
    ((m.hl i).wire w).property (Bundle.integral_map ..)).symm

lemma port_frame' (F) (w : ℝ≥0) {u u'} (hu : u ≤ u') :
    L.unary.pre (_ ◁ₐ m.port j u u') (m.frame i j F (w,u')) = m.frame i j F (w,u) := by
  apply L.D.sub.incl.injective
  simp only [frame, inclPre, generic_left, (m.hl j).onWires.incl_sections]
  exact (((m.hl j).source_good.pair (m.hl j).source_good).pull_sections u.property u'.property
    (Filter.Eventually.of_forall fun _ _ =>
      ((m.hl j).label.kernel_rad_pull (m.hl j).tape (m.uses j false) u.property hu _).symm)
    (wire_core _)).symm

omit [Projector] in
lemma chip_rational [HaveBraidDepth] {q : LieQuotient T.K} (n : Shoot (lie q))
    {F : Light (lie q).K} (h : IsGroupTest F.pr.toFun) (w) :
    (B.R.ofN _).Rational ((lie q).D.sub.incl ((n.hl i).kernel w F.pr)) := by
  rw [(n.hl i).onWires.incl_kernel]
  exact ((HaveBraidDepth.atTape (n.hl i)).smooth h).regular.kernel_rat (n.hl i).label (n.hl i).tape w.property

lemma diagonal [HaveBraidDepth] {q : LieQuotient T.K} (n : Shoot (lie q))
    {F : Light (lie q).K} (h : IsGroupTest F.pr.toFun) : n.GoodFrame i j F where
  rng u hw := (lie q).unary.map_le_iff.mpr (n.port_frame i j F hw u).ge
  rng' w {_ _} hu := (lie q).unary.map_le_iff.mpr (n.port_frame' i j F w hu).ge
  rat := Filter.Eventually.of_forall (n.chip_rational i h)

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Shoot
