module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Shoot.Screening
public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveBoxes
import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Conclusion
import OAI.NumberTheory.Langlands.BaseAmbient
import OAI.NumberTheory.Langlands.OrbitsPlaceLabel

/-!
# Conclusion of the arithmetic box construction
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox

open ArithmeticIntersections Arith Tower.Level

private lemma site_ext {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K] {a b : Site K}
    (d : a.D = b.D) (v : a.vol = b.vol) (l : a.lam = b.lam) (p : a.period = b.period) :
    a = b := by
  cases a; cases b; cases d; cases v; cases l; cases p; rfl

variable [Projector] {B : Base} [B.Valid] {T : Tower B} [T.Valid]

lemma site_eq_here (m : Shoot (Tower.Level.full : T.Level)) :
    m.site = here m.χ.asPlacePt := by
  refine site_ext rfl rfl rfl ?_
  have h := m.χ.asPlacePt.rational_eq_label
  exact congrArg Place.period h.symm

theorem arithmetic_boxes [HaveAtlas] [HaveTiltTrick] [RectangleTheory] [JetLevelAPI] :
    HaveBoxes := by
  refine { towerContactBoxes := ?_ }
  intro B _ T _
  apply boxes_of_sources
  intro x
  obtain ⟨m,h⟩ := Shoot.exists_shoot x.asCompactPt
  have e : m.site = here x := by rw [site_eq_here,h]
  rw [← e]
  exact m.source

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
