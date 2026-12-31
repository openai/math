module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleComparison
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reshape
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Line
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormTransport

/-!
# Comparison of lines under arithmetic maps
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TMap.Reshape

open scoped Ac

variable {R S : Arith} {m : TMap R S} {r : ℝ → ℝ → Prop}
  {a b c a' b' c' : ℝ} {v : Place R} {w : Place S}
  (h : m.Reshape r v w)

include h

lemma integral_line (ha : r a a') :
    (m.bundle (v.lineBundle a)).Integral (w.lineBundle a') m.tg.unit.inv ∧
    (w.lineBundle a').Integral (m.bundle (v.lineBundle a)) m.tg.unit.hom := by
  rw [← Bundle.integral_form, ← Bundle.integral_form (w.lineBundle _)]
  apply (Form.reframe_eq_iff _ _ m.tg.unit.symm).mp
  rw [← m.form_bundle, v.form_lineBundle, w.form_lineBundle, h.path ha]

lemma map_lineHomAt (ha : r a a') :
    (m.bundle (v.lineBundle a)).map (w.lineBundle a') (m.lineHomAt v w a a') = m.tg.unit.inv := by
  rw [lineHomAt, dite_eq_left (h.integral_line ha).1]
  exact (h.integral_line ha).1.choose_spec

lemma map_lineInvAt (ha : r a a') :
    (w.lineBundle a').map (m.bundle (v.lineBundle a)) (m.lineInvAt v w a a') = m.tg.unit.hom := by
  rw [lineInvAt, dite_eq_left (h.integral_line ha).2]
  exact (h.integral_line ha).2.choose_spec

/-- Comparison at the line. Underlying arrows are `lineHomAt` and `lineInvAt`. -/
def lineIso (h : m.Reshape r v w) (ha : r a a') : IsoA (m.c (v.line a)) (w.line a') where
  hom := m.lineHomAt v w a a'
  inv := m.lineInvAt v w a a'
  hom_inv := by
    apply (m.bundle (v.lineBundle a)).map_injective (m.bundle (v.lineBundle a))
    erw [Bundle.map_seq _ (w.lineBundle a'), Bundle.map_aid, h.map_lineHomAt ha,
      h.map_lineInvAt ha, IsoA.inv_hom]
  inv_hom := by
    apply (w.lineBundle a').map_injective (w.lineBundle a')
    erw [Bundle.map_seq _ (m.bundle (v.lineBundle a)), Bundle.map_aid, h.map_lineInvAt ha,
      h.map_lineHomAt ha, IsoA.hom_inv]

@[simp] lemma lineIso_hom (ha : r a a') : (h.lineIso ha).hom = m.lineHomAt v w a a' := rfl
@[simp] lemma lineIso_inv (ha : r a a') : (h.lineIso ha).inv = m.lineInvAt v w a a' := rfl

lemma cmp_line (ha : r a a') :
    m.cmp (v.lineBundle a) (w.lineBundle a') (h.lineIso ha) = m.tg.unit.symm :=
  IsoA.ext (h.map_lineHomAt ha)

lemma carries_step (ha : r a a') (hb : r b b') :
    m.c.Carries (h.lineIso ha) (h.lineIso hb) (v.step a b) (w.step a' b') := by
  by_cases hab : a ≤ b
  · apply (m.carries_iff (v.lineBundle a) (v.lineBundle b) (w.lineBundle a')
      (w.lineBundle b') ..).mpr
    erw [h.cmp_line, h.cmp_line, v.map_step hab, w.map_step ((h.le ha hb).mp hab)]
    exact m.g.carries_aid _
  · rw [Place.step, Place.step, ite_eq_right hab, ite_eq_right (mt (h.le ha hb).mpr hab)]
    exact m.c.carries_zero ..

lemma carries_lineUnit :
    m.c.Carries (h.lineIso h.zero) m.tc.unit.symm v.lineUnit.hom w.lineUnit.hom := by
  apply (m.carries_iff (v.lineBundle 0) R.unit (w.lineBundle 0) S.unit ..).mpr
  erw [h.cmp_line, m.cmp_unit, v.map_lineUnit_hom, w.map_lineUnit_hom]
  exact m.g.carries_aid _

lemma carries_lineMul (ha : r a a') (hb : r b b') (hc : r c c')
    (he : a + b = c) (he' : a' + b' = c') :
    m.c.Carries (m.tc.cmul (h.lineIso ha) (h.lineIso hb)) (h.lineIso hc)
      (v.lineMul he).hom (w.lineMul he').hom := by
  apply (m.carries_iff ((v.lineBundle a).tensor (v.lineBundle b)) (v.lineBundle c)
    ((w.lineBundle a').tensor (w.lineBundle b')) (w.lineBundle c') ..).mpr
  erw [m.cmp_tensor, h.cmp_line, h.cmp_line, h.cmp_line, v.map_lineMul_hom, w.map_lineMul_hom]
  exact m.tg.carries_lunit _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TMap.Reshape
