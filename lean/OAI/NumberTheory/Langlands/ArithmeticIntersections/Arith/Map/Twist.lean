module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TMap.TwistBaseChange
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Place
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.PlaceAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormTransport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormInterval
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TwistAway

/-! # Transport of twists and splittings -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map

open scoped Ac

variable {R S : Arith} (m : Map R S)
  {v : R.Place} {w : S.Place} (h : m.place v = w)

theorem twist_nonneg {D : R.Twist} (h : 0 ≤ D) : 0 ≤ m.twist D := by
  simpa only [m.twist_zero] using m.twist_mono h

private theorem form_twist (D : R.Twist) :
    (m.bundle D.form.rep).form.reframe m.tg.unit.symm = (m.twist D).form := by
  rw [← m.form_bundle, Form.form_rep]
  rfl

theorem twist_deg (D : R.Twist) : (m.twist D).deg = D.deg := by
  rw [Twist.deg, ← m.form_twist, Form.deg_reframe, Bundle.deg_form]
  exact m.deg_eq _

include h

theorem twist_place (a : ℝ) : m.twist (v.twist a) = w.twist a := by
  subst w
  exact Twist.ext (m.path_place v a).symm

theorem twist_away {D : R.Twist} (d : D.Away v) : (m.twist D).Away w := by
  let X := m.bundle D.form.rep
  let Y := (m.twist D).form.rep
  have e : X.form.reframe m.tg.unit.symm = Y.form :=
    (m.form_twist D).trans (Form.form_rep _).symm
  rw [Form.reframe_eq_iff, Bundle.integral_form, Bundle.integral_form] at e
  let i : IsoA X.obj Y.obj := e.1.liftIso e.2
  have hi : X.map Y i.hom = m.tg.unit.inv := e.1.map_lift
  have hD := m.twist_nonneg d.nonneg
  have fac : Twist.inc hD = m.tc.unit.hom ≫ₐ m.c.map (Twist.inc d.nonneg) ≫ₐ i.hom := by
    apply S.unit.map_injective Y
    rw [S.unit.map_seq (m.bundle R.unit), Bundle.map_seq _ X, m.unit_hom, hi,
      m.bundle_map, Twist.map_inc, Twist.map_inc, m.g.map_aid]
    erw [Mor.aid_seq, IsoA.hom_inv]
  refine ⟨hD, fun A a b => Twist.grow_isIso_of_inc hD _ _ ?_ _⟩
  rw [fac, AF.map_seq, AF.map_seq]
  refine ((w.reduce a b).map_isIso m.tc.unit.hom_isIso).seq
    (Mor.IsIso.seq ?_ ((w.reduce a b).map_isIso i.hom_isIso))
  apply Mor.IsIso.of_seq_right _ (m.reduceIso h a b _).hom_isIso
  rw [reduceIso_hom, ← m.reduceHom_nat h]
  exact (m.c.map_isIso (d.inc_iso _ _)).seq (m.reduceIso h a b _).hom_isIso

theorem twist_split {D : R.Twist} {a : ℝ} (d : D.Split v a) :
    (m.twist D).Split w a := by
  obtain ⟨E, F, e, f, eq⟩ := d
  refine ⟨_, _, m.twist_away h e, m.twist_away h f, ?_⟩
  rw [←m.twist_add, eq, m.twist_add, m.twist_place h]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map
