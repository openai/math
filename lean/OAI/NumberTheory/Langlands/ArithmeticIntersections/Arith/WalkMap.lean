module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TiltMove
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AddMap.Forms
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrongTestAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormTransport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.RationalTest
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SpecVisible
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrongCuts
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TMap.TwistBaseChangeLub

/-! Realizing rational tilts before and after a map. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

namespace Map

variable {R S : Arith} (m : Map R S) {P : R.G}
variable {L M : Form P} {X : Sb P} {a : ℝ}

theorem step_map (h : L.Step M a X) :
    (m.form L).Step (m.form M) a (m.g.sub X) := by
  have d {N : Form P} (hn : N.Rational X) : (m.form N).d (m.g.sub X) = N.d X := by
    unfold AddMap.form
    erw [Bundle.d_form, ← m.subCmp_refl N.rep X,
      m.dilates.d_subCmp _ _ _ hn, EReal.coe_one, one_mul]
    rfl
  obtain ⟨D,rfl,l,u,hX,e⟩ := h
  refine ⟨m.twist D, ?_, m.form_mono l, ?_, ?_, ?_⟩
  · rw [m.deg_twist (c := 1) (fun x => by rw [one_mul, m.deg_eq]), one_mul]
  · have q := m.form_mono u
    rw [m.form_vadd] at q
    exact q
  · rwa [← Form.d_ne_bot, d hX, Form.d_ne_bot]
  · rw [d hX, d ((Form.rational_iff_of_le l X).mp hX), e, m.rk_g_sub]

end Map

theorem StrongTestAPI.of_step [HaveStepSeq] : StrongTestAPI where
  strong m v pair h := by
    refine m.strong_of_approx h fun A J hu => ?_
    obtain ⟨Q,hp,-,hw⟩ := HaveStepSeq.exists_seq v pair A J hu
    refine ⟨Q,hp,fun n x => ?_⟩
    have d := ((hw n).map _ _ m.step_map).d_bound x
    rwa [m.form_bundle, Bundle.d_form, AddMap.form, Bundle.d_form] at d

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
