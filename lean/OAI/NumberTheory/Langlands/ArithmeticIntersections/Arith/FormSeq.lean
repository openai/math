module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormPole
public import Mathlib.Topology.Instances.EReal.Lemmas
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormMetricDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormMetricBip
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormMetricTensor

/-! Cauchy sequences of forms as symbols -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open Filter Topology
open scoped Ac

variable {R : Arith}

structure FormSeq (X : R.G) where
  atSeq : ℕ → Form X
  cauchy : CauchySeq atSeq

namespace FormSeq

variable {X Y : R.G}

instance : CoeFun (FormSeq X) (fun _ => ℕ → Form X) where
  coe := atSeq

def const (L : Form X) : FormSeq X :=
  ⟨fun _ => L, tendsto_const_nhds.cauchySeq⟩

variable (s : FormSeq X) (t : FormSeq Y)

def plus : FormSeq (bip X Y) :=
  ⟨fun i => (s i).bip (t i),
    by exact Form.uniformContinuous_bip.comp_cauchySeq (s.cauchy.prodMk t.cauchy)⟩

def tensor : FormSeq (X ⊗ₒ Y) :=
  ⟨fun i => (s i).tensor (t i),
    by exact Form.uniformContinuous_tensor.comp_cauchySeq (s.cauchy.prodMk t.cauchy)⟩

variable (U : Sb X)

def d : EReal := limUnder atTop (fun i => (s i).d U)

private theorem d_exists :
    ∃ a : EReal, Tendsto (fun i => (s i).d U) atTop (𝓝 a) ∧
      a ≠ ⊤ ∧ ∀ᶠ i in atTop, ((s i).d U ≠ ⊥ ↔ a ≠ ⊥) := by
  obtain ⟨n,h⟩ := EMetric.cauchySeq_iff'.mp s.cauchy ⊤ (by simp)
  have k : ∀ᶠ i in atTop, ((s i).d U ≠ ⊥ ↔ (s n).Rational U) :=
    (eventually_ge_atTop n).mono fun _ hi =>
      Form.d_ne_bot.trans (Form.rational_iff_of_edist_lt (h _ hi) U)
  by_cases hu : (s n).Rational U
  · obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete
      ((Form.lipschitz_toReal_d U).uniformContinuous.comp_cauchySeq s.cauchy)
    refine ⟨x, (EReal.tendsto_coe.mpr hx).congr' ?_, EReal.coe_ne_top _, ?_⟩
    · filter_upwards [k] with i hi
      exact EReal.coe_toReal (Form.d_ne_top _ _) (hi.mpr hu)
    · exact k.mono fun _ hi => iff_of_true (hi.mpr hu) (EReal.coe_ne_bot _)
  · refine ⟨⊥, tendsto_const_nhds.congr' ?_, bot_ne_top, ?_⟩
    · filter_upwards [k] with i hi
      exact (not_ne_iff.mp (mt hi.mp hu)).symm
    · exact k.mono fun _ hi => iff_of_false (mt hi.mp hu) (not_ne_iff.mpr rfl)

theorem d_spec :
    Tendsto (fun i => (s i).d U) atTop (𝓝 (s.d U)) ∧ s.d U ≠ ⊤ ∧
      ∀ᶠ i in atTop, ((s i).d U ≠ ⊥ ↔ s.d U ≠ ⊥) := by
  obtain ⟨a,h⟩ := s.d_exists U
  rw [d,h.1.limUnder_eq]
  exact h

theorem tendsto : Tendsto (fun i => (s i).d U) atTop (𝓝 (s.d U)) :=
  (s.d_spec U).1

theorem d_ne_top : s.d U ≠ ⊤ := (s.d_spec U).2.1

theorem d_const (L : Form X) : (const L).d U = L.d U :=
  tendsto_nhds_unique ((const L).tendsto U) tendsto_const_nhds

theorem d_eventually (h : s.d U ≠ ⊥) : ∀ᶠ i in atTop, (s i).d U ≠ ⊥ :=
  (s.tendsto U).eventually_ne h

end FormSeq
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
