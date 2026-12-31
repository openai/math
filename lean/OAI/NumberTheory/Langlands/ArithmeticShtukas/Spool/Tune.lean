module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.FocusSlopeAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.OptimizationAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Drop
import OAI.NumberTheory.Langlands.ArithmeticIntersections.TurnProfit

/-! Focusing slots are sharp along all translates. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool

open Filter ArithmeticIntersections

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G]

variable {R : Arith} [R.Ambient] {P : PrimePlaces R}
variable {k : KernelSource R G} {s : Sample P G} {m w e : ℝ}

/-- Suitable focusing slot. -/
structure Tuned (k : KernelSource R G) (e w : ℝ) (f : Profile G) : Prop where
  mass_pos : 0 < f.mass
  fit : f.mass ≤ w
  slim : f.mass ≤ e * w
  rational (z : TimeGroup G) : (k.T w).Rational (k.ker w (f.right z))
  profit (z : TimeGroup G) :
    ((k.T w).drop (k.ker w (f.right z))).dPlus (w * z.scale) ≤
    k.mult * f.mass * e^2 * (w * z.scale)

theorem eventually_tuned [KernelAPI] [OptimizationAPI] [FocusSlopeAPI]
    (hk : k.Good s m) (hw : 0 < w) (he : 0 < e) :
    ∀ᶠ f in k.focusing w 1, Tuned k e w f := by
  have ha := k.aims_focusing w 1
  have hc := hk.concentration ha hw tendsto_const_nhds
  simp only [TimeGroup.scale_one, mul_one, id_eq] at hc
  have hp : 0 < k.mult * e^2 * w := mul_pos (mul_pos hk.source.mult_pos (pow_pos he _)) hw
  filter_upwards [ha.mass_pos, ha.mass.eventually_le_const hw,
    ha.mass.eventually_le_const (mul_pos he hw), ha.rational hk.toRankLaws hw tendsto_const_nhds,
    hc.eventually_le_const hp] with f hf fit slim h low
  simp only [id_eq] at h hf
  have act := fun z => hk.optimizerLaws.dPlus_drop_act (hk.sectionLaws.core_ker hw.le f) h z w
  refine ⟨hf, fit, slim, ?_, ?_⟩
  · intro z
    rw [← hk.sectionLaws.act_ker hw.le]
    exact (act z).1
  · intro z
    rw [← hk.sectionLaws.act_ker hw.le, mul_comm w, (act z).2, h.dPlus_drop]
    rw [KernelSource.residue_eq h] at low
    refine le_trans (mul_le_mul_of_nonneg_left ((h.quotBundle.dPlus_le_dAbs w).trans
      ((div_le_iff₀ hf).mp low)) z.scale_pos.le) ?_
    exact le_of_eq (by ring)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool
