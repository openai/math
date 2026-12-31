module

public import OAI.NumberTheory.Langlands.Profile.Fee

/-! Framing a lag window. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool

open _root_.MeasureTheory TimeGroup

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G]

structure Cup (G : Type) [TopologicalSpace G] where
  rim : Set (TimeGroup G)
  hot : Set (TimeGroup G)
  opened : IsOpen rim
  nonempty : rim.Nonempty
  bounded : IsCompact (closure rim)
  compact : IsCompact hot
  inside : hot ⊆ rim
  height : ℝ
  fill : ℝ
  pos : 0 < fill
  slack : fill < height

namespace Cup
variable (c : Cup G)

def poured : Profile G :=
  .strip c.opened.measurableSet c.bounded ⟨_,(c.pos.trans c.slack).le⟩

def Full (e : ℝ) : Prop :=
  (1 - e) * c.poured.mass < c.fill * (kappa G).real (interior c.hot)

variable [SecondCountableTopology G]

set_option backward.isDefEq.respectTransparency.types false in
theorem mass_poured : c.poured.mass = c.height * (kappa G).real c.rim := by
  unfold Profile.mass
  rw [poured, Profile.coe_strip, integral_indicator c.opened.measurableSet, setIntegral_const,
    smul_eq_mul, mul_comm]
  rfl

theorem mass_pos : 0 < c.poured.mass := by
  rw [mass_poured]
  exact mul_pos (c.pos.trans c.slack)
    (ENNReal.toReal_pos (c.opened.measure_pos _ c.nonempty).ne'
      (measure_mono subset_closure |>.trans_lt c.bounded.measure_lt_top).ne)

end Cup
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool
