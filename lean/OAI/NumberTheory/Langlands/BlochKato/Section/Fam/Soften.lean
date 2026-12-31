module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.PotScene
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Dense
import OAI.NumberTheory.Langlands.Surplus
import OAI.NumberTheory.Langlands.Concave.MoreauMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ApartBasic
import OAI.NumberTheory.Langlands.ScoreComplete

/-!
# Jointly regular score approximation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

open _root_.Filter _root_.Topology ArithmeticIntersections.Packet

namespace Fam

variable {D : DivSys} {F : Fam D} [Scene F]
variable [F.Sound] [AxisAPI] [RRAPI] [Degree.EnergyAPI.{0}] [Degree.GridAPI.{0}]

/-- Both free potentials have finite slope. -/
def BothSmooth (x : Score2 F.Generic) : Prop := ∀ i, (F.free.pot i).Regular x

/-- Symmetry-preserving regularizer. -/
def soften (t : ℝ) (x : Score2 F.Generic) :=
  (F.free.pair.mix 1 1).prox t x

variable {x y : Score2 F.Generic} {t : ℝ}

theorem soften_fixed (ht : 0 < t) (g : Sym) (hx : g • x = x) :
    g • soften t x = soften t x := by
  have C : (F.free.pair.mix 1 1).Carries (F.free.pair.mix 1 1) (g • ·) := by
    refine ⟨fun _ _ => (Score2.dist_smul ..).le, ?_, ?_⟩
    · rw [DegreePair.mix_dom]
      intro x h
      exact ⟨(F.free_sym_mem false g x).mpr h.1, (F.free_sym_mem true g x).mpr h.2⟩
    · intro x _
      rw [DegreePair.mix_apply _ zero_lt_one zero_lt_one,
        DegreePair.mix_apply _ zero_lt_one zero_lt_one]
      rw [show F.free.pair.h = F.free.pot false from rfl,
        show F.free.pair.v = F.free.pot true from rfl, F.free_sym, F.free_sym]
  exact C.fixed_prox ht hx

theorem apart_soften (ht : 0 < t) (h : Apart x y) :
    Apart (soften t x) (soften t y) :=
  (h.symm.imp (soften_fixed ht)).symm.imp (soften_fixed ht)

omit [Scene F] in
theorem soften_tendsto (x : Score2 F.Generic) :
    Tendsto (fun t => soften t x) (𝓝[>] 0) (𝓝 x) :=
  Concave.tendsto_prox_zero_of_closure _ (by rw [DegreePair.mix_dom]; exact F.free.dense_pair x)

omit [Scene F] [AxisAPI] in
theorem BothSmooth.dilate (h : F.BothSmooth x) (t : ℝ) : F.BothSmooth (dilate t x) := by
  intro i
  obtain ⟨s,h⟩ := h i
  rw [Score2.dilate_eq]
  refine ⟨s, (F.free.slopeFacts i).map h ?_ rfl⟩
  exact fun _ _ h => mul_le_mul_of_nonneg_left h (le_max_right ..)

variable [ReserveAPI]

omit [Scene F] [Degree.EnergyAPI] [Degree.GridAPI] in
theorem soften_joint (ht : 0 < t) (x : Score2 F.Generic) :
    F.BothSmooth (soften t x) := by
  have fin : F.free.FiniteChi := by rw [Model.FiniteChi, F.ax.chi_free]; simp
  obtain ⟨a,b⟩ := ((Model.hasReserve_chi fin).error.regular_iff zero_lt_one zero_lt_one).mp
    ((F.free.pair.mix 1 1).regular_prox ht x)
  exact fun | false => a | true => b

end Fam

end OAI.NumberTheory.Langlands.BlochKato.Section
