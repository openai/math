module

import OAI.NumberTheory.Langlands.LieInstance
import OAI.NumberTheory.Langlands.Profile.Weight
import OAI.NumberTheory.Langlands.TimeGroup.Test
import OAI.LieTheory.Langlands.Ops
public import OAI.NumberTheory.Langlands.BraidChart
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.BraidOps
public import OAI.NumberTheory.Langlands.SlotsSetup
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TransferAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Regular
public import OAI.NumberTheory.Langlands.WaveHeight
import OAI.NumberTheory.Langlands.ArithmeticIntersections.EnergyQuad
import OAI.LieTheory.Langlands.Bump

/-!
# Phase regularity toolkit
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

open LieTheory.Langlands

open FundamentalCurve Arith Profile _root_.MeasureTheory
open scoped NNReal ENNReal

variable {R : Arith} {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsCompactLie G] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
  {l : t.Label G} {m : PrimeMotion P G} (p : l.Phase m)

open Topology Filter Set

theorem button {K U : Set (TimeGroup G)} (hk : IsCompact K) (hu : U ∈ 𝓝ˢ K)
    (c : ℝ) (hc : 0 < c) :
    ∃ A : Profile G, IsGroupTest A.toFun ∧ Function.support A ⊆ U ∧
      (∀ x, A x ≤ c) ∧ (∀ᶠ x in 𝓝ˢ K, A x = c) := by
  obtain ⟨b,hb,k,s,bnd,one⟩ := exists_smooth_tsupport hk hu
  let B : Profile G := ⟨b, .of_continuous hb.continuous k, fun x => (bnd x).1⟩
  let d : ℝ≥0 := ⟨c,hc.le⟩
  let A := d • B
  refine ⟨A,⟨?_,A.hasCompactSupport⟩,?_,?_,?_⟩
  · exact hb.const_smul c
  · intro x hx
    refine s (subset_tsupport _ fun h => hx ?_)
    change c * b x = 0
    rw [h,mul_zero]
  · intro x
    exact mul_le_of_le_one_right hc.le (bnd x).2
  filter_upwards [one] with x hx
  change c * b x = c
  rw [hx,Pi.one_apply,mul_one]

namespace Phase

variable [Ambient R] [HaveTapeTransfer] [ModesTheory.{0}]
  {A B : Profile G}
include p

private def amp (A : Profile G) : TimeGroup G → ℂ := fun z => A.signal z

private theorem tuning (A : Profile G) :
    spectralEnergy (modeMeasure m.retainedᶜ m.law) (amp A) ≠ ∞ ↔ l.Regular A := by
  rw [← p.energy_ne_top,
      p.spectral_energy.eq_spectralEnergy A.signal.isSignal A.signal.nonneg]
  rfl


omit p [Ambient R] [HaveTapeTransfer] [ModesTheory.{0}] in
private theorem amp_int (A : Profile G) :
    Integrable (amp A) (TimeGroup.kappa G) :=
  A.signal.integrable.ofReal

omit p [Ambient R] [HaveTapeTransfer] [ModesTheory.{0}] [Group G] [IsCompactLie G] in
private theorem amp_add (A B : Profile G) : amp (A+B) = amp A + amp B := by
  ext1
  rw [Pi.add_apply]
  simp only [amp,signal_add,Profile.add_apply, Complex.ofReal_add]

private theorem stack (ha : l.Regular A) (hb : l.Regular B) : l.Regular (A+B) := by
  rw [← p.tuning,amp_add]
  exact spectralEnergy_add_ne_top _ (amp_int _) (amp_int _)
    ((p.tuning _).mpr ha) ((p.tuning _).mpr hb)

private theorem carve (ha : l.Regular A) (hb : l.Regular B) : l.Regular (A-B) := by
  have e : A - B + (A ⊓ B) = A := by
    ext z
    rw [Profile.add_apply,Profile.sub_apply,Profile.inf_apply]
    rcases le_total (A z) (B z) with h|h
    · rw [min_eq_left h]; simp [h]
    · rw [min_eq_right h]; simp [h]
  have d := ha.inf p.label p.tape hb
  rw [← p.tuning, show amp (A-B) = amp A - amp (A⊓B) from
    eq_sub_of_add_eq ((amp_add ..).symm.trans (congrArg amp e))]
  exact spectralEnergy_sub_ne_top _ (amp_int _) (amp_int _)
    ((p.tuning _).mpr ha) ((p.tuning _).mpr d)

omit [ModesTheory.{0}] in
private theorem dial (ha : l.Regular A) (c : ℝ≥0) : l.Regular (c • A) := by
  rw [← p.energy_ne_top, signal_smul]
  have e := p.isEnergy.smul A.signal.isSignal A.signal.nonneg c
  change l.energy (c • A.signal.toFun) ≠ ∞
  rw [e]
  exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top)
    ((p.energy_ne_top _).mpr ha)

variable [WaveTheory.{0}]

theorem regular_test (ha : IsGroupTest A.toFun) : l.Regular A := by
  have w := WaveTheory.construction p.spectral_energy.spectrum
  exact (p.tuning _).mp ((WaveTheory.cost w).finite (isGroupTest_signal ha.smooth))

open TimeGroup in
private theorem leg [DiscreteTopology G] (a b : ℝ) (g : G) {c : ℝ} (hc : 0 < c) :
    l.Regular (openLeg a b g c) := by
  let s : Set (TimeGroup G) := Prod.snd ⁻¹' {g}
  have h : s ∈ 𝓝ˢ (closure (rect a b {g})) :=
    ((isOpen_discrete _).preimage continuous_snd).mem_nhdsSet.mpr
      (closure_minimal (fun _ hz => hz.2) (isClosed_singleton.preimage continuous_snd))
  obtain ⟨A,ha,supp,_,one⟩ := button isCompact_closure_rect h c hc
  have : Finite G := finite_of_compact_of_discrete
  have e : colored a b {g} c = slab a b c ⊓ A := by
    ext z
    rw [Profile.inf_apply]
    by_cases hz : z ∈ rect a b {g}
    · have az : A z = c :=
        subset_of_mem_nhdsSet one (subset_closure hz)
      dsimp only [colored,slab]
      rw [bar_mem _ _ hz, bar_mem _ _ (show z ∈ rect a b univ from ⟨hz.1,trivial⟩),
        az,max_eq_left hc.le,min_self]
    · rw [colored,bar_notMem _ _ hz]
      refine le_antisymm (le_min (nonneg_apply ..) (nonneg_apply ..)) ?_
      by_cases he : A z = 0
      · exact inf_le_right.trans_eq he
      refine inf_le_left.trans_eq (bar_notMem _ _ fun hz' => hz ⟨hz'.1,supp he⟩)
  have reg : l.Regular (colored a b {g} c) := e.symm ▸
    (p.label.regular_slab p.tape a b c).inf p.label p.tape (p.regular_test ha)
  exact reg.congr p.label p.tape openLeg_ae_colored.symm

private theorem step [DiscreteTopology G] (h : A.OpenStep) : l.Regular A := by
  induction h with
  | zero => exact p.label.regular_zero p.tape
  | leg _ hc => exact p.leg _ _ _ hc
  | sup _ _ h k => exact h.sup p.label p.tape k

theorem mechanic [Jet.SetupAPI] (slots : l.HasSlots) : l.Mechanic where
  slots := slots
  zero := ⟨p.label.regular_zero p.tape, lowerSemicontinuous_const⟩
  add := p.stack
  inf := Regular.inf p.label p.tape
  sup := Regular.sup p.label p.tape
  sub := p.carve
  smul := p.dial
  smooth h := ⟨p.regular_test h,h.smooth.continuous.lowerSemicontinuous⟩
  step h := ⟨p.step h,h.lsc⟩
  firm := p.firm
  rational := Regular.kernel_rat p.label p.tape
  tape := p.tape
  label := p.label

end Phase

theorem BraidPrep.charts (g : l.BraidPrep) : Pleat l.IsChart where
  zero := g.zeroChart
  sup := g.supChart
  clip z U hu c hc := by
    obtain ⟨A,ha,s,b,one⟩ := button isCompact_singleton
      (show U ∈ 𝓝ˢ {z} by simpa using hu) c hc
    exact ⟨A,⟨(g.smooth ha).regular,ha.smooth.continuous⟩,s,b,by simpa using one⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label
