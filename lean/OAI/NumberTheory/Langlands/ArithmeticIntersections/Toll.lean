module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Height
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.BraidSize
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Mechanic
public import OAI.NumberTheory.Langlands.FundamentalCurve.DiffusionTheory.DiffusionAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HeightCube
import OAI.NumberTheory.Langlands.Profile.InteractionLemmas
import OAI.NumberTheory.Langlands.LambdaLemmas
import OAI.NumberTheory.Langlands.Horizon

/-!
# Paying braid toll

Cube + pure-jump for every speaking tape. To change phases on
sparse exceptions we do not need uniqueness/compatibility of
the wave: compare heights on common phase, via the broad-width
formula itself.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open FundamentalCurve Profile Arith _root_.MeasureTheory Set Filter TimeGroup
open scoped ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsCompactLie G] {R : Arith} {P : PrimePlaces R}
  {m : PrimeMotion P G} {L M : ℝ} {t : Tape P L} {v : Tape P M}
  {l : t.Label G} {k : v.Label G}

namespace Tape.Label

theorem Phase.speaks (p : l.Phase m) (ht : t.Full) : l.Speaks m :=
  ⟨ht,_,p,.of_forall fun _ => rfl⟩

omit [Group G] [BorelSpace G] [IsCompactLie G] in
private theorem prob {a : PrimeMotion P G} (h : a.Valid) (p : Nat.Primes) :
    (a.measure p).real univ ≤ 1 := by
  by_cases hp : p ∈ a.retained
  · rw [a.measure_of_mem hp, Measure.real, a.law_eq_map p (h.measurable p).aemeasurable,
      Measure.map_apply (h.measurable p) MeasurableSet.univ, preimage_univ]
    simp
  · simp [a.measure_of_notMem hp]

theorem Speaks.common (h : l.Speaks m) (g : k.Speaks m) :
    ∃ n, l.Phase n ∧ k.Phase n := by
  obtain ⟨a,pa,ha⟩ := h.phase
  obtain ⟨b,pb,hb⟩ := g.phase
  let s := {p | p ∈ a.retained ∧ p ∈ b.retained ∧ a.h p = b.h p}
  have hs : s ∈ cosparse :=
    mem_of_superset
      (inter_mem (mem_cosparse.mpr pa.motion.sparse)
        (inter_mem (mem_cosparse.mpr pb.motion.sparse) (inter_mem ha hb)))
      fun p hp => ⟨hp.1,hp.2.1,hp.2.2.1.trans hp.2.2.2.symm⟩
  let n := a.withSet s
  have ns := mem_cosparse.mp hs
  have sa : n.retained ⊆ a.retained := fun _ hp => hp.1
  have sb : n.retained ⊆ b.retained := fun _ hp => hp.2.1
  have valid : n.Valid :=
    ⟨pa.motion.places.mono sa,ns,fun hp => pa.motion.continuous (sa hp),pa.motion.measurable⟩
  have hor : n.Horizon := by
    refine HorizonLaw.congr_sparse pa.horizon (prob pa.motion) (prob valid) ns ?_
    intro p hp
    have ps : p ∈ n.retained := not_not.mp hp
    rw [a.measure_of_mem (sa ps), n.measure_of_mem ps]
    rfl
  exact ⟨n,
    ⟨⟨pa.tape,valid,pa.label,pa.separation,sa.trans pa.subset,
       fun hp => pa.localAt (sa hp)⟩,hor⟩,
    ⟨⟨pb.tape,valid,pb.label,pb.separation,sb.trans pb.subset,
       fun hp => hp.2.2.symm ▸ pb.localAt (sb hp)⟩,hor⟩⟩

end Tape.Label

namespace PrimeMotion

/-- Exact witness for the motion (as given at Lie levels). -/
@[expose] def Voice (m : PrimeMotion P G) : Prop :=
  ∃ M, ∃ v : Tape P M, ∃ k : v.Label G, v.Full ∧ k.Phase m

namespace Voice

variable (g : m.Voice) [Ambient R] [HaveTapeTransfer] [ModesTheory.{0}]
include g

theorem affine (h : l.Speaks m) :
    HasAffineHeight l.source.height (modeEnergy m.retainedᶜ m.law) := by
  obtain ⟨_,_,_,full,p⟩ := g
  obtain ⟨_,left,right⟩ := h.common (p.speaks full)
  intro A w hw
  rw [left.affine.modeEnergy left.spectral_energy A w hw,
    ← right.affine.modeEnergy right.spectral_energy A w hw]
  exact p.affine.modeEnergy p.spectral_energy A w hw

variable [WaveTheory.{0}]

theorem waveLaw : IsLieWave m.retainedᶜ m.law m.wave := by
  obtain ⟨_,_,_,_,p⟩ := g
  exact p.spectral_energy.spectrum.isLieWave

theorem finite : FiniteOffOne m.intensity :=
  g.waveLaw.finiteOffOne.lambda

open Multiplicative

theorem reflect (b : Profile G) :
    ∫ z, b.adjoint z ∂m.intensity = ∫ z, b z ∂m.intensity := by
  unfold intensity
  rw [integral_lambda, integral_lambda]
  have e : m.wave.Ω.map (MeasurableEquiv.inv _) = m.wave.Ω := g.waveLaw.map_inv_eq
  conv_rhs => rw [← e, integral_map_equiv]
  refine integral_congr_ae (.of_forall fun z => ?_)
  change _ * b.adjoint z = Real.exp (z⁻¹.1.toAdd / 2) * b _
  rw [adjoint_apply,scale,← mul_assoc, ← Real.exp_add, Prod.fst_inv, toAdd_inv]
  rw [show z.1.toAdd / 2 + -z.1.toAdd = -z.1.toAdd / 2 by ring]
  rfl

theorem jump [DiffusionTheory] : m.wave.PureJump := by
  have law := g.waveLaw
  obtain ⟨_,_,_,full,p⟩ := g
  exact DiffusionTheory.pureJump p full law

end Voice
end PrimeMotion

namespace Tape.Label

open Analysis.Langlands

private theorem epair (A B : Profile G) :
    corr A.signal B.signal =
      (fun z => Real.exp (z.1.toAdd / 2) • A.interaction B z) := by
  ext z
  rw [smul_eq_mul,← interaction_signals,mulConv]
  symm
  rw [← integral_inv_eq_self]
  simp only [Profile.check_apply, inv_inv, corr]

variable {w : ℝ}

private theorem minus_height (ht : t.Valid) (l : t.Label G) (hw : 0 ≤ w)
    (A : Profile G) :
    ((t.T w).d (l.kernel w A)).toReal =
      -(t.mult * (l.source.height w A).toReal) := by
  rw [l.source.height_of_nonneg hw]
  change _ = -(t.mult * ((t.T w).height (l.kernel w A) / ENNReal.ofReal t.mult).toReal)
  rw [ENNReal.toReal_div, ENNReal.toReal_ofReal ht.mult_pos.le,
      mul_div_cancel₀ _ ht.mult_pos.ne', ← (ht.neutral hw).neg_height]
  simp

variable [Ambient R] [HaveTapeTransfer]

private theorem hf (h : l.Speaks m) {A : Profile G} (ok : l.StageOK w A) :
    l.source.height w A ≠ ∞ := by
  obtain ⟨_,p,_⟩ := h.phase
  exact (p.affine.finite_iff_signal ok.broad).mpr
    ((p.energy_ne_top _).mpr ok.regular)

variable [ModesTheory.{0}] [WaveTheory.{0}] [DiffusionTheory]

theorem Mechanic.toll (u : l.Mechanic) (g : m.Voice) (h : l.Speaks m) :
    l.Toll m := by
  have both {w H A B} (ok : l.BraidOK w H A B) :
      InCone m.intensity (A.interaction B) ∧
      R.deg (l.BraidCost w H A B) = t.mult * ∫ z, A.interaction B z ∂m.intensity := by
    have apart (z) : A z * B z = 0 := by
      have k : min (A z) (B z) = 0 :=
        congrArg (fun X : Profile G => X z) ok.apart
      rcases min_choice (A z) (B z) with e|e
      · rw [e.symm.trans k, zero_mul]
      · rw [e.symm.trans k, mul_zero]
    have ab : (A + B).mass < w :=
      (mass_le_mass (add_le_add_left le_add_self _)).trans_lt ok.sw.broad
    have e := g.affine h
    have a := hf h ok.single
    have b := hf h ok.sw.single
    obtain ⟨-,integrable,pair⟩ := e.wave_pureJump_disjoint g.waveLaw.cost g.jump ab a b
      (.of_forall apart)
    rw [epair] at pair integrable
    unfold PrimeMotion.intensity
    refine ⟨⟨A.interaction_nonneg B,(integrable_lambda ..).mpr integrable⟩,?_⟩
    rw [integral_lambda,← pair,← e.cube_diff ok.sw.broad (hf h ok.start) a b]
    refine (u.degree ok).trans ?_
    simp_rw [minus_height u.tape l ok.start.w0]
    rw [add_right_comm H B A]
    ring
  exact ⟨fun ok => (both ok).1,fun ok => (both ok).2⟩

end Tape.Label
end OAI.NumberTheory.Langlands.ArithmeticIntersections
