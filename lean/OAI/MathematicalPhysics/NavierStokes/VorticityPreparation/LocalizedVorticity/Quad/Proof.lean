module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Quad.raticFlightEstimates
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Quad.Schedule
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Quad.Dipole
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Quad.TwoCutoffKernelEstimates
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Basic
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.PocketCash


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

open Set Filter

namespace VorticityPreparation.LocalizedVorticity.Quad
open Lens Quadratic Analysis.AsymptoticField

section
variable [Scale] {p : RepresentativeSequence Cell} {r R a g s b} (h : PocketScale p r R a g s b)
include h

open LogProfile

lemma cash : Ev i, Cash (p i) := by
  have ht : Tendsto (fun i => cap (p i)) ultra atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp h.large.tendsto
  obtain ⟨A, hA⟩ : BoundedContDiffOn 6 primitive (Icc 0 2) :=
    bcOn_of_compact isCompact_Icc (fun _ _ =>
      (smooth_primitive.of_le (nat_le_infty _)).contDiffAt)
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := blob) (s := Icc 0 2) smooth_blob.continuous.continuousOn
  filter_upwards [h.pocketCash, ht.eventually Pair.paid_large,
    ht.eventually (eventually_ge_atTop area),
    ht.eventually (eventually_ge_atTop A), ht.eventually (eventually_ge_atTop B),
    h.tendsto_N.eventually (eventually_ge_atTop (interpCost 1)),
    h.tendsto_N.eventually (fee_large impulseC),
    h.tendsto_N.eventually (fee_large (shellC 3 * newtonC))]
    with i cash paid vol a b ci imp bs
  refine ⟨⟨one_le_interpCost _, ci⟩, paid, vol, hA.weaken a, fun t ht => ?_, imp, bs⟩
  rcases le_or_gt t 2 with h | h
  · exact (hB t ⟨ht, h⟩).trans b
  · rw [blob_hi h, norm_zero]
    exact area_nonneg.trans vol

lemma desk [Stroke.Theory] [Block.Theory] [Passive.Theory] [PocketCutAPI] :
    Ev i, Desk (p i) (r i) (R i) := by
  obtain ⟨d, hd, margin⟩ := h.margin
  filter_upwards [Stroke.Theory.eventual p h.toStrokeScale, Block.Theory.eventual p h.toStrokeScale,
    h.toStrokeScale.passive (by norm_num : (-0.001 : ℝ) < 0) 20,
    pocketCut h, h.tendsto_N.eventually (eventually_ge_atTop extractCost), margin,
    (scalePower_tendsto hd).eventually (eventually_ge_atTop 8), h.within, h.radius]
    with i stroke block passiveLaw cut cost hm hm' hw hr
  exact ⟨block, stroke, passiveLaw, cut, cost, hr.1, by pay [hm, hm', hw, hr.1]⟩

lemma schedule (hg : a ≤ g) :
    Ev i, ∀ t u, u - t ∈ Icc (((p i).N * (r i).speed) ^ (-1000 : ℝ)) 1 →
      ∃ S, S.a = t ∧ S.b = u ∧ Flight (p i) (r i) S := by
  filter_upwards [cash h, h.toRigScale.numbers, fair_eventually h.toRigScale,
    RigScale.delivery h.toRigScale, h.seat, h.speed] with i hc hn fair hd hr hv t u hu
  obtain ⟨L, ε, m, n, hf⟩ := fair
  let batch : Batch (p i) (r i) (r i).aperture := ⟨L, scalePower s i, ε, m, n, hf,
    ⟨by pay [hr], by pay [hn.facts, hr]⟩, by pay [hn.facts]⟩
  rw [Asymptotic.Npow_mul_left_apply] at hd
  refine batch.plan hn.good (by pay [hr]) ⟨by pay [hn.facts], ?_⟩ hd ⟨le_trans ?_ hu.1, hu.2⟩
  · pay [hn.facts]
  · change (scalePower s i ^ (10 ^ 16 : ℝ))⁻¹ ≤ _
    pay [hn.facts, hv.1, hv.2, scalePower_mono hg i]

end

public theorem proof [Stroke.Theory] [Block.Theory] [Passive.Theory] [PocketCutAPI]
    [ImpulseTheory] [Chamber.ViscousTheory] : API where
  build := by
    refine ⟨1, le_rfl, ?_⟩
    intro _ p r R a g s b h hg
    rw [one_mul] at hg
    filter_upwards [cash h, desk h, schedule h hg,
      h.tendsto_N.eventually chart_eventually]
      with i hc d plan chart reg good P hP t u hu
    obtain ⟨S, rfl, rfl, flight⟩ := plan t u hu
    have hw := chart _ good P hP
    exact ⟨_, flight.calibration_good hw,
      fun seat => d.prints seat flight hw hw.toShape.drum⟩

end VorticityPreparation.LocalizedVorticity.Quad

end

end OAI.MathematicalPhysics.NavierStokes
