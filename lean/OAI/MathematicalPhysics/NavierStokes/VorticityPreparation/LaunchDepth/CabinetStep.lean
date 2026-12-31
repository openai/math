module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.CabinetEncore
public import OAI.Analysis.Harmonic.SolidHarmonic.Theory
public import OAI.Analysis.Harmonic.SolidHarmonic.NearlyInternalCalculus
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.StationProof
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.PotentialSynthesis.HarmonicSynthesis
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.AsymptoticSynthesis.Playback
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Wind.Play.Pulse
import OAI.Analysis.AsymptoticField.SeparatedParameters.Separated
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Wind.TwoRoomGeometry

/-! # A compatible pair of pulses: construction

This time we want synthesis both upstairs (real) and downstairs
(Colombeau). But we need not lift: we already have a common motion
(twin). So we go straight to synthesis playback (`ready`). We use a
workspace set by cash 80000, a time cost covering cash 90000, and we
reserve the device error scaled up by cash 100000. Thus, as soon as we
have the actual venue and it has budget for this rapid error, we can use
the real pulse as well. Importantly we have a *permit*: we're free to
reorient, resize and retime the pulse in the ranges specified there.

In `stock` we use the common pulse to provide an `Encore` (sharp deck
and ratio) and accompanying `Record` (real performance and required
allowance) along with the kit.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.IncompressibleFlow.VolumePreserving OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace VorticityPreparation.LaunchDepth

open Analysis.AsymptoticField Asymptotic.Wind LayerGeneration LocalizedVorticity.Lens Filter
open scoped FastCol FastVector

open PotentialSynthesis (Device synthExp)

private theorem permit
    {b : TierBudgets} {o : Booth} {T : VortexWinding.Twin} {G : Motion} {w}
    {r U N H L ε Q : ℝ} (hap : Aperture b o)
    (hu : U = 3 * (b.tierBudget 80000) ^ 2) (hh : b.tierBudget 90000 ≤ H)
    (hr : 0 < r) (hrn : r ≤ N) (hn : N ≤ b.tierBudget 30000)
    (hq : b.tierBudget 90000 ≤ Q) (hq' : Q ^ 1000 ≤ b.tierBudget 100000)
    (hc : L * H ^ synthExp ≤ Q) (he : 0 ≤ ε) (he' : b.tierBudget 100000 * ε ≤ o.ε)
    (hi : Device.Input r N T.sail) (hs : Device.Spec synthExp r U N H L ε T.sail G w) :
    Permit b o Q⁻¹ T G where
  move := hs.move
  endpoint := hs.endpoint
  dress O _ _ _ hR hR' hR'' dur := by
    subst U
    refine EventAPI.dress O hap.toGood hi hs hR ((b.pos _).trans_le hh) he
      ?_ ?_ ?_ hc ?_ ?_ dur ?_ ?_ ?_ ?_ (hap.cost.symm ▸ hq') (by rwa [hap.cost])
    all_goals payfund [hap.harmonic, hap.support, hap.radial, hR, hR', hR'', hr, hrn, hn, hq, hh]

section
variable [Scale]

private theorem represents_three : Represents (fun _ => 3)
    (3 : 𝓡) := by simpa using Represents.natCast 3

private theorem ev_le {s : RepresentativeSequence ℝ} {a b : ℝ} (hs : s ≼ scalePower a) (hab : a < b) :
    Ev i, s i ≤ scalePower b i :=
  (hs.lt_scalePower hab).mono fun _ hi => (le_abs_self _).trans hi.le

private theorem matched [HarmCol] {a h r m q G} {g : AsymptoticSynthesis.Piece} (hq : 0 < q)
    (proj : AsymptoticSynthesis.Projects G g.toTravel)
      (hs : AsymptoticSynthesis.Success AsymptoticSynthesis.cost a h r (cpowN q) m g) :
    Matches (pulsePlay g) G := by
  have time {u t} (hu : Represents u t) : Represents (fun i => 3 * u i - 1) (-1 + 3 * t : 𝓡) := by
    rw [add_comm, ← sub_eq_add_neg]
    exact (represents_three.mul hu).sub Represents.one
  refine ⟨fun _ _ _ _ hu hx => proj.f.represents (time hu) hx, ?_⟩
  intro u t y x hu hx hn
  have hg := hx.norm_le_exp_iff.mp (show ‖x‖ ≤ Real.exp 0 by simpa)
  have hr : clen x ≤ cpowN q :=
    hx.clen.le (represents_cpowN _) (ev_le hg.mag hq)
  change VRep _ (VJet.ceval ((3 : 𝓡) • g.cmd (-1 + 3 * t)) x)
  rw [VJet.ceval_smul, hs.wave _ hr]
  exact (proj.v.represents (time hu) hx).smul represents_three

variable [p : Params] [Separated p]

private theorem ready [HarmCol] [HarmTheory] [Play.API]
    (sep : AsymptoticSynthesis.cost < p.B 0) {W ε width T} {t : Twin} {r}
    (taken : t.Taken T r) (budget : Play.Budget W ε width (p.S 214))
    (hw : W < Real.exp (2 * p.S 219)) :
    ∃ pulse G δ, (Deck.mk t pulse width).Law W ε ∧ BasePulse T pulse G δ := by
  -- Set the stage for desired sharp and real costs
  let q := 2 * p.S 219
  let U i := 3 * scalePower q i
  have qpos : 0 < q := by unfold q; separate
  obtain ⟨R, N, hr, slow, inputs⟩ := taken.ready
  have gn : N ≼ scalePower 0 := scalePower_zero.symm ▸ slow
  have hu : Represents U (3 * cpowN q) := represents_three.mul (represents_cpowN _)
  have low : r ≤ cpowN q :=
    hr.le (represents_cpowN _) (ev_le (hr.norm_le_exp_iff.mp (by simp [taken.r_norm])) qpos)
  obtain ⟨s, rfl, rfl, u⟩ := AsymptoticSynthesis.Stage.setup PotentialSynthesis.synthesis
    le_rfl budget.pos.le taken.r_ge low
    (by rw [norm_cpowN]; exact Real.exp_le_exp.mpr (by separate)) hr hu
    (inputs.mono fun _ hi => hi.2.1) (by simpa using gn)

  -- Play and verify compatibility
  obtain ⟨σ⟩ := AsymptoticSynthesis.stencil_exists
  let F i := (T i).sail
  have ready : s.Ready t.move F := ⟨taken.request, taken.move_v, inputs.mono fun _ hi => hi.2.2⟩
  obtain ⟨p', proj, success⟩ := s.play σ ready
  have pulse := Play.pulse budget taken.r_norm.le (cpowN_pos q)
    (by rwa [norm_cpowN]) taken.request success
  refine ⟨_, s.out F, scalePower (p.S 213.5) * (fun i => (s.d i).ε), ⟨⟨r, taken.toLaw⟩, pulse⟩,
    matched qpos proj success, (polyGrowth_scalePower _).mul_rapid s.rapid, ?_⟩

  -- Now show the permit for actual deployment
  let Q := scalePower (p.S 213.9)
  have hc : Ev i, s.rate i ≤ Q i :=
    ev_le s.rate_growth ((AsymptoticSynthesis.Stage.base_le budget.pos.le).trans_lt
      ((mul_lt_mul_of_pos_right sep budget.pos).trans (by separate)))
  filter_upwards [s.good, inputs, hc, ev_le (b := p.S 252) gn (by separate), s.h_min]
    with i hd hi hc hn high
  intro b o pin hap hδ
  have p3 : b.tierBudget 30000 = scalePower (p.S 252) i := pin.at_30000
  have p8 : b.tierBudget 80000 = scalePower (p.S 219) i := pin.at_80000
  have p9 : b.tierBudget 90000 = scalePower (p.S 214) i := pin.at_90000
  have p10 : b.tierBudget 100000 = scalePower (p.S 213.5) i := pin.at_100000
  rw [scalePower_neg]
  refine permit (Q := Q i) hap ?_ (p9.le.trans high) (zero_lt_one.trans_le hi.1) hi.2.1
    (by rwa [p3]) (by rw [p9]; exact scalePower_mono (by separate) i)
    ?_ hc hd.nonneg (by rw [p10]; exact hδ) hi.2.2 (hd.spec hi.2.2)
  · rw [u, p8, sq]
    dsimp [U, q]
    rw [two_mul, scalePower_add_apply]
  · rw [p10]
    dsimp [Q]
    rw [← Pi.pow_apply, ← scalePower_mul_natCast]
    exact scalePower_mono (by separate) i

end

open Cadence
open Real (exp)

public theorem stock [Play.API] [HarmCol] [HarmTheory] :
    WStep (Roster) (Cabinet Record Encore Stocked EncoreOK : Compatible) := by
  have hc : Earlier 0 (fun _ => AsymptoticSynthesis.cost) := fun _ _ _ => rfl
  filter_upwards [eventually_isSeparated, hc.eventually_lt_B] with p hp cost
  intro _ _
  obtain ⟨k, hk⟩ := buildKit Roster.cast
  let c : Cabinet := ⟨k⟩
  have budget : Play.Budget encoreW 1 (exp (-p.S 213)) (p.S 214) := by
    exact .create cost.le (Real.exp_le_exp.mpr (by separate))
      (Real.one_le_exp_iff.mpr (by separate)) (Real.exp_lt_exp.mpr (by separate))
      (Real.exp_le_one_iff.mpr (by separate)) (Real.exp_pos _)
  obtain ⟨pulse, G, δ, law, base⟩ :=
    ready cost hk.twin budget (Real.exp_lt_exp.mpr (by separate))
  let r : Record := ⟨G, δ⟩
  let e : Encore := ⟨⟨k.t, pulse, exp (-p.S 213)⟩, k.s.scale⟩
  exact ⟨c, r, e, ⟨hk⟩,
    ⟨law, le_rfl, zero_lt_one.trans_le hk.split.scale_ge, hk.split.scale_norm⟩, rfl, rfl, base⟩

end VorticityPreparation.LaunchDepth

end

end OAI.MathematicalPhysics.NavierStokes
