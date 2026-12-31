module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Bridge.Normalize
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIPoleMono
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APISymbolSpectral
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APISymbolPi
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.PastActionAPIConeAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIDispBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.SymbolDispersion

/-!
# Exact free pole splitting by the positive stack

Cf. ADS xlocal §6. Here K is vacuumK (Bridge.Normalize), and
D = opD is flattened off cone. Main results:

* mkVacBasic: Exact reduction and reconstruction identities.
  Algebraically these say
      K U = V D,
      U V† + E K = 1,
  with E selfadjoint. Thus the wave coordinate of a solution of
  K x = f is y = V† x; we have D y = U† f and x = U y + E f.
  (For identities on vectors one needs the usual domain
  considerations; here these are matrix identities.)
* mkVacMono: The three stationary operators with homogeneous
  principal symbols, of orders ½, −½, 0.
* mkResonance: Flux and electric normalization.

All this holds on full cylinder spaces, not parity subspaces;
instead we record equivariance and reality.

### Route

RawPoleAPI supplies raw columns Z = poleZ and Z' = poleTest.
We have phaseK Z = Z' D on the nose. Moreover
    Z' = phaseY Z senseOp,
    Z'† Z = poleCut² projectTT.
Here phaseY is the raw frequency-derivative matrix. Having these
exact raw relations simplifies matters greatly: in particular we
won't need the spectral difference quotient lemma of xlocal. Instead
we get the normalized reduction from the raw one by the **same**
operation that identifies the kernel: projecting out the gauge.
And the exact flux factor will survive the passage unchanged.

Clean phases by removing a free c-gauge then a closed connection.
With clean this composite, put
    U = embed Z = graphOp clean phaseProj Z,
    V = readPhase† Z'.
A useful testing identity: K embed = readPhase† phaseK.
In particular U gives the desired reduction. And on the smooth
kernel of K the raw phase is a solution; this forces all penalty
terms to vanish so our vector already lies in the clean lift, and the
kernel description follows from the raw one. As to orders, the clean
projection improves connection regularity as needed to avoid loss
in the graph lift; key use of highDiff residual being order zero.

Despite the gauge change we have V† U = Z'† Z exactly. The
correction term vanishes after left composition by D, hence vanishes
identically using continuation from non-resonant periods. For the
resonance flux identity, there is also a gauge-gauge pairing to check;
use raw gauge_flux to kill these terms.

Now take the stack with rows
    K, M = narrow V†,
where narrow is an order ½ cone multiplier supported where
poleCut = 1, and positive on the roots. The monitor M is chosen
so it absorbs U V† exactly. Thus, by explicit algebra, to get E we
can just solve
    positive E = K (1 - V U†),
where positive is the normal operator of the stack: K² + M† M.
Here we monitor a narrower cone where the J₀
correction in xlocal isn't needed.

Invertibility uses the stationary inversion criterion:
* The stack is injective on rapid vectors. Use the description of
  kernel K and that M U is narrow times the TT projection.
* It is elliptic. Now the U symbol, applied to polarizations,
  fills the kernel of the K symbol, and M detects all of it. Again
  use the exact identity for M U, taking principal symbols.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Stack

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
section
open scoped Extensions.Matrix

open RM Matrix Filter
open scoped ContDiff Topology
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open Micro
open scoped RM.Charge RM.Matcalc

@[expose] public section
/-- Shared inputs to this part of the argument. -/
class Setup [Primitive] [RawPole] : Prop where
  BridgeTools : Bridge.Tools
  RawPoleAPI : RawPoleAPI
  RawPoleMono : RawPoleMono
  JointAPI : JointAPI
  MonoSpectral : MonoSpectral
  SpectralAPI : SpectralAPI
  PencilCompact : PencilCompact
  DispersionAPI : DispersionAPI
  PencilKernelAPI : Pencil.KernelAPI

theorem mkSetup [Primitive] [RawPole] [Bridge.Tools] [RawPoleAPI] [RawPoleMono] [JointAPI]
    [MonoSpectral] [SpectralAPI] [PencilCompact] [DispersionAPI] [Pencil.KernelAPI] :
    Setup := by constructor <;> infer_instance

attribute [scoped instance] Setup.BridgeTools Setup.RawPoleAPI Setup.RawPoleMono Setup.JointAPI
    Setup.MonoSpectral Setup.SpectralAPI Setup.PencilCompact Setup.DispersionAPI
    Setup.PencilKernelAPI
end

open Bridge RawPoleAPI CoreAPI MonoExt

variable [Primitive] [RawPole]

section
variable [Period]

def stripC := rawGaugeC ⊚ residualOp
def stripA := laOp ⊚ ha₁Op
def clean := (1 - phaseA† ⊚ stripA ⊚ phaseA) ⊚ (1 - stripC)

/-- Gauge-fixed lift (including the pointwise projection). -/
def embed := graphOp ⊚ clean ⊚ phaseProj

public def opU := embed ⊚ poleZ
public def opV := readPhase† ⊚ poleTest

end

attribute [irreducible] stripC stripA clean embed opU opV

/-! ## Stationary orders -/

variable [Setup]

attribute [local charge_rule] RawPoleMono.z RawPoleMono.test RawPoleMono.gauge

@[local charge_rule]
lemma order_la : HasMono 1 laOp := by
  have h : HasMono 1 (laOp - connDiff₀Op) := .raise (station_la_sub _)
  exact (h.add mono_connDiff₀.has).congr (sub_add_cancel _ _)

@[local charge_rule]
lemma order_A : HasMono 0 stripA := by
  unfold stripA; charge <;> norm_num

@[local charge_rule]
lemma order_C : HasMono 0 stripC := by
  unfold stripC
  exact (RawPoleMono.gauge_mul mono_residual.has order_curl).1

@[local charge_rule]
lemma order_clean : HasMono 0 clean := by
  unfold clean; charge <;> norm_num

@[local charge_rule]
lemma order_embed : HasMono 1 embed := by
  unfold embed; charge <;> norm_num

private lemma order_clean_z : HasMono (-1/2) (phaseA ⊚ clean ⊚ poleZ) := by
  have hc : HasMono 0 (connDiffOp ⊚ phaseA ⊚ stripC) := by
    unfold stripC
    exact (RawPoleMono.gauge_mul mono_residual.has order_curl).2
  have he : ∀ [Period], phaseA ⊚ clean ⊚ poleZ =
      (1 - stripA) ⊚ ((phaseA ⊚ poleZ) -
        ha₂Op ⊚ (connDiffOp ⊚ phaseA ⊚ stripC) ⊚ poleZ) := by
    intro
    rw [clean, stripA]
    matrigid [AA, ha₁_split]
  simp_rw [he]
  charge [RawPoleMono.z_a, hc] <;> norm_num

@[local charge_rule]
lemma order_u : HasMono (1/2) opU := by
  have he : ∀ [Period], opU =
      statePhase† ⊚ clean ⊚ poleZ +
      stateGrad† ⊚ connGradOp ⊚ (phaseA ⊚ clean ⊚ poleZ) := by
    intro
    rw [opU, embed, graphOp]
    matrigid [RawPoleAPI.proj]
  simp_rw [he]
  charge [order_clean_z] <;> norm_num

@[local charge_rule]
lemma order_v : HasMono (-1/2) opV := by
  have he : ∀ [Period], opV =
      readPhase† ⊚ (phaseTail ⊚ poleTest) +
      readConn† ⊚ phaseA ⊚ poleTest := by
    intro
    rw [opV, phaseTail, readConn]
    matrigid
  simp_rw [he]
  charge [RawPoleMono.test_tail] <;> norm_num

/-! ## Gauge identities -/

section
variable [Period]

lemma r_gauge : residualOp ⊚ rawGaugeC = 1 := by
  rw [residualOp]
  matrigid [gauge_C, gauge_F]

lemma r_A : residualOp ⊚ phaseA† = 0 := by
  rw [residualOp]
  matrigid [CA, FA]

lemma r_proj : residualOp ⊚ phaseProj = residualOp := by
  rw [residualOp]
  matrigid [C_proj, F_proj]

lemma clean_proj : clean ⊚ phaseProj = phaseProj ⊚ clean := by
  rw [clean, stripA, stripC]
  matrigid [gauge_proj, r_proj, proj_A, A_proj.symm, ha₁_project₁.symm, la_project₀.symm]

lemma k_clean : phaseK ⊚ clean = phaseK := by
  rw [clean, stripA, stripC]
  matrigid [gauge_K, K_A, connDiff_la]

lemma clean_gauge : clean ⊚ rawGaugeC = 0 := by
  rw [clean, stripC]
  matrigid [r_gauge]

lemma clean_A {a} (ha : SwiftC a) (h : connDiffOp a = 0) :
    clean (phaseA† a) = 0 := by
  rw [clean, stripA, stripC]
  have hd : (1 - laOp ⊚ ha₁Op) a = 0 := by
    rw [← ha₁_split]
    matrigid [h] using [ha]
  matrigid [AA, r_A, hd] using [ha]

lemma read_embed : readPhase ⊚ embed = clean ⊚ phaseProj := by
  rw [embed]
  matrigid [read_graph, clean_proj.symm, proj_sq]

lemma excess_embed : excess ⊚ embed = 0 := by
  rw [excess, embed]
  matrigid [read_graph, clean_proj.symm, proj_sq]

lemma lowR_embed : lowR ⊚ embed = 0 := by
  have h : residualOp ⊚ clean = 0 := by
    rw [clean, stripC]
    matrigid [r_A, r_gauge]
  rw [lowR]
  matrigid [read_embed, h]

lemma lowHa_embed : lowHa ⊚ embed = 0 := by
  have h : ha₁Op ⊚ phaseA ⊚ clean = 0 := by
    rw [clean, stripA]
    matrigid [AA, ha₁_la]
  rw [lowHa, readConn]
  matrigid [read_embed, h]

@[local charge_rule]
lemma rigid_penalty : Rigid penalty := by
  unfold penalty gram
  charge -relax

lemma penalty_embed : penalty ⊚ embed = 0 := by
  unfold penalty gram highHa highR
  matrigid [excess_embed, lowR_embed, lowHa_embed]

lemma k_embed : vacuumK ⊚ embed = readPhase† ⊚ phaseK := by
  rw [vacuumK]
  matrigid [penalty_embed, read_embed, k_clean, K_proj.symm, congrArg (·†) proj_read]

lemma reduce_u : vacuumK ⊚ opU = opV ⊚ opD := by
  rw [opU, opV]
  matrigid [k_embed, reduction]

/-! ## Smooth kernel -/

section
omit [Primitive] [RawPole] [Setup]

/-- A nonnegative quantity and the consequence of its vanishing. -/
structure Detects (r : ℂ) (P : Prop) : Prop where
  nonneg : 0 ≤ r.re
  eqn : r.re = 0 → P

omit [Period] in
lemma Detects.add {r s P Q} (h : Detects r P) (k : Detects s Q) :
    Detects (r+s) (P ∧ Q) where
  nonneg := add_nonneg h.nonneg k.nonneg
  eqn he :=
    let ⟨a, b⟩ := (add_eq_zero_iff_of_nonneg h.nonneg k.nonneg).mp he
    ⟨h.eqn a, k.eqn b⟩

omit [Period] in
lemma Detects.get {r P} (h : Detects r P) (he : r = 0) : P :=
  h.eqn (by rw [he]; rfl)

lemma detects {I J} {x : CField I} (hx : SwiftC x) (T : COp I J)
    (h : Rigid T) : Detects (pair x (gram T x)) (T x = 0) := by
  have eqn : pair x (gram T x) = pair (T x) (T x) := by
    unfold gram
    matrigid using [hx, h]
  have hy := (h.ap hx).fits_one
  rw [eqn, hy.pair_self]
  refine ⟨sq_nonneg _, fun e => ?_⟩
  exact (hy.self.mono (sq_eq_zero_iff.mp e).le).eq_zero
end

lemma penalty_force {x} (hx : SwiftC x) (hk : penalty x = 0) :
    excess x = 0 ∧ lowHa x = 0 ∧ lowR x = 0 := by
  have a := detects hx excess (by charge -relax)
  have b := detects hx lowHa (by charge -relax)
  have c := detects hx highHa (by charge -relax)
  have d := detects hx lowR (by charge -relax)
  have e := detects hx highR (by charge -relax)
  unfold penalty gram at hk
  obtain ⟨⟨⟨⟨a, b⟩, _⟩, d⟩, _⟩ := ((((a.add b).add c).add d).add e).get (by
    unfold gram; matrigid [hk] using [hx])
  exact ⟨a, b, d⟩

lemma kernel {x} (hx : SwiftC x) (hk : vacuumK x = 0) :
    ∃ y : Wave, SwiftC y ∧ projectTT y = y ∧ opD y = 0 ∧ x = opU y := by
  have he : embed† ⊚ vacuumK = phaseK ⊚ readPhase := by
    matrigid [k_dag, K_dag] subtracting [congrArg (·†) k_embed]
  have h : phaseK (readPhase x) = 0 := by
    matrigid [he.symm, hk] using [hx]
  have hp : penalty x = 0 := by
    rw [vacuumK] at hk
    matrigid [h] subtracting [hk] using [hx]
  -- Having seen the measurements vanish, x is gauge-clean.
  obtain ⟨e, b, r⟩ := penalty_force hx hp
  have he : x = graphOp (clean (readPhase x)) := by
    rw [clean, stripC, stripA]
    rw [lowR] at r
    rw [lowHa, readConn] at b
    rw [excess] at e
    matrigid [r, b, e] using [hx]
  -- Now recover it from a wave.
  obtain ⟨y, c, a, hy, hc, ha, ht, hd, hb, hf⟩ :=
    RawPoleAPI.ker (cov_phase.rigid.ap hx) (by matrigid [proj_read] using [hx]) h
  refine ⟨y, hy, ht, hd, he.trans ?_⟩
  change SwiftC _ at hy hc ha
  rw [hf, opU, embed]
  matrigid [clean_A ha hb, clean_gauge, RawPoleAPI.proj] using [ha, hc, hy]

end

/-! ## Cancelling D

No smooth inverse is needed here. Use non-resonant periods and exact
joint spectral calculus, then stationarity.
-/

section
omit [Primitive] [RawPole] [Setup]
open Filter Set MeasureTheory

private def bad : Set ℝ :=
  range (fun ((s, l, n) : Sense × ℤ × ℕ) => s.val * (-l : ℝ) / n)

private lemma frequently_good [Period] :
    ∃ᶠ r in 𝓝 Period.rad, r ∈ Ioi 1 ∩ badᶜ := by
  have h : Dense badᶜ := by
    apply Measure.dense_of_ae (μ := volume) (p := fun r => r ∉ bad)
    rw [ae_iff]
    simpa only [not_not, ofPred_mem_eq] using
      (show bad.Countable from countable_range _).measure_zero volume
  have hi : Ioi 1 ⊆ closure (Ioi 1 ∩ badᶜ) :=
    fun x hx => isOpen_Ioi.inter_closure ⟨hx, h x⟩
  apply mem_closure_iff_frequently.mp
  apply closure_minimal hi isClosed_closure
  rw [closure_Ioi]
  exact Period.valid

private lemma cancel_good [JointAPI] [Period] (hr : Period.rad ∉ bad)
    {I} {T : COp I WaveIx} (ht : opD ⊚ T = 0) :
    T = 0 := by
  let f (s : Sense) (l : ℤ) (m k : ℕ) :=
    (freeDisp s (tau l) (waveFreq m k) : ℂ)⁻¹
  have he : cjoint f ⊚ opD = 1 := by
    rw [opD, csp_eq, cjoint_mul, ← cjoint_one]
    refine cjoint_congr fun s l m k _ =>
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr fun hz => hr ?_)
    refine ⟨⟨s, l, waveFreq m k⟩, (div_eq_iff (waveFreq_pos m k).ne').mpr ?_⟩
    have h := (freeDisp_zero_iff (waveFreq_pos m k).le).mp hz
    rw [tau, ← mul_div_assoc, div_eq_iff Period.rad_pos.ne', mul_comm _ Period.rad] at h
    exact h
  rw [← MatOp.one_mul T, ← he, (rowFin_cjoint f).mul_assoc, ht, MatOp.mul_zero]

lemma cancel_D [JointAPI] {I} {T : PerOp I WaveIx}
    (hc : Coherent T) (h : ∀ [Period], opD ⊚ T = 0) :
    ∀ [Period], T = 0 := by
  obtain ⟨f, hc, hf⟩ := hc
  have hz : ∀ [Period], Period.rad ∉ bad → fiberOp (fun k => f (tau k)) = 0 := by
    intro _ hr
    rw [← hf]; exact cancel_good hr h
  intro per
  refine Eq.trans hf ?_
  apply MatOp.ext
  rintro ⟨⟨l, j⟩, s⟩ ⟨⟨k, i⟩, a⟩
  simp only [fiberOp_get, MatOp.zero_get]
  split
  · rename_i eqn; subst k
    have ct : ContinuousAt (fun r => (-l : ℝ) / r) Period.rad :=
      continuousAt_const.div continuousAt_id Period.rad_pos.ne'
    refine tendsto_nhds_unique_of_frequently_eq
      (((hc (j, s) (i, a)).tendsto (tau l)).comp ct)
      tendsto_const_nhds (frequently_good.mono fun r hr => ?_)
    have hzr := congrArg (fun A => A.get ((l, j), s) ((l, i), a))
      (@hz ⟨r, (mem_Ioi.mp hr.1).le⟩ hr.2)
    rw [fiberOp_get, ite_eq_left rfl] at hzr
    exact hzr
  · rfl
end

/-! ## Flux -/

@[local charge_rule]
lemma order_y : HasMono 0 phaseY := by
  unfold phaseY phaseFluxCell
  dsimp only
  charge <;> norm_num

lemma dag_D [Period] : opD† = opD := by
  rw [opD, csp_eq, dag_cjoint]
  exact cjoint_congr fun _ _ _ _ _ => Complex.conj_ofReal _

lemma dag_sense : senseOp† = senseOp := by
  joint_norm
  exact cjoint_congr fun _ _ _ _ _ => Complex.conj_ofReal _

lemma sense_sq : senseOp ⊚ senseOp = 1 := by
  joint_norm
  exact cjoint_congr fun s _ _ _ _ => by cases s <;> norm_num [Sense.val]

lemma test_clean : ∀ [Period], poleTest† ⊚ (1 - clean) = 0 := by
  have ht : HasMono (1/2) (poleTest† ⊚ (1 - clean)) := by charge <;> norm_num
  apply cancel_D ht.station.coherent
  intro
  have he : opD ⊚ poleTest† = poleZ† ⊚ phaseK := by
    matrigid [K_dag, dag_D] subtracting [congrArg (·†) reduction.symm]
  matrigid [he, k_clean]

section
variable [Period]

@[local charge_rule]
lemma rigid_tt : Rigid projectTT :=
  .of_maps_zero fun r => (mbd_projectTT_full r).maps

@[local charge_rule]
lemma rigid_cone (w) : Rigid (coneCut w) :=
  .of_maps_zero fun r => (mbd_coneCut_full w r).maps

@[local charge_rule]
lemma rigid_poleCut : Rigid poleCut := MonoSpectral.pole.main.station.rigid

lemma read_u : readPhase ⊚ opU = clean ⊚ poleZ := by
  rw [opU]
  matrigid [read_embed, RawPoleAPI.proj]

lemma flux_u : opV† ⊚ opU = poleCut ⊚ poleCut ⊚ projectTT := by
  rw [opV]
  matrigid [read_u, test_clean, flux]

/-- Gauge corrections are isotropic. -/
lemma flux_clean :
    (1-clean)† ⊚ phaseY ⊚ (1-clean) = 0 := by
  obtain ⟨T, ht, h⟩ := gauge_flux
  have ak : (phaseA† ⊚ stripA)† ⊚ phaseK = 0 := by
    rw [stripA, ← K_dag]
    matrigid [congrArg (·†) K_A, congrArg (·†) connDiff_la]
  have rr : stripC† ⊚ phaseY ⊚ stripC = 0 := by
    rw [stripC]
    have hk : rawGaugeC† ⊚ phaseK = 0 := by
      rw [← K_dag]; matrigid [congrArg (·†) gauge_K]
    matrigid [h, hk] using [ht]
  have ar : (phaseA† ⊚ stripA)† ⊚ phaseY ⊚ stripC = 0 := by
    rw [stripC]
    matrigid [h, ak] using [ht]
  have ra : stripC† ⊚ phaseY ⊚ phaseA† ⊚ stripA = 0 := by
    rw [← Y_dag]; matrigid [congrArg (·†) ar]
  rw [clean]
  matrigid [A_Y_A, rr, ar, ra]

lemma y_z : poleZ† ⊚ phaseY = senseOp ⊚ poleTest† := by
  rw [poleTest]
  matrigid [Y_dag, dag_sense, sense_sq]

lemma resonance_flux :
    opU† ⊚ readPhase† ⊚ phaseY ⊚ readPhase ⊚ opU =
      senseOp ⊚ poleCut ⊚ poleCut ⊚ projectTT := by
  have h : poleZ† ⊚ phaseY ⊚ (1-clean) = 0 := by
    matrigid [y_z, test_clean]
  have e : (1-clean)† ⊚ phaseY ⊚ poleZ = 0 := by
    rw [← Y_dag]; matrigid [congrArg (·†) h]
  have f : poleZ† ⊚ clean† ⊚ phaseY ⊚ clean ⊚ poleZ =
      poleZ† ⊚ phaseY ⊚ poleZ := by
    matrigid [flux_clean, h, e]
  matrigid [read_u, congrArg (·†) read_u, f, y_z, flux]

lemma resonance_electric {x : Wave} (hx : SwiftC x)
    (ht : projectTT x = x) (hd : opD x = 0) :
    electricRead (phaseHigh (readPhase (opU x))) = electricSum x := by
  have he : phaseHigh (readPhase (opU x)) = phaseHigh (clean (poleZ x)) := by
    congr 1; matrigid [read_u] using [hx]
  rw [he, ← electric hx ht hd]
  congr 1
  rw [clean, stripC, phaseHigh]
  matrigid [gauge_C, gauge_F, CA, FA] using [hx]

/-! ## Support and symmetries -/

lemma u_cone : opU ⊚ coneCut 0.001 = opU := by
  rw [opU]
  matrigid [RawPoleAPI.cone]

lemma u_tt : opU ⊚ projectTT = opU := by
  rw [opU]
  matrigid [RawPoleAPI.tt]

lemma v_cone : opV ⊚ coneCut 0.001 = opV := by
  have h : senseOp ⊚ coneCut 0.001 = coneCut 0.001 ⊚ senseOp := by
    joint_norm
    exact cjoint_congr fun _ _ _ _ _ => mul_comm ..
  rw [opV, poleTest]
  matrigid [h, RawPoleAPI.cone]

lemma v_tt : opV ⊚ projectTT = opV := by
  have h : senseOp ⊚ projectTT = projectTT ⊚ senseOp := by
    joint_norm
    exact cjoint_congr fun _ _ _ _ _ => mul_comm ..
  rw [opV, poleTest]
  matrigid [h, RawPoleAPI.tt]

@[local charge_rule]
lemma cov_la : Cov (signed flipAlg) (signed flipA) laOp :=
  Cov.smul_both
    ⟨trAlg, trA, by charge -relax, (cbarMat_plain _).trans bar_la, reflect_la⟩ _

@[local charge_rule]
lemma cov_gauge : Cov flipC reflectPhase rawGaugeC :=
  ⟨trC, trPhase, by charge -relax, (cbarMat_plain _).trans gauge_bar, gauge_reflect⟩

@[local charge_rule]
lemma cov_z : Cov reflectWave reflectPhase poleZ :=
  ⟨trWave, trPhase, by charge -relax, RawPoleAPI.bar, RawPoleAPI.reflect⟩

@[local charge_rule]
lemma cov_test : Cov reflectWave reflectPhase poleTest where
  left := trWave
  right := trPhase
  rigid := by charge -relax
  reflect r := by
    have h : senseOp ⊚ reflectWave r = reflectWave r ⊚ senseOp :=
      (reflectWave_mul_csp ..).symm
    rw [poleTest]
    matrigid [h, RawPoleAPI.reflect r, Y_reflect r] using [trWave.rigid r, trPhase.rigid r]
  bar := by
    have yy : cbarMat phaseY = -phaseY := (cbarMat_plain _).trans Y_bar
    have ss : cbarMat senseOp = -senseOp := by
      joint_norm
      exact cjoint_congr fun _ _ _ _ _ => by simp [Sense.val_neg]
    rw [poleTest, rigid_cbar_mul, yy, rigid_cbar_mul, RawPoleAPI.bar, ss, MatOp.mul_neg,
      MatOp.mul_neg, MatOp.neg_mul, neg_neg]
    all_goals charge -relax

@[local charge_rule]
lemma cov_u : Cov reflectWave reflectState opU := by
  unfold opU embed clean stripA stripC
  charge

@[local charge_rule]
lemma cov_v : Cov reflectWave reflectState opV := by
  unfold opV; charge

end

attribute [local charge_rule] rigid_tt rigid_cone rigid_poleCut cov_u cov_v

/-! ## Narrow weight

The flux factor is not a projection globally, but on a narrow
cone it acts as the identity (on TT waves). Choose the half-order
weight supported in this cone.
-/

def narrowSym (ζ : V 4) :=
  rad (space ζ) ^ (1/2 : ℝ) • coneDiag 0.0002 0.0004 ζ

def narrow [Period] :=
  csp (fun s k n => ((n : ℝ) ^ (1/2 : ℝ)) •
    (coneSwitch 0.0002 0.0004 s (tau k) n : ℂ))

@[local charge_rule]
lemma order_narrow : Mono (1/2) narrow (fun _ _ => narrowSym) :=
  (Disperse.weighted_cone _ (by norm_num) (by norm_num) (by norm_num)).main

section
variable [Period]

lemma cov_narrow : Cov reflectWave reflectWave narrow where
  left := trWave
  right := trWave
  rigid := by charge -relax
  reflect _ := (reflectWave_mul_csp ..).symm
  bar := by
    unfold narrow
    joint_norm
    refine cjoint_congr fun _ _ _ _ _ => ?_
    simp [Complex.real_smul, coneSwitch, Sense.val_neg]

lemma narrow_cut : narrow ⊚ poleCut = narrow := by
  unfold narrow poleCut coneBump
  joint_norm
  apply cjoint_congr
  intro s k m l _
  by_cases h : coneOK 0.0005 s k (waveFreq m l)
  · rw [coneSwitch_one (by norm_num) (waveFreq_pos _ _) h, Complex.ofReal_one, mul_one]
  · have hn : ¬ coneOK 0.0004 s k (waveFreq m l) := fun he => h (he.mono (by norm_num))
    rw [coneSwitch_zero (by norm_num) (le_of_not_ge hn), Complex.ofReal_zero, smul_zero, zero_mul]

omit [Period] in
private lemma joint_detect {f g : Sense → ℤ → ℕ → ℕ → ℂ}
    (h : ∀ s k m l, f s k m l = 0 → g s k m l ≠ 0)
    {y : Wave} (hf : cjoint f y = 0) (hg : cjoint g y = 0) :
    y = 0 := by
  let a s k m l := (f s k m l)⁻¹
  let b s k m l := if f s k m l = 0 then (g s k m l)⁻¹ else 0
  have he : cjoint a ⊚ cjoint f + cjoint b ⊚ cjoint g = 1 := by
    joint_norm
    refine cjoint_congr fun s k m l _ => ?_
    by_cases hz : f s k m l = 0
    · simp [a, b, hz, h s k m l hz]
    · simp [a, b, hz]
  rw [← MatOp.one_ap y, ← he, MatOp.add_ap, (rowFin_cjoint a).mul_ap,
    (rowFin_cjoint b).mul_ap, hf, hg, map_zero, map_zero, add_zero]

lemma narrow_detect {y : Wave} (hd : opD y = 0) (hn : narrow y = 0) : y = 0 := by
  rw [opD, csp_eq] at hd
  rw [narrow, csp_eq] at hn
  refine joint_detect ?_ hd hn
  intro s k m l h
  have hz := (freeDisp_zero_iff (waveFreq_pos m l).le).mp (Complex.ofReal_eq_zero.mp h)
  rw [coneSwitch_one (by norm_num) (waveFreq_pos ..)
    (by rw [hz, sub_self, abs_zero]; positivity), Complex.ofReal_one]
  exact smul_ne_zero (Real.rpow_pos_of_pos (waveFreq_pos ..) _).ne' one_ne_zero

end

attribute [local charge_rule] cov_narrow

/-! ## The positive stack -/

def monitor [Period] := narrow ⊚ opV†

def positive [Period] := gram vacuumK + gram monitor

def numerator [Period] := vacuumK ⊚ (1 - opV ⊚ opU†)

attribute [irreducible] monitor positive numerator

@[local charge_rule]
lemma order_monitor : HasMono 0 monitor := by
  unfold monitor; charge <;> norm_num

@[local charge_rule]
lemma order_numerator : HasMono 0 numerator := by
  unfold numerator; charge <;> norm_num

section
variable [Period]

@[local charge_rule]
lemma cov_monitor : Cov reflectState reflectWave monitor := by
  unfold monitor; charge

lemma cov_positive : Cov reflectState reflectState positive := by
  unfold positive gram; charge

lemma cov_numerator : Cov reflectState reflectState numerator := by
  unfold numerator; charge

omit [Setup] in
lemma dag_positive : positive† = positive := by
  unfold positive gram; matcalc

lemma monitor_u : monitor ⊚ opU = narrow ⊚ projectTT := by
  unfold monitor
  matrigid [flux_u, narrow_cut]

lemma absorb : monitor ⊚ opU ⊚ opV† = monitor := by
  unfold monitor
  have h : projectTT ⊚ opV† = opV† := by
    rw [← dag_projectTT]; matrigid [congrArg (·†) v_tt]
  matrigid [flux_u, narrow_cut, h]

lemma injective_positive (x : StateField) (hx : SwiftC x) (hp : positive x = 0) :
    x = 0 := by
  have hk := detects hx vacuumK cov_k.rigid
  have hm := detects hx monitor cov_monitor.rigid
  unfold positive gram at hp
  obtain ⟨hk, hm⟩ := (hk.add hm).get (by
    unfold gram; matrigid [hp] using [hx])
  obtain ⟨y, hy, ht, hd, he⟩ := kernel hx hk
  have hn : narrow y = 0 := by
    matrigid [he, monitor_u, ht] subtracting [hm] using [hx, hy]
  rw [he, narrow_detect hd hn, map_zero]

private lemma adjoint_reduce :
    opU† ⊚ vacuumK = opD ⊚ opV† := by
  matrigid [k_dag, dag_D] subtracting [congrArg (·†) reduce_u]

lemma numerator_identity :
    numerator ⊚ vacuumK = positive ⊚ (1 - opU ⊚ opV†) := by
  unfold numerator positive gram
  matrigid [k_dag, adjoint_reduce, reduce_u, absorb]

lemma numerator_adj :
    positive ⊚ numerator† = numerator ⊚ positive := by
  -- Both are K (1 - V U†) K².
  unfold numerator positive gram
  matrigid [k_dag, adjoint_reduce, reduce_u, absorb, congrArg (·†) absorb]

end

attribute [local charge_rule] cov_positive cov_numerator

/-! ## Ellipticity of the stack

The monitor detects everything in the pencil kernel: off-null there
is nothing there. On a null ray, use the two-dimensional active TT
space. Injection maps it into the kernel and composing with the
monitor acts as a nonzero scalar. Since the dimensions match, this
detects the whole kernel.
-/

open Action.Region FitProof

section
omit [Primitive] [RawPole] [Setup]
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    {k : Matrix I I ℂ} {m : Matrix J I ℂ}

open scoped ComplexOrder in
lemma gram_det (h : ∀ x, k *ᵥ x = 0 → m *ᵥ x = 0 → x = 0) :
    (Pencil.gram k + Pencil.gram m).det ≠ 0 := by
  intro hz
  obtain ⟨x, hx, he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  have sq := congrArg (star x ⬝ᵥ ·) he
  rw [add_mulVec, Pencil.gram, ← mulVec_mulVec, Pencil.gram, ← mulVec_mulVec, dotProduct_add,
    dotProduct_mulVec, ← star_mulVec, dotProduct_mulVec _ mᴴ, ← star_mulVec, dotProduct_zero,
    add_eq_zero_iff_of_nonneg (dotProduct_star_self_nonneg _) (dotProduct_star_self_nonneg _),
    dotProduct_star_self_eq_zero, dotProduct_star_self_eq_zero] at sq
  exact hx (h x sq.1 sq.2)

lemma gram_rank [DecidableEq J] (u : Matrix I J ℂ) (p : Matrix J J ℂ)
    (r : ℝ) (hr : r ≠ 0)
    (hid : p * p = p)
    (hd : Module.finrank ℂ (LinearMap.range p.toLin') =
      Module.finrank ℂ (LinearMap.ker k.toLin'))
    (hk : k * u * p = 0)
    (hm : m * u = r • p) :
    (Pencil.gram k + Pencil.gram m).det ≠ 0 := by
  apply gram_det
  intro x hx hy
  obtain ⟨_, h⟩ := rank_dual _ _ hd u (r⁻¹ • m)
    (by
      rintro _ ⟨y, rfl⟩
      simp only [LinearMap.mem_ker, toLin'_apply]
      matcalc +finite [hk])
    (by
      rintro _ ⟨y, rfl⟩
      rw [toLin'_apply, mulVec_mulVec, Matrix.smul_mul, hm, inv_smul_smul₀ hr,
        mulVec_mulVec, hid])
    x hx
  rwa [smul_mulVec, hy, smul_zero, mulVec_zero, eq_comm] at h
end

section

variable {u : ASym WaveIx Ix.State} {m : ASym Ix.State WaveIx}

lemma monitor_principal (hu : Mono (1/2) opU u) (hm : Mono 0 monitor m)
    (q) {ζ} (hz : ζ ≠ 0) :
    m q 1 ζ * u q 1 ζ = ttMat (space ζ) * narrowSym ζ := by
  have e : ∀ [Period], monitor ⊚ opU = projectTT ⊚ narrow := by
    intro
    rw [monitor_u, narrow]
    joint_norm
    exact cjoint_congr fun _ _ _ _ _ => mul_comm ..
  have ht : Mono (1/2) (projectTT ⊚ narrow)
      (fun _ _ ζ => ttMat (space ζ) * narrowSym ζ) :=
    (Disperse.weighted_cone _ (by norm_num) (by norm_num) (by norm_num)).tt
  have h := hm.mul hu
  rw [zero_add] at h
  exact h.unique ht e q hz

lemma elliptic (hm : Mono 0 monitor m) (q) (ζ) (hz : ζ ≠ 0) :
    (Pencil.gram (pencilK q 1 ζ) + Pencil.gram (m q 1 ζ)).det ≠ 0 := by
  have hg := good.self_of_nhds
  have snd := Pencil.KernelAPI.sound.self_of_nhds
  have norm := PencilCompact.dot (q := q) hz
  by_cases hn : ζ ⬝ᵥ raised 1 ζ = 0
  swap
  · exact gram_det fun x hx _ => Matrix.mulVec_injective_of_isUnit (snd.off_null q hn norm)
      (hx.trans (mulVec_zero _).symm)
  obtain ⟨s, hs⟩ : ∃ s, Region.Root 1 s ζ :=
    ((hg.reg.null_iff .pos ζ).mp hn).elim (fun h => ⟨_, h⟩) (fun h => ⟨_, h⟩)
  have hc := hg.cone hs
  have hx := hc.ne hz
  have dim : Module.finrank ℂ (LinearMap.ker (pencilK q 1 ζ).toLin') = 2 :=
    snd.on_null q hz hn norm (PencilCompact.real_null.self_of_nhds q ζ hz hn)
  obtain ⟨u, hu⟩ := order_u
  refine gram_rank (u q 1 ζ) (singleTT s (space ζ))
    (rad (space ζ) ^ (1/2 : ℝ)) (Real.rpow_pos_of_pos (rad_pos_iff.mpr hx) _).ne'
    (tt_idem hx) ((tt_rank hx).trans dim.symm) ?_ ?_
  · obtain ⟨v, hv⟩ := order_v
    have hd := hv.mul MonoSpectral.op_d
    rw [show (-1/2 + 1 : ℝ) = 0 + 1/2 by norm_num] at hd
    have red : pencilK q 1 ζ * u q 1 ζ = v q 1 ζ * symPi q 1 ζ :=
      (mono_k.mul hu).unique hd reduce_u q hz
    have h : symPi q 1 ζ * senseMat s = 0 := by
      rw [← sense_herm, ← pi_adj, ← conjTranspose_mul, sense_pi, (hg.disp.zero ..).mpr hs,
        zero_smul, conjTranspose_zero]
    rw [red, singleTT]
    matcalc +finite [h]
  · rw [monitor_principal hu hm q hz, narrowSym, Matrix.mul_smul]
    exact congrArg _ (cone_tt_eq hz (by norm_num) (by norm_num) (hc.mono (by norm_num)))

end

/-! ## Reconstruction -/

lemma exists_inv :
    ∃ b : PerOp Ix.State Ix.State, HasMono 0 b ∧
      ∀ [Period], b† = b ∧ positive ⊚ b = 1 ∧ b ⊚ positive = 1 := by
  obtain ⟨m, hm⟩ := order_monitor
  have hp := (mono_gram mono_k).add (mono_gram hm)
  obtain ⟨b, hb, e⟩ := hp.exists_inverse (by intro; rw [← positive]; exact dag_positive)
    (elliptic hm)
    (by intro; rw [← positive]; exact injective_positive)
  refine ⟨b, hb.has, ?_⟩
  unfold positive; exact e

def parametrix : PerOp Ix.State Ix.State :=
  @exists_inv _ _ _ |>.choose

lemma order_parametrix : HasMono 0 parametrix :=
  exists_inv.choose_spec.1

lemma inverse [Period] :
    parametrix† = parametrix ∧ positive ⊚ parametrix = 1 ∧ parametrix ⊚ positive = 1 :=
  exists_inv.choose_spec.2

public def opE [Period] := parametrix ⊚ numerator

lemma order_e : HasMono 0 opE := by
  simpa only [zero_add] using! order_parametrix.mul order_numerator

section
variable [Period]

lemma cov_e : Cov reflectState reflectState opE :=
  (cov_positive.inverse order_parametrix.station.rigid inverse.2.2 inverse.2.1).mul cov_numerator

attribute [local charge_rule] order_parametrix

@[local charge_rule] lemma rigid_positive : Rigid positive := cov_positive.rigid

lemma reconstruction : opU ⊚ opV† + opE ⊚ vacuumK = 1 := by
  rw [opE]
  matrigid [numerator_identity, inverse.2.2]

lemma e_dag : opE† = opE := by
  rw [opE]
  matrigid [inverse.1, inverse.2.1, inverse.2.2]
    subtracting [congrArg (fun x => parametrix ⊚ x ⊚ parametrix) numerator_adj]
end

/-! ## Packaging -/

@[expose, instance_reducible] public def vac : Vac where
  freeU := opU
  freeV := opV
  freeE := opE

attribute [local instance] vac

public theorem mkVacBasic : VacBasic where
  reduction := reduce_u
  reconstruction := reconstruction
  flux := flux_u
  u_cone := u_cone
  v_cone := v_cone
  u_tt := u_tt
  v_tt := v_tt
  e_dag := e_dag
  u_bar := cov_u.bar
  v_bar := cov_v.bar
  e_bar := cov_e.bar
  u_reflect := cov_u.reflect
  v_reflect := cov_v.reflect
  e_reflect := cov_e.reflect

public theorem mkVacMono : VacMono where
  u := by rw [show (0.5 : ℝ) = 1/2 by norm_num]; exact order_u
  v := by rw [show (-0.5 : ℝ) = -1/2 by norm_num]; exact order_v
  e := order_e

public theorem mkResonance : Resonance where
  flux := resonance_flux
  electric := resonance_electric

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Action.Stack.mkSetup
  SmoothBranching.ADS.Action.Stack.vac
  SmoothBranching.ADS.Action.Stack.mkVacBasic
  SmoothBranching.ADS.Action.Stack.mkVacMono
  SmoothBranching.ADS.Action.Stack.mkResonance

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Stack
