module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.DetunedLane.Sweep
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Factory
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.AxisymmetricTransportDesign
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayoutElasticDrive
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.HamiltonJacobi.WideInvSolve
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SpinPadding.SpinPaddingDesign

/-!
# Model geometry on the actual slow strips

Here we describe the bed of the packet model (`bedrock`) and relate its
properties and those of the model flow to wide accessibility when requested.
See `Sweep` for solution of the nominal problem over a model bed; we
apply it here. This is used by `Deploy`.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.DetunedLane

open Analysis.AsymptoticField Packet HamiltonJacobi
open SpinPadding.Design
open scoped FastPack

variable [Scale]

theorem vt_free : vt free = 0 := by
  apply Prod.ext
  · simp [free_axial, constant, dt, pd_single]
  · simp [free, axial]

theorem slope_free : vgrad free = 0 :=
  Prod.ext grad_free (map_zero grad)

theorem canonical_iff {Y π k} (hk : Closed k) :
    Canonical Y π k ↔ resid Y k = -gpred π := by
  rw [resid, hk.curlAct, add_zero, eq_neg_iff_add_eq_zero]
  exact ⟨Canonical.eqn, fun h => ⟨hk, h⟩⟩

variable [AxisymmetricTransport] (b : Block) (i : Strip)

local notation "Y₀" => AxisymmetricTransport.Y b i
local notation "π₀" => AxisymmetricTransport.p b i
local notation "k₀" => AxisymmetricTransport.k b i
local notation "v₀" => axial (AxisymmetricTransport.u b i)
local notation "rest" => AxisymmetricTransport.v0 b i

open BedEst

section
variable [BedEst]

private theorem free_estimates :
    ‖vel Y₀ free - free‖ ≤ Real.exp (-4) ∧
    ‖ham Y₀ free - halfQ * dot free free‖ ≤ Real.exp (-4) := by
  have n := AxisymmetricTransport.Y_near b i
  have rb : (chart Y₀).rb = (dz Y₀, 0) := by
    simp only [Chart.rb, Chart.sharp, chart, grad_fst, grad_snd,
      (base_Y b i).sole.da_eq, mul_zero]
  have phase : ‖(chart Y₀).phase free‖ ≤ ‖P‖⁻¹ := by
    rw [Chart.phase, rb]
    change ‖dt Y₀ + _‖ ≤ _
    spend2 [norm_dt_Y b i, norm_dz_Y b i, norm_free]
  have sh : (chart Y₀).sharp free = free := by simp [Chart.sharp, free, axial]
  constructor
  · simp only [vel, Chart.vel, sh, rb, sub_right_comm free _ free, sub_self, zero_sub]
    spend2 [n.a_le, phase, norm_dz_Y b i]
  · have he : ham Y₀ free =
        halfQ * dot free free - halfQ * ((chart Y₀).a * (chart Y₀).phase free ^ 2) := by
      rw [ham, Chart.ham, sh, mul_sub]
      rfl
    rw [he, sub_right_comm, sub_self, zero_sub]
    spend2 [n.a_le, phase]

private theorem v_slope : ‖vgrad v₀‖ ≤ ‖P‖⁻¹ ^ 2 := by
  rw [norm_vgrad_axial (base_u b i).sole]
  exact norm_dz_u b i

private theorem v_time : ‖vt v₀‖ ≤ ‖P‖⁻¹ :=
  max_le (norm_dt_u b i) (by simp [axial]; positivity)

theorem gap_rest : ‖v₀ - axial rest‖ ≤ ‖P‖⁻¹ :=
  max_le (norm_u_sub b i) (by simp [axial]; positivity)

end

variable [LayoutPkt]

local notation "pdsgn" => designQ b i
local notation "inv" => Ring.inverse pdsgn

/-- Bed data. R is the momentum difference in units of design speed.
We estimate it by reducing to the simpler velocity difference. -/
def bedrock : Rock :=
  ⟨pdsgn, inv, Y₀, π₀, inv • (k₀ - free), axial (AxisymmetricTransport.shift b i)⟩

namespace bedrock

local notation "r" => bedrock b i

open LayoutPktLaw

variable [Layout] [KPop] [DPop] [PadPop] [LayoutPktLaw]

theorem k : (r).k = k₀ := by
  simp only [Rock.k, bedrock, smul_smul, cancel_design, one_smul, add_sub_cancel]

omit [AxisymmetricTransport] in
private theorem grad_q : grad inv = 0 :=
  Prod.ext (inverse_profile b i).dz (inverse_profile b i).base.sole.da_eq

variable [BedEst] [BedLaneLaw]

omit [BedLaneLaw] in
theorem v : (r).v = v₀ := by
  rw [Rock.v, k]
  exact AxisymmetricTransport.vel_k b i

private theorem valid : (r).Valid where
  inverse := cancel_design b i
  dt := (design_profile b i).dt
  grad := Prod.ext (design_profile b i).dz (design_profile b i).base.sole.da_eq
  near := AxisymmetricTransport.Y_near b i
  canonical := by rw [k]; exact (canonical_iff (AxisymmetricTransport.closed_k b i)).mpr (AxisymmetricTransport.force b i)
  material := by rw [v]; exact AxisymmetricTransport.shift_material b i

omit [BedLaneLaw] in
private theorem regular : (r).Regular := by
  have q := base_macro .narrow (inverse_profile b i).base
  have kv : VMacro .narrow k₀ :=
    (AxisymmetricTransport.Y_near b i).macro_mom (base_macro .narrow (base_Y b i)) bed_vel_macro
  exact {
    p := base_macro .narrow (design_profile b i).base
    q := q
    R := q.vmul (kv.sub macro_free)
    Y := base_macro .narrow (base_Y b i)
    δ := bed_shift_macro
  }

private theorem R_grad : ‖vgrad (r).R‖ ≤ Real.exp (-4) := by
  simp only [bedrock]
  rw [vgrad_const (grad_q b i), map_sub vgrad, slope_free,
    ← sub_add_cancel k₀ v₀, map_add vgrad]
  spend2 [AxisymmetricTransport.norm_k_sub b i, inverse_norm b i, v_slope b i]

private theorem R_time : ‖vt (r).R‖ ≤ Real.exp (-4) := by
  simp only [bedrock]
  rw [vt_smul, (inverse_profile b i).dt, zero_smul, zero_add, map_sub, vt_free,
    ← sub_add_cancel k₀ v₀, map_add]
  spend2 [AxisymmetricTransport.norm_k_sub b i, inverse_norm b i, v_time b i]

variable [Challenge] [LayoutBounds] [BedProfile]

private theorem R_norm : ‖(r).R‖ ≤ 1 := by
  have eq : k₀ - free = (k₀ - v₀) + (v₀ - axial rest) + axial rest - free := by
    simp only [sub_add_sub_cancel, sub_add_cancel]
  have mul : inv • axial rest = (inv * rest, 0) :=
    Prod.ext rfl (mul_zero _)
  simp only [bedrock]
  rw [eq, smul_sub, smul_add, mul]
  spend2 [AxisymmetricTransport.norm_k_sub b i, gap_rest b i,
    inverse_norm b i, ratio_norm b i, norm_free]

variable (hs : track b i = .slow)
include hs

omit [BedLaneLaw] in
private theorem norm_rest : ‖rest‖ ≤ 1 := by
  have eq : pdsgn * (inv * rest) = rest := by rw [← mul_assoc, cancel_design, one_mul]
  rw [← eq]
  spend2 [ratio_norm b i, design_norm_slow hs]

private theorem bounds : (r).Bounds where
  q := inverse_norm b i
  fixed := grad_q b i
  p := design_norm_slow hs
  R := R_norm b i
  vt := R_time b i
  slopeR := R_grad b i
  metric :=
    ((AxisymmetricTransport.Y_near b i).mat_error
      (AxisymmetricTransport.norm_two_Y_sub_one b i)).trans (by tfast)
  slopeV := by rw [v]; exact (v_slope b i).trans (by tfast)
  slopeδ := by
    change ‖vgrad (axial (AxisymmetricTransport.shift b i))‖ ≤ _
    rw [norm_vgrad_axial (BedEst.base_shift b i).sole]
    exact (BedEst.norm_dz_shift b i).trans (by tfast)

open HarmonicTransfer.Frame

/- For the narrow case, rest and design speeds can differ far out.
This difference is also damped. -/

omit [BedLaneLaw] in
private theorem remote : Remote (rest - pdsgn) (rectErr * ‖emissionTimescale‖⁻¹) := by
  have nn : 0 ≤ rectErr * ‖emissionTimescale‖⁻¹ := by tfast
  have eq {x} (hx : x ∈ qSlab.dom) (h : ‖z x‖ < ‖L0‖) :
      ev x (rest - pdsgn) = 0 := by
    rw [RingHom.map_sub, v0_design b i hx (.inr h), sub_self]
  refine ⟨nn, ((base_v0 b i).macro _).sub ((design_profile b i).base.macro _),
    fun _ hx hz => eq hx (hz.trans_lt (by tfast)), fun x hx => ?_⟩
  rcases lt_or_ge ‖z x‖ ‖L0‖ with hz|hz
  · rw [eq hx hz, norm_zero]
    exact div_nonneg nn (zRate_pos ..).le
  have hn : ‖rest - pdsgn‖ ≤ 1 := by spend2 [norm_rest b i hs, design_norm_slow hs]
  refine ((norm_ev_le ..).trans hn).trans ((one_le_div (zRate_pos ..)).mpr ?_)
  have hfar : Width.narrow.zFar ≤ max 1 ‖z x‖ :=
    le_max_of_le_right (le_trans (by tfast) hz)
  rw [zRate, min_eq_left hfar]
  exact (min_le_right ..).trans (by rw [Width.zNum]; tfast)

omit [BedLaneLaw] in
private theorem damp : Damp ((r).v - axial (r).p) := by
  have hp : (r).p = pdsgn := rfl
  rw [v, hp, ← sub_add_sub_cancel _ (axial rest)]
  refine (Damp.tiny ((gap_rest b i).trans (by tfast))).add (.remote (remote b i hs) ?_)
  simp only [axial, Prod.snd_sub, sub_self]
  exact .zero (by tfast)

/-- Baseline control to be used for modeling. -/
theorem known : (r).Known (designQ b i 0) where
  speed := design_speed (by simp [hs])
  speed_eq := (design_profile b i).sole.single.symm
  valid := valid b i
  regular := regular b i
  bounds := bounds b i hs
  gap := (free_estimates b i).1
  energy := (free_estimates b i).2
  damp := damp b i hs

omit hs [LayoutBounds] [BedLaneLaw] in
theorem gap_wide (hw : Challenge.goal = .wide) :
    ‖v₀ - axial (r).p‖ ≤ ‖P‖⁻¹ := by
  have h : rest = (r).p := ext_ev fun _ hx => v0_design b i hx (.inl hw)
  rw [← h]
  exact gap_rest b i

end bedrock

/-!
## Solving at the template

Include the exterior speed checks needed to pass to wide. Note the
exterior wave velocity is not necessarily small compared to design
speed, but the wave estimate makes it small compared to |z|/T, and
the modeling error is small even relative to design speed.
-/

open HarmonicTransfer.Frame

variable [Challenge]

section
variable [Vacuum] [ElasticDrive.Reference]

/-- A solver at template geometry in the format we will need. -/
structure Nominal (o : PacketPerturbation) : Prop where
  nice : o.Nice .narrow (Real.exp 2)
  y : o.Y = Template.Y b i
  force : o.res = -gpred (Template.p b i)
  closed : Closed o.k
  early : VSilent (o.v - v₀)
  shift : VSilent (o.δ - axial (AxisymmetricTransport.shift b i))
  wide : Challenge.goal = .wide → Onto .wide o.v

end

variable {φ χ : Qpkt} {wave v : V}

section exterior
omit [Challenge] [AxisymmetricTransport] [LayoutPkt]

variable {c : Rock} {p : TrigonometricField qSlab}
variable (hc : c.Known p) (hw : Wave wave) (ha : ‖c.q • (v - c.v - wave)‖ ≤ stepErr)
  (rest_gap : ‖c.v - axial c.p‖ ≤ ‖P‖⁻¹)

include hc hw ha rest_gap

private theorem core_size : ‖v - axial c.p‖ ≤ stepErr := by
  rw [← sub_add_sub_cancel v c.v, ← sub_add_cancel (v - c.v) wave,
      ← hc.valid.cancel (_ - _ - _)]
  spend2 [ha, hc.bounds.p, hw.size, rest_gap]

private theorem outer_size {x} (hx : x ∈ qSlab.dom) (hz : ‖B‖ < ‖z x‖) :
    ‖ev x (v.1 - c.p)‖ < max ‖p x‖ (min ‖Om‖ (‖z x‖ / ‖emissionTimescale‖)) := by
  have rel : ‖c.q • (v - axial c.p - wave)‖ ≤ stepErr := by
    rw [← sub_add_sub_cancel v c.v, add_sub_right_comm, smul_add]
    spend2 [ha, hc.bounds.q, rest_gap]
  have pair := ev_relative (hc.speed_eq.symm ▸ hc.valid.inverse) rel x
  have hp : 0 < ‖p x‖ := lt_of_lt_of_le (by tfast) (hc.speed.lower x hx)
  have gap : ‖ev x (v.1 - c.p - wave.1)‖ < ‖p x‖ :=
    (le_of_max_le_left pair).trans_lt (mul_lt_of_lt_one_left hp (by tfast))
  have small : ‖ev x wave.1‖ < ‖Om‖ :=
    ((norm_ev_le ..).trans ((norm_fst_le wave).trans hw.size)).trans_lt (by tfast)
  rw [← sub_add_cancel (_ - _) wave.1, RingHom.map_add]
  exact um_add_lt (lt_max_of_lt_left gap)
    (lt_max_of_lt_right (lt_min small (hw.outer _ hx hz)))

end exterior

variable [Layout] [KPop] [DPop] [PadPop] [LayoutBounds] [LayoutPktLaw]
  [BedEst] [BedProfile] [BedLaneLaw]

variable [Vacuum] [ElasticDrive.Reference] [Template.Law]

/-- A model potential flow around speed U suffices for an exact solution
with incoming data prescribed instead by the bed. -/
theorem solve
    (hs : track b i = .slow)
    (hf : ModelFlow (bedrock b i) (Template.Y b i) (Template.p b i) φ χ wave) :
    ∃ o, Nominal b i o := by
  let y := Template.Y b i
  have hb := bedrock.known b i hs
  obtain ⟨k, δ, ha, gap⟩ := hf.solve hb
  let o : PacketPerturbation := ⟨y, k, δ⟩
  have can := ha.canonical
  have hv : vel y k = o.v := rfl
  have hk : ‖k‖ ≤ 1 := by
    rw [← hf.near.mom_vel k]
    exact hf.near.norm_mom ha.bound
  have mk := ha.match_k.rm
  have jac : ‖Jac δ - idMat‖ < 1 := by
    rw [Jac_sub]; exact ha.slope.trans_lt (by tfast)
  have early : VMatch o.v v₀ := by
    rw [← bedrock.v b i]
    exact hf.match_Y.vel hf.near (AxisymmetricTransport.Y_near b i) ha.match_k
  have force := (canonical_iff can.closed).mp can
  refine ⟨o,
    ⟨le_rfl, hk.trans (by tfast), hf.near, hf.match_Y.rm, mk, ha.match_δ.rm,
      ha.material, jac, ha.onto⟩,
    rfl, force, can.closed, early.silent, ha.match_δ.silent, ?_⟩
  intro hw
  have trans := Template.Law.anchor b i
  have sk : VSilent (k - k₀) := by rw [← bedrock.k]; exact ha.match_k.silent
  have dm : mean (dt k.2) = 0 := by
    rw [← can.closed.mean_resid y, force, Prod.snd_neg, gpred_snd, map_neg, mean_da, neg_zero]
  have rg := bedrock.gap_wide b i hw
  rw [← bedrock.v b i] at rg
  refine SweepData.onto (δ := δ) {
    vel := early.rm
    shift := ha.match_δ.rm
    material := ha.material
    jac := jac
    transverse := Horizon.transverse hf.near hv early.rm.star_eq
      (ha.bound.trans (by tfast)) ha.material
      ha.match_δ.rm.star_eq jac can.closed trans.y ?_
      sk trans.k ha.match_δ.silent trans.shift
    start := starts_at_zero (ha.match_δ.silent.angular rfl)
    speed := hb.speed
    core := ⟨stepErr, by tfast, ?_⟩
    exterior := ?_
    swirl := Horizon.swirl hf.near hv hf.match_Y.rm mk
      (sk.angular (AxisymmetricTransport.k_snd b i)) dm
  }
  · rw [force]
    exact trans.g
  · intro x _ _
    let u := o.v - axial (bedrock b i).p
    have u2 : u.2 = o.v.2 := sub_zero _
    rw [hb.speed_eq, ← u2]
    exact (max_le
      ((norm_ev_le ..).trans (norm_fst_le u))
      ((norm_ev_le ..).trans (norm_snd_le u))).trans
        ((core_size hb hf.wave gap rg).trans
          (le_mul_of_one_le_right (by tfast) (le_max_left ..)))
  · intro x hx hz
    rw [hb.speed_eq]
    exact outer_size hb hf.wave gap rg hx hz

end HarmonicTransfer.DetunedLane

end

end OAI.MathematicalPhysics.NavierStokes
