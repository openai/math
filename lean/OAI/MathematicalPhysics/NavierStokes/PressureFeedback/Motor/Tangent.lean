module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Motor.PicardRelabeling
public import OAI.Analysis.AsymptoticField.InducedField
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.NearlyInternalCalculus
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.SupplementaryPaths.LaunchedEulerMotion
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.SupplementaryPaths.Journey
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Sales
import OAI.Analysis.AsymptoticField.SpacetimeFrames
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.SupplementaryPaths.Rules
import OAI.Analysis.AsymptoticField.AnalyticDisc.Joint


open OAI.Analysis.AsymptoticField AnalyticBall
open AnalyticDisc SeparatedParameters
open SmoothRepresentative OAI.Analysis.PotentialTheory.BiotSavart
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.Motor

open Analysis.AsymptoticField MovingDomain Set Filter Topology
open scoped FastCol FastMatrix Matrix Matrix.Norms.Elementwise

variable [Scale]

local notation "ST" => 𝓡 × AsymptoticVector3
local notation "Vec" => ST → AsymptoticVector3
local notation "𝔻" => Set.ofPred (fun z : 𝓡 => ‖z‖ < 1)
local notation "∂t" => MovingDomain.dot

@[expose] public section

/-! ## Variation by an analytic parameter -/

lemma opU : OpenRep 𝔻 := by
  simpa [Metric.ball] using OpenRep.ball (0 : 𝓡) 1

lemma zeroU : (0 : 𝓡) ∈ 𝔻 := by simp

section

variable {X E : Type} {X₀ E₀ : ℕ → Type} [Model X X₀] [Model E E₀]
variable [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable [NormedAddCommGroup E] [NormedSpace 𝓡 E] {S : Set X} {f : 𝓡 → X → E}

/-- Regularity jointly in the parameter and the original variable. -/
structure Joint (S : Set X) (f : 𝓡 → X → E) : Prop where
  op : IsOpen S
  reg : RegularOn (Function.uncurry f) (𝔻 ×ˢ S)

lemma Pulse.joint [FiniteDimensional 𝓡 X] [ModelVectorSpace X X₀]
    [ModelVectorSpace E E₀] (d : Pulse S f)
    (op : OpenRep S) (hf : ∀ z, ‖z‖ < 1 → RegularOn (f z) S) :
    Joint S f :=
  ⟨op.isOpen, Disc.joint op hf d⟩

namespace Joint

lemma at_joint (hf : Joint S f) {q} (hq : q ∈ 𝔻 ×ˢ S) : RegularAt (Function.uncurry f) q :=
  hf.reg.regAt ((opU.isOpen.prod hf.op).mem_nhds hq)

lemma change_eq (hf : Joint S f) :
    EqOn (change f) (MovingDomain.freeze (∂t (Function.uncurry f)) 0) S := fun p hp =>
  (hf.at_joint (q := (0, p)) ⟨zeroU, hp⟩).hasDerivAt_dot.deriv

lemma reg_change (hf : Joint S f) : RegularOn (change f) S := by
  have h := (hf.reg.timeDot (opU.isOpen.prod hf.op)).freeze 0
  rw [MovingDomain.fibre_prod_of_mem zeroU] at h
  exact h.congr hf.change_eq

lemma dirDerivWithin_eq (hf : Joint S f) (v : X) :
    EqOn (Function.uncurry (fun z => dirDerivWithin univ v (f z)))
      (dirDerivWithin univ (0, v) (Function.uncurry f)) (𝔻 ×ˢ S) :=
  fun _ hp => MovingDomain.dirDerivWithin_freeze (hf.at_joint hp) _

lemma derived (hf : Joint S f) (v : X) : Joint S fun z => dirDerivWithin univ v (f z) :=
  ⟨hf.op, (hf.reg.cds_univ (opU.isOpen.prod hf.op) [_]).congr (hf.dirDerivWithin_eq v)⟩

lemma dirDerivWithin_change [ModelVectorSpace X X₀]
    [ModelVectorSpace E E₀] (hf : Joint S f) {p} (hp : p ∈ S) (v : X) :
    dirDerivWithin univ v (change f) p = change (fun z => dirDerivWithin univ v (f z)) p := by
  have h : (0, p) ∈ 𝔻 ×ˢ S := ⟨zeroU, hp⟩
  have hr := hf.at_joint h
  rw [(hf.derived v).change_eq hp, dirDerivWithin_congr_open hf.op hp hf.change_eq]
  refine (MovingDomain.dirDerivWithin_freeze (hr.cd _) _).trans ?_
  rw [hr.dirDerivWithin_comm]
  exact dirDerivWithin_congr_open (opU.isOpen.prod hf.op) h (hf.dirDerivWithin_eq v).symm _

end Joint

lemma change_reg (h : IsOpen S)
    (a : RegularOn (fun p : 𝓡 × X => f p.1 p.2) (𝔻 ×ˢ S)) : RegularOn (change f) S :=
  Joint.reg_change ⟨h, a⟩

lemma Pulse.change_reg [FiniteDimensional 𝓡 X]
    [ModelVectorSpace X X₀] [ModelVectorSpace E E₀] (d : Pulse S f)
    (op : OpenRep S) (hf : ∀ z, ‖z‖ < 1 → RegularOn (f z) S) :
    RegularOn (change f) S :=
  (d.joint op hf).reg_change

end

/-! Swap parameter and time. -/

section

variable {S : Set ST} {Y f : 𝓡 → Vec} {p : ST}

abbrev slice (f : 𝓡 → Vec) (t : 𝓡) (q : ST) : AsymptoticVector3 := f q.1 (t, q.2)
abbrev area (S : Set ST) (t : 𝓡) := 𝔻 ×ˢ MovingDomain.fibre S t

namespace Joint

lemma reg_slice (hf : Joint S f) (t : 𝓡) : RegularOn (slice f t) (area S t) :=
  hf.reg.comp (S := area S t) (f := fun q => (q.1, t, q.2)) (by fun_prop) (fun _ h => h)

lemma sliceAt (hf : Joint S f) (hp : p ∈ S) : RegularAt (slice f p.1) (0, p.2) :=
  (hf.reg_slice _).regAt
    ((opU.isOpen.prod (MovingDomain.isOpen_fibre hf.op p.1)).mem_nhds ⟨zeroU, hp⟩)

lemma dot_slice (hf : Joint S f) (hp : p ∈ S) :
    ∂t (slice f p.1) (0, p.2) = change f p :=
  (hf.sliceAt hp).hasDerivAt_dot.deriv.symm

lemma dotted (hf : Joint S f) : Joint S fun z => ∂t (f z) :=
  hf.derived _

lemma dot_change (hf : Joint S f) (hp : p ∈ S) :
    ∂t (change f) p = change (fun z => ∂t (f z)) p :=
  hf.dirDerivWithin_change hp _

lemma snap_slice (hf : Joint S f) (hy : Joint S Y) (hp : p ∈ S) :
    MovingDomain.snap (slice Y p.1) (slice f p.1) (0, p.2) =
      change f p - MovingDomain.jacY (Y 0) (f 0) p *ᵥ change Y p := by
  rw [MovingDomain.snap_eq (hf.sliceAt hp), hf.dot_slice hp, hy.dot_slice hp]
  rfl

end Joint

end

/-! ## Analytic families of motions -/

/-- Eulerian velocity variation (at fixed positions). -/
def tangent (Y : 𝓡 → Vec) (p : ST) : AsymptoticVector3 :=
  change (fun z => MovingDomain.dot (Y z)) p - MovingDomain.strainY (Y 0) p *ᵥ change Y p

/-- Hypotheses to linearize. Forces at labels; parameter analytic disc.
Motion at zero unforced. Marker relatively closed. -/
structure Linearized (S K : Set ST) (Y H f : 𝓡 → Vec) : Prop where
  run : ∀ z ∈ 𝔻, MovingDomain.Euler S K (Y z) (H z ∘ MovingDomain.along (Y z)) (f z)
  travel : Joint S Y
  force : Joint S f
  unforced : EqOn (f 0) 0 S
  rim : IsOpen (S \ K)

end

section

variable {S K : Set ST} {Y H f : 𝓡 → Vec}

/-- Parameter-slice assumptions suffice for linearization. -/
public theorem linearized
    (h : ∀ z, ‖z‖ < 1 → MovingDomain.Euler S K (Y z) (H z ∘ MovingDomain.along (Y z)) (f z))
    (hy : Pulse S Y) (hf : Pulse S f) (hz : EqOn (f 0) 0 S) (hr : IsOpen (S \ K)) :
    Linearized S K Y H f := by
  have o := (h _ zeroU).move.op
  exact ⟨h, hy.joint o (fun z p => (h z p).move.reg),
    hf.joint o (fun z p => (h z p).reg_force), hz, hr⟩

namespace Linearized
variable (g : Linearized S K Y H f)
include g

abbrev vel (Y : 𝓡 → Vec) (z : 𝓡) := ∂t (Y z)
abbrev acc (Y : 𝓡 → Vec) (z : 𝓡) := ∂t (vel Y z)

lemma refMove : MovingDomain.Move S (Y 0) := (g.run _ zeroU).move
lemma jointV : Joint S (vel Y) := g.travel.dotted
lemma jointA : Joint S (acc Y) := g.jointV.dotted

public lemma reg : RegularOn (change Y) S :=
  g.travel.reg_change

public lemma dot : EqOn (∂t (change Y)) (change (fun z => ∂t (Y z))) S :=
  fun _ hp => g.travel.dot_change hp

/-! ### Linearized equation and launch

Work on each time-slice. Under snapshot derivation, acceleration
becomes recoil. -/

lemma inset (t : 𝓡) : MovingDomain.Inlage 𝔻 (area S t) (area K t) :=
  .prod opU (OpenRep.fibre g.refMove.op _) ((g.run _ zeroU).inset t)

lemma current (t : 𝓡) :
    MovingDomain.Current (area S t) (area K t) (slice Y t) (slice (vel Y) t)
      (slice H t ∘ MovingDomain.along (slice Y t)) := by
  apply Current.of_velocity_on (g.inset t).op
    (g.travel.reg_slice _) (g.jointV.reg_slice _)
    (g.inset t).sub
  rintro z ⟨x, hz, -⟩
  rw [area, area, MovingDomain.fibre_prod_of_mem hz, MovingDomain.fibre_prod_of_mem hz]
  exact (g.run z hz).velocity t

lemma tangent_slice (t : 𝓡) :
    EqOn (MovingDomain.freeze (tangent Y) t)
      (MovingDomain.freeze (MovingDomain.snap (slice Y t) (slice (vel Y) t)) 0)
      (MovingDomain.fibre S t) :=
  fun x hx => (g.jointV.snap_slice g.travel (p := (t, x)) hx).symm

lemma force_slice (t : 𝓡) :
    EqOn (MovingDomain.freeze (change f) t)
      (MovingDomain.freeze (MovingDomain.snap (slice Y t) (slice f t)) 0)
      (MovingDomain.fibre S t) := by
  intro x hx
  have hz : MovingDomain.jacY (Y 0) (f 0) (t, x) = 0 :=
    (MovingDomain.jacY_congr .rfl (g.unforced.eventuallyEq_of_mem (g.refMove.nhds hx))).trans
      (MovingDomain.jacY_const 0)
  have hs := g.force.snap_slice g.travel (p := (t, x)) hx
  rw [hz, Matrix.zero_mulVec, sub_zero] at hs
  exact hs.symm

lemma recoil_slice (t : 𝓡) :
    EqOn (MovingDomain.freeze (MovingDomain.recoil (Y 0) (tangent Y)) t)
      (MovingDomain.freeze (MovingDomain.snap (slice Y t) (slice (acc Y) t)) 0)
        (MovingDomain.fibre S t) := by
  intro x hx
  let p := (t, x)
  let A := MovingDomain.strainY (Y 0)
  have hp : p ∈ S := hx
  have dA : ∂t A p = MovingDomain.jacY (Y 0) (acc Y 0) p - A p * A p :=
    g.refMove.dot_jacY ((g.run _ zeroU).regAt hp) hp
  have hn := g.refMove.nhds hp
  have ra : RegularAt A p := g.refMove.reg_strainY.regAt hn
  have ry := g.travel.reg_change.regAt hn
  have rv := g.jointV.reg_change.regAt hn
  have dy : ∂t (change Y) p = change (vel Y) p := g.travel.dot_change hp
  have dv : ∂t (change (vel Y)) p = change (acc Y) p := g.jointV.dot_change hp
  refine Eq.trans ?_ (g.jointA.snap_slice g.travel hp).symm
  change dirDerivWithin univ _ (fun q => change (vel Y) q - A q *ᵥ change Y q) p +
      A p *ᵥ (change (vel Y) p - A p *ᵥ change Y p) = _
  unfold MovingDomain.dot at dA dy dv
  rw [rv.cdr.dirDerivWithin_sub (ra.cdr.mulVec ry.cdr), ra.cdr.dirDerivWithin_mulVec ry.cdr,
    dv, dy, dA, Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
  abel

omit g in
private lemma curl_swap (Y f : 𝓡 → Vec) (t z : 𝓡) (x : AsymptoticVector3) :
    MovingDomain.curlY (slice Y t) (slice f t) (z, x) = MovingDomain.curlY (Y z) (f z) (t, x) := rfl

lemma eqn_slice (t : 𝓡) :
    EqOn (MovingDomain.freeze (MovingDomain.curlY (Y 0) (MovingDomain.recoil (Y 0) (tangent Y))) t)
      (MovingDomain.freeze (MovingDomain.curlY (Y 0) (change f)) t) (MovingDomain.fibre S t) := by
  have eqn : EqOn (MovingDomain.curlY (slice Y t) (slice (acc Y) t))
      (MovingDomain.curlY (slice Y t) (slice f t)) (area S t) := by
    rintro ⟨z, x⟩ ⟨hz, hx⟩
    rw [curl_swap, curl_swap]
    exact (g.run z hz).eqn (t, x) hx
  have e := (g.current t).move.curl_snap (g.jointA.reg_slice _) (g.force.reg_slice _) eqn
  intro x hx
  have hn := (g.refMove.place t).nhds hx
  rw [MovingDomain.freeze_curlY, MovingDomain.freeze_curlY,
    MovingDomain.curlAt_congr .rfl ((g.recoil_slice t).eventuallyEq_of_mem hn),
    MovingDomain.curlAt_congr .rfl ((g.force_slice t).eventuallyEq_of_mem hn)]
  rw [show MovingDomain.freeze (Y 0) t = MovingDomain.freeze (slice Y t) 0 from rfl,
    ← MovingDomain.freeze_curlY, ← MovingDomain.freeze_curlY]
  exact e (show (0, x) ∈ area S t from ⟨zeroU, hx⟩)

/-- If launching with fixed placement, launch also linearizes. -/
public lemma launch {t} {m : 𝓡 → AsymptoticVector3 → AsymptoticVector3}
    (hl : ∀ z ∈ 𝔻, MovingDomain.Starts S (Y z) (∂t (Y z)) t (m z))
    (hy : ∀ z ∈ 𝔻, EqOn (MovingDomain.freeze (Y z) t)
      (MovingDomain.freeze (Y 0) t) (MovingDomain.fibre S t))
    (hp : Pulse (MovingDomain.fibre S t) m) :
    MovingDomain.Starts S (Y 0) (tangent Y) t (change m) := by
  have rm : RegularOn (Function.uncurry m) (area S t) :=
    Disc.joint (OpenRep.fibre g.refMove.op _) (fun z hz => (hl z hz).reg_m) hp
  have hz : EqOn (∂t (slice Y t)) 0 (area S t) := by
    rintro ⟨z, x⟩ ⟨hz, hx⟩
    have hd := ((g.current t).move.regAt (p := (z, x)) ⟨hz, hx⟩).hasDerivAt_dot
    apply hd.unique
    refine (hasDerivAt_const z (Y 0 (t, x))).congr_of_eventuallyEq ?_
    filter_upwards [opU.isOpen.mem_nhds hz] with a ha using hy a ha hx
  have ll : ∀ z, (MovingDomain.fibre (area S t) z).Nonempty →
      MovingDomain.Starts (area S t) (slice Y t)
        (slice (vel Y) t) z (MovingDomain.freeze (Function.uncurry m) z) := by
    rintro z ⟨x, hz, -⟩
    rw [MovingDomain.Starts, area, MovingDomain.fibre_prod_of_mem hz]
    exact hl z hz
  have h := (g.current t).move.launch_snap (g.current t).reg rm ll hz 0
  rw [MovingDomain.Starts, area, MovingDomain.fibre_prod_of_mem zeroU] at h
  refine h.congr (fun _ _ => rfl) (g.tangent_slice t) fun x hx => ?_
  have hn := (g.current t).move.nhds (p := (0, x)) ⟨zeroU, hx⟩
  exact (rm.regAt hn).hasDerivAt_dot.deriv

/-! ### Glow and incident variation -/

omit g in
lemma glow_swap (Y v : 𝓡 → Vec) (S : Set ST) (t : 𝓡) {z} (hz : z ∈ 𝔻) (x : AsymptoticVector3) :
    MovingDomain.glow (area S t) (slice Y t) (slice v t)
      (z, x) = MovingDomain.glow S (Y z) (v z) (t, x) := by
  rw [MovingDomain.glow, MovingDomain.glow, area, MovingDomain.fibre_prod_of_mem hz]

variable [NearlyInternal.ColKernelTheory]

public lemma glowReg (t : 𝓡) : RegularOn
    (fun p : ST => MovingDomain.glow S (Y p.1) (∂t (Y p.1)) (t, p.2)) {p | ‖p.1‖ < 1} := by
  rw [show {p : ST | ‖p.1‖ < 1} = 𝔻 ×ˢ univ by ext; simp]
  refine ((g.current t).reg_glow (g.inset t)).congr ?_
  rintro ⟨z, x⟩ ⟨hz, -⟩
  exact (glow_swap Y (vel Y) S t hz x).symm

/-- Glow derivative on the whole physical space. -/
public lemma glow_deriv (p) :
    HasDerivAt (fun z => MovingDomain.glow S (Y z) (∂t (Y z)) p)
      (MovingDomain.glow S (Y 0) (tangent Y) p) 0 := by
  obtain ⟨t, x⟩ := p
  have nh := (opU.prod (.univ (X := AsymptoticVector3))).isOpen.mem_nhds
    (show (0, x) ∈ _ from ⟨zeroU, trivial⟩)
  have hd := (((g.current t).reg_glow (g.inset t)).regAt nh).hasDerivAt_dot
  rw [(g.current t).dot_glow (g.inset t) (show (0, x).1 ∈ 𝔻 from zeroU), MovingDomain.glow, area,
    MovingDomain.fibre_prod_of_mem zeroU] at hd
  have eq : (fun z => MovingDomain.glow S (Y z) (vel Y z) (t, x)) =ᶠ[𝓝 0]
      fun z => MovingDomain.glow (area S t) (slice Y t) (slice (vel Y) t) (z, x) := by
    filter_upwards [opU.isOpen.mem_nhds zeroU] with z hz using (glow_swap _ _ _ _ hz _).symm

  convert hd.congr_of_eventuallyEq eq using 1
  rw [MovingDomain.glow]
  exact congrFun ((g.refMove.place t).glow_congr (fun _ _ => rfl)
    (g.tangent_slice t)) x

lemma incident_deriv {t x} (hx : x ∈ MovingDomain.fibre S t) :
    HasDerivAt (fun z => H z (MovingDomain.along (Y 0) (t, x)))
      (∂t (slice H t) (0, Y 0 (t, x))) 0 := by
  have hr := (g.current t).reg_incident_phys (g.inset t)
  have nh := (g.current t).move.opImage.isOpen.mem_nhds ⟨(0, x), ⟨zeroU, hx⟩, rfl⟩
  exact (hr.regAt nh).hasDerivAt_dot

lemma velocity (t : 𝓡) :
    MovingDomain.Velocity (MovingDomain.fibre S t) (MovingDomain.fibre K t)
      (MovingDomain.freeze (Y 0) t) (MovingDomain.freeze (tangent Y) t)
      (MovingDomain.freeze (change H ∘ MovingDomain.along (Y 0)) t) := by
  have ho : IsOpen (area S t \ area K t) := by
    rw [area, area, prod_sdiff_prod, sdiff_self, empty_prod, union_empty]
    exact opU.isOpen.prod (MovingDomain.isOpen_fibre g.rim t)
  have v := ((g.current t).by_snap (g.inset t) ho).velocity 0
  rw [area, area, MovingDomain.fibre_prod_of_mem zeroU, MovingDomain.fibre_prod_of_mem zeroU] at v
  exact v.congr (fun _ _ => rfl) (g.tangent_slice t) fun _ hx => (g.incident_deriv hx).deriv

/-- Linearized Euler, with physical incident differentiated at fixed positions. -/
public lemma delta : MovingDomain.Delta S K (Y 0) (tangent Y)
    (change H ∘ MovingDomain.along (Y 0)) (change f) where
  toCurrent := Current.of_velocity g.refMove.op g.refMove.reg
    (g.jointV.reg_change.sub (g.refMove.reg_strainY.mulVec g.travel.reg_change)) g.velocity
  reg_force := g.force.reg_change
  eqn p hp := g.eqn_slice p.1 (show p.2 ∈ _ from hp)

end Linearized

end

/-! ## Varying a launched run -/

public section

namespace Linearized

open SupplementaryPaths

variable {Y H F : 𝓡 → Motion} {U : Set 𝓡} {Ω : Set AsymptoticVector3}

section

variable {K : Set AsymptoticVector3} {P : 𝓡 → AsymptoticVector3 → 𝓡}
variable {h : 𝓡 → 𝓡 → AsymptoticVector3 → AsymptoticVector3}
  {τ : 𝓡} {g : AsymptoticVector3 → AsymptoticVector3}
variable (run : ∀ z, ‖z‖ < 1 → LaunchedMotion U Ω K τ g (P z) (Y z) (h z) (F z))

include run

local notation "S" => SProd.sprod U Ω

lemma of_run
    (py : Pulse S Y) (pf : Pulse S F) (zero : EqOn (F 0) 0 S) (closed : IsClosed K) :
    Linearized S (U ×ˢ K) Y (fun z => Function.uncurry (h z)) F :=
  linearized (fun z hz => (run z hz).euler) py pf zero (by
    let r := run 0 zeroU
    rw [prod_sdiff_prod, sdiff_self, empty_prod, union_empty]
    exact r.time.isOpen.prod (r.op.isOpen.sdiff closed))

lemma run_launch (l : Linearized S (U ×ˢ K) Y (fun z => Function.uncurry (h z)) F)
    (pp : Pulse Ω P) :
    MovingDomain.Launch Ω (MovingDomain.freeze (Y 0) τ)
      (MovingDomain.freeze (tangent Y) τ) (dz (change P)) := by
  have e := MovingDomain.fibre_prod_of_mem (run 0 zeroU).start Ω
  have a := l.launch (fun z hz => (run z hz).starts) (by
    rw [e]
    exact fun z hz => (run z hz).anchor.trans (run 0 zeroU).anchor.symm) (by
    rw [e]
    exact fun _ hx => (pp _ hx).smul (Disc.const _))
  rw [MovingDomain.Starts, e] at a
  exact a.congr (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ hx => (deriv_smul_const ((pp _ hx).differentiableAt zeroU) (asymptoticUnitVec 2)).symm)

end

open Repinning Ports

variable [Params] [HarmonicTransfer.Return.Baseline] [Sales] [NearlyInternal.ColKernelTheory]

/-- Bill the tangent glow exactly. -/
lemma charge_deriv {K} (l : Linearized (U ×ˢ Ω) K Y H F)
    (χ : 𝓡 → 𝓡) (hχ : ∀ t ∈ hours, χ t ≠ 0 → t ∈ U) :
    HasSlope (fun z => charge Ω (Y z) χ)
      (emit (fun t x => χ t • MovingDomain.glow (U ×ˢ Ω) (Y 0) (tangent Y) (t, x))) := by
  have eq (t) (ht : t ∈ hours) (z x) :
      beam Ω (Y z) χ t x = χ t • MovingDomain.glow (U ×ˢ Ω) (Y z) (∂t (Y z)) (t, x) := by
    by_cases h : χ t = 0
    · simp [beam, dim, h]
    · rw [← aura_glow (hχ t ht h)]
      rfl
  refine Sales.reg_tangent ?_ ?_
  · intro t ht
    simp_rw [eq t ht]
    exact (RegularOn.const (χ t)).smul ((l.glowReg t).mono
      fun _ hp => mem_ball_zero_iff.mp hp.1)
  · intro t ht x _
    simp_rw [eq t ht]
    exact (l.glow_deriv (t, x)).const_smul (χ t)

end Linearized

end

end PressureFeedback.Motor

end

end OAI.MathematicalPhysics.NavierStokes
