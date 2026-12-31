module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Wake.Axis.PhaseSpaceField
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BroadInversion.Jac.obiMomentLaw
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BroadInversion.Bridge.Definition
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Spin.SectionDataInPhaseGauge
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CoreActive


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.BroadInversion
open Analysis.AsymptoticField Set Bridge Ray
open scoped FastPack

variable [Scale]

structure Paths where
  /-- Where lifts give physical values. -/
  sample : PhysPt → 𝓡 → Prop
  /-- Mean reciprocal speed; time delay is d*tau. -/
  tau : Pt → 𝓡
  /-- Earlier speed parameter. -/
  q₁ : Pt → 𝓡
  /-- Earlier axial velocity. -/
  u : Pt → 𝓡
  /-- Earlier reciprocal square radius; multiply by angular
  momentum to get angular velocity. -/
  factor : Pt → 𝓡
  /-- Integrated ratio to angular momentum. -/
  avg : Pt → 𝓡

namespace Paths

open TrigonometricField

open Wake.Axis (Packet Velocity)
open Packet (playQ)
open Compact (speed damp pitch)

/-- Reference fields and the packets they play, with Newton equations,
slow geometry and bounds coming from the direct Engine. -/
structure Ready (i : Bank) (x : Jac.Base) (b v s m : Qpkt) : Prop where
  ok : x.OK
  slow : x.Slow
  cont : dt x.l.m + dz x.l.j + PhysQ.da (x.l.m * x.l.v) + PhysQ.dq (x.l.m * x.l.w) = 0
  drift : x.l.w = playQ damp *
    (x.l.u - playQ speed + playQ speed * playQ pitch * x.l.v)
  vel_z : Velocity b
  vel_a : Velocity v
  angular : Wake.Axis.Packet s
  mass : Wake.Axis.Packet m
  bound : ∀ j p, p ∈ qSlab.dom → ‖m j p‖ ≤ ElasticDrive.majorant i p.2
  axial : x.l.u = playQ speed + playQ b
  turn : x.l.v = playQ v
  momentum : x.C * x.l.v = playQ s
  density : x.l.m = playQ m

def lift (f : Qpkt) (p : Pt) : 𝓡 := cre (Packet.lift f p.1)

def velocity (x : Jac.Base) (y : PhysPt) : PhysPt :=
  (((((1, cre (x.l.u y)), cre (x.l.v y)), 0), 0), cre (x.l.w y))

abbrev distance (p : Pt) := p.z - Bs / 2

variable (h : Paths)

def time (p : Pt) := p.t - p.d * h.tau p
def gamma (s : Qpkt) (p : Pt) := lift s p * h.avg p

/-- Physical coordinates at axial delay. -/
def foot (s : Qpkt) (θ ψ : 𝓡) (p : Pt) : PhysPt :=
  place ((h.time p, p.z - p.d), p.y) (θ - p.d * h.gamma s p) ψ (h.q₁ p)

def sectionTau (p : Pt) := h.tau (p.1, distance p)

/-- Chart coordinates upon reaching the section. -/
def gate (p : Pt) : Exit :=
  (((p.t - distance p * h.sectionTau p, p.y), h.q₁ (p.1, distance p)), p.φ)

def Hit (p : Pt) : Prop :=
  distance p < dMax ∧ (h.gate p).t ∈ timeTile.dom

abbrev accuracy := Real.exp (-0.27)

open Filter Topology

/-- Output for a lift of density m and angular momentum s. -/
structure OK (i : Bank) (x : Jac.Base) (s m : Qpkt) : Prop where
  mass : RegularOn (lift m) domain
  ang : RegularOn (lift s) domain
  regTau : RegularOn h.tau domain
  regQ : RegularOn h.q₁ domain
  regU : RegularOn h.u domain
  regFactor : RegularOn h.factor domain
  regAvg : RegularOn h.avg domain
  perMass : Periodic (lift m)
  perAng : Periodic (lift s)
  perTau : Periodic h.tau
  perU : Periodic h.u
  perFactor : Periodic h.factor
  perAvg : Periodic h.avg
  /-- Sweep in speed: on a local interval adequate for kernels,
  sample when phase equals a fixed angle plus fast slope over speed. -/
  slope (s : Surf) (ht : s.1.1 ∈ timeTile.dom) (hz : Bs / 2 < s.1.2) (hy : s.2 ∈ yBand.dom)
      (θ ψ q₀ : 𝓡) (hq : q₀ ∈ qBand.dom) :
    ∃ a b : 𝓡, ‖s.1.2‖ < ‖b‖ ∧ ∀ q ∈ qBand.dom,
      ‖q - q₀‖ ≤ ‖s.1.2‖⁻¹ → h.sample (place s θ ψ q) (a + b / q)
  foot_q : ∀ p ∈ domain, h.q₁ p ∈ qBand.dom
  foot_zero : ∀ p ∈ domain, p.d = 0 → h.q₁ p = p.q
  dens_eq : ∀ θ ψ, ∀ p ∈ domain, h.sample (here θ ψ p) p.φ →
    x.l.m (here θ ψ p) = lift m p
  /-- `foot` gives true motion in delay, from every sample
  with physical angles θ and ψ (the latter a marker). -/
  deriv : ∀ θ ψ, ∀ p ∈ domain, h.sample (here θ ψ p) p.φ → h.time p ∈ timeTile.dom →
    HasDerivAt (fun d => h.foot s θ ψ (p.1, d))
      ((-(h.u p)⁻¹) • velocity x (h.foot s θ ψ p)) p.d
  vel : ∀ θ ψ, ∀ p ∈ domain, h.sample (here θ ψ p) p.φ → h.time p ∈ timeTile.dom →
    let y := h.foot s θ ψ p
    x.l.u y = h.u p ∧
    x.l.v y = ((lift s p * h.factor p : 𝓡) : 𝓒) ∧
    x.l.w y = cre (x.l.w y)

  jetMass : ∀ p ∈ domain, JetBound (Bridge.cap p) (lift m) p (Real.exp (-0.28))
  band : ∀ p ∈ domain, lift m p ≠ 0 → ElasticDrive.majorant i p.q ≠ 0
  jetTau : ∀ p ∈ domain, JetBound (Bridge.cap p) (fun p => h.tau p - p.q⁻¹) p accuracy
  jetU : ∀ p ∈ domain, JetBound (Bridge.cap p) (fun p => h.u p - p.q) p accuracy
  jetFactor : ∀ p ∈ domain, JetBound (Bridge.cap p) (fun p => h.factor p - 1) p accuracy
  jetAvg : ∀ p ∈ domain, JetBound (Bridge.cap p) (fun p => h.avg p - p.q⁻¹) p accuracy

  jetGateTime : ∀ p ∈ domain, distance p < dMax →
    JetBound (Bridge.cap p) (fun p => h.sectionTau p - p.q⁻¹) p accuracy
  jetGateQ : ∀ p ∈ domain, distance p < dMax →
    JetBound (Bridge.cap p) (fun p => (h.gate p).q - p.q) p accuracy
  /-- On reaching the section during the tile: momentum read off
  from section locally; nonvanishing density transfers too. -/
  hit : ∀ p ∈ domain, h.Hit p →
    (h.gate p).q ∈ qBand.dom ∧
    lift s =ᶠ[𝓝 p] (fun p => Spin.exit s (h.gate p)) ∧
    (lift m p ≠ 0 → Spin.exit m (h.gate p) ≠ 0)
  /-- Otherwise we run off to early times and momentum vanishes locally. -/
  miss : ∀ p ∈ domain, ¬ h.Hit p →
    lift s =ᶠ[𝓝 p] 0 ∧ (distance p < dMax → (h.gate p).t < Time.start)

end Paths
end HarmonicTransfer.BroadInversion

end

end OAI.MathematicalPhysics.NavierStokes
