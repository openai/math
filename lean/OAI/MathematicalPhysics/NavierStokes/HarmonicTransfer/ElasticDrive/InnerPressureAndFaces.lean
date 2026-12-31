module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.DerivativeRateCalculusForPackets
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.StageElasticDrive
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ExteriorPotential.PreservationByGraphConversion
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Ride.DirectSolution
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.VerticalPacketOperators
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Asymptotic.FastRig
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MacroBasic


open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.ElasticDrive

open Analysis.AsymptoticField Packet Set
open scoped FastPack

variable [Scale]

namespace BoreBounds

/-- Coarse size. -/
abbrev size : ℝ := Real.exp (-0.41)

/-- Low pressure budget (includes the low elastic term). -/
abbrev lowErr : ℝ := ‖A‖ / ‖K‖ ^ 2 * Real.exp (-0.5 * Ex.e)

/-- Accuracy for K pressure. -/
abbrev err : ℝ := ‖A‖ * Real.exp (-0.287) * ‖D‖ ^ 880

/-- Coarse size and structure. -/
structure Small {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E]
    [NormedSpace 𝓡 E] [Frame E] {b : Tile E} (w : Width) (f : Packet b) : Prop where
  good : Good w f
  bound : WOver f tWeight univ (.const size)

/-- Model elasticity at all labels. -/
def leading (f : Ypk) := red (Elastic.pad (K • f))

/-- Envelope for pressure (D and K, after replacing K pressure). -/
abbrev price := ‖A‖ * ‖D‖ ^ 180

abbrev pCost : Cost := ⟨lowErr, price, price⟩
abbrev rCost : Cost := ⟨lowErr, price, err⟩

abbrev u2 (z : 𝓡) : Cost := .const (Real.exp (-5) * zGain z ^ 2)

/-- Pressure contribution: approximation by a target `f₀` (on K, meant
to capture its leading part), bound on all labels, decay (two gains
upstream; one gain downstream for pure).
-/
structure Paid {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X]
    [NormedSpace 𝓡 X] [Frame X] {a : Tile X}
    (μ : Bool) (w : Width) (f f₀ : Packet a) : Prop where
  good : Good w f
  bound : WOver f tWeight univ pCost
  approx : WOver (f - f₀) tWeight univ rCost
  up {z} : ZLeft ‖B‖ z → WOver f tWeight (ZPatch z) (u2 z)
  down {z} : ZRight ‖B‖ z → μ = false → WOver f tWeight (ZPatch z) (.const (price * zGain z))

/-- Model pressure location from a state. -/
def aim (s : State) (b : Bank) : Ypk :=
  liftY s.Pk + if b = .spin then Elastic.pad (K • kp (s.rows b).n) else 0

/-- At the inner wall. -/
structure Edge [Vacuum] (w : Width) (s : State) : Prop where
  valid : ExteriorPotential.Valid s.iY
  diY : Small w s.diY
  iF : Small w s.iF
  dip : Small w s.dip
  bore : Small w s.bore
  mismatch : Small w s.mismatch
  kp : kp s.mismatch = s.mismatch

/-- Estimates throughout one bank. -/
structure Face [Vacuum] (μ : Bool) (w : Width) (s : State) (b : Bank) : Prop where
  dY : Small w (s.dY b)
  p : Small w (s.p b)
  area : Ride.AreaBounds (liftQ (s.dY b))
  press : Ride.PressBounds μ (liftQ (s.p b))
  decay (z) :
    WOver (s.p b) tWeight (ZPatch z) (.const (‖A‖ * ‖D‖ ^ 180 * maskGain μ z))
  approx : WOver (s.p b - red (aim s b)) tWeight univ rCost

end BoreBounds
open BoreBounds

structure State.Bore [Vacuum] (μ : Bool) (w : Width) (s : State) : Prop where
  edge : Edge w s
  face : ∀ b, Face μ w s b

class BoreLaw [Vacuum] : Prop where
  raw {μ w} (hd : Direct μ w) {s : State} (hi : s.input.OK w)
    (hr : s.rows.Box μ w) (he : Paid μ w s.elastic (kp (leading (s.rows .spin).n))) :
    s.Bore μ w
  coarse {μ w} (hd : Direct μ w) {s : State} (hi : s.input.OK w)
    (hr : s.rows.Box μ w) (he : Small w s.elastic) :
    Edge w s ∧ ∀ b, Small w (s.dY b) ∧ Small w (s.p b)

variable [Elastic]
open ElasticDrive.Elastic

/-- Direct elasticity requirements (proved for the virtual pad; see `PadEstimate`). -/
class ElasticLaw : Prop where
  paid {μ w} (hd : Direct μ w) {m : Mom} (hm : m.Box μ w) :
    Paid μ w (response μ m.n) (kp (leading m.n))
  rig {μ w} (hd : Direct μ w) :
    RigOn (response μ) {f | ∃ m : Mom, m.Box μ w ∧ m.n = f}
  front {μ w μ' w'} (hd : Direct μ w) (hd' : Direct μ' w')
    {m m' : Mom} (hm : m.Box μ w) (hm' : m'.Box μ' w')
    (ha : Agree (Column HarmonicTransfer.front) m.n m'.n) :
    Agree (Column HarmonicTransfer.front) (response μ m.n) (response μ' m'.n)
  precore {μ w μ' w'} (hd : Direct μ w) (hd' : Direct μ' w')
    {m m' : Mom} (hm : m.Box μ w) (hm' : m'.Box μ' w')
    (ha : Agree (Column HarmonicTransfer.precore) m.n m'.n) :
    Agree (Column HarmonicTransfer.precore) (response μ m.n) (response μ' m'.n)
  y_rate {m : Mom} (hm : m.Box false .narrow) (hy : m.n.YRate) :
    (response false m.n).YRate
  short {m : Mom} (hm : m.Box false .narrow)
    (ha : Agree (Column {z | ‖emissionTimescale‖ < ‖z‖}) m.n 0) :
    Agree (Column {z | ‖emissionTimescale‖ < ‖z‖}) (response false m.n) 0

variable [Vacuum] [BoreLaw] [ElasticLaw]

theorem State.Trial.bore {μ w} {s : State} (hs : s.Trial μ w) : s.Bore μ w :=
  BoreLaw.raw hs.direct hs.input hs.rows
    (hs.elastic_eq.symm ▸ ElasticLaw.paid hs.direct (hs.rows _))

end HarmonicTransfer.ElasticDrive

/-! ## Analytic dependence in the radial updates -/

namespace HarmonicTransfer.ElasticDrive.State
open Analysis.AsymptoticField Packet
open scoped FastPack

variable [Scale] {s : Set State}

theorem rig_mom (b : Bank) : RigOn (fun x : State => x.rows b) s :=
  (RigOn.id (s := s)).snd.fst.apply b

theorem rig_feed : RigOn feed s := (RigOn.id (s := s)).fst.fst

@[fun_prop] theorem rig_N : RigOn N s :=
  Asymptotic.RigOn.padd (Asymptotic.RigOn.pmap (rig_mom .core).fst _)
    (Asymptotic.RigOn.pmap (rig_mom .spin).fst _)

@[fun_prop] theorem rig_flux : RigOn flux s :=
  Asymptotic.RigOn.padd (Asymptotic.RigOn.pmap (rig_mom .core).snd.fst _)
    (Asymptotic.RigOn.pmap (rig_mom .spin).snd.fst _)

@[fun_prop] theorem rig_diY : RigOn diY s :=
  Asymptotic.RigOn.psub rig_feed.snd.fst rig_N

@[fun_prop] theorem rig_iY : RigOn iY s :=
  Asymptotic.RigOn.padd (RigOn.const _) rig_diY

@[fun_prop] theorem rig_iF : RigOn iF s :=
  Asymptotic.RigOn.psub (Asymptotic.RigOn.padd rig_feed.snd.snd.fst
    (Asymptotic.RigOn.pmap (Asymptotic.RigOn.pmap
      (Asymptotic.RigOn.psub rig_flux ((RigOn.const _).smul rig_N)) _) _))
      (Asymptotic.RigOn.pmap (Asymptotic.RigOn.padd (Asymptotic.RigOn.pmap rig_N _)
        ((RigOn.const _).smul (Asymptotic.RigOn.pmap rig_N _))) _)

@[fun_prop] theorem rig_dY (b : Bank) : RigOn (fun x => dY x b) s := by
  refine Asymptotic.RigOn.psub (rig_feed.fst.apply b).fst ?_
  cases b with
  | core => exact Asymptotic.RigOn.padd (Asymptotic.RigOn.pmap
    (Asymptotic.RigOn.pmap (rig_mom .spin).fst _) _) (Asymptotic.RigOn.pmap (rig_mom .core).fst _)
  | spin => exact Asymptotic.RigOn.pmap (rig_mom .spin).fst _

variable [Vacuum] [ExteriorPotential.API]

theorem rig_dip (h : ∀ x ∈ s, ExteriorPotential.Valid x.iY) : RigOn dip s :=
  Asymptotic.RigOn.padd
    ((ExteriorPotential.all_rigOn rig_iY rig_iF (fun _ hx => h _ hx)).pressure .inner)
    rig_feed.snd.snd.snd

theorem rig_bore (h : ∀ x ∈ s, ExteriorPotential.Valid x.iY) : RigOn bore s :=
  Asymptotic.RigOn.padd (Asymptotic.RigOn.psub (rig_dip h) (Asymptotic.RigOn.pmap (rig_dip h) _))
    (Asymptotic.RigOn.pmap (RigOn.id (s := s)).fst.snd.fst _)

theorem rig_mismatch (h : ∀ x ∈ s, ExteriorPotential.Valid x.iY) : RigOn mismatch s :=
  Asymptotic.RigOn.psub (rig_bore h) (rig_dip h)

theorem rig_p (h : ∀ x ∈ s, ExteriorPotential.Valid x.iY) (b : Bank) : RigOn (fun x => p x b) s := by
  refine Asymptotic.RigOn.padd (Asymptotic.RigOn.padd
    (rig_feed.fst.apply b).snd (Asymptotic.RigOn.pmap (rig_bore h) _)) ?_
  cases b with
  | core => exact Asymptotic.RigOn.pmap (rig_mom .core).snd.snd _
  | spin =>
    exact Asymptotic.RigOn.padd (Asymptotic.RigOn.padd
      (Asymptotic.RigOn.pmap (Asymptotic.RigOn.pmap (rig_mom .core).snd.snd _) _)
      (Asymptotic.RigOn.pmap (rig_mom .spin).snd.snd _)) (RigOn.id (s := s)).snd.snd

end HarmonicTransfer.ElasticDrive.State

/-! ## Flux and area helpers -/

namespace HarmonicTransfer.ElasticDrive.BoreBounds

open Analysis.AsymptoticField Set Packet
open scoped FastPack
open ContinuousLinearMap renaming map_add → ladd, map_sub → lsub

variable [Scale]

lemma iY_eq (s : State) : s.iY = ExteriorPotential.half +
    s.diY := by rw [ExteriorPotential.half_real]; rfl

lemma iY_sub (s : State) : s.iY - ExteriorPotential.half = s.diY := by
  rw [iY_eq, add_sub_cancel_left]

/-- Convective derivative. -/
def cv (f : Skt) := dt f + U • dz f

lemma cv_coe (f : Skt) : dt f + (U : 𝓒) • dz f = cv f := by
  exact congrArg (dt f + ·) (algebraMap_smul 𝓒 _ _)

lemma cv_sub (f g : Skt) : cv (f - g) = cv f - cv g := by
  unfold cv; rw [lsub, lsub, smul_sub, sub_add_sub_comm]

lemma cv_iY (s : State) : cv s.iY = cv s.diY := by
  unfold cv
  rw [iY_eq, ladd, ladd, ExteriorPotential.half, map_smul, map_smul, pd_one, pd_one,
    smul_zero, zero_add, zero_add]

variable {w : Width} {s : State}

lemma yMacro (hy : Good w s.diY) : Macro w s.iY :=
  (Macro.one.smul _).add hy.macro

lemma iY_outputs [Vacuum] [ExteriorPotential.API]
    (hv : ExteriorPotential.Valid s.iY) (hy : Good w s.diY)
    (hf : Good w s.iF) : ExteriorPotential.Outputs fun g => Good w (g s.iY s.iF) :=
  ExteriorPotential.all_good hv (yMacro hy)
    (by rw [State.iY, star_add, hy.real, star_smul, star_one, star_trivial]) hf

end HarmonicTransfer.ElasticDrive.BoreBounds

end

end OAI.MathematicalPhysics.NavierStokes
