module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CascadeTransport.Signature
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CascadeTransport.Gauge
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CascadeTransport.RidingAtPoseIdentity
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Inside a ride

Drive coefficients and tracks witnessing the ride stages. These are not
needed for the game specification. They're used in the verification:
through a whole leg and at the joins, reading a passenger as an initial-value
problem (also its linearized equation), and relating physical motions — and
wet emissions — to the modeled ones.

* `GimbalLaw`: credentials for the actual ride, and feeding into wet emission.
* `TorqueLaw`: drive geometry, used in comparing reruns.
-/

open scoped OAI.Analysis.VectorCalculus

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.Calculus.RightDerivative OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.CascadeTransport

open Analysis.AsymptoticField RegularStages CapsuleExposure PacketTravel ParabolicEvolution
open scoped FastCol

variable [Scale]

/-! ## The realized ride and wet emission -/

section

variable [Params] [Width]

abbrev PortAt (l : Leg) := Ultra (Cell (route l))

/-- Landing gain. Nontrivial only for the direct leg to Main. -/
def gain {l : Leg} (a : Dot (Air l).X) : Dot 𝓡 :=
  ((forecast l).run a.l).r.r.l

def finish {l : Leg} (x : Dot (Stream l)) : Dot (Parcel (lands l)) :=
  (PktStream.trace (Hyper.std l.stop) x.val, PktStream.trace (Hyper.std l.stop) x.vel)

structure Rig (l : Leg) where
  drive (j : PortAt l) : Air l ⇝ VS.of Motor
  track (k : Crew) : Load l k ⇝ Track l k
  /-- See `Rotor.Turns.motor_represents` for descent. -/
  rawDrive (i : ℕ) (j : Cell (route l) i) : (Air l).raw i → Wire

class Gimbal where
  rig (l) : Rig l

abbrev drive [Gimbal] (l) := (Gimbal.rig l).drive
abbrev track [Gimbal] (l) := (Gimbal.rig l).track

namespace Raw

variable {l : Leg} {k : Crew}

def gain (i) (a : (Air l).raw i) : ℝ :=
  (prepare 1 l a.1).2.2.1

def tracks (g : Rig l) (r : rides l k) (i) (x : (Load l k).raw i) : (Track l k).raw i :=
  fun j => shoot l i (g.rawDrive i (port r j) x.1) (x.2 j)

def landsAt (g : Rig l) (r : rides l k) (i) (x : (Load l k).raw i) :
    (Batch (lands l) k).raw i :=
  fun j => gain i x.1 • (tracks g r i x j).pkt l.stop

variable [Gimbal]

abbrev drive (l) := (Gimbal.rig l).rawDrive
abbrev track (r : rides l k) := tracks (Gimbal.rig l) r
abbrev ride (r : rides l k) := landsAt (Gimbal.rig l) r

end Raw

abbrev waterLimit : ℝ := Real.exp (-2 * Expo.visc)

variable {l : Leg}

structure Rig.Law (m : Method l) (g : Rig l) : Prop where
  warm {a} : m.gate a → Warm l ((steam l).out a.1)
  water {a} : m.gate a → ‖a.2‖ ≤ waterLimit
  refill {a} : m.gate a → ∀ n, ‖n‖ ≤ waterLimit → m.gate (a.1, n, a.2.2)
  drive_ni : NearlyInternalOn (fun p : Dot (Air l).X × PortAt l => (g.drive p.2).run p.1)
    {p | m.gate p.1.val}
  drive_reg j : (g.drive j).Reg (Budget.fee 929.34)
  drive_ok j a : (g.drive j).Ok a ↔ m.gate a
  track_reg k : (g.track k).Reg (Budget.fee 929.35)
  track_ok k x : (g.track k).Ok x ↔ (m.ride k).Ok x
  cap k {a} (h : m.gate a) (z) : ‖(g.track k).out (a, z)‖ ≤ ‖z‖
  stamp {k} (r : rides l k) (x : Dot (Load l k).X) (h : m.gate x.l.val) (j) :
    Stamp l ((g.drive (uport r j)).run x.l) (dget x.r j) (dget ((g.track k).run x) j)
  lands {k} (x : Dot (Load l k).X) (j) :
    dget ((m.ride k).run x) j =
      dscale (CascadeTransport.gain x.l) (finish (dget ((g.track k).run x) j))
  track_represents {k} (r : rides l k) {x₀ x} : Represents x₀ x → m.gate x.1 →
    Represents (fun i => Raw.tracks g r i (x₀ i)) ((g.track k).out x)
  ride_represents {k} (r : rides l k) {x₀ x} : Represents x₀ x → m.gate x.1 →
    Represents (fun i => Raw.landsAt g r i (x₀ i)) ((m.ride k).out x)

/-! ### Splash stage before visibility -/

variable [Wet]

namespace Splash

open Budget

abbrev Toss (l : Leg) := Near (route l) ×ₚ Harvest

def wet (l : Leg) (k : Crew) : Steam ×ₚ Track l k ⇝ Toss l :=
  ((Arrow.clm (Wet.lab l k)).comp .snd).prod (Wet.cast l k)

def here (g : Rig l) (k : Crew) : Load l k ⇝ Steam ×ₚ Track l k :=
  ((steam l).comp (Arrow.fst.comp .fst)).prod (g.track k)

def cloud (g : Rig l) (k : Crew) := (wet l k).comp (here g k)

/-- Sign-stage splash, wiring the cloud outputs into the game loops. -/
def emit {T : VS} (g : Rig l) (z : (Toss l).X → T.X) : Load l .sign ⇝ T ×ₚ Fax :=
  let f := fun x => (z x, x.2.1)
  (Arrow.lin f).comp (cloud g _)

def t0 (x : (Toss .arrive).X) : Tide0.X := (x.1, 0)
def t1 (x : (Toss .sail).X) : Tide1.X := ((x.1, 0), 0, x.2.1)
def t2 (x : (Toss .issue).X) : Tide2.X := ((x.1, 0), x.2.2)

variable [HarmonicTransfer.FarApart] [Wet.Price] {m : Method l} {g : Rig l}

lemma reg (h : Rig.Law m g) (k) : (cloud g k).Reg (fee 929.39) := by
  have hd := Wet.Price.desc l k
  have hl := Arrow.reg_clm (Wet.lab l k) (by trop) hd.ni hd.norm
  have hw : (wet l k).Reg (fee 929.35) :=
    ((hl.comp Arrow.reg_snd).mono (by trop)).prod (Wet.Price.reg l k)
  have hh : (here g k).Reg (fee 929.35) :=
    (((steam_reg l).comp Arrow.reg_fst.fst).mono (by trop)).prod (h.track_reg _)
  exact (hw.comp hh).mono (by trop)

lemma aboard (h : Rig.Law m g) (f : Fare m) (k) {x} (hx : (m.ride k).Ok x) :
    (Wet.cast l k).Ok ((here g k).out x) :=
  have ⟨t, c⟩ := (f.ok ..).mp hx
  (Wet.Price.ok _).mpr ⟨h.warm t, (h.cap k t _).trans (c.trans (by trop))⟩

lemma ok (h : Rig.Law m g) (f : Fare m) (k x) :
    (cloud g k).Ok x ↔ (m.ride k).Ok x :=
  ⟨fun hx => (h.track_ok ..).mp hx.1.2, fun hx =>
    ⟨⟨⟨⟨trivial, trivial⟩, trivial⟩, (h.track_ok ..).mpr hx⟩,
      ⟨trivial, trivial⟩, aboard h f k hx⟩⟩

private lemma fee_out (k) {x} (hx : (Wet.cast l k).Ok x) :
    ‖(wet l k).out x‖ ≤ fee 929.35 := by
  refine max_le (((Wet.lab l k).le_opNorm x.2).trans ?_) (Wet.Price.fee_out hx)
  refine le_trans (mul_le_mul (Wet.Price.desc l k).norm (((Wet.Price.ok _).mp hx).2)
    (norm_nonneg _) (Real.exp_pos _).le) ?_
  trop

lemma law {T : VS} {z} (hz : Arrow.Lin (Toss l) T z 1)
    (h : Rig.Law m g) (f : Fare m) : SplashLaw m (emit g z) := by
  have hz' := hz.pair (Arrow.Lin.wire _).snd.fst
  constructor
  · simpa only [one_mul, emit] using hz'.reg.comp (reg h .sign)
  · intro x
    rw [← ok h f]
    exact ⟨fun e => e.1, fun e => ⟨e, trivial⟩⟩
  · intro x hx
    exact (hz'.le _).trans ((fee_out _ hx.1.2.2).trans (by trop))
  · exact fun hx _ ht => Wet.Price.clip hx.1.2.2 _ ht

end Splash

open Gimbal Fleet Splash in
class GimbalLaw [Express] [Fleet] [Gimbal] : Prop where
  law (l : Leg) : Rig.Law (method l) (rig l)
  zero : splash0 = emit (rig _) t0
  one : splash1 = emit (rig _) t1
  two : splash2 = emit (rig _) t2

end

/-!
## Through-drive credentials

Use Gimbal even for reruns such as deleting the near emissions on a window.
Here we specify

* the exact dependence of the coefficients on those emissions
* for smooth proxies (Blend) the cheap spatial jet costs on the whole roster,
  for the dry part
* sharper credentials and point formulas on the invisible, sharp probes

A distinguishing feature of the roster estimate is that **time** dependence
of coefficients needn't be cheap at all; though it comes from cadenced
histories.
-/

section

open scoped Matrix Matrix.Norms.Elementwise

variable [p : Params] [Width] {l : Leg}

/-- Remove the near component, keeping the far wall as is. -/
def dry (x : Dot (Air l).X) : Dot (Air l).X := ⦗x.l, 0, x.r.r⦘

def BlendBoth (x : Dot (Air l).X) : Prop :=
  let f := ((forecast l).run x.l).r.r.r.r
  AmbientField.Blend f.val ∧ AmbientField.Blend f.vel ∧
    AmbientField.Blend x.r.r.val ∧ AmbientField.Blend x.r.r.vel

def power (x : Dot (Air l).X) (t : Hyper ℝ) : Dot 𝓡 :=
  let s := (steam l).run x.l
  let a := vapor s.val t
  let v := vapor s.vel t
  let m := a.2.1.2.1
  if t ∈ l.active then
    ((1 + a.1) / m^2, v.1 / m^2 - 2 * (1 + a.1) * v.2.1.2.1 / m^3)
  else (0, 0)

def slice (x : Dot (Col Lane)) (t : Hyper ℝ) : Dot (Col Sheet) :=
  (Breeze.trace x.val t, Breeze.trace x.vel t)

/-- Unit-group formula on references. `localWind` computes the variation
at the identity pose (not the general posed formula), at fixed spatial
point y. Includes no walls. -/
def localWind (x : Dot (Air l).X) (t : Hyper ℝ) (y : AsymptoticVector3) : Dot AsymptoticVector3 :=
  let f := (forecast l).run x.l
  let H := FrameRegistration.evalWide (f.r.r.r.l.val t) y
  let dH := FrameRegistration.evalWide (f.r.r.r.l.vel t) y
  let F := SolX.evalLift (SmTime.trace f.r.r.r.r.val t)
  let dF := SolX.evalLift (SmTime.trace f.r.r.r.r.vel t)
  let m := (vapor f.l.vel t).2.2
  let L := FrameRegistration.dlin ident m
  (H + F y, dH + (vapor f.l.vel t).1 • H + dF y + L *ᵥ F y -
    jacobianWithin Set.univ F y *ᵥ (L *ᵥ y + m.2.2))

/-- No variation in this group's pose or pose speed. The main
similarity parameters, and the slot rate, can still vary. -/
def level (x : Dot (Air l).X) (t : Hyper ℝ) : Prop :=
  let f := (forecast l).run x.l
  (vapor f.l.vel t).2.1 = 0 ∧ sim f.r.l.vel t = 0

abbrev deck : Set AsymptoticVector3 := Metric.closedBall 0 (Real.exp (0.35 * p.S 146))

/-- Slice of coefficients (drift, diffusion; also variations). -/
abbrev Face := Dot (AsymptoticVector3 × AsymptoticMatrix3)

def face (w : Dot Motor) (t : Hyper ℝ) (u : AsymptoticVector3) : Face :=
  ((gust w.val.1 u t, matrix w.val t), (gust w.vel.1 u t, matrix w.vel t))

/-- The face in terms of positions and velocities of an unposed cradle.
Here the group pose is fixed, but Main pose can vary. -/
def atLevel (a : Atlas l) (h : House) (x : Dot (Air l).X)
    (t : Hyper ℝ) (s u : AsymptoticVector3) : Face :=
  let e := a.entry h
  let A := e.arm h t s
  let v := localWind x t (e.pos t s + A *ᵥ u)
  let G := cpowN (-2 * Expo.visc) • (A⁻¹ * A⁻¹ᵀ)
  ((A⁻¹ *ᵥ (v.val - (e.vel t s + e.speed h t s *ᵥ u)), G),
   (A⁻¹ *ᵥ v.vel, (vapor ((steam l).run x.l).vel t).1 • G))

abbrev Pane := AsymptoticVector3 × AsymptoticVector3
abbrev paneStep : Set Pane := Metric.closedBall 0 (Real.exp (-p.B 998))

abbrev domain (l : Leg) (k : Crew) : Set Pane :=
  abroad (house (route l) k) ×ˢ deck

section
variable {Y : Type} {Y₀ : RepresentativeSequence Type}
  [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
  [∀ i, NormedAddCommGroup (Y₀ i)] [∀ i, NormedSpace ℝ (Y₀ i)] [ModelNorm Y Y₀]

/-- Roster records with cheap spatial jets in label and cell coordinate. -/
structure Woven (D : Set Pane) (F : Pane → MCad Y) : Prop where
  ni : NearlyInternalOn F D
  reg (t) : RegularOn (fun z => F z t) D
  fee : ∃ B, ∀ t z, z ∈ D → JetBound paneStep (fun z => F z t) z B

omit [Width] in
theorem Woven.prod {Z : Type} {Z₀ : RepresentativeSequence Type}
    [Model Z Z₀] [NormedAddCommGroup Z] [NormedSpace 𝓡 Z]
    [∀ i, NormedAddCommGroup (Z₀ i)] [∀ i, NormedSpace ℝ (Z₀ i)] [ModelNorm Z Z₀]
    {D : Set Pane} {F : Pane → MCad Y} {J : Pane → MCad Z}
    (h : Woven D F) (g : Woven D J) :
    Woven D (fun z => (F z).prod (J z)) where
  ni := MCad.ni_prod.after (h.ni.prod g.ni)
  reg t := by
    simp only [MCad.prod_apply]
    exact (h.reg t).prod (g.reg t)
  fee := by
    obtain ⟨a, ha⟩ := h.fee
    obtain ⟨b, hb⟩ := g.fee
    simp only [MCad.prod_apply]
    exact ⟨max a b, fun t z hz => (ha t z hz).prod (hb t z hz)⟩

end

variable [MemoryGeometry.Roster]

structure Torque (a : Atlas l) (m : Method l) (g : Rig l) : Prop where
  near {x : Dot (Air l).X} (h : m.gate x.val) (j) :
    let w := (g.drive j).run x
    let y := (g.drive j).run (dry x)
    w.r = y.r ∧ ∀ t, slice w.l t = slice y.l t + dscale (power x t) (slice (dget x.r.l j) t)
  roomy {x} : m.gate x → ∀ j, Roomy l ((g.drive j).out x)
  bound {x} : m.gate x → ∀ j, ‖(g.drive j).out x‖ ≤ Real.exp (-0.255 * Expo.visc)
  sharp {x : Dot (Air l).X} : m.gate x.val → Sunny a x →
    ∀ j, ‖((g.drive j).run x).vel‖ ≤ Real.exp (0.68 * Expo.visc)
  fine {x : Dot (Air l).X} (h : m.gate x.val) (b : BlendBoth x) (j) :
    let y := (g.drive j).run (dry x)
    Fine y.val.1 ∧ Fine y.vel.1
  cheap {x : Dot (Air l).X} (h : m.gate x.val) (b : BlendBoth x) {k} (r : rides l k) :
    ∃ F : Pane → MCad Face, Woven (domain l k) F ∧
      ∀ j t u, u ∈ deck → face ((g.drive (uport r j)).run (dry x)) t u = F (site r j, u) t
  face {x : Dot (Air l).X} (h : m.gate x.val) (s : Sunny a x)
      {t} (ht : t ∈ l.active) (e : level x t)
      {k} (r : rides l k) (j) {u} (hu : u ∈ deck) :
    face ((g.drive (uport r j)).run x) t u = atLevel a (house (route l) k) x t (site r j) u

class TorqueLaw [PacketTravel.Direct] [Reservation] [Express] [Fleet] [Gimbal] : Prop where
  torque (l : Leg) : Torque (.late l) (method l) (Gimbal.rig l)

end

end StableCascade.CascadeTransport

end

end OAI.MathematicalPhysics.NavierStokes
