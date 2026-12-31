module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Cable
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Spoke
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing.API
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.EchoAPI.RampaAPI
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Shines.Radiance
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Drive

/-!
# Closing the turn

At the half-turn test, use the pulse/slot discrepancy and Echo
to characterize horizontal matching purely by smudged link tests.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk

open scoped Echo.High

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

open Scale Studio _root_.Filter Amp
open scoped TargetRingTC

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  [ContactMarginal K] [PrimeDistribution K]
  (d : Desk K) {D : Cadre K} {dye : D.Pigment} (B : Braid D dye) (T : TanShift D.E)
  (U : Zoom T.target)
  {W : D.Swivel dye} {R : Rates K} {I : Batch} {ℓ : LieQuotient K}
  (bat : Battery (W.aura (T.zoom U)) R ℓ d.S I)
  {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] (rot : Rotor K p J)
  (echo : Echo.EchoAPI) (wing : Wing.API K)
  (valid : d.Valid) (base : D.b = d.b)
  (rated : Echo.Rated (rot.radar R d.S) ℓ)
  (frame : d.Framed ((W.aura (T.zoom U)).dust I).X)
  (dp : B.Performing T U W R bat.a.toShines)
  {x y : ℕ} {l : ℕ → Label K} {k : ℕ → ℕ}

include echo wing valid base rated frame dp

local notation:max "rackIce " x:arg k:arg => Zoom.ice U (rack d B T I J x k)
local notation "broadcast" => emit (J := J) d B T U W R I

local notation "r" => Rotor.radar rot R (S d)

local notation "A" => Cadre.Swivel.aura W (TanShift.zoom T U)
local notation "ax" => (fun n => page d x (k n))
local notation "ay" => (fun n => page d y (following l k n))
local notation "track" => Wing.track d r x y l k I

lemma touch_iff (ne : x ≠ y) (dr : Drive l k)
    {u v} (hu : u ∈ rackIce x k room) (hv : v ∈ rackIce y (following l k) room)
    {w} (hw : Den w) :
    d.Touch B T U I r x y l k w u v ↔
    d.Match (bat.fleet.roll rot) x y l k (broadcast x k u) (broadcast y _ v) := by
  -- valid Echo track; in particular gives both page tableaux
  have ok : Echo.Track.OK track r A := wing.track_ok valid ne dr base rfl
    (echo.span rated (wing.dial_ok I ne dr))

  -- it suffices to test on any two well-padded seat tuples
  suffices h : ∀ (a : J → Braid.seats T U I ax) (b : J → Braid.seats T U I ay),
      d.Padded B T U I x k w u a → d.Padded B T U I y _ w v b →
      (Signal.Link (T.zoom U) (d.beatSignal r x y l k) r a b (Signal.Slide dye I _ _ (charge k w))
        ↔ d.Match (bat.fleet.roll rot) x y l k (broadcast x k u) (broadcast y _ v)) by
    constructor
    · rintro ⟨a,b,p,q,t⟩
      exact (h a b p q).mp t
    · intro m
      obtain ⟨a,p⟩ := exists_padded dp ok.aTab hw u
      obtain ⟨b,q⟩ := exists_padded dp ok.bTab hw v
      exact ⟨a,b,p,q,(h a b p q).mpr m⟩
  intro a b pa pb
  have board := bat.a.toShines.boarded I.troupeBatch
  refine (link_iff d T U I W r x y l k _ a b).trans (Iff.trans ?_
    (wing.match_iff (Wing.route_run r I valid ne dr) board base (bat.fleet.roll rot)
      (ok.juiced.den.mul hw) ok.aPay ok.bPay ok.gPay ok.wPay
      (logs_pairs frame dr.swift u) (logs_pairs frame dr.following_swift v)).symm)
  exact forall_congr' fun i =>
    (echo.hear bat.a.toShines rated bat.lease ok hw
      (logs_rep dp ok.aTab hw hu pa i) (logs_rep dp ok.bTab hw hv pb) i).symm

theorem bearing (ground : ∀ m [NeZero m], Mesh.Ground B T m) : d.Bearing B T U bat rot where
  grow ne _ _ dr hi _ _ hu hv _ hz e :=
    (d.touch_iff B T U bat rot echo wing valid base rated frame dp ne dr hu hv
      ((Fine.den_overdrive dr.swift).mul hz)).mp (e.touch hz hi valid ground)
  probe ne _ _ dr lo _ _ hu hv h := by
    have den := Fine.den_overdrive dr.swift
    exact ((d.touch_iff B T U bat rot echo wing valid base rated frame dp ne dr hu hv den).mpr h)
      |>.engaged den lo valid ground

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk
