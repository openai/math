module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Own.Dark
public import OAI.NumberTheory.Langlands.BlochKato.TP.Sounds
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.RampaAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Concerto.Ensemble

/-!
# Recording: studying bounded samples of solutions

Ownership proof setup. We will bring one skinny trial into play
on bounded solutions. "Recording" here packages assumptions:
one battery has the Gait properties for our desk; the sample batch size
is n+1 (to fit the invisibility budget); any drive
between active axes gives a Match on the emitted digits, for bounded samples.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace Visit.Own

open _root_.Filter Studio Scale Gait
open Amp
open scoped TargetRingTC NNReal
set_option autoImplicit false

variable {tick : Unit} [Epoch tick]
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {d e : Desk K} {x y : ℕ} {S : Finset (Place ℚ)} {A A' : Finset ℕ}
  {D : Cadre K} {dye : D.Pigment} {W : D.Swivel dye} {B : Braid D dye}
  {T : TanShift D.E} {U : Zoom T.target}
  {R : Rates K} {I : Batch} {ℓ : LieQuotient K}
  {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] [DecidableEq J]
  {rot : Rotor K p J}

local notation "radar" => rot.radar R S
local notation:max "concert " d:arg => Desk.concerto d B T radar

variable {bat : Battery (W.aura (T.zoom U)) R ℓ S I}
local notation:max "samples " d:arg A:arg r:arg =>
  Amp.Rows U (I := I) (fun _ => Concerto.Ball (concert d) A (tests 0.06) r)
variable {r : ℝ≥0} {k : ℕ → ℕ} {z : (d.concerto B T (rot.radar R S)).Signal U I}
variable {z' : (e.concerto B T (rot.radar R S)).Signal U I}

/-- Raw stamp: emit the solution sample at vertex x and depth profile k. -/
def stamp (W : D.Swivel dye) (z : (concert d).Signal U I) (x : ℕ) (k : ℕ → ℕ) :
    d.Mark ((W.aura (T.zoom U)).dust I).X J x k :=
  d.emit B T U W R I x k ((concert d).pre x k z)

/-- A coordinate of the input to that emit (a Zoom batch of pages). -/
def chip (z : (concert d).Signal U I) (x : ℕ) (k : ℕ → ℕ) (j : J) :
    B.play T U I (fun n => d.page x (k n)) :=
  U.decant I J _ ((concert d).pre x k z) j

section
variable (d B T U rot bat)

structure Recording : Prop extends d.Journey B T U bat rot where
  endorsed : B.Endorsed T
  performing : B.Performing T U W R bat.a.toShines
  sees : Place.infinite default ∈ d.S
  size : ∀ n, Fintype.card (I n) = n + 1
  forest : Fabric.ForestTheorem
  palette : PaletteAPI K
  ready (A : Finset ℕ) : (concert d).Ready A (tests 0.06)
  test {x y : ℕ} {A : Finset ℕ} {l : ℕ → Label K} {k : ℕ → ℕ} {r : ℝ≥0}
      {z : (concert d).Signal U I} (xy : x ≠ y) (hx : x ∈ A) (hy : y ∈ A) (dr : Drive l k)
      (rows : samples d A r z) :
    d.Match (bat.fleet.roll rot) x y l k (stamp W z x k) (stamp W z y (following l k))
end

section

omit [DecidableEq J]

private theorem row_eq {E : Point} (U : Zoom E) {I X Y : ℕ → Type}
    [∀ n, AddCommGroup (X n)] [∀ n, Module E.R (X n)]
    [∀ n, AddCommGroup (Y n)] [∀ n, Module E.R (Y n)]
    {z : Chorus U I X} {z' : Chorus U I Y} {f : ∀ n, X n →ₗ[E.R] Y n}
    (h : ∀ᶠ ω in U.env, ∀ i, f (U.idx ω) (U.rep z ω i) = U.rep z' ω i) :
    row U I f z = z' := by
  apply U.eq_of_eventually
  filter_upwards [h, rep_row U f z] with _ h r
  exact funext fun i => (r i).trans (h i)

theorem rep_chip (z : (concert d).Signal U I) (x) (k) (j) :
    ∀ᶠ ω in U.env, ∀ i,
      U.rep (chip z x k j) ω i = U.rep z ω i x (k (U.idx ω)) j := by
  filter_upwards [U.rep_decant I J _ ((concert d).pre x k z), (concert d).rep_pre z x k]
    with ω a b i
  exact (congrFun (a j) i).trans (congrFun (b i) j)

theorem rows_clips (hz : samples d A r z) (x) (j) :
    ∀ᶠ ω in U.env, ∀ i, d.Clips B T x (fun k => U.rep z ω i x k j) := by
  filter_upwards [hz] with _ h i
  exact compatible_clips
    ((concert d).tune_ball.mp ((concert d).stage_ball.mp (h i).1 x)).2 j

theorem pre_room (hz : samples d A r z) (x) (hk : swift k) :
    (concert d).pre x k z ∈ U.ice (d.rack B T I J x k) room :=
  ((concert d).pre_low hz x hk).relax

private theorem rack_rise (hp : ∀ᶠ ω in U.env, ∀ i,
      (U.rep z ω i, U.rep z' ω i) ∈ dusk B T radar d e x y) (k) :
    d.rackTo B T U I J e y k ((concert d).pre y k z) = (concert e).pre y k z' := by
  apply row_eq
  filter_upwards [hp, (concert d).rep_pre z y k, (concert e).rep_pre z' y k] with ω h p q i
  erw [p, q]
  exact funext ((h i).2.2 _)

end

theorem Recording.stamp_rise (h : Recording d B T U rot bat)
    (hz : samples d A r z)
    (hp : ∀ᶠ ω in U.env, ∀ i, (U.rep z ω i, U.rep z' ω i) ∈ dusk B T radar d e x y)
    (s : d.Shared y e) (hk : swift k) :
    voiceUp (s.bill I k) (stamp W z y k) = stamp W z' y k := by
  unfold stamp
  rw [← rack_rise hp]
  exact (h.performs.to_emit s hk (pre_room hz y hk)).symm

theorem Recording.valid (h : Recording d B T U rot bat) : d.Valid := h.station.valid

theorem Recording.eqb (h : Recording d B T U rot bat) : D.b = d.b := h.station.base

end Visit.Own
end OAI.NumberTheory.Langlands.BlochKato.TP
