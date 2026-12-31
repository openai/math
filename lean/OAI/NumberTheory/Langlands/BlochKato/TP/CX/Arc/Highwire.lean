module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Stagehand
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Clock

/-!
# Across the high wire

For a valid issue, we get matched pairs at the two ends, including
matched primitives.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology ENNReal Classical
open TP
open Studio Scale
open scoped DC
open Twist
open Local Fabric

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc

open ENV

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {p : ℕ} [Fact p.Prime]

variable {s : Theater K p}
  {I : Type} [Fintype I] [DecidableEq I] {S : Shader p I}
  {x y z : ℕ}
open Gazette

open FIN CMP

section
variable {R : Type} [Ring R] {N M : Node K R} {d e : Holes}
    (f : Beam N d M e) (u : Tuner) (x m : ℕ)

abbrev high (N : Node K R) (d : Holes) (u : Tuner) (x m : ℕ) :=
  sash [u.trig K x] (N.W.F m) N.cuts (N.twist d)

abbrev wire (f : Beam N d M e) (u : Tuner) (x m : ℕ) :
    Welt.Map (high N d u x m) (high M e u x m) where
  body := f.slot.f m
  cap := (f.cap u x).f m
  comm v := (f.on_slot u x m v).symm

theorem wire_smooth : Smooth (wire f u x m) :=
  fun t ht _ _ h => f.window u x t ht m h

end

variable {ρ : AbsGal ℚ →* Matrix I I ℤ_[p]}
  {b : Band s S} {v : s.g.Medium I} {t : s.g.Medium MonoT}
  {J : Finset ℕ}
variable {B : Board} {D : NNReal}

local notation "Q" => b.bench J B D
local notation "room" x:arg r:arg => b.hall x r B.C
local notation "dawn" x:arg => -drip K x (FIN.Route.day (FIN.Bench.toRoute Q))
local notation "night" x:arg => -drip K x (FIN.Route.cold (FIN.Bench.toRoute Q))


variable (b J B D) in
def Acrobatic (m : ℕ) (e : FIN.Edge J)
    (u : ((((Q).vm e.x).slot (Q).cold).X m).H 1)
    (w : ((((Q).vm e.y).slot (Q).cold).X m).H 1) : Prop :=
  Welt.Across
    (wire ((Q).east e (Q).cold) (tuner p) e.x m)
    (wire ((Q).west e (Q).cold (Q).cold) (tuner p) e.x m)
    ((((Q).left e (Q).cold).slot.f m).H 1 u)
    ((((Q).right e (Q).cold).slot.f m).H 1 w)

theorem Concert.acrobat (h : Concert b ρ v t) (c : Cue b J B D)
    (hz : z ∉ J) {σ} (e : FIN.Edge J)
    (m : s.g.Matched s.T z v t σ e.x e.y (B.ribbon K e)) :
    ∀ᶠ ω in s.T.env,
      Acrobatic b J B D (height p (s.T.idx ω)) e
        (s.T.rep (seats b J B D e.x σ) ω)
        (s.T.rep (seats b J B D e.y σ) ω) := by
  have hp := c.card e
  have ne := e.val_ne
  have tr := tree_edge ne hp
  have xz := ne_of_mem_of_not_mem e.x.property hz
  have yz := ne_of_mem_of_not_mem e.y.property hz
  have ra := h.seat (balcony ne xz yz hp) B.a B.C
  have rb := h.toEncore.seat_right ne xz yz hp B.a B.C
  have f := m.fork h.pin ra rb
    (coldFare b J B D e.x) (coldFare b J B D e.y)
  have lit := h.toPlays.lit e.x B.B B.C
  filter_upwards [f,s.T.eventually (h.west c e)] with ω fork west
  let n := s.T.idx ω
  have hx : (e.x:ℕ) ∈ ({e.x.val,e.y.val} : Finset ℕ) := by simp
  have hy : (e.y:ℕ) ∈ ({e.x.val,e.y.val} : Finset ℕ) := by simp
  have route := Route.follow ra.1 rb.1 lit ((lit.climate _ hx).silent tr (height p n))
    (h.east c e (height p n)) west
  have across := Fork.across fork
    (wire_smooth ((Q).east e (Q).cold) (tuner p) e.x (height p n))
    (wire_smooth ((Q).west e (Q).cold (Q).cold) (tuner p) e.x (height p n))
    route
    ((h.climate I _).hot tr hx (pegs_hold s.D hx hy n) (height p n))
  exact across

end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc
