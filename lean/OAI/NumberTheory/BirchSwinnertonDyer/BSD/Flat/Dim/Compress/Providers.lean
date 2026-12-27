module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Fit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.CompressTier

/-!
# Layout supply criteria

Uses (under Step hypothesis for ports):
* Shuffle: HasShrink Good and HasPorts Good
* Repack: HasRepacks
Here Good discharges modular motif inequalities.

`energy_templates` turns such an inequality into a bound on the
squared widths of the supply wires, allowing slack for corrections.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress

open Rows
variable {q : ℕ}

namespace RowAPI

/-- Slots in a finite type through our DSL are encoded by a canonical (arbitrary)
rank into [0,#type). Addresses with lane action are encoded as the pair of
ranks (row, lane). -/
def addr (L : Type) {X : Type} [Rows L X] (x : X) : ℕ × ℕ :=
  (num (row L x), num (lane L x))

def rows (L : Type) [Zero L] {X Y : Type} [Rows L X] [Rows L Y] (f : X → Y) :
    Row L X → ℕ × ℕ :=
  fun r => addr L (f (pair r 0))
end RowAPI
open RowAPI

/-- Public input array for a grid: base neighbors and offsets. -/
def gridCode {S : Shape q} (g : Grid S) : Fin S.d × S.B → ℕ × ℕ :=
  fun p => (num (g.base p.1 p.2), num (g.offset p.1 p.2))

def routingCode {m : Motif} {S : Shape q} {f : Frame m S} (rt : Routing f) :=
  (gridCode rt.grid, rows (Binary q) rt.move, rows (Binary q) rt.loc,
   rows (Binary q) rt.bypass, rows (Binary q) rt.bank)

def layoutCode {m : Motif} {S : Shape q} {f : Frame m S} {g : Grid S} (l : Layout f g) :=
  (rows (Binary q) l.which, fun b : Bool => routingCode (l.rt b))

def probeCode {S : Shape q} (p : Probe S) (w : S.Arc → ℕ) :=
  (p.total w, p.square w)

/-- We want regular transitions of degrees d→d', factor ≤ρ. Constants
can depend on d,d' but not shape or planner scale. Here:

* good motif sufficiently strong
* price chosen for energy rewrite
* cap C
* whenever board and shape have room, a frame satisfying size conditions
  and price factor, and deterministic mapping grid→Layout meeting conditions
  and circuits for reading public layout fields

Idea: choose C large to dominate all constants and levels. -/
def Regular (Good : Motif → Prop) (d d' : ℕ) (ρ : ℝ) : Prop :=
  ∃ (m : Motif) (price : Price) (C : ℕ), Good m ∧
  ∀ (b : Board), C ≤ b.H →
  ∀ (q : ℕ) (S : Shape q), S.d = d → C ≤ S.h → Small b S → Nonempty (Grid S) →
    ∃ (f : Frame m S), FitsFrame C d' f ∧
      f.dst.a * price.mult m ≤ ρ * S.a ∧
      ∃ (lay : ∀ g : Grid S, Layout f g), (∀ g, (lay g).Pays price) ∧
        Reads (b.tier C) gridCode (fun g => layoutCode (lay g))

def HasShrink (Good : Motif → Prop) : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ i : ℕ, 1 ≤ i →
    ∃ N : ℕ, ∀ j, N ≤ j → Regular Good (2^i) (2^j) ρ

def HasPorts (Good : Motif → Prop) : Prop :=
  ∀ minimum : ℕ, ∃ (i : ℕ) (ρ : ℝ), minimum ≤ i ∧ 0 < ρ ∧
    ∀ N : ℕ, ∃ j, N ≤ j ∧ Regular Good (2^j) (2^i) ρ

/-- Input to repack. May assume add'l max-width cap b.H. -/
structure ToPack (S : Shape q) (X : ℕ) (b : Board) where
  g : Grid S
  w : S.Arc → ℕ
  load : Energy S w ≤ (X:ℝ)^2
  width : ∀ a, w a ≤ b.H

def packCode {S : Shape q} {X : ℕ} {b : Board} (p : Probe S) (i : ToPack S X b) :=
  (gridCode i.g, probeCode p i.w)

/-- Repack quality: outgoing energy bounded by A X², tail above
threshold C X/a' bounded by η X². -/
def Packed {S : Shape q} {X : ℕ} {b : Board} {f : Frame Motif.point S}
    (C : ℕ) (A η : ℝ) (i : ToPack S X b) (l : Layout f i.g) : Prop :=
  ∀ e : Bool, Energy f.dst ((l.rt e).direct i.w) ≤ A * X^2 ∧
    Tail f.dst ((l.rt e).direct i.w) (C * X / f.dst.a : ℝ) ≤ η * X^2

def Repack (d d' : ℕ) (A η : ℝ) : Prop :=
  ∃ C : ℕ,
  ∀ (b : Board), C ≤ b.H →
  ∀ (q : ℕ) (S : Shape q), S.d = d → C ≤ S.h → Small b S → Nonempty (Grid S) →
  ∀ (X : ℕ), 0 < X → X < 2 ^ b.H →
    ∃ (f : Frame Motif.point S) (p : Probe S), FitsFrame C d' f ∧ FitsProbe C p ∧
      ∃ (lay : ∀ i : ToPack S X b, Layout f i.g),
        (∀ i, Packed C A η i (lay i)) ∧
        Reads (b.tier C) (packCode p) (fun i => layoutCode (lay i))

def HasRepacks : Prop :=
  ∀ i : ℕ, 1 ≤ i →
    ∃ (j : ℕ) (A : ℝ), 1 ≤ j ∧ 0 < A ∧
      ∀ η : ℝ, 0 < η → Repack (2^i) (2^j) A η

/-- Dummy input from a grid. This allows using invariants from mere
existence of a layout, even in case of an empty history type. -/
def ToPack.dummy {S : Shape q} (X : ℕ) (b : Board) (g : Grid S) : ToPack S X b where
  g := g
  w _ := 0
  load := by simp [Energy]
  width _ := Nat.zero_le _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress
