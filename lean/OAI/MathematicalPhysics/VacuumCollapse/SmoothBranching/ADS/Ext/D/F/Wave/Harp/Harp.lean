module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastAdd
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.WavePacket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Soft.Core

/-!
# The ordinary width slot

Specification for the soft part of the inverse at a station.
This needs no glider or ED. It resonates in the empty packet
and operates with all controller parameters.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave.Harp

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide Spool
open scoped Matrix FastAdd

variable [Request] [Design] [Forecast] [Zoom]

open Pict

variable (f : Gateway)

/-- Applicability to a residual bundle. -/
structure Cord (F : TLine) : Prop where
  packet : Packet f f.c.wall F
  price : ∃ p, Price p F

def song (F : TLine) (t : K) : ED.Lane :=
  f.road.band 0 (den f F t)
def note (G : TLine) (t : K) : ED.Lane :=
  f.road.band 0 (cov f G t)

variable (Λ : K)

/-- Use the canonical venue through the station only. -/
def density (G : TLine) : TLine :=
  fun k => Raw.L (Λ : KC) (Soft.venue f.c.emit) (G k)

structure Reply (F G : TLine) : Prop where
  packet : Packet f 0 G
  width : Width f.c.F75 G
  price {p} : Price p F → Price p G
  quiet (t θ θ' a z) :
    G (pack t θ (a + Pi.single 1 z)) = G (pack t θ' a)
  eqn (t) {p : Place} : f.c.Bed p.2.1 → 0 ≤ p.2.1 →
    Soft.tt (den f (density f Λ G) t (origin p) + song f F t p) = 0
  act (t) {q} :
    (∀ p ∈ f.bench, Price q (song f F t p)) →
    ∀ p ∈ f.bench, Price (q - f.c.ω) (note f G t p)
  still (t) : ED.Still f.road (song f F t) → ED.Still f.road (note f G t)
  glow (t) : ED.Glow f.road (song f F t) → ED.Glow f.road (note f G t)

/-- Agreement of two fields with ctrl at the indicated keys. -/
def Like (t : K) (F : TLine) (s : K) (F' : TLine) : Prop :=
  ∀ θ a, F (pack t θ a) = F' (pack s θ a)

abbrev Pad := TLine → TLine

structure Ready (P : Pad) : Prop where
  reply {F} : Cord f F → Reply f Λ F (P F)
  pair {F F'} : Cord f F → Cord f F' → Pict.Pair F F' → Pict.Pair (P F) (P F')
  localize {t F s F'} : Cord f F → Cord f F' → Like t F s F' → Like t (P F) s (P F')

variable {f}

structure Session (S : Gateway → Pad) : Prop where
  ready {g} : g.Usable → Ready g Λ (S g)
  agree {g a e F F' t t'} :
    g.Usable → (g.reload a e).Usable →
    Cord g F → Cord (g.reload a e) F' →
    g.bench.EqOn (song g F t) (song (g.reload a e) F' t') →
    g.bench.EqOn (note g (S g F) t) (note (g.reload a e) (S (g.reload a e) F') t')

class Theory [Block] : Prop where
  hold (l : K) : Price 0 l → ∃ S, Session l S

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave.Harp
