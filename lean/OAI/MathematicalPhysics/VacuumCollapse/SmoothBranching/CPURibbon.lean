module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.HbDesign
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoords
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Base
public import Mathlib.Basic.Complex.Basic

/-!
# Cuts, passage IDs, flag algebra

Vocabulary for joining Hb–Ci bridge optics to Ck–o. See Ci2,4, Cn. The
formulas in these structures have no off-patch significance.

A `Face` is a chamber socket chart: the label (phase), two transverse spatial
coordinates, and relative time. `Ribbons` carries actual charts. A `Span` is
a passage ID, with incidences precisely a stable incoming socket (input of
the bridge) and an unstable outgoing socket; used identically across echoes.
`PolFlag` represents the Lorenz subspace with the two circular polarizations
on its quotient.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
@[expose] public section

noncomputable section

open Ultra Hb Code

namespace CPU

/-- A patch near a connector. Absolute chamber coordinates. -/
structure Face where
  center : V 4
  phase : V 4 → ℝ
  side : V 3 → V 2
  /-- Inverse spatial chart given relative time and (label, transverse). -/
  pos : ℝ → V 3 → V 3
  deriving Inhabited

def Face.uv (f : Face) (X : V 4) : V 3 := tx (f.phase X) (f.side (sp X))

/-- Absolute chamber to local coordinates, relative time first. -/
def Face.chart (f : Face) (X : V 4) : V 4 :=
  tx (X 0 - f.center 0) (f.uv X)

/-- Local to absolute chamber. -/
def Face.loc (f : Face) (z : V 4) : V 4 :=
  tx (f.center 0 + z 0) (f.pos (z 0) (sp z))

def Face.pt (f : Face) (s u : ℝ) (x : V 2) : V 4 :=
  f.loc (tx s (tx u x))

/-- Actual mark coordinates by cycle. -/
class Ribbons where
  cut : Hy (Socket → ℤ → Face)
  mark : Hy (Gate → ℤ → V 4)

/-- Passage ID. -/
structure Span where
  src : Socket
  dst : Socket
  deriving Inhabited, DecidableEq

def Span.node (p : Span) (c : Circuit) := p.src.bridge c

structure Span.Ok (p : Span) (c : Circuit) : Prop where
  src : p.src ∈ c.sockets
  dst : p.dst ∈ c.sockets
  enters : p.src.side = .stable
  exits : p.dst.side = .unstable
  node : p.dst.bridge c = p.node c

end CPU
namespace Code.Circuit
open CPU

variable (c : Circuit) (p : Route) (i : ℕ)

/-- The i-th passage of a wire. -/
def span : Span where
  src := if i = 0 then .arm (.away p.wire.src) else .link (c.link p (i-1)) .stable
  dst := if i+1 < c.len p.wire then .link (c.link p i) .unstable else .arm (.into p.wire.dst)

theorem span_src_zero : (c.span p 0).src = .arm (.away p.wire.src) := rfl
theorem span_src_succ : (c.span p (i+1)).src = .link (c.link p i) .stable := rfl

theorem span_dst (h : i+1 < c.len p.wire) :
    (c.span p i).dst = .link (c.link p i) .unstable := ite_eq_left h

theorem span_dst_last :
    (c.span p (c.len p.wire - 1)).dst = .arm (.into p.wire.dst) := ite_eq_right (by omega)

theorem span_node : (c.span p i).node c = c.node p.wire i := by cases i <;> rfl

theorem Valid.span_ok {c : Circuit} (hc : c.Valid) {p : Route} (hp : p ∈ c.paths)
    {i : ℕ} (hi : i < c.len p.wire) : (c.span p i).Ok c := by
  have hw := c.mem_paths.mp hp
  constructor
  · cases i with
    | zero => simpa [span_src_zero] using hc.src hw
    | succ i => simpa [span_src_succ] using c.link_mem hp hi
  · by_cases hn : i+1 < c.len p.wire
    · simpa [c.span_dst p i hn] using c.link_mem hp hn
    · rw [show i = c.len p.wire - 1 by omega]
      simpa [span_dst_last] using hc.dst hw
  · cases i <;> rfl
  · dsimp only [span]
    split <;> rfl
  · rw [span_node]
    by_cases hn : i+1 < c.len p.wire
    · rw [c.span_dst p i hn]; rfl
    · rw [show i = c.len p.wire - 1 by omega, span_dst_last, hc.node_last hw]; rfl

end Code.Circuit
namespace CPU

open EAlg Matrix

/-- Bridge processing matrix, in chamber displacement coordinates. -/
abbrev Proc := Matrix SymIx SymIx ℂ

/-- Polarization data: projection to Lorenz, and split quotient to TT.
Slot zero is the selected helicity. -/
structure PolFlag where
  good : Proc
  see : Matrix (Fin 2) SymIx ℂ
  put : Matrix SymIx (Fin 2) ℂ
  deriving Inhabited

structure PolFlag.Ok (f : PolFlag) : Prop where
  idem : f.good * f.good = f.good
  rep : f.good * f.put = f.put
  view : f.see * f.good = f.see
  full : f.see * f.put = 1

def ttBlock (src dst : PolFlag) (p : Proc) := dst.see * p * src.put

def ttDiag (src dst : PolFlag) (p : Proc) : Fin 2 → ℂ := (ttBlock src dst p).diag

/-- The ideal block rule: Lorenz output, annihilation of the incoming gauge
subspace, and diagonal action on the two circular polarizations.
No condition on the incoming non-Lorenz columns. -/
structure Polar (src dst : PolFlag) (p : Proc) : Prop where
  good : dst.good * p = p
  gauge : p * src.good = p * src.put * src.see
  diag : ttBlock src dst p = diagonal (ttDiag src dst p)

end CPU

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
