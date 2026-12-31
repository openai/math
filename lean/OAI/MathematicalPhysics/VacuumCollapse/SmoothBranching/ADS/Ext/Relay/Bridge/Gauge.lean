module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.Clasp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Casement
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Tack
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Zinc.FacetZinc

/-!
# Depths and retreats

For every track and pose coordinate, the main data used to
paint the wave as well as to keep track of its footprint. The
depths and retreats depend on the label, not position along
the trajectory. The gate is a separate matter, used for
terminations.

On the bridge, one depth and one retreat feature the grazing
data, to handle even very nearly grazing photons. Think of
`topD = x-a` and retreat

`wide + past^κ * past * a / (past+a)`.

For `a` tiny, we want an individually small retreat; also
it should pay for motions on the scale of `a` (up to
the surcharge factor `past^κ`) when `a ≤ past`.
In renewals it stays much smaller than past.
On mates use a fixed narrow width.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Silo

/-! ## Labels -/

section

variable [Request] [Design] [Block]

def taxRaw (x : ℝ) : ℝ :=
  x ^ ((s 260 : ℝ) / s 800)

open Classical in
def tax [Zoom] (x : K) : K :=
  if h : ∃ y : K, 0 < y ∧ y ^ s 800 = x ^ s 260 then h.choose else 0

end

def poncho {A : Type} [Field A] (wide past tax₀ a : A) :=
  wide + tax₀ * past * a / (past+a)

/-- Depths and retreats. -/
structure Gauge (A : Type) where
  roof : (Fin 4 → A) → A
  bottom : (Fin 4 → A) → A
  roofPay : (Fin 4 → A) → A
  bottomPay : (Fin 4 → A) → A

def measure {A : Type} [Field A] (i : Track)
    (hi lo tax₀ : A) (w : Swatch A) (g : Grazing A) : Gauge A where
  roof q := if i = 0 then g.x (q 0) (q 2) (q 1) - g.a (q 0) (q 1) else hi - q 2
  bottom q := q 2 - lo
  roofPay q := if i = 0 then poncho w.wide w.past tax₀ (g.a (q 0) (q 1)) else w.narrow
  bottomPay _ := if i = 0 then w.wide else w.narrow

variable [Request] [Design] [Forecast] [Block]

section

variable [Grain]

def gaugeRaw (i : Track) (w : Swatch ℝ) (g : Grazing ℝ) :=
  measure i (board.hi i) (board.lo i) (taxRaw w.past) w g

variable [Zoom]

def gaugeK (i : Track) (w : Swatch K) (g : Grazing K) :=
  measure i (K.real (board.hi i)) (K.real (board.lo i)) (tax w.past) w g

variable (i : Track) (b : Brochure)

def gauge (v : K) := gaugeK i b.slip.width (b.ledger v).graze

def topD (v : K) := (gauge i b v).roof

def botD (v : K) := (gauge i b v).bottom

def topE (v : K) := (gauge i b v).roofPay

def botE (v : K) := (gauge i b v).bottomPay

lemma bridgeD (v : K) (q : KV 4) :
    topD 0 b v q = (b.ledger v).graze.x (q 0) (q 2) (q 1) - (b.ledger v).graze.a (q 0) (q 1) := rfl

lemma bridgeE (v : K) (q : KV 4) :
    topE 0 b v q = poncho b.slip.width.wide b.slip.width.past
      (tax b.slip.width.past) ((b.ledger v).graze.a (q 0) (q 1)) := rfl

lemma mateD (h : i ≠ 0) (v : K) (q : KV 4) :
    topD i b v q = K.real (board.hi i) - q 2 := ite_eq_right h

lemma mateE (h : i ≠ 0) (v : K) (q : KV 4) :
    topE i b v q = b.slip.width.narrow := ite_eq_right h

lemma bottomD (v : K) (q : KV 4) :
    botD i b v q = q 2 - K.real (board.lo i) := rfl

lemma bottomE (v : K) (q : KV 4) :
    botE i b v q = if i = 0 then b.slip.width.wide else b.slip.width.narrow := rfl

end

/-! ## Gate -/

def stripe {A : Type} [Field A] (h : Hall A) :=
  h.d ^ s 621

def gateWith {A : Type} [Field A] [LinearOrder A]
    (i : Track) (h : Hall A) (rail : A → A) (e : Bool) (x : Fin 4 → A) :=
  let y := Wing.sign e * x 3
  let g := x 2 - rail (max 0.32 (min 0.968 |y|))
  (if i = 0 then g else min g (y - 0.47)) / stripe h

def gateRaw (i : Track) (c : Card ℝ) :=
  gateWith i c.hall (Arch.coreRaw c)

variable [Zoom]

def rail (b : Brochure) := Arch.coreK (shadowCard b.print)

variable [Grain] [Tube]

def gate (i : Track) (b : Brochure) (e : Bool) (v : K) (q : KV 4) :=
  gateWith i b.hall (rail b) e (run i b e v q)

lemma gate_eq (i : Track) {b : Brochure} {g : Gate} (h : rail b = g.rail)
    (e : Bool) (v : K) (q : KV 4) :
    let x := run i b e v q
    gate i b e v q = sill i g (x 2) (Wing.sign e * x 3) / stripe b.hall := by
  rw [gate,h]
  rfl

/-- Pose location. -/
def pin (i : Track) (b : Brochure) (e : Bool) (v : K) (q : KV 4) : Room.Pin :=
  (v,cart b.hall.s (run i b e v q))

/-- Our slot on this track. -/
def idx (i : Track) : Zinc.Token := ⟨role i, i.val⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge
