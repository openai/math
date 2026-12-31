module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Teller
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Bay.Milestone

/-!
# The bridge veil

Besides the common `Veil` criteria, these are specific formulas
for the painted controls; useful in particular in protecting
the relay footprints.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Drape.Paint

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc DSL Silo Stave Stage
open scoped Matrix

variable [Request] [Design] [Forecast] [Block] [Grain] [Tube] [Screen]

section
variable [Zoom]

def clock (b : Brochure) (q : Q K) := K.smoothTransition (0.5 + q 3 / b.hall.d ^ s 270.5)

def rose (i : Track) (b : Brochure) (e : Bool) (v : K) (q : Q K) :=
  if Wing.sign e * run i b e v q 3 < 0.918 then 0 else
  K.smoothTransition (Bay.dust b e (pin i b e v q) / b.slip.width.deep - 24)

def τ (r : ℝ) (x : K) := K.smoothTransition (10 * (x - K.real r))

structure Colors (i : Track) (b : Brochure) (e : Bool) (v : K) : Prop where
  L {r} : r ∈ Veil.levels → ∀ q, (veil i b e v).L r q =
    τ r (topD i b v q / topE i b v q) * τ r (botD i b v q / botE i b v q)
  viable {r q} : r ∈ Veil.levels → 0 < (veil i b e v).L r q → board.viable i (q 2)
  slab {r q} : r ∈ Veil.levels → 0 < (veil i b e v).G r q → q ∈ (plate i).slab 0
  G {r q} : r ∈ Veil.levels → board.viable i (q 2) → q ∈ (plate i).slab 0 →
    (veil i b e v).G r q = τ r (gate i b e v q - 30)
  early {q} : i = 0 ∨ topD i b v q ≤ K.real board.p ^ 6 → (veil i b e v).dial q = clock b q
  late {q} : i ≠ 0 → board.viable i (q 2) → q ∈ (plate i).slab 0 → 10 ≤ gate i b e v q →
    rose i b e v q ≤ (veil i b e v).dial q ∧ (veil i b e v).dial q ≤ clock b q ∧
      (-0.001 * K.real board.p ^ 3 ≤ botD i b v q →
        2 * K.real board.p ^ 6 ≤ topD i b v q → (veil i b e v).dial q = rose i b e v q)

end

variable [Aperture] [Vista] [Bell] [Rider]

class Once : Prop where
  single : Single
  colors [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {a : Stagebill} :
    p.OK → a.OK p → ∀ i e v, Colors i a.b e v

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Drape.Paint
