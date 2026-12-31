module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.FacetTithe
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastLow

/-!
# Building the polar pier

See ADS `rgeo`, `rell`; `Coin`, `Keel`. In an opening, build the pier.
Use wall slots for the meter; polar slots for depth. See the laws
`PierSafe` and its components for what these are to achieve. This file
gives the construction and contracts for some components.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wallet

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra ZoomCalc Silo Room Stage Room.Polaris

section

variable [Request] [Design] [Forecast] [Block] [Grain] [PiecerAll]

section
variable [Zoom]

abbrev markAt (b : Brochure) (r : Role) (i : ℕ) : KV 4 → K :=
  ((Piecer.piece r).sleeveK b.print (b.ledger 0) i).val false

/-- Highest of the scores for this role. -/
def mark (b : Brochure) (r : Role) (x : KV 4) : K :=
  let s := (Piecer.piece r).slots
  if h : s.Nonempty then max (-75) (s.sup' h (fun i => markAt b r i x)) else -75

omit [Block] [Grain] in
theorem mark_le_iff {b : Brochure} {r : Role} {x : KV 4} {a : K} :
    mark b r x ≤ a ↔ -75 ≤ a ∧ ∀ i ∈ (Piecer.piece r).slots, markAt b r i x ≤ a := by
  by_cases h : (Piecer.piece r).slots.Nonempty
  · rw [mark, dite_eq_left h, max_le_iff, Finset.sup'_le_iff]
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]
    simp [mark, h]

omit [Block] [Grain] in
theorem le_mark_iff {b : Brochure} {r : Role} {x : KV 4} {a : K} :
    a ≤ mark b r x ↔ a ≤ -75 ∨ ∃ i ∈ (Piecer.piece r).slots, a ≤ markAt b r i x := by
  by_cases h : (Piecer.piece r).slots.Nonempty
  · rw [mark, dite_eq_left h, le_max_iff, Finset.le_sup'_iff]
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]
    simp [mark, h]

local notation "seed" => K.real Grain.p
local notation "scale" => K.real Grain.ep

/-- Putting together the scores and lines. -/
def pier [Pole.Survey] (b : Brochure) : Pier where
  p := seed
  ep := scale
  δ := mon (s 301)
  j := 0.116 - seed ^ 10
  meter := mark b .wall
  beta := fun x => mark b .pole x + 50
  lines := {
    frame := ⟨b.hall.s, s 302⟩
    dot := Pole.Survey.dot b
    z := Pole.Survey.z b
    region := (CapStage.polarAt b.hall.s seed).region
    active := {x ∈ (CapStage.polarAt b.hall.s seed).region |
      LEstd (0.225 * seed) (Polaris.u x) ∧
      LEstd |b.hall.R x - 0.116| (0.605 * scale)}
  }

end

variable [Pole.Survey]

class Slipway [Keel] : Prop where
  eq [Zoom] (b : Brochure) : Keel.pier b = pier b

variable [Aperture] [Vista] [Bell] [Rider]

class WallPier : Prop where
  hall [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {s' : Stagebill} :
    p.OK → s'.OK p → Birth p s'.b → (pier s'.b).HallOK (s 301)

class PolePier [Press] : Prop where
  depth [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {s' : Stagebill} :
    p.OK → s'.OK p → Birth p s'.b → (pier s'.b).DepthOK (s 301)
  line [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {s' : Stagebill} :
    p.OK → s'.OK p → Birth p s'.b → (pier s'.b).LineOK (s 301)
  vega [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {s' : Stagebill} :
    p.OK → s'.OK p → Birth p s'.b →
    ∃ (V : Pairs.Vega (pier s'.b)) (i : Year.Color), i.val = 0 ∧
      V.Good (s'.b.nom 0) (s 274) (s 365) ∧
      ⟨9, i⟩ ∈ Press.cells .full ∧
      ∀ v, V.Ready (stave s'.b v .full ⟨9, i⟩)

@[instance_reducible] def buildKeel : Keel := ⟨pier⟩

section
attribute [local instance] buildKeel

omit [Aperture] [Vista] [Bell] [Rider] in
theorem slipway : Slipway := ⟨fun _ => rfl⟩

end

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.Wallet.buildKeel
  SmoothBranching.ADS.Ext.Relay.Wallet.slipway

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wallet
