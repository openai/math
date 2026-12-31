module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastLow

/-!
# Putting together staves and masts from the seven layers

Part of the relay construction, see `Story`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra ZoomCalc

def Role.all : Finset Role :=
  {.rim, .fly, .arc, .bridge, .mate, .wall, .pole}

theorem Role.mem_all : ∀ r, r ∈ Role.all := by
  intro r
  cases r <;> decide

def roleOf (j : Year.Rank) : Role :=
  match j.val with
  | 4 => .fly
  | 5 => .arc
  | 6 => .bridge
  | 7 => .mate
  | 8 => .wall
  | 9 => .pole
  | _ => .rim

theorem roleOf_rank (r : Role) : roleOf r.rank = r := by cases r <;> rfl

theorem Role.rank_injective : Function.Injective Role.rank :=
  (show Function.LeftInverse roleOf Role.rank from roleOf_rank).injective

variable [Request] [Design] [Forecast]

def Role.cell (r : Role) (c : Year.Color) : Year.Cell := ⟨r.rank,c⟩

variable [PiecerAll]

open Classical in
def listed : Finset Year.Cell :=
  Role.all.biUnion (fun r => (Piecer.piece r).colors.image r.cell)

theorem listed_iff {a : Year.Cell} :
    a ∈ listed ↔ ∃ r c, c ∈ (Piecer.piece r).colors ∧ a = r.cell c := by
  classical
  rw [listed, Finset.mem_biUnion]
  constructor
  · rintro ⟨r, _, h⟩
    obtain ⟨c,h,e⟩ := Finset.mem_image.mp h
    exact ⟨_,_,h,e.symm⟩
  · rintro ⟨r,c,h,rfl⟩
    exact ⟨r, r.mem_all, Finset.mem_image.mpr ⟨c,h,rfl⟩⟩

theorem cell_listed_iff {r : Role} {c : Year.Color} :
    r.cell c ∈ listed ↔ c ∈ (Piecer.piece r).colors := by
  rw [listed_iff]
  constructor
  · rintro ⟨r',c',h,e⟩
    rw [Role.rank_injective (congrArg Year.Cell.rank e),
      show c = c' from congrArg Year.Cell.color e]
    exact h
  · exact fun h => ⟨_,_,h,rfl⟩

@[instance_reducible] def codedPress : Press where
  cells _ := listed
  staveRaw p l crop a :=
    let r := roleOf a.rank
    Half.staveRaw r.tiled (((Piecer.piece r).deckRaw p l a.color).half crop)
  bandRaw p l crop a :=
    ((Piecer.piece (roleOf a.rank)).deckRaw p l a.color).band crop
  staveK p l crop a :=
    let r := roleOf a.rank
    Half.stave r.tiled (((Piecer.piece r).deckK p l a.color).half crop)
  bandK p l crop a :=
    ((Piecer.piece (roleOf a.rank)).deckK p l a.color).band crop

@[instance_reducible] def codedHead : Head where
  mast p l crop short a :=
    let r := roleOf a.rank
    Half.mast r.tiled short (((Piecer.piece r).deckK p l a.color).half crop)

/-- Staves and masts were built according to the layers. -/
class Harmony [Press] [Head] : Prop where
  press_eq : ‹Press› = codedPress
  head_eq : ‹Head› = codedHead

variable [Press] [Head] [Harmony]

theorem Harmony.cells (crop : Crop) : Press.cells crop = listed := by
  rw [press_eq]
  rfl

section
variable (p : Print) (l : Ledger ℝ) (crop : Crop) (r : Role) (c : Year.Color)

theorem Harmony.staveRaw : Press.staveRaw p l crop (r.cell c) =
    Half.staveRaw r.tiled (((Piecer.piece r).deckRaw p l c).half crop) := by
  rw [press_eq]
  cases r <;> rfl

theorem Harmony.bandRaw : Press.bandRaw p l crop (r.cell c) =
    ((Piecer.piece r).deckRaw p l c).band crop := by
  rw [press_eq]
  cases r <;> rfl

end

section
variable [Zoom] (p : Hy Print) (l : Ledger K) (crop : Crop) (r : Role) (c : Year.Color)

theorem Harmony.staveK : Press.staveK p l crop (r.cell c) =
    Half.stave r.tiled (((Piecer.piece r).deckK p l c).half crop) := by
  rw [press_eq]
  cases r <;> rfl

theorem Harmony.bandK : Press.bandK p l crop (r.cell c) =
    ((Piecer.piece r).deckK p l c).band crop := by
  rw [press_eq]
  cases r <;> rfl

theorem Harmony.mast (short : Bool) : Head.mast p l crop short (r.cell c) =
    Half.mast r.tiled short (((Piecer.piece r).deckK p l c).half crop) := by
  rw [head_eq]
  cases r <;> rfl

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay
