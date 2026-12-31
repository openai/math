module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.Green
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.Clasp

/-!
# The arch piece of the relay

Fix the slots and colors of the arch, and their recipes in terms
of

* the recipe for illumination in `Green`,
* arch depth (`Canvas`).

This gives our contribution for the layer indexed by `.arc`:
a `Piecework`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra Set ZoomCalc Green

/-! ## Slots -/

def Beam.num (i : Beam) : ℕ :=
  match i with
  | ⟨.a,false⟩ => 0
  | ⟨.a,true⟩ => 1
  | ⟨.d,false⟩ => 2
  | ⟨.d,true⟩ => 3
  | ⟨.e,false⟩ => 4
  | ⟨.e,true⟩ => 5

def beam : ℕ → Beam
  | 0 => ⟨.a,false⟩
  | 1 => ⟨.a,true⟩
  | 2 => ⟨.d,false⟩
  | 3 => ⟨.d,true⟩
  | 4 => ⟨.e,false⟩
  | _ => ⟨.e,true⟩

theorem beam_num (i) : beam (Beam.num i) = i := by
  rcases i with ⟨(_|_|_),(_|_)⟩ <;> rfl

theorem Beam.num_lt (i : Beam) : i.num < 6 := by
  rcases i with ⟨(_|_|_),(_|_)⟩ <;> decide

def slots := Finset.range 6

theorem Beam.slot (i : Beam) : i.num ∈ slots :=
  Finset.mem_range.mpr i.num_lt

theorem num_beam {n} (h : n ∈ slots) : (beam n).num = n := by
  have h := Finset.mem_range.mp h
  interval_cases n <;> rfl

/-! ## Colors -/

variable [Request] [Design]

set_option exponentiation.threshold 4096 in
theorem color_room : 6 ≤ c 50 :=
  calc
    _ ≤ 2^3 := by decide
    _ ≤ 2^4096 := Nat.pow_le_pow_right (by decide) (by decide)
    _ ≤ _ := le_trans (Slot.base_step _).le (c_start (by decide))

/-- For each copy, two color indices. -/
def color (i : Copy) (shade : Bool) : Year.Color :=
  ⟨Beam.num ⟨i,shade⟩, (Beam.num_lt _).trans_le color_room⟩

def copy (x : Year.Color) : Copy := (beam x.val).copy
def shade (x : Year.Color) : Bool := (beam x.val).south

theorem copy_color (i b) : copy (color i b) = i :=
  congrArg Beam.copy (beam_num _)

theorem shade_color (i b) : shade (color i b) = b :=
  congrArg Beam.south (beam_num _)

def colors : Finset Year.Color :=
  Finset.univ.filter (·.val < 6)

theorem color_mem (i b) : color i b ∈ colors :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _,Beam.num_lt _⟩

theorem color_of_mem {x} (h : x ∈ colors) : color (copy x) (shade x) = x :=
  Fin.ext (num_beam (Finset.mem_range.mpr (Finset.mem_filter.mp h).2))

def slot (x : Year.Color) (e : Bool) :=
  Beam.num ⟨copy x,e⟩

/-! ## The deck -/

variable [Forecast] [Block]

def pigment {A : Type} [Field A] (y : Almanac A) (z : Year.Color) : Pigment A :=
  let i := Role.arc.cell z
  ⟨y.leaflet.tau i, y.leaflet.mesh i, y.leaflet.ratio i, y.width.deep⟩

def stock (c : Card ℝ) (z : Year.Color) : Stock :=
  ⟨pigment c.year z, (floorRaw c).d, (floorRaw c).m,
    (artifact c).dial, (artifact c).pendant (copy z)⟩

def deckRaw (p : Print) (l : Ledger ℝ) (z : Year.Color) : Deck ℝ where
  half _ e := recipe.raw (copy z) (shade z) (stock p.card z) e l.nom
  band _ _ := p.hall.d ^ s 649

section
variable [Zoom]

def tint (f : Forge K) (y : Almanac K) (p : Hy Print) (z : Year.Color) : Paint :=
  recipe.paint f (copy z) (shade z) (pigment y z) (stock p.card z)

def deckK (p : Hy Print) (l : Ledger K) (z : Year.Color) : Deck K where
  half _ e := (tint (floorK (shadowCard p)) (shadowCard p).year p z).half e l.nom
  band _ _ := (shadowCard p).hall.d ^ s 649

end

/-! ## Sleeve -/

section
variable {A : Type} [Field A] [LinearOrder A]

def score (deep depth : A) : A :=
  min 30 (max (-70) (depth/deep - 50))

def sleeve (deep : A) (depth : (Fin 4 → A) → A) : Sleeve A where
  val _ x := score deep (depth x)
  apron x := score deep (depth x)
  panel _ := .blank

end

/-! ## Piecer -/

def showPiece : Piecework where
  colors := colors
  slots := slots
  slot := slot
  deckRaw := deckRaw
  deckK := deckK
  sleeveRaw p l n := sleeve p.year.width.deep (paintRaw ⟨p.card,l⟩ (beam n))
  sleeveK p l n :=
    sleeve (shadowCard p).year.width.deep (paintK ⟨shadowCard p,l⟩ (beam n))

class Fit [PiecerAll] : Prop where
  eq : Piecer.piece .arc = showPiece

section
variable [PiecerAll] [Fit]

theorem Fit.slots : (Piecer.piece .arc).slots = Arch.slots :=
  congrArg Piecework.slots eq

theorem Fit.slot : (Piecer.piece .arc).slot = Arch.slot :=
  congrArg Piecework.slot eq

theorem Fit.colors : (Piecer.piece .arc).colors = Arch.colors :=
  congrArg Piecework.colors eq

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch
