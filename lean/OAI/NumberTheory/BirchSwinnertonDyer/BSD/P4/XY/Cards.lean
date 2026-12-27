module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XY.Lift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XY.Tick
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Keys
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Binary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchSector.Place

/-!
# The Y-grid cards

The elliptic pencil has tables (grids). Read their numerals one bit
at a time; the masks give mixtures of steady motions.

`Shield`: these data across trial sizes, many shifts in a common slot at
each size. We want these to support **simultaneous** movement of
the bit masks on any small finite list of shifts. Thus the marker
criterion (`Marks`).
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section

namespace BSD.P4.XY

open Y Hol P2 Masks

/-- Shared data of a family of tables. Y uses tag zero. -/
structure Loft where
  slot : PencilSlot
  fit : slot.P.Fit
  tag : slot.tag = 0
  J : Log.Shape

/-- A Y-grid mask table with binary numerals at each point.
One numeral for each Betti coordinate. -/
structure Card (L : Loft) where
  table : Table L.slot.P L.slot.a L.J
  valid : table.Valid
  k : L.J → letter.obj.ι → ℕ

variable {C : Context} (B : Bead C) {L : Loft}

def Card.shade (a : Card L) (v : letter.obj.ι) (h : ℕ) : Set L.J :=
  { j | (a.k j v).testBit h }

abbrev Spot (L : Loft) := Sec (Card L)

def Spot.Fits (a : Spot L) (c : ℝ) : Prop :=
  ∀ γ, (a γ).table.FitsAt (ArchSector.toPlace γ).val c

def Marks (spot : ℂ → Spot L) (n : ℕ) : Prop :=
  ∀ (γ : ArchSector) (α : Type) (_ : Finite α) (f : α → ℂ),
    (∀ i, ‖f i‖ ≤ ((D n)^4)⁻¹) →
    ∀ v h, Proxy.Slide.Marker γ.emb.toRingHom (d n) f
      (fun i => (spot (f i) γ).table)
      (fun i => (spot (f i) γ).shade v h)

def Card.cut (a : Card L) (s : Set L.J) : B.steadyRing :=
  ⟨C.R.mask B.axis L.slot a.table s, B.steady_mask L.slot L.fit a.valid s⟩

def Spot.bit (a : Spot L) (v : letter.obj.ι) (h : ℕ) : B.Blend :=
  a.map fun x => x.cut B (x.shade v h)

def Spot.num (a : Spot L) (n : ℕ) (v : letter.obj.ι) : B.Blend :=
  ∑ h ∈ Finset.range (g n), (2^h : ℕ) • a.bit B v h

structure Shield (B : Bead C) where
  loft : ℕ → Loft
  spot (n : ℕ) : ℂ → Spot (loft n)

namespace Shield

variable {B} (s : Shield B)

abbrev bit (n : ℕ) (v : letter.obj.ι) (h : ℕ) (z : ℂ) := (s.spot n z).bit B v h
abbrev num (n : ℕ) (v : letter.obj.ι) (z : ℂ) := (s.spot n z).num B n v

lemma num_eq (n v z) :
    s.num n v z = ∑ h ∈ Finset.range (g n), (2^h : ℕ) • s.bit n v h z := rfl

end Shield
end BSD.P4.XY

end

/-!
# Shield criteria

Masks support movement (marker), digital contrasts stay controlled
(even at twice the bit rate), and the lifted shifts get paid.
-/

@[expose] public noncomputable section

namespace BSD.P4.XY.Shield

open Y Hol P5.Lie

variable {C : Context} {B : Bead C} (s : Shield B)

/-- Numeral-adjusted shift at mesh scale. -/
def post (n : ℕ) (v : letter.obj.ι) (z : ℂ) : B.Blend :=
  mesh n • (s.num n v z - s.num n v 0) + (tick n v z : B.Blend)

structure Good (n₀ : ℕ) : Prop where
  marks (n) (hn : n₀ ≤ n) : Marks (s.spot n) n
  fits (n) (hn : n₀ ≤ n) (z) : (s.spot n z).Fits (((D n)^3)⁻¹)
  digit (r : B.Rail 1) {I : Type} (n : I → ℕ) (hn : ∀ i, n₀ ≤ n i)
      (v : I → letter.obj.ι) (h : I → ℕ) (z : I → ℂ) {c : ℕ} (hc : c ≤ 4) :
    (r.spine dyad).Pace (pc ∘ n) 1 (fun i =>
      (c^h i) • (s.bit (n i) (v i) (h i) (z i) - s.bit (n i) (v i) (h i) 0))
  lift (r : B.Rail 1) {I : Type} (n : I → ℕ) (hn : ∀ i, n₀ ≤ n i)
      (z : I → ℂ) (hz : ∀ i, ‖z i‖ ≤ ((D (n i))^4)⁻¹) :
    Lift r n 1 (fun i v => s.post (n i) v (z i))

end BSD.P4.XY.Shield

end
end OAI.NumberTheory.BirchSwinnertonDyer
