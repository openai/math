module
public import OAI.NumberTheory.EllipticRank.Oscillator.Clay.Twist
public import OAI.NumberTheory.RankCircuits.Marker.Dilation
public import OAI.NumberTheory.EllipticRank.Oscillator.Clay.Armory
public import OAI.NumberTheory.RankCircuits.Lantern.Rays
public import OAI.NumberTheory.RankCircuits.Mac.Base
public import OAI.NumberTheory.RankCircuits.Mac.Swing
public import OAI.NumberTheory.RankCircuits.Marker.Realizes
public import OAI.NumberTheory.RankCircuits.Marker.Linear
public import OAI.NumberTheory.RankCircuits.Ramp.Sum
public import OAI.NumberTheory.RankCircuits.Flags.UI

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

open Hearth Arena.Pt

variable {A : Arena topS} {E : EC.Env} {V : A.Obj}
  {B C : Obj.{0}}

/-- Tables of colors, indexed by the ear.
A medoid step in the upper construction can change the actual
ray/MT/mask tables to get pointwise recoding identities. -/
structure Pot (h : Horn E V) where
  light : Strokesheet E ⟶ᵢ SongChip E
  dark : Strokesheet E ⟶ᵢ SongChip E
  beacon : Tile ⟶ᵢ Sheet E
  mask : IPred Bit ⟶ᵢ Tile ⟶ᵢ Sheet E
  enamel : FuelObj ⟶ᵢ Schema E ⟶ᵢ Tile ⟶ᵢ Sheet E

namespace Pot

variable {h : Horn E V} (p : Pot h)

def ray (X : Packet E ⟶ᵢ B) : V.Pt :=
  h.chip (p.light (strokesheet X))

def back (X : Packet E ⟶ᵢ B) : V.Pt :=
  h.chip (p.dark (strokesheet X))

def mt (b : Tile) : V.Pt :=
  h.coat (p.beacon b)

def shade (m : IPred Bit) (b : Tile) : V.Pt :=
  h.coat (p.mask m b)

def seed (b : Tile) : V.Pt :=
  p.mt b + p.ray (letterbook E)

/-- Seed after a marker move, pulled back to compare to the seed at tile b. -/
def shifted (g : Move) (b : Tile) : V.Pt :=
  h.twist (movePacket E g b) (p.seed (moveTile g b))

def trial (f : Fuel) (a : Schema E) (b : Tile) : V.Pt :=
  h.coat (p.enamel f a b)

@[legal] theorem legal_mt : Legal p.mt := by unfold mt; legal
@[legal] theorem legal_shade : Legal p.shade := by unfold shade; legal
@[legal] theorem legal_seed : Legal p.seed := by unfold seed; legal
@[legal] theorem legal_shifted : Legal p.shifted := by unfold shifted; legal
@[legal] theorem legal_trial : Legal p.trial := by unfold trial; legal

/-- Ray geometry. -/
structure Rays : Prop where
  nested {B C : Obj.{0}} {X : Packet E ⟶ᵢ B} {Y : Packet E ⟶ᵢ C}
    (e : hFactors X Y) (x : ThinArrow X) (y : ThinArrow Y) :
    ((p.ray X).pair (p.ray Y)).val =ₐ[pressS.v] Igneous.W * hH X
  joint {B C : Obj.{0}} {X : Packet E ⟶ᵢ B} {Y : Packet E ⟶ᵢ C}
    (e : hIndep X Y) (x : ThinArrow X) (y : ThinArrow Y) :
    p.ray (Leaf.joint X Y) = p.ray X + p.ray Y
  opposite {B C : Obj.{0}} {X : Packet E ⟶ᵢ B} {Y : Packet E ⟶ᵢ C}
    (e : hIndep X Y) (j : hSeparate X Y) (x : ThinArrow X) (y : ThinArrow Y) :
    p.ray X + p.back Y = 0
  ray_nil : p.ray (nilRead (Packet E)) = 0
  ray_ray {B C : Obj.{0}} (X : Packet E ⟶ᵢ B) (Y : Packet E ⟶ᵢ C)
    (x : ThinArrow X) (y : ThinArrow Y) :
    0 ≤ (p.ray X).pair (p.ray Y)
  mt_ray {B : Obj.{0}} (X : Packet E ⟶ᵢ B) (x : ThinArrow X) (b) :
    0 ≤ (p.mt b).pair (p.ray X)
  seed_back {B : Obj.{0}} {X : Packet E ⟶ᵢ B}
    (e : hFactors (codon E) X) (f : hFactors (letterbook E) X) (x : ThinArrow X) (b) :
    0 ≤ (p.seed b).pair (p.back X)
  shade_ray {B : Obj.{0}} {X : Packet E ⟶ᵢ B} {m : IPred Bit}
    (e : hIndep (partialCodon E m) X) (x : ThinArrow X) (b) :
    (p.shade m b).pair (p.ray X) = 0
  seed_distance (b) : ((p.seed b).d (p.mt b)).val ≺ Q 451
  shade_distance (m : IPred Bit) (s : BitSlot)
    (e : ∀ j, j ∈ m → bitSlot j = s) (b) :
    ((p.mt b).d (p.shade m b)).val ^ 2 =ₐ[pressS.v]
      temp (tau s)^2 * (hcard (ISub m) * primeLog E)

/-- Conveniently we have exact recoding at topS (the medoid
adjustment can preserve the dabs in the rays laws exactly too). -/
structure Sings : Prop where
  rays {B C : Obj.{0}} {X : Packet E ⟶ᵢ B} {Y : Packet E ⟶ᵢ C} {g}
    (s : Sends g X Y) (bg : Brief song g) (x : ThinArrow X) (y : ThinArrow Y) :
    h.twist g (p.ray Y) = p.ray X ∧ h.twist g (p.back Y) = p.back X
  mt (b) {g : HPerm (Packet E)}
    (s : ∀ w, codon E (g w) = codon E w) (bg : Brief song g) :
    h.twist g (p.mt b) = p.mt b
  shade (m b) {g : HPerm (Packet E)}
    (s : ∀ w, partialCodon E m (g w) = partialCodon E m w) (bg : Brief song g) :
    h.twist g (p.shade m b) = p.shade m b

/-- Single-tile movement. -/
structure Chimes : Prop where
  turn {g : Move} {F : Shape} {d : HMatrix Marker Bit ℝ}
    (r : Realizes g (blockGL F d 1)) (t : Turn F)
    {b : Tile} (near : HardNear gS (physical g b) (blockGL F d 1)) :
    (p.seed b).Near gS (p.shifted g b)
  resonates :
    ∃ f : Profile, ∀ {x : MVec} {g : Move} {d} {b : Tile},
      (∀ j, |x j| ≤ U) →
      Realizes g (blockGL (dil x) d 1) →
      HardNear gS (physical g b) (blockGL (dil x) d 1) →
      let X := p.seed b
      let Y := p.shifted g b
      (X.d Y).val^2 =ₐ[Q 790] f.sum x ∧ ((hsum fun j => |x j|) ≼ 1 → X.UI Y)

/-- Arch macro. -/
structure Costed : Prop where
  cost {f : Fuel} (ok : f.OK) (a b) :
    (p.trial f a b).d (p.seed b) ^ 2 ≤ topS.res (f.debit E + U^1600)
  swing {f g : Fuel} (sg : f.Swing g) (a b) :
    (p.trial f a b).d (p.trial g a b) ≤
      topS.res (f.sigma g) + topS.res (f.sigma g/U^60 + U^530)
    ∧ ∀ z, (p.trial f a b).tail (p.trial g a b) z ≤
      Normal.rtail (topS.res (f.sigma g)) z + topS.res (f.sigma g/U^60 + U^530)
  whisper (a : Schema E) (b : Tile)
    {f : Fuel} (ok : f.OK) {r t} (hf : f.Has r t)
    (c : Col) (z : GridM E)
    (small : (QS 1000000000).Mod (drift a r z ^ 2 * price E r t c)) :
    (p.trial f a b).Near gS
      (h.twist (advance (inset r c z)) (p.trial f a b))

structure Glossy : Prop where
  rays : p.Rays
  sings : p.Sings
  chimes : p.Chimes
  costed : p.Costed

end Pot

/-- Target at the single-tile level: one recipe library with the
ray, chime, recoding and trial laws. See Gaze/Final. -/
def Glost (h : Horn E V) : Prop :=
  ∃ p : Pot h, p.Glossy
