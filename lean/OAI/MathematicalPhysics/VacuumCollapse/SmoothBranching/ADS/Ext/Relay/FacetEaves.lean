module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastLow

/-!
# Building the relay atlas and sweep panels

Here we construct the scores (`Atlas`, `Facet` and treat) of `Loom`,
`Facia` from the individual sleeves of `Piecework`.

* For acquisition through some rank, just a maximum.
* For separating upper from lower zones, we use a graph defined
  using the peaks. On the polar cap the cut stays inside the pole
  slab but below its center, giving some extra room for renewing
  the lower mock without having to use that layer.
* For sweep panels we use an elementary blend. It is designed so
  that at a relevant shoulder depth the data are precisely that
  of one sleeve.
* `twin` and `treat` are scores for renewal regions, not using any
  polarity score (through the wall only). They use additional
  collars with shrinking widths.

These operations do not have to be smooth, and we use sharp corners.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open Ultra ZoomCalc
open Room.Zones (Loc)

namespace Zinc

/-- A sleeve slot in the relay. -/
structure Token where
  role : Role
  index : ℕ
deriving DecidableEq

/-- Rank as integer. -/
abbrev Token.rank (X : Token) : ℤ := X.role.rank.val

section
variable [Request] [Design] [Forecast] [PiecerAll]

def Token.Valid (X : Token) : Prop :=
  X.index ∈ (Piecer.piece X.role).slots

def tokens : Finset Token :=
  let roles : Finset Role := {.rim, .fly, .arc, .bridge, .mate, .wall, .pole}
  roles.biUnion fun r => (Piecer.piece r).slots.image fun i => ⟨r,i⟩

theorem mem_tokens {X : Token} : X ∈ tokens ↔ X.Valid := by
  constructor
  · intro h
    obtain ⟨r, -, h⟩ := Finset.mem_biUnion.mp h
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
    exact hi
  · rintro h
    refine Finset.mem_biUnion.mpr ⟨X.role, ?_, Finset.mem_image.mpr ⟨X.index, h, rfl⟩⟩
    cases X.role <;> simp

end

theorem Token.rank_mem (X : Token) : X.rank ∈ Set.Icc 3 9 := by
  change 3 ≤ (X.role.rank.val : ℤ) ∧ (X.role.rank.val : ℤ) ≤ 9
  cases X.role <;> decide

/-! ## The cut between upper and lower -/

section
variable {A : Type} [Field A] [LinearOrder A] [Hall.Scalar A]

/-- The latitude argument for computing a peak, extended to small radii. -/
def lat (x : Loc A) : A := x 3 / max 2 (Hall.radius x)

/-- The cut function as a function of latitude coordinate `z`.
See ADS rgeo for the use of an interior belt. -/
def shape (p ep : A) (peak : A → A) (z : A) : A :=
  let u2 := (1 - z^2) / p^2
  let w := max 0 (min 1 ((u2 - 0.39^2) / (0.42^2 - 0.39^2)))
  let flat := 0.116 - 0.32 * ep
  flat * (1 - w) + (peak z - p^30) * w

end

section
variable [Grain] [Peaks]

def cutRaw (x : Loc ℝ) : ℝ :=
  shape Grain.p Grain.ep Peaks.peakR (lat x)

def cut [Zoom] (x : KV 4) : K :=
  shape (K.real Grain.p) (K.real Grain.ep) Peaks.peakK (lat x)

end

/-! ## Through and atlas -/

section
variable {A : Type} [LinearOrder A]

/-- Maximum or initial level. -/
def mmax (a : A) (l : Finset Token) (f : Token → A) : A :=
  l.toList.foldr (fun X b => max (f X) b) a

theorem mmax_le_iff {a : A} {l : Finset Token} {f : Token → A} {y : A} :
    mmax a l f ≤ y ↔ a ≤ y ∧ ∀ X ∈ l, f X ≤ y := by
  unfold mmax
  simp only [← Finset.mem_toList]
  induction l.toList with
  | nil => simp
  | cons X t ih =>
    rw [List.foldr_cons, max_le_iff, ih]
    simp only [List.mem_cons, forall_eq_or_imp]
    exact and_left_comm

theorem le_mmax_iff {a : A} {l : Finset Token} {f : Token → A} {y : A} :
    y ≤ mmax a l f ↔ y ≤ a ∨ ∃ X ∈ l, y ≤ f X := by
  unfold mmax
  simp only [← Finset.mem_toList]
  induction l.toList with
  | nil => simp
  | cons X t ih =>
    rw [List.foldr_cons, le_max_iff, ih]
    simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left]
    exact or_left_comm

end

section
variable {A : Type} [Field A] [LinearOrder A]

def clip (y : A) : A := min 20 (max (-20) y)

def loosen (y : A) : A := min y (0.7 * y)

variable [Request] [Design] [Forecast] [PiecerAll]

/-- Through score (and a variant for the wide upper zone). -/
def through (slot : Token → Sleeve A) (wide : Bool)
    (j : ℤ) (x : Loc A) : A :=
  min 20 (mmax (-75) (tokens.filter (fun X => X.rank ≤ j)) (fun X => (slot X).val wide x))

section
variable {slot : Token → Sleeve A} {wide : Bool} {j : ℤ} {x : Loc A} {y : A}

theorem through_le_iff :
    through slot wide j x ≤ y ↔
      20 ≤ y ∨ (-75 ≤ y ∧ ∀ X : Token, X.Valid → X.rank ≤ j → (slot X).val wide x ≤ y) := by
  rw [through, min_le_iff, mmax_le_iff]
  simp only [Finset.mem_filter, mem_tokens, and_imp]

theorem le_through_iff :
    y ≤ through slot wide j x ↔
      y ≤ 20 ∧ (y ≤ -75 ∨ ∃ X : Token, X.Valid ∧ X.rank ≤ j ∧ y ≤ (slot X).val wide x) := by
  rw [through, le_min_iff, le_mmax_iff]
  simp only [Finset.mem_filter, mem_tokens, and_assoc]

theorem through_mono' {i : ℤ} (h : ∀ X : Token, X.rank ≤ i → X.rank ≤ j) :
    through slot wide i x ≤ through slot wide j x := by
  have le := through_le_iff.mp (le_refl (through slot wide j x))
  refine through_le_iff.mpr (le.imp id fun u => ?_)
  exact ⟨u.1, fun X hX hx => u.2 X hX (h X hx)⟩

theorem through_mono {i : ℤ} (h : i ≤ j) :
    through slot wide i x ≤ through slot wide j x :=
  through_mono' fun _ he => le_trans he h

theorem through_large (h : 9 ≤ j) :
    through slot wide j x = through slot wide 9 x :=
  le_antisymm (through_mono' fun X _ => X.rank_mem.2) (through_mono h)

variable [IsStrictOrderedRing A]

theorem through_mem (slot : Token → Sleeve A) (wide : Bool) (j : ℤ) (x : Loc A) :
    through slot wide j x ∈ Set.Icc (-75) 20 :=
  ⟨le_through_iff.mpr ⟨by norm_num, Or.inl le_rfl⟩, through_le_iff.mpr (Or.inl le_rfl)⟩

theorem through_small (h : j < 3) : through slot wide j x = -75 :=
  le_antisymm (through_le_iff.mpr (Or.inr ⟨le_rfl, fun X _ hr =>
    (not_le.mpr h (le_trans X.rank_mem.1 hr)).elim⟩)) (through_mem ..).1

end

variable [Block]

/-- Keeps zones away from the low levels. -/
def water (a : Hall A) (x : Loc A) : A :=
  1000 * ((a.d ^ s 630 - a.level x) / a.d ^ s 630)

variable [Hall.Scalar A]

def atlas (a : Hall A) (wide : A) (slot : Token → Sleeve A) (cut : Loc A → A) : Atlas A :=
  let χ x := a.R x - cut x
  let q x := χ x / a.d ^ s 272
  let f := through slot false
  { through := f
    hi x := clip (max (max (f 9 x) (water a x)) (-q x))
    lo x := clip (max (max (f 9 x) (water a x)) (q x))
    twin x := clip (max (max (loosen (f 8 x)) (water a x)) (χ x / wide - 20))
    wide x := clip (max (max (through slot true 9 x) (water a x)) (-q x))
    sep := χ }

/-- A renewal score adding satellite and outer collars. -/
def treat (a : Hall A) (wide : A) (atl : Atlas A) (x : Loc A) : A :=
  clip (max ((a.off x - 0.5) / wide - 20)
    (min (atl.twin x) ((3.32 - Hall.radius x) / wide - 20)))

end

/-! ## Aggregating a glimpse from each slot -/

section
variable {A : Type} [Field A] [LinearOrder A]

def weight (y : A) : A := max 0 (min 1 (10 * y - 3))

variable [Request] [Design] [Forecast] [PiecerAll]
variable (g : Token → Glimpse A)

def fallback (x : Loc A) : A :=
  max 0 (1 - ∑ X ∈ tokens, weight ((g X).eye x))

def depth (x : Loc A) : A :=
  (∑ X ∈ tokens, weight ((g X).eye x) * (g X).depth x) - fallback g x

def retreat (x : Loc A) : A :=
  (∑ X ∈ tokens, weight ((g X).eye x) * (g X).retreat x) + fallback g x

def normal (x : Loc A) : Loc A :=
  ∑ X ∈ tokens, weight ((g X).eye x) • (g X).normal x

def faceted : Facet A where
  eye x := mmax 0 tokens fun X => (g X).eye x
  depth := depth g
  retreat := retreat g
  normal := normal g
  score x := depth g x / retreat g x

end

/-! ## Construction -/

variable [Request] [Design] [Forecast] [Block] [Grain] [Peaks] [PiecerAll]

def slotRaw (p : Print) (l : Ledger ℝ) (X : Token) : Sleeve ℝ :=
  (Piecer.piece X.role).sleeveRaw p l X.index

def slotK [Zoom] (p : Hy Print) (l : Ledger K) (X : Token) : Sleeve K :=
  (Piecer.piece X.role).sleeveK p l X.index

def atlasRaw (p : Print) (l : Ledger ℝ) : Atlas ℝ :=
  atlas p.hall p.year.width.wide (slotRaw p l) cutRaw

def atlasK [Zoom] (p : Hy Print) (l : Ledger K) : Atlas K :=
  atlas (shadowCard p).hall (shadowCard p).year.width.wide (slotK p l) cut

@[instance_reducible]
def codedLoom : Loom where
  atlasRaw := atlasRaw
  atlasK := atlasK

@[instance_reducible]
def codedFacia : Facia where
  facetsRaw p l pan := faceted fun X => (slotRaw p l X).panel pan
  facetsK p l pan := faceted fun X => (slotK p l X).panel pan
  treatRaw p l := treat p.hall p.year.width.wide (atlasRaw p l)
  treatK p l := treat (shadowCard p).hall (shadowCard p).year.width.wide (atlasK p l)

end Zinc

open Zinc

variable [Request] [Design] [Forecast] [Block] [Grain] [Peaks] [PiecerAll]

class HarmonyLoom [Loom] [Facia] : Prop where
  loom_eq : ‹Loom› = codedLoom
  facia_eq : ‹Facia› = codedFacia

theorem Zinc.encoded : @HarmonyLoom _ _ _ _ _ _ _ codedLoom codedFacia :=
  @HarmonyLoom.mk _ _ _ _ _ _ _ codedLoom codedFacia rfl rfl

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Relay.Zinc.codedLoom
  SmoothBranching.ADS.Ext.Relay.Zinc.codedFacia
  SmoothBranching.ADS.Ext.Relay.Zinc.encoded

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay
