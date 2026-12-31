module

public import OAI.Geometry.PlaneColoring.RegularCover
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Post-surgery interface

The geometry constructs a `Post` (the fixed post-surgery token system) together with
`Comparison`s at arbitrary accuracy with additional conflict restrictions depending on
sampling. We retain only the notions needed after building the carrier. In particular

* `Occ` refers to **exterior** occurrences only;
* `Center` refers to **wheel** centers only;
* post-edges are on tokens (`Edge`); we don't include the realization. AA steps carry their
  companion-color set as data. Spokes are exactly the edges incident to centers. For a given
  center, spokes have distinct other endpoints; "opposite" within spokes of a given label
  can therefore be read off from the firm comparison matrix.
-/

@[expose] public section

open Filter Function Set TopologicalSpace
open scoped _root_.Topology

noncomputable section
namespace OAI.Geometry.PlaneColoring

/-- A post-surgery system of tokens. -/
structure Post where
  Token : Type
  [topology : TopologicalSpace Token]
  [hausdorff : T2Space Token]
  [locComp : LocallyCompactSpace Token]
  [secondCount : SecondCountableTopology Token]
  [totDisc : TotallyDisconnectedSpace Token]
  color : Token → Color
  /-- Position after surgery. -/
  Pos : Token → ℂ → Prop
  /-- Exterior occurrence. -/
  Occ : Token → ℂ → Prop
  Firm : Token → Prop
  /-- Wheel center. -/
  Center : Token → Prop
  Edge : Token → Token → Prop
  /-- AA step. The third argument records the triple of companion colors. -/
  AA : Token → Token → Finset Color → Prop
  /-- Firm comparisons. Only the rows and columns at firm tokens are meaningful. -/
  nu : Token → Token → Bool
  /-- The original palette of colors on the physical plane (used for the limiting frontier). -/
  raw : ℂ → Finset Color
  /-- Set exterior to the shape interiors. -/
  Outside : Set ℂ
  /-- Flag granting stronger properties (no wheels and no double roots). -/
  Tame : Prop

  lc_color : IsLocallyConstant color
  isClosed_pos : IsClosed {p : Token × ℂ | Pos p.1 p.2}
  exists_pos : ∀ t, ∃ x, Pos t x
  pos_diam : ∀ ⦃t x y⦄, Pos t x → Pos t y → dist x y ≤ 1
  compact_over : ∀ {K : Set ℂ}, IsCompact K → IsCompact {t | ∃ x ∈ K, Pos t x}

  isClosed_occ : IsClosed {p : Token × ℂ | Occ p.1 p.2}
  occ_pos : ∀ ⦃t x⦄, Occ t x → Pos t x
  occ_unique : ∀ ⦃s t x⦄, Occ s x → Occ t x → color s = color t → s = t
  occ_raw : ∀ ⦃t x⦄, Occ t x → color t ∈ raw x
  raw_usc : ∀ x, ∀ᶠ y in 𝓝 x, raw y ⊆ raw x
  raw_card : ∀ x, (raw x).card ≤ 4
  raw_dust : ∀ ⦃L : Set ℂ⦄, (∀ x ∈ L, (raw x).card = 4) → IsCompact L →
    IsPreconnected L → L.Subsingleton
  raw_clean : ∀ ⦃q : ℂ⦄ ⦃L : Set ℂ⦄, IsPreconnected L → L.Nontrivial →
    L ⊆ Metric.sphere q 1 → (∀ x ∈ L, 2 ≤ (raw x).card) → ∃ x ∈ L, raw x ⊆ raw q

  occ_or_firm : ∀ ⦃t x⦄, Pos t x → Occ t x ∨ Firm t
  finite_firm_over : ∀ {K : Set ℂ}, IsCompact K → {t | Firm t ∧ ∃ x ∈ K, Pos t x}.Finite
  lc_firm_row : IsLocallyConstant fun t (u : {u // Firm u}) => nu t u
  nu_symm : ∀ s t, nu s t = nu t s
  nu_color : ∀ ⦃s t⦄, nu s t = true → color s = color t
  nu_diag : ∀ ⦃t⦄, Firm t → nu t t = true
  reach : ∀ ⦃s t x y⦄, Firm s → nu s t = true → Pos s x → Pos t y → dist x y ≤ 1

  edge_symm : ∀ ⦃s t⦄, Edge s t → Edge t s
  edge_ne : ∀ ⦃s t⦄, Edge s t → s ≠ t
  edge_aa : ∀ ⦃s t⦄, Edge s t → color s = color t → ∃ J, AA s t J

  aa_symm : ∀ ⦃s t J⦄, AA s t J → AA t s J
  aa_edge : ∀ ⦃s t J⦄, AA s t J → Edge s t
  aa_color : ∀ ⦃s t J⦄, AA s t J → color s = color t
  aa_firm : ∀ ⦃s t J⦄, AA s t J → Firm s
  aa_card : ∀ ⦃s t J⦄, AA s t J → J.card = 3
  aa_notMem : ∀ ⦃s t J⦄, AA s t J → color s ∉ J
  /-- AA Rule: witnesses can't touch a companion color. -/
  aa_rule : ∀ ⦃s t J u v⦄, AA s t J → Edge u v → color v ∈ J → nu u s = nu u t
  /-- AA Rule: witnesses aren't AA endpoints. -/
  aa_rule_self : ∀ ⦃s t J u v K⦄, AA s t J → AA u v K → nu u s = nu u t

  center_firm : ∀ ⦃s⦄, Center s → Firm s
  center_near : ∀ ⦃s t⦄, Center s → nu s t = true → t = s
  spoke_firm : ∀ ⦃s t⦄, Center s → Edge s t → Firm t
  spoke_color : ∀ ⦃s t⦄, Center s → Edge s t → color s ≠ color t
  spoke_noncenter : ∀ ⦃s t⦄, Center s → Edge s t → ¬Center t
  /-- Post Rule for spokes. -/
  spoke_rule : ∀ ⦃s t u v⦄, Center s → Edge s t → Edge u v →
    color s = color u → color t = color v → nu s u ≠ nu t v → u = s
  /-- Each spoke has a unique opposite. -/
  spoke_opposite : ∀ ⦃s t⦄, Center s → Edge s t →
    ∃! v, Edge s v ∧ color v = color t ∧ nu t v = false
  spoke_protected : ∀ ⦃s t u v J⦄, Center s → Edge s t → AA u v J → nu t u = nu t v

  tame_noCenter : Tame → ∀ t, ¬Center t
  /-- In tame case, a non-occurring position comes with an AA step. If exterior occurrences
  at both endpoints avoid a disk around a point outside, the position is still far from it. -/
  tame_spindle : Tame → ∀ ⦃t y⦄, Pos t y → ¬Occ t y → ∃ u J, AA t u J ∧
    ∀ x ∈ Outside, (∀ z, Occ t z → 0.999 ≤ dist x z) → (∀ z, Occ u z → 0.999 ≤ dist x z) →
      0.72 < dist x y

namespace Post

attribute [instance] topology hausdorff locComp secondCount totDisc

variable (P : Post)

/-- Token witnesses some AA step with prescribed companion colors. -/
def Witness (u : P.Token) (J : Finset Color) : Prop :=
  ∃ s t, P.AA s t J ∧ P.nu u s ≠ P.nu u t

/-- Token witnesses some AA step. -/
def Light (u : P.Token) : Prop := ∃ J, P.Witness u J

/-- Palette of exterior colors. -/
def exPal (x : ℂ) : Finset Color := by
  classical exact Finset.univ.filter fun c => ∃ t, P.Occ t x ∧ P.color t = c

/-- Comparisons of tolerance `δ`. -/
structure Comparison (δ : ℝ) where
  b : P.Token → P.Token → Bool
  lc : IsLocallyConstant b
  symm : ∀ s t, b s t = b t s
  diag : ∀ t, b t t = true
  color : ∀ ⦃s t⦄, b s t = true → P.color s = P.color t
  firm : ∀ ⦃s t⦄, P.Firm s → b s t = P.nu s t
  pos_bound : ∀ ⦃s t x y⦄, b s t = true → P.Pos s x → P.Pos t y → dist x y ≤ 1+δ
  occ_bound : ∀ ⦃s t x y⦄, P.color s = P.color t → b s t = false →
    P.Occ s x → P.Occ t y → 1-δ ≤ dist x y

/-- A clopen patch of tokens with no leakage along post-edges in the given palette.
Compactness follows. -/
structure IsPocket (I : Finset Color) (A : Set P.Token) : Prop where
  color : ∀ ⦃t⦄, t ∈ A → P.color t ∈ I
  clopen : IsClopen A
  diam : ∀ ⦃s t x y⦄, s ∈ A → t ∈ A → P.Pos s x → P.Pos t y → dist x y ≤ 10
  edge : ∀ ⦃s t⦄, P.Edge s t → s ∈ A → P.color t ∈ I → t ∈ A

/-- Some token (of the palette) here does not belong to any pocket. -/
def Dangerous (I : Finset Color) (x : ℂ) : Prop :=
  ∃ t, P.color t ∈ I ∧ P.Pos t x ∧ ∀ A, P.IsPocket I A → t ∉ A

/-- Rich pockets for center visits: if both neighbor colors possible, there is a pocket,
and membership is determined by color and the row against firm tokens. -/
def RichPockets : Prop :=
  ∀ ⦃I : Finset Color⦄, I.card = 3 → ∀ ⦃s t u⦄, P.Center s → P.color s ∈ I →
    P.Edge s t → P.Edge s u → P.color t ∈ I → P.color u ∈ I → P.color t ≠ P.color u →
    ∃ A, P.IsPocket I A ∧ s ∈ A ∧
      ∀ ⦃v w⦄, v ∈ A → P.color v = P.color w →
        (∀ f, P.Firm f → P.nu v f = P.nu w f) → w ∈ A

/-- Case with wheels (but no wheel-5). -/
def WheelCase : Prop :=
  P.RichPockets ∧ ∃ I : Finset Color, I.card = 3 ∧
    ∀ r : ℝ, ∃ x : ℂ, r < ‖x‖ ∧ ∀ y, P.Dangerous I y → 0.7 < dist x y

/-- Case with no wheels, but with double roots. -/
def DoubleCase : Prop :=
  (∀ t, ¬P.Center t) ∧ ∃ I : Finset Color, I.card = 3 ∧
    ∀ r : ℝ, ∃ x : ℂ, r < ‖x‖ ∧ ¬P.Dangerous I x ∧
      ∀ u : ℂ, ‖u‖ = 1 → ∀ a b : ℝ, 0 < a → 0 < b →
        P.Dangerous I (x + a • u) → P.Dangerous I (x + b • (-u)) → 1 < a+b

end Post
end OAI.Geometry.PlaneColoring
