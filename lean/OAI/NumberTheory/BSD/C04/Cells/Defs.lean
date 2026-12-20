module

public import OAI.NumberTheory.BSD.C02.Tape.Hub

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Hub

open Filter Matrix Classical ShaFiniteness HeckeWeil.AR

variable {C : ℝ} {s : Scale} {K : NF} (H : Hub C s K)

def seedCell (X : Coord s) (w : ℝ) (B : Box) (c : Tint) : (H.T X w).Cut :=
  if h : c.F ≤ K ∧ B.h * Real.log 2 < w then
    (H.exists_cell X h.1 h.2).choose
  else ⊥

/-- The cell cut, one tint in a box. Used for c.F ≤ K. -/
def cell (X : Coord s) (w : ℝ) (B : Box) (c : Tint) : (H.T X w).Cut :=
  let W := max w (B.h * Real.log 2 + 1)
  (H.act W w (Tbl.ident X ℂ)).map (H.seedCell X W B c)

/-- The all-colors box cut. -/
def box (X : Coord s) (w : ℝ) (B : Box) : (H.T X w).Cut :=
  ⨆ g : K.Gal, H.cell X w B ⟨K, g⟩

/-- Internal column predicate, for presenting row spaces through annihilators. -/
abbrev Ann (X : Coord s) := ∀ n, (X n → ℂ) → Prop

def Rows (B : Box) (c : Tint) {X : Coord s} {w : ℝ}
    (U : (H.T X w).Cut) (P : Ann X) : Prop :=
  ∃ (Y : Coord s) (W : ℝ) (a : Tbl Y X ℂ),
    a.Price K (W - w) ∧
    U = (H.act W w a).map (H.cell Y W B c) ∧
    ∀ᶠ n in divF, ∀ x, P n x ↔ a n *ᵥ x = 0

/-- U represents the age-indexed internal row spaces with annihilator predicate P.
Only ages strictly between 0 and B.h are consulted. -/
structure Represents (B : Box) (c : Tint) {X : Coord s} {w : ℝ}
    (U : (H.T X w).Cut) (P : ℝ → Ann X) : Prop where
  field : c.F ≤ K
  usable : B.m ≤ w
  nested : ∀ u ∈ Set.Ioo 0 B.h, ∀ v ∈ Set.Ioo 0 B.h, u ≤ v →
    ∀ᶠ n in divF, ∀ x, P u n x → P v n x
  witness : ∃ f : Set.Ioo 0 B.h → (H.T X w).Cut,
    (U = ⨆ u, f u) ∧ ∀ u : Set.Ioo 0 B.h, H.Rows ⟨B.band, u, u.2.1⟩ c (f u) (P u)

end OAI.NumberTheory.BSD.C02.Hub
