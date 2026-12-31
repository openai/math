module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Boarding.Port
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Priced
public import OAI.NumberTheory.Langlands.RealizationPalette
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.ClusterCross.Cluster

/-!
# Primal cluster laws
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Boarding

open scoped Ac
open Arith

variable {R : Arith}

open Filter
noncomputable section

variable {P : PrimePlaces R} {L : ℝ} {t : Tape P L} {F : GField}

/-- Slot quotients for subsets of colors. `deliver` maps the full slot onto them. -/
structure Cargo (t : Tape P L) (F : GField) where
  port (B : Box L) (s : Set F.G) : Port t.T
  deliver (B s w) : Mor (t.S B w).obj ((port B s).X w).obj

namespace Cargo

open MeasureTheory.Langlands

variable (c : Cargo t F) (l : t.Label F.G)

/-- Primal slot quotient and operations. The kernel on the generic fiber is precisely
the complementary cell. -/
structure Good : Prop where
  epic (B s w) : (c.deliver B s w).Epic
  ker (B s w) : ((t.S B w).map ((c.port B s).X w) (c.deliver B s w)).ker = l.cell B w sᶜ
  ev (B s w) : t.ev B w ≫ₐ c.deliver B s w = (c.port B s).ev w
  rad (p B s) {u w} : u ≤ w →
    t.radS p B u w ≫ₐ c.deliver B s w = c.deliver B s u ≫ₐ (c.port B s).rad p u w
  rank (B s w) : ((c.port B s).X w).rank = (t.S B w).rank * (haarProb F.G).real s
  price (B s w) : ((c.port B s).X w).deg ≤ B.quote F s t.mult w
  cell_price (B s w) : ((t.S B w).d (l.cell B w s)).toReal ≤ B.quote F s t.mult w

variable (A : Palette R F) (v : FinPlace F)

abbrev localCell (a b B w s) := A.sp v a b (t.S B w) (l.cell B w s)

def whole (s : Set F.G) := ∀ g ∈ s, ∀ σ ∈ v.inertia ℚ, g * σ ∈ s

/-- Primal cluster splitting and crossings at a sector. -/
structure Clustered : Prop where
  slot_clear (B) {q} : q ≠ v.p → (slot t B).Clear (A.place v) q
  clear (B s) {q} : q ≠ v.p → (c.port B s).Clear (A.place v) q
  ker (a b B w s) :
    ((A.reduce v a b).map (c.deliver B s w)).ker = localCell l A v a b B w sᶜ
  compl {a b} (le : a ≤ b) (B w) {s} (hs : whole v s) :
    IsCompl (localCell l A v a b B w s) (localCell l A v a b B w sᶜ)
  union {a b} (le : a ≤ b) (B w) {s r} (hs : whole v s) :
    localCell l A v a b B w (s ∪ r) = localCell l A v a b B w s ⊔ localCell l A v a b B w r
  inter {a b} (le : a ≤ b) (B w) {s r} (hs : whole v s) :
    localCell l A v a b B w (s ∩ r) = localCell l A v a b B w s ⊓ localCell l A v a b B w r
  crosses {j B C s s' a b} : a ≤ b → Price.ClusterCross v j B C s s' (b-a) →
    ∃ f, (c.port C s').Crosses (c.port B s) (A.place v) a b f


theorem Good.crosses {c : Cargo t F} {l} (h : c.Good l) (B s) (ν : R.Place) (a b) :
    (slot t B).Crosses (c.port B s) ν a b
      (fun w => (ν.reduce a b).map (c.deliver B s w)) where
  ev _ := by simp only [slot, ← AF.map_seq, h.ev]
  rad p _ _ hu := by simp only [slot, ← AF.map_seq, h.rad p B s hu]

end Cargo

end

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Boarding
