module
public import OAI.Geometry.PlaneColoring.Cover.Knot

/-!
# API of the Knots stage

These rules are bundled as `Knots H` to separate verification, including
the finite checks needed to eliminate unwanted ties and tips, from downstream use.
The package is discharged in `OAI.Geometry.PlaneColoring.Cover.KnotConstruction`. The rules are
in groups, in approximate order of proof.
-/

@[expose] public section
noncomputable section

open Set Filter _root_.Topology

namespace OAI.Geometry.PlaneColoring.Cover

variable (H : Cover)

/-! ### Narrow and wide diagonals -/

class SignatureRules : Prop where
  card_le_four (x : ℂ) : (H.M x).card ≤ 4
  narrow_card {x} : H.Crown x → (H.narrow x).card = 2
  wide_card {x} : H.Crown x → (H.wide x).card = 2
  narrow_union {x} : H.Crown x → H.narrow x ∪ H.wide x = H.M x
  blocker_iff_pair {x} (h : H.Crown x) {p} :
    H.Blocker x p ↔ p = H.narrow x ∨ p = H.wide x
  wide_test_iff {x} (h : H.Crown x) {p} :
    H.Blocker x p ∧ H.WideTest x p ↔ p = H.wide x
  legal_iff {x} (h : H.Crown x) {p} :
    H.Legal x p ↔ p ⊆ H.M x ∧ ¬H.wide x ⊆ p
  edge_iff_mixed {x} (h : H.Crown x) {a b} :
    H.Edge x a b ↔
      (a ∈ H.narrow x ∧ b ∈ H.wide x) ∨ (b ∈ H.narrow x ∧ a ∈ H.wide x)

namespace Crown
export SignatureRules (narrow_card wide_card narrow_union blocker_iff_pair
  wide_test_iff legal_iff edge_iff_mixed)
end Crown

/-! ### Tie table -/

class TieRules : Prop where
  cases_table {x y} : H.CTie x y →
    H.QTie x y ∨ H.NTie x y ∨ H.WTie x y ∨ H.Shaft x y ∨ H.Shaft y x
  n_meet {x y} : H.NTie x y → (H.narrow x ∩ H.narrow y).card = 1
  w_meet {x y} : H.WTie x y → (H.wide x ∩ H.wide y).card = 1
  -- excludes overlap of N and W via card
  crystal {x y} : H.Shaft x y → H.outside x = H.narrow y ∧ H.wide x = H.outside y
  unanimous {x y} (h : H.QTie x y) {a b} :
    a ∈ H.M x ∩ H.M y → b ∈ H.M x ∩ H.M y → (H.Near x y a ↔ H.Near x y b)
  near_symm {x y} (h : H.CTie x y) {a} : H.Near x y a ↔ H.Near y x a
  opposite {x y} (h : H.CTie x y) {a b} :
    H.Blocker x {a,b} → a ∈ H.M y → b ∈ H.M y → (H.Near x y a ↔ ¬H.Near x y b)

namespace CTie
export TieRules (cases_table near_symm opposite)
end CTie
namespace NTie
export TieRules (n_meet)
end NTie
namespace WTie
export TieRules (w_meet)
end WTie
namespace Shaft
export TieRules (crystal)
end Shaft
namespace QTie
export TieRules (unanimous)
end QTie

/-! ### Arc trichotomy, neighbors -/

class ArcRules : Prop where
  exists_knot {x} : H.Crown x → ∃ k : H.Knot, k.x = x
  read_narrow_iff {x} (h : H.Crown x) {t} :
    (∃ᶠ s in 𝓝 t, H.Reading x s (H.narrow x)) ↔
    ∃ k : H.Knot, k.x = x ∧ x + ray t ∈ k.trace
  body_not_crown (k : H.Knot) {y} : y ∈ k.body → ¬H.Crown y
  arc_eq_antipode (k : H.Knot) {l : H.Knot} :
    k.x = l.x → k ≠ l → k.arc = l.arc.antipode
  ntie_tip (k : H.Knot) (b : Bool) : H.NTie k.x (k.tip b)
  exists_tip {x y} : H.NTie x y → ∃ (k : H.Knot) (b : Bool), k.x = x ∧ k.tip b = y

namespace Crown
export ArcRules (exists_knot read_narrow_iff)
end Crown
namespace Knot
export ArcRules (body_not_crown arc_eq_antipode ntie_tip)
end Knot
namespace NTie
export ArcRules (exists_tip)
end NTie

/-! ### Chain table -/

namespace Knot

abbrev pos {H : Cover} (k : H.Knot) (b : Bool) : Prop :=
  H.NPos k.x (k.tip b)

/-- Chain table. `s = false` for the usual ordering; reversing the
order swaps a and c. Also gives the table at the backside, if present. -/
structure Table {H : Cover} (k : H.Knot) (s : Bool) (a b c d : Color) : Prop where
  narrow : k.P = {b,d}
  wide : k.R = {a,c}
  near : ∀ y ∈ k.trace, H.Near k.x y b
  far : ∀ y ∈ k.trace, H.Far k.x y d
  pos : k.pos s → H.narrow (k.tip s) = {b,c}
  neg : ¬k.pos s → H.narrow (k.tip s) = {d,a}
  pos' : k.pos (!s) → H.narrow (k.tip (!s)) = {b,a}
  neg' : ¬k.pos (!s) → H.narrow (k.tip (!s)) = {d,c}
  backside : ∀ (l : H.Knot), l.x = k.x → l ≠ k →
    H.narrow (l.tip s) = {d,a} ∧ H.narrow (l.tip (!s)) = {d,c}

end Knot

class ChainRules : Prop where
  pos_iff (k l : H.Knot) {b c} :
    l.x = k.tip b → k.x = l.tip c → (H.NPos k.x l.x ↔ b ≠ c)
  pos_of_double {x y} : H.NTie x y → H.Double x → H.NPos x y
  table (k : H.Knot) (s : Bool) : ∃ a b c d, k.Table s a b c d
  tip_tangent (k : H.Knot) (b : Bool) {y} (hy : y = k.tip b)
    (S : H.Sectors y) (i : ℤ) :
    k.P = {S.color i, S.color (i+1)} →
    ray (S.angle (i+1)) = ray (k.arc.tangent b)

namespace Knot
export ChainRules (pos_iff table tip_tangent)
end Knot
namespace NTie
export ChainRules (pos_of_double)
end NTie

/-! ### Pinwheel and free hit -/

class CrossingRules : Prop where
  arc_rule {x y} : H.Crown x → dist x y = 1 → H.Legal y (H.narrow x) →
    ∃ k : H.Knot, k.x = x ∧ y ∈ k.trace
  pinwheel {x y z} {p : Palette} :
    H.Legal x p → H.Legal y pᶜ → p.card = 3 →
    x ≠ y → dist x y < 2 → dist x z = 1 → dist y z = 1 →
    (∃ k : H.Knot, k.x = x ∧ z ∈ k.trace) ∨
    (∃ k : H.Knot, k.x = y ∧ z ∈ k.trace) ∨
    ∃ k : H.Knot, k.x = z ∧ ((x ∈ k.body ∧ k.P ⊆ p) ∨ (y ∈ k.body ∧ k.P ⊆ pᶜ))
  free_hit {x} : H.Crown x → ∀ f ∈ H.outside x, ∃ y,
    dist x y = 1 ∧ H.M x ∩ H.M y = H.wide x ∧ H.Legal y (insert f (H.wide x)) ∧
    (H.Crown y → H.Shaft y x)
  crossed {x y} : H.Crown x → H.Crown y →
    (H.narrow x ∩ H.wide y).Nonempty → (H.narrow x ∩ H.outside y).Nonempty →
    (H.wide x ∩ H.narrow y).Nonempty → (H.wide x ∩ H.outside y).Nonempty →
    (H.outside x ∩ H.narrow y).Nonempty → (H.outside x ∩ H.wide y).Nonempty →
    2 ≤ dist x y

namespace Crown
export CrossingRules (arc_rule free_hit crossed)
end Crown
namespace Legal
export CrossingRules (pinwheel)
end Legal

/-! ### Crystal and Wide levers -/

class CrystalRules : Prop where
  not_double {x y} : H.Shaft x y → ¬H.Double x
  away {x y} (h : H.Shaft x y) {k : H.Knot} : k.x = x → x + (x - y) ∈ k.trace
  far_one {x y} (h : H.Shaft x y) {u} : H.NTie x u → 1 < dist u y
  far_two {x y} (h : H.Shaft x y) {u v} : H.NTie x u → H.NTie y v → 1 < dist u v

class WideRules : Prop where
  not_double {x y} : H.WTie x y → ¬H.Double x
  both {x y} : H.WTie x y →
    (∀ u, H.NTie x u → dist u y < 1) ∨ (∀ u, H.NTie x u → 1 < dist u y)

namespace Shaft
export CrystalRules (not_double away far_one far_two)
end Shaft

namespace WTie
export WideRules (not_double both)
end WTie

/-! ### All rules -/

class Knots : Prop where
  signatureRules : SignatureRules H
  tieRules : TieRules H
  arcRules : ArcRules H
  chainRules : ChainRules H
  crossingRules : CrossingRules H
  crystalRules : CrystalRules H
  wideRules : WideRules H

attribute [instance] Knots.signatureRules Knots.tieRules Knots.arcRules
  Knots.chainRules Knots.crossingRules Knots.crystalRules Knots.wideRules

end OAI.Geometry.PlaneColoring.Cover
