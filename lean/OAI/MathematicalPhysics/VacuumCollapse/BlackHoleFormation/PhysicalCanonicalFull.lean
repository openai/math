module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Attachment.PhysicalCanonical

/-!
# A bridge based over a future portion of spacetime

Here `U` is the physical spacetime. We may use `Attachment.Signal g R` for
an **open future subset** `R` rather than all of `U`. The Scri chart D's
image covers a past subset of R; we give the causal relations between
this chart and the remaining spacetime.

This module also describes trimming (the collar is restricted to a
causally convex region, perhaps re-targeted), and comparison with
arbitrary competitors on the full spacetime.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false

@[expose] public section

open SmoothBranching

open Set Filter Topology SmoothBranching.Cau.Plus SmoothBranching.Lor

variable {M N M' : Mfd 4}

/-- R is a future portion with complement bounded above by a compact set. -/
structure Tail (g : Lor M) (U R : Set M) : Prop where
  subset : R ⊆ U
  future : ∀ ⦃x y⦄, g.Causal U x y → x ∈ R → y ∈ R
  bounded : ∃ K, IsCompact K ∧ K ⊆ U ∧ U \ R ⊆ g.past U K

namespace Attachment

variable (a : Attachment M N)

/-- Full-spacetime signal from x (physical) to y (in D).
Between points of D just use `a.h.Causal a.D`. -/
def toCollarPoint (g : Lor M) (U : Set M) (x : M) (y : N) : Prop :=
  ∃ z ∈ a.P, g.Causal U x (a.map z) ∧ a.h.Causal a.D z y

/-- On the full spacetime. -/
def visibleFrom (g : Lor M) (U : Set M) : Set M :=
  g.past U a.visible

/-- Closedness on all product chart domains. -/
structure ClosedRelation (g : Lor M) (U : Set M) : Prop where
  phys : IsClosed {p : U × U | g.Causal U p.1 p.2}
  collar : a.Closed
  to_collar : IsClosed {p : U × a.D | a.toCollarPoint g U p.1 p.2}
  to_phys : IsClosed {p : a.D × U | p.1.1 ∈ a.P ∧ g.Causal U (a.map p.1) p.2}

/-- Mixed diamonds are covered by compacta in the two chart domains.
We need only consider diamonds from physical starts to ends on or
near Scri. Together with closedness and GH on both patches this gives
diamond compactness for compact endpoints. -/
def MixedDiamonds (g : Lor M) (U : Set M) : Prop :=
  ∀ A ⊆ U, IsCompact A → ∀ B ⊆ a.scri ∪ a.seen, IsCompact B →
  ∃ K L, IsCompact K ∧ K ⊆ U ∧ IsCompact L ∧ L ⊆ a.D ∧
    ∀ x ∈ A, ∀ y ∈ B,
      (∀ z, g.Causal U x z → a.toCollarPoint g U z y → z ∈ K ∨ z ∈ a.map '' (a.P ∩ L)) ∧
      (∀ z ∈ a.scri, a.toCollarPoint g U x z → a.h.Causal a.D z y → z ∈ L)

/-- As `Shield`, but the compact set is allowed outside R. -/
def ExternalShield (g : Lor M) (U R : Set M) : Prop :=
  ∃ K ⊆ U, IsCompact K ∧ R \ (a.map '' a.P) ⊆ g.future U K ∧
    ∀ γ, a.h.Ray a.P γ → (∀ t, 0 ≤ t → a.map (γ t) ∉ g.future U K) →
      ∃ y ∈ a.scri, Tendsto γ atTop (𝓝 y)

/-- Additional claims on the full spacetime. For causality (absence
of nontrivial closed causal curves) and the unmixed diamond cases,
see also GH on U and GH on D (in `Attachment.Signal`). -/
structure Total (g : Lor M) (U : Set M) : Prop where
  closed : a.ClosedRelation g U
  mixed : a.MixedDiamonds g U
  represents : ∀ K ⊆ U, IsCompact K → ∃ y ∈ a.scri, ∀ x ∈ K, ¬a.toCollarPoint g U x y
  comparison {X : Mfd 4} (b : Bridge M X) : b.End g U →
    ∃ S f j r, a.toBridge.Match b S f j r ∧ (b.Transport → a.Affine S r)

class TotalAPI : Prop where
  total {M N : Mfd 4} {g : Lor M} {U R : Set M} {a : Attachment M N} {A W : Set N} :
    g.Regular 2 U → g.GH U → Tail g U R → a.Signal g R → a.Separated U →
    a.Sound → a.ExternalShield g U R → a.Extra R A W → a.Total g U

end Attachment

/-- A trim keeps a neighborhood of Scri. -/
structure Trim (b : Collar N) (P : Set N) : Prop where
  subset : P ⊆ b.P
  isOpen : IsOpen P
  near : ∀ y ∈ b.D \ b.P, P ∈ 𝓝[b.P] y

def Bridge.trim (a : Bridge M N) (P : Set N) (f : N → M') : Bridge M' N :=
  { a with P := P, D := P ∪ a.scri, map := f }

def Attachment.trim (a : Attachment M N) (P : Set N) (f : N → M') : Attachment M' N :=
  ⟨a.toBridge.trim P f, a.toBondi⟩

structure Attachment.GoodTrim (a : Attachment M N) (P : Set N) : Prop
    extends Trim a.toCollar P where
  convex : ∀ ⦃x y z⦄, a.g.Causal a.P x y → a.g.Causal a.P y z → x ∈ P → z ∈ P → y ∈ P

/-- Neighborhood of relevant cut points where trimming keeps
the entire retained interior and physical escape holds. -/
structure Attachment.Protected (a : Attachment M N) (P : Set N) (f : N → M')
    (R : Set M') (A W O : Set N) : Prop where
  isOpen : IsOpen O
  near : (A \ W) ∩ closure a.seen ⊆ O
  keeps : a.P ∩ O ⊆ P
  escape : ∀ y ∈ (W \ a.P) ∩ O, ∀ x ∈ R, ∃ U ∈ 𝓝 x, ∀ᶠ z in 𝓝[P] y, f z ∉ U

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
