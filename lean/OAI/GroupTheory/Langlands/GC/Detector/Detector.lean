module

public import OAI.GroupTheory.Langlands.Global
public import OAI.GroupTheory.Langlands.GC.Stable
public import OAI.GroupTheory.Langlands.GC.Size

/-!
# Compact detection by cyclotomic extensions

Supplement to GlobalPT over ℚ, interface.
-/

@[expose] public section

noncomputable section

namespace OAI.GroupTheory.Langlands.GC.Detector

open NumberTheory.Langlands

variable {S : Finset (Place ℚ)} (p : ℕ)

/-- Residual coefficients. -/
structure Residual (A : GMod (GS S)) : Prop where
  finite : Finite A
  discrete : DiscreteTopology A
  kills : Kills p A

theorem Residual.finiteP {p} {A : GMod (GS S)} (h : Residual p A) :
    A.FiniteP p :=
  ⟨h.1,h.2,1,by rw [pow_one]; exact h.3⟩

/-- Testable coefficients for a selected cyclotomic μ: nonzero classes in
compact H² are detected by boundaries landing entirely in the "local" subgroup of
compact H³ μ. The extension is not required to be split by any given N. -/
def Testable (μ A : GMod (GS S)) : Prop :=
  ∀ x : (GS.locs S).Hc A 2, x ≠ 0 →
    ∃ (B : GMod (GS S)) (f : GMod.Hom μ B) (g : GMod.Hom B A)
        (e : Cx.Exact (f.mapCompact (GS.locs S)) (g.mapCompact (GS.locs S))),
      Residual p B ∧ SES f.f g.f ∧
      (e.δ 2).range ≤ ((GS.locs S).bd μ 2).range ∧
      e.δ 2 x ≠ 0

/-- Coefficients of controlled level. -/
structure Level (N : OpenNormalSubgroup (AbsGal ℚ)) (A : GMod (GS S)) : Prop
    extends Residual p A where
  split : SplitModP p N A


/-- Testability suffices, for extension- and retract-closed properties.
Conclusions at level N; must test at possibly finer level N'. -/
def Devissage (N N' : OpenNormalSubgroup (AbsGal ℚ)) (μ : GMod (GS S)) : Prop :=
  ∀ (P : GMod (GS S) → Prop),
    (∀ {A}, Level p N' A → Testable p μ A → P A) →
    (∀ {A B C} (f : GMod.Hom A B) (g : GMod.Hom B C), SES f.f g.f →
      Level p N' A → Level p N' B → Level p N' C → P A → P C → P B) →
    (∀ {A B} (i : GMod.Hom A B) (r : GMod.Hom B A), (∀ x, r.f (i.f x) = x) →
      Level p N' A → Level p N' B → P B → P A) →
    ∀ {A}, Level p N A → P A

/-- p-th roots of unity. -/
abbrev mu {p} (d : GS.Descends S (roots ℚ p)) : GMod (GS S) :=
  d.down.tor p

variable (S)

structure Facts (N N' : OpenNormalSubgroup (AbsGal ℚ)) : Prop where
  d : GS.Descends S (roots ℚ p)
  mu_level : Level p N' (mu d)
  mu_card : Nat.card (mu d) = p
  bd_card : Nat.card ((GS.locs S).bd (mu d) 2).range = p
  dyadic : p = 2 → Nat.card ((GS.locs S).Hc (mu d) 1) = 2 ^ (S.card - 1)
  devissage : Devissage p N N' (mu d)


class Theory : Prop where
  exists_eventually (p : ℕ) [Fact p.Prime] (N : OpenNormalSubgroup (AbsGal ℚ)) :
    ∃ N' ≤ N, ∀ᶠ S in Filter.atTop, Facts S p N N'

end OAI.GroupTheory.Langlands.GC.Detector

