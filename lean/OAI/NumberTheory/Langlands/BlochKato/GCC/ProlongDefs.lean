module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Label
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Actuation
public import OAI.NumberTheory.Langlands.CompactBasic
public import OAI.NumberTheory.Langlands.Prolong
public import OAI.NumberTheory.Langlands.WD.WDEulerDefs
public import OAI.NumberTheory.Langlands.LocalWeil.LocalMap

/-!
# Comparison at prolonged primes
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Prolongation

open WeilDegree _root_.NumberField

variable {W : Type} [Group W] [TopologicalSpace W] [GalCompact W]
    {G : Type} [Group G] [TopologicalSpace G]
    {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [PeriodRings] [LocalWDData]
    {p : ℕ} [Fact p.Prime] (ι : QpBar p ≃+* ℂ) (A : Label p W)
    (r : W →ₜ* G) (c : Cover K W)
    {v : FinPlace ℚ} (l : ClosureHom ℚ v.Comp)
    {F : Type} [Field F] [NumberField F]

/-- Square of localizations/substitutions into a field `F` (extending `l`). -/
structure Extension (e : ClosureHom ℚ F) where
  u : FinPlace F
  loc : ClosureHom F u.Comp
  loc_base : loc.base = algebraMap F u.Comp
  g : ClosureHom v.Comp u.Comp
  continuous : Continuous g.base
  square : g.comp l = loc.comp e

abbrev Source (u : FinPlace F) := LocalWeil u.Comp × SU2

def Extension.map {l : ClosureHom ℚ v.Comp} {e : ClosureHom ℚ F}
    (s : Extension l e) : Source s.u →ₜ* Source v :=
  (LocalWeil.map s.g s.continuous).prodMap (.id _)

/-- Kernel condition for representation on the level subgroup. -/
def Factors {e : ClosureHom ℚ F} (Y : FRep ℂ (KF W e)) : Prop :=
  ∀ z : KF W e, r z = 1 → Y.ρ z = 1

/-- A rational prime is good for the level `r` iff all normalized
arithmetic parameters on it have trivial inertia and monodromy.
Tested on simple geometric lifts. -/
def Good (u : FinPlace ℚ) : Prop :=
  ∀ X : FRep (QpBar p) (AbsGal ℚ),
    X.Geometric → X.Simple → Factors r (A.row (.id ℚ) X) →
    (localWd ι X u).Unramified

/-- Connected conjugacy in `G`. -/
def ConnectedConj (x y : G) : Prop :=
  ∃ t ∈ connectedComponent (1 : G), t * x * t⁻¹ = y

/-- The projection to the absolute Galois group. -/
def projection (y : Source v) : AbsGal ℚ :=
  l.galMap (LocalWeil.toGalois _ y.1)

/-- Condition testing `L` in a particular representation (even
over extension fields `F`): equals the action `Y` in suitable bases. -/
def Plays {e : ClosureHom ℚ F} {u : FinPlace F}
    (L : Source u →ₜ* G) (X : FRep ℂ (KF W e))
    (Y : FRep ℂ (Source u)) : Prop :=
  ∃ E : X ≃ₗ[ℂ] Y, ∀ (y) (z : KF W e), r z = L y →
    ∀ x, E (X.ρ z x) = Y.ρ y (E x)

/-- `L` is a simultaneous compact pair realizing the normalized
arithmetic Weil–Deligne data at `l` in the level `r`.
The component is prescribed. We also require compatibility in
every open subgroup of the level, i.e. over fields in its component
field, at the **same** localization. For the whole `W`, all fields. -/
structure Compatible (L : Source v →ₜ* G) : Prop where
  component (y : Source v) (w : W) :
    GalCompact.gal W w = projection l y →
    L y / r w ∈ connectedComponent (1 : G)
  /-- Hence `L ∘ s.map` lands in `r(KF W e)`; require it realizes
  the local pair on every simple geometric lift factoring there. -/
  realization {E : Type} [Field E] [NumberField E]
    {e : ClosureHom ℚ E} (s : Extension l e)
    (X : FRep (QpBar p) (AbsGal E)) :
    (∀ w, r w = 1 → w ∈ KF W e) →
    X.Geometric → X.Simple → Factors r (A.row e X) →
    Plays r (L.comp s.map) (A.row e X) (localType ι X s.u).rep

/-- The specified connected class of arithmetic Frobenius on this
level for this prolongation (at a good prime). -/
def Specified (x : G) : Prop :=
  ∃ L, Compatible ι A r l L ∧
    ConnectedConj x (L (frob _, 1))

/-- `F` is a model for the component field. -/
def ComponentField (e : ClosureHom ℚ F) : Prop :=
  ∀ w : W, w ∈ KF W e ↔ r w ∈ connectedComponent (1 : G)

/-- Assertions on a Lie level and rational prime. -/
structure AtPrime (v : FinPlace ℚ) : Prop where
  pair (l : ClosureHom ℚ v.Comp) :
    ∃ L, Compatible ι A r l L
  good (l : ClosureHom ℚ v.Comp) (L) :
    Compatible ι A r l L →
    (Good ι A r v ↔ ∀ y : Source v, deg y.1 = 0 → L y = 1)
  specified (l : ClosureHom ℚ v.Comp) (L) :
    Compatible ι A r l L →
    Good ι A r v →
    ∀ y : Source v, deg y.1 = 1 → ∀ x,
      (Specified ι A r l x ↔ ConnectedConj x (L y))
  curve (P : Prolong K (.id ℚ) v) :
    Good ι A r v →
    ∀ z ∈ P.D, z.1.toAdd = Real.log v.q →
      Specified ι A r P.loc (r (c.π z.2))
  same_place {E : Type} [Field E] [NumberField E]
    (e : ClosureHom ℚ E) {l l' : ClosureHom ℚ v.Comp}
    (s : Extension l e) (t : Extension l' e) :
    ComponentField r e →
    Good ι A r v →
    s.u = t.u →
    ∀ x, (Specified ι A r l x ↔ Specified ι A r l' x)

end OAI.NumberTheory.Langlands.BlochKato.GCC.Prolongation

namespace OAI.NumberTheory.Langlands.BlochKato.GCC

open Prolongation

variable {W : Type} [Group W] [TopologicalSpace W] [GalCompact W]
    {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [PeriodRings] [LocalWDData]
    {p : ℕ} [Fact p.Prime] (ι : QpBar p ≃+* ℂ) (A : Label p W)
    (c : Cover K W)

/-- The prolongation conclusions. -/
structure Prolonged : Prop where
  globalPair (v : FinPlace ℚ) (l : ClosureHom ℚ v.Comp) :
    ∃ L, Compatible ι A (.id W) l L
  level {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
    (r : W →ₜ* G) :
    Function.Surjective r →
    (∀ᶠ v in Filter.cofinite, Good ι A r v) ∧
      ∀ v, AtPrime ι A r c v

end OAI.NumberTheory.Langlands.BlochKato.GCC
