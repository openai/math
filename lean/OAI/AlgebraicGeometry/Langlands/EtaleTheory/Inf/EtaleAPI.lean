module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.RZAPI
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Derived
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period.Prism
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Cohomology

/-! # Infinitesimal cohomology API for periods -/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf

open NumberTheory.Langlands

open CategoryTheory AG Space
open Period (Inte Prism)

variable (p : ℕ) [Fact p.Prime]

abbrev generic : Inte p →+* QpBar p := (unitBall _).subtype
abbrev base := (generic p).comp (Period.coeff p)
abbrev overK (X : Over (spec (QpBar p))) := X.hom ≫ sp (base p)
abbrev pt := Over.mk (𝟙 (spec (QpBar p)))

/-- The de Rham comparison for spaces over the algebraic closure. -/
structure Comparison where
  cmp (d : ℕ) (X : Over (spec (QpBar p))) (i : ℕ) :
    H 0 d (overK p X) i →+ DR.H (DR.head d) X i
  bijective d X i : Smooth X.hom → Function.Bijective (cmp d X i)
  map {X Y : Over (spec (QpBar p))} (d : ℕ)
    (σ : QpBar p →+* QpBar p) (f : Y.left ⟶ X.left)
    (w : f ≫ X.hom = Y.hom ≫ sp σ)
    (_ : σ.comp (base p) = base p) (e : f ≫ overK p X = overK p Y)
    (_ : IsScheme X.left) (_ : IsScheme Y.left) (i x) :
    cmp d Y i (mapH _ _ f e i x) = DR.map _ σ f w i (cmp d X i x)
  lower {a b} (h : a ≤ b) X i x :
    cmp a X i (dropH dvd_rfl h _ i x) = DR.lower (DR.head_le h) X i (cmp b X i x)

  cup d X {i j k} (e : i + j = k) x y :
    cmp d X k (cupH _ _ _ e x y) =
      DR.cup (DR.self _) X e (cmp d X i x) (cmp d X j y)
  constant d (z : ℤ_[p]) :
    cmp d (pt p) 0 (atH 0 d (base p) 0 ((box ..).cls _ (ground_cycle 0 d (base p) z))) =
      DR.lower (DR.head_full d) (pt p) 0 (base p z • DR.unit (pt p))
  one (c : (box 0 1 (base p)).X 0) (hc : (box 0 1 (base p)).d 0 c = 0)
    (x : QpBar p)
    (_ : Env.red 0 0 (base p) (V 0) (entry _ _ _ _ c) = Red.mk 0 (base p) x) :
    cmp 1 (pt p) 0 (atH 0 1 (base p) 0 ((box ..).cls _ hc)) =
      DR.lower (DR.head_full 1) (pt p) 0 (x • DR.unit (pt p))

/-- The crystalline calculation on Riemann–Zariski stalks. -/
def CrystalLocal : Prop :=
  ∀ (_ : Prism p) (n d : ℕ) {C : Coeff (spec (Inte p))}
    (f : C.Hom ((Z ((p : ℤ_[p])^n) d).pull (sp (Period.coeff p)))),
  Rigid C → f.atX.QI → f.Local properSite

/-- An isomorphism after inverting n. -/
structure Inverting (n : ℕ) {A B : Ab} (f : A →+ B) : Prop where
  inj (x : A) : f x = 0 → ∃ k : ℕ, n^k • x = 0
  surj (y : B) : ∃ k : ℕ, n^k • y ∈ f.range

/-- Restriction to generic fiber after inverting p. -/
def GenericIso : Prop :=
  ∀ {X Y : Spc} {u : Y ⟶ spec (Inte p)} {v : X ⟶ spec (QpBar p)} {f : X ⟶ Y}
    (_ : Proper u) (_ : IsPullback f v u (sp (generic p)))
    (w : f ≫ u ≫ sp (Period.coeff p) = v ≫ sp (base p))
    (d i : ℕ), Inverting p (mapH 0 d f w i)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf

