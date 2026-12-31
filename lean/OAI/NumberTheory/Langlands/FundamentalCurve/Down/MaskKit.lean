module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Fill
public import OAI.NumberTheory.Langlands.ED.Code.Matching

/-!
# Mask kit interface

Splitting patches from bases, lacing, locks, transverse inverse bounds,
and a universal formula expressing the second normalized leg.

For a row with denominators, we may write `i₁ = i₀ ≫ₐ expr` on any
width, for a deterministic quadratic polynomial of two theta ratios
(`MaskKit.formula`). This formula uses common coefficients, so it suffices
to intertwine those ratios and scalars in order to intertwine
the normalized second leg (`i₀⁻¹ ≫ₐ i₁` or `i₁ ≫ₐ i₀⁻¹`).
This pertains only to the two legs of the square pencil – for a
reconstruction criterion with theta ratios on one width, see
`RatioLaws.axis_reconstruction`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open ED ED.Torsion ED.Code
open scoped Ac

variable [Division] [TorsionData] [Phases]
  {d : Type} [Fintype d] {G : Ac.{0}} {T : Target G} {A : Diagram d G}

structure MaskFacts (T : Target G) (A : Diagram d G) [Abel G] : Prop where
  /-- Existence of patch. -/
  patch {I : Type} [Fintype I] (p : Module.Basis I P (d → P))
      (hd : ∀ i, Denominators A (p i)) :
    Nonempty (Patch A)
  /-- Localization patch laced for the base model. -/
  laced {J : Type} {S : Atelier G J}
      {I : Type} [Fintype I] (p : Module.Basis I P (d → P))
      (hd : ∀ i, Denominators A (p i))
      {C : Set J} {x : S.M (A 0)}
      (hs : ∀ c, S.Sound x x (T.scalar c (A 0)))
      (hr : ∀ i t, ∃ j ∈ C, S.Good j x x (ratio A (p i) t 0)) :
    ∃ r : Patch A, Laced x C r
  /-- Locks from integrality of axis ratios. -/
  locks [Measured G] {J : Type} {S : Atelier G J} (F : Cloth S A)
      {I : Type} [Fintype I] (p : Module.Basis I P (d → P))
      (hd : ∀ i, Denominators A (p i)) {a c : J}
      (hr : ∀ i t, S.Good a (F.m 0) (F.m 0) (ratio A (p i) t 0)
          ∨ S.Good c (F.m 0) (F.m 0) (ratio A (p i) t 0)) :
    F.Locks a c
  /-- Transverse integrality and degree constancy. -/
  transverse {J : Type} {S : Atelier G J} (F : Cloth S A)
      {p} (hd : Denominators A p) {j : J}
      (hr : ∀ t, S.Good j (F.m 0) (F.m 0) (ratio A p t 0)) (W) :
    ∃ h : (i₀ A W p).IsIso, S.Good j (F.m _) (F.m W) h.iso.inv ∧
      F.val j (W + twice p) ⊤ = F.val j W ⊤ ∧
      ∀ {K}, Invariant A K → F.val j (W + twice p) (K _) = F.val j W (K W)

/-- Polynomial in ratios. -/
def legPoly (T : Target G) (A : Diagram d G) (p : d → P)
    (z : P) (a b : K0) (W) : Mor (A W) (A W) :=
  T.scalar a _ + (T.scalar b _ ≫ₐ ratio A p z W ≫ₐ ratio A p (-z) W)

class MaskKit : Prop where
  iso {G : Ac.{0}} {T : Target G} {d : Type} [Fintype d] {A : Diagram d G}
      (h : IsPencil T Set.univ A) {p} (hd : Denominators A p) (W) :
    (i₀ A W p).IsIso
  formula :
    ∃ (z : P) (a b : K0),
      ∀ {G : Ac.{0}} {T : Target G} {d : Type} [Fintype d] {A : Diagram d G},
        IsPencil T Set.univ A → ∀ {p}, Denominators A p → ∀ W,
          i₀ A W p ≫ₐ legPoly T A p z a b _ = i₁ A W p ∧
          legPoly T A p z a b W ≫ₐ i₀ A W p = i₁ A W p
  facts {G : Ac.{0}} [Abel G] {T : Target G} {d : Type} [Fintype d]
      {A : Diagram d G} (h : IsPencil T Set.univ A) :
    MaskFacts T A

end OAI.NumberTheory.Langlands.FundamentalCurve.Down
