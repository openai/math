module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Isogeny
public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.BiAPI
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Lie

/-!
# Duality for abelian varieties

All characteristics. See `IsDual` for the definition, `Bi` for
`DualPair` over more general bases.

`DualTheory` contains the main field results. We include isogeny
of multiplication (over any locally noetherian base).

For additional relative results see PairSpec.
-/

@[expose] public section

open CategoryTheory _root_.AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

open OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods

/-- Biadditivity of the polarization difference, in adjoint form. -/
def PolarEquation {S : Scheme.{0}} {A D : AGp S} (P : Bi A D) (L : A.alg.X.Pic)
    (f : A ⟶ D) : Prop :=
  ∀ {X : Scheme} {s : X ⟶ S} (x y : Sec A s),
    P.eval x (Sec.map f y) =
      (x+y).hom.picMap L - x.hom.picMap L - y.hom.picMap L

/-- A finite product presentation. -/
def IsProductFamily {S : Scheme.{0}} {ι : Type} [Fintype ι]
    {A : AGp S} {B : ι → AGp S} (f : ∀ i, A ⟶ B i) : Prop :=
  ∃ g : ∀ i, B i ⟶ A,
    (∀ i, g i ≫ f i = 𝟙 _) ∧
    (∀ i j, i ≠ j → g i ≫ f j = 0) ∧
    (∑ i, f i ≫ g i) = 𝟙 A

class DualTheory : Prop where
  exists_dual {k : Type} [Field k] {A : AGp (Sp k)}
    (h : A.AbVar) :
    ∃ (D : AGp (Sp k)) (P : Bi A D), IsDual A D P

  pair {k : Type} [Field k] {A D : AGp (Sp k)} {P : Bi A D}
    (h : IsDual A D P) : DualPair A D P

  swap {k : Type} [Field k] {A D : AGp (Sp k)} {P : Bi A D}
    (h : IsDual A D P) : IsDual D A P.swap

  dim {k : Type} [Field k] {A D : AGp (Sp k)} {P : Bi A D}
    (h : IsDual A D P) : D.dim = A.dim

  isogenous {k : Type} [Field k] {A D : AGp (Sp k)} {P : Bi A D}
    (h : IsDual A D P) : ∃ f : A ⟶ D, Isogeny f

  polar {k : Type} [Field k] {A D : AGp (Sp k)} {P : Bi A D}
    (h : IsDual A D P) (L : A.alg.X.Pic) : ∃ f : A ⟶ D, PolarEquation P L f

  diagonal {k : Type} [Field k] {A D : AGp (Sp k)} {P : Bi A D}
    (h : IsDual A D P) (L : A.alg.X.Pic) {f : A ⟶ D} (hf : PolarEquation P L f) :
    (AGp.pair (𝟙 _) f).alg.hom.picMap P = L + (-𝟙 A).alg.hom.picMap L

  row_injective {k : Type} [Field k] {A D : AGp (Sp k)} {P : Bi A D}
    (h : IsDual A D P) : Function.Injective P.row

  base_row_injective {k : Type} [Field k] {A D : AGp (Sp k)} {P : Bi A D}
    (h : IsDual A D P) {S : Scheme} {u : S ⟶ Sp k} {A' D' : AGp S}
    (a : Cart u A' A) (d : Cart u D' D) :
    Function.Injective (P.base a d).row

  torsion {k : Type} [Field k] {A D : AGp (Sp k)} {P : Bi A D}
    (h : IsDual A D P) {n : ℕ} (hn : n ≠ 0) (L : A.alg.X.Pic) (hL : n • L = 0) :
    ∃ y, n • y = 0 ∧ P.row y = L

  universal {k : Type} [Field k] {A D : AGp (Sp k)} {P : Bi A D}
    (h : IsDual A D P) {B : AGp (Sp k)} (hB : B.AbVar) (Q : Bi A B) (hQ : IsBi A B Q) :
    ∃! g : B ⟶ D, P.pull (𝟙 _) g = Q

  product {k : Type} [Field k] {A D : AGp (Sp k)}
    (hA : A.AbVar) (hD : D.AbVar)
    {ι : Type} [Fintype ι] {B C : ι → AGp (Sp k)}
    (Q : ∀ i, Bi (B i) (C i)) (h : ∀ i, IsDual (B i) (C i) (Q i))
    (f : ∀ i, A ⟶ B i) (g : ∀ i, D ⟶ C i)
    (hf : IsProductFamily f) (hg : IsProductFamily g) :
    IsDual A D (∑ i, (Q i).pull (f i) (g i))

  descent {k : Type} [Field k] {A D : AGp (Sp k)}
    (hA : A.AbVar) (hD : D.AbVar) {P : Bi A D} (hP : IsBi A D P)
    {K : Type} [Field K] {u : Sp K ⟶ Sp k} {A' D' : AGp (Sp K)}
    (a : Cart u A' A) (d : Cart u D' D) (h : IsDual A' D' (P.base a d)) :
    IsDual A D P

  split {k : Type} [Field k] {A : AGp (Sp k)}
    {B : AGp (Sp k)} (hA : A.AbVar) (hB : B.AbVar)
    (i : A ⟶ B) (hi : IsClosedImmersion i.alg.hom) :
    ∃ (n : ℕ) (r : B ⟶ A), n ≠ 0 ∧ i ≫ r = n • 𝟙 A

  cube {k : Type} [Field k] {A : AGp (Sp k)}
    (hA : A.AbVar) (L : A.alg.X.Pic)
    {X : Scheme} {s : X ⟶ Sp k} (x y : Sec A s) :
    (x+y).hom.picMap L + (x-y).hom.picMap L =
    x.hom.picMap L + x.hom.picMap L + y.hom.picMap L + (-y).hom.picMap L

  mul {S : Scheme.{0}} [IsLocallyNoetherian S] {A : AGp S}
    (hA : A.AbVar) (n : ℕ) (hn : n ≠ 0) :
    Isogeny (n • 𝟙 A)

variable [DualTheory]

namespace IsDual

export DualTheory
  (pair swap dim isogenous polar diagonal row_injective base_row_injective torsion universal)

variable {k : Type} [Field k] {A D : AGp (Sp k)} {P : Bi A D}

lemma bi (h : IsDual A D P) : IsBi A D P := h.pair.bi

lemma base (h : IsDual A D P) {K : Type} [Field K] {u : Sp K ⟶ Sp k} {A' D' : AGp (Sp K)}
    (a : Cart u A' A) (d : Cart u D' D) :
    IsDual A' D' (P.base a d) :=
  h.pair.fiber a d

lemma adjoint (h : IsDual A D P)
    {B C : AGp (Sp k)} {Q : Bi B C} (h' : IsDual B C Q) (f : A ⟶ B) :
    ∃! g : C ⟶ D, P.pull (𝟙 _) g = Q.pull f (𝟙 _) :=
  h.universal h'.right _ (h'.bi.pull _ _)

end IsDual

lemma DualPair.swap {S : Scheme.{0}} {A D : AGp S} {P : Bi A D} (h : DualPair A D P) :
    DualPair D A P.swap where
  left := h.right
  right := h.left
  bi := h.bi.swap
  fiber d a := by
    rw [← Bi.swap_base]
    exact (h.fiber a d).swap

end OAI.NumberTheory.Transcendence.AGp
