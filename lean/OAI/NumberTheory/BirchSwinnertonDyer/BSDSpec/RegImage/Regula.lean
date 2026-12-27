module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Samples.Fees
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Extraction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Source
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Geometry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Passage.Passage

/-!
# The regulator image theorem
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage

set_option autoImplicit false

open scoped TensorProduct Abelian


open Abelian Samples Ports Reader Slat

/-- A linear relation: every source class gives a mark,
unique up to plus loops. Its values are all backed, and
include *all* admitted marks. -/
structure ImageTheorem (a : Atlas) (W : Profile)
    {H : Type} [AddCommGroup H] [Module ℚ H]
    (reg : H → Mark W → Prop) : Prop where
  add {x y s t} : reg x s → reg y t → reg (x + y) (s + t)
  smul (q : ℚ) {x s} : reg x s → reg (q • x) (q • s)
  exists_mark (x) : ∃ s, reg x s
  loop (s) : reg 0 s ↔ ∃ w, W.Plus w ∧ s = Samples.loop W w
  backed {x s} : reg x s → Backed a s
  admitted {s} : Admitted a s → ∃ x, reg x s

variable {R : Type} [CommRing R] [Algebra ℚ R]
  {a : Atlas} {S : Models} {E : Points ℚ} {V : Profile}
  (π : Puncture E R)
  (P : Projectives S a.j.toRingHom)

abbrev BarGroup (R : Type) [CommRing R] [Algebra ℚ R] (r : ℕ) :=
  SquareGL (SymPair R) r

def barDiagonal (R : Type) [CommRing R] [Algebra ℚ R] (r : ℕ) :
    BarGroup R r →* SquareGL R r :=
  SquareGL.map (symPairDiag R).toRingHom r

def multiplier (n : ℕ) : ℚ := (-1)^n / (2 * n.factorial)

abbrev SourceCochain (π : Puncture E R) (S : Models) (a : Atlas) (V : Profile) :=
  (V.ι → ℚ) → ((S.rat a.j.toRingHom).objQ (.ofPoints E) π.good).A

/-- Compute a regulator column set from the cohomology of
an explicit cone of spaces. -/
def Extracted (W : Profile) (ι : V.ι ≃ W.ι)
    (e : SourceCochain π S a V) (n k r : ℕ)
    (B : Bank (BarGroup R r)) (z : B.Cell → ℤ)
    (col : Mark W → Prop) : Prop :=
  ∃ (C : Cone P k r B (barDiagonal R r)) (U : Packet)
    (L : Reads S a.j.toRingHom (C.diagram (2*n) z) (2*r) r U)
    (slot : _) (pr : _),
    Extraction W U slot pr (multiplier n) col ∧
    Passage.Pass (2*(n+1)-1) L.toBasis pr ∧
    (∀ v, C.Source L π (e (v ∘ ι)) (slot v)) ∧
    ∀ u q, C.Restricts L u q ↔ pr u = q

abbrev SourceClass {n : ℕ} (M : RationalK (SymPair R) (2*n)) :=
  ↥(M.motivic (n+1))

/-- Calibration for **every** integral bar presentation.
And such presentations do cover the source after clearing
denominators. -/
structure ColumnLaw (W : Profile) (ι : V.ι ≃ W.ι)
    (e : SourceCochain π S a V)
    (n : ℕ) (M : RationalK (SymPair R) (2*n))
    (reg : SourceClass M → Mark W → Prop) : Prop where
  cover (x : SourceClass M) :
    ∃ (r : ℕ), n+1 ≤ r ∧
      ∃ (β : Primitive (BarGroup R r) (2*n)) (B : Bank (BarGroup R r)) (z : B.Cell → ℤ),
        B.Presents z β.val ∧ ∃ q : ℚ, q ≠ 0 ∧ M.cls r β = q • x.val
  extract (k r : ℕ) (hr : k + (n+1) = r) (β : Primitive (BarGroup R r) (2*n))
      (B : Bank (BarGroup R r)) (z : B.Cell → ℤ) (hz : B.Presents z β.val)
      (x : SourceClass M) (hx : M.cls r β = x.val) :
    Extracted π P W ι e n k r B z (reg x)

/-- All positive shifts, in the **same** coordinates as
the special value and Selmer formulas. -/
def Regula (a : Atlas) (E : Points ℚ) (V : Profile) (W : ℕ → Profile) : Prop :=
  ∃ (b : Betti V a.j E)
    (R : Type) (_ : CommRing R) (_ : Algebra ℚ R) (π : Puncture E R)
    (S : Models) (P : Projectives S a.j.toRingHom)
    (M : ∀ n : ℕ, 1 ≤ n → RationalK (SymPair R) (2*n))
    (ι : ∀ n : ℕ, V.ι ≃ (W n).ι),
    (∀ n, Reindexes V (W n) n (ι n)) ∧
    (∃ J, Polarization.Normalized V J) ∧
    ∀ J, Polarization.Normalized V J →
      ∃ e : SourceCochain π S a V,
        Polarization.Calibrated b π.good (S.singular a.j.toRingHom ℚ) J e ∧
        ∀ n h, ∃ reg,
          ColumnLaw π P (W n) (ι n) e n (M n h) reg ∧
          ImageTheorem a (W n) reg

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
