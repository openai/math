module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Libra.Arrows
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Libra.Span

/-!
# Arithmetic calibration data

Two-layer scalars B and single-layer scalars L, realized as stage quotient or
coordinates thereon. The equations below are on **rational maps of grains**;
it suffices to check them on the archimedean component.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
namespace BSDSpec.Libra
open Laurent Ports

variable {P : Plaza} {H : Alphabet P} {D : Board H ℝ}

/-- Algebraic-number action. -/
structure ScalarAction {B : Grain D} (α : AlgebraicClosure ℚ → QMap B B) : Prop where
  add (x y) : (α (x+y)).arch = (α x).arch + (α y).arch
  one : (α 1).arch = 𝟙 _
  mul (x y) : (α (x*y)).arch = (α x).arch ≫ (α y).arch

open scoped Classical in
/-- Presenting all stage quotients by the **same** object (ι copies of U),
compatibly as poles increase. lo → hi → sum(U) split short exact.
No compatibility needed for splittings. -/
structure Presents (S : Span D) (U : Grain D) (ι : Type) [Fintype ι]
    (v : ∀ {n} (h : S.N ≤ n), ι → QMap (S.hi h) U) : Prop where
  kills {n} (h : S.N ≤ n) (i) : (S.asc h).arch ≫ (v h i).arch = 0
  split {n} (h : S.N ≤ n) :
    ∃ (l : QMap (S.hi h) (S.lo h)) (r : ι → QMap U (S.hi h)),
      (S.asc h).arch ≫ l.arch = 𝟙 _ ∧
      (∀ i j, (r i).arch ≫ (v h j).arch = if i = j then 𝟙 _ else 0) ∧
      l.arch ≫ (S.asc h).arch + ∑ i, (v h i).arch ≫ (r i).arch = 𝟙 _
  compat {m n} (h : S.N ≤ m) (g : m ≤ n) (i) :
    (S.inc h g).arch ≫ (v (h.trans g) i).arch = (v h i).arch

/-- The Tate-square fixture: quotient q, shortening s and scalar actions. -/
structure Lamp (X : Span D) where
  B : Grain D
  L : Grain D
  q {n} (h : X.N ≤ n) : QMap (X.hi h) B
  s : QMap B L
  α : AlgebraicClosure ℚ → QMap B B
  α₁ : AlgebraicClosure ℚ → QMap L L

variable {X : Span D}

/-- Laws, relative to reference grain Ω and expected unit-thickness rank c. -/
structure Lamp.Sound (j : Lamp X) (Ω : Grain D) (c : ℝ) : Prop where
  splitB : j.B.Split Ω
  splitL : j.L.Split Ω
  rankB : (D.rank j.B.arch).toReal = 2 * c
  rankL : (D.rank j.L.arch).toReal = c
  actB : ScalarAction j.α
  actL : ScalarAction j.α₁
  equivariant (z) : (j.α z).arch ≫ j.s.arch = j.s.arch ≫ (j.α₁ z).arch
  onto : ∃ t : QMap j.L j.B, t.arch ≫ j.s.arch = 𝟙 _
  presentation : Presents X j.B Unit (fun h _ => j.q h)

/-- Relative to this fixture: arithmetic coordinates π indexed by ι. -/
structure Lyra (j : Lamp X) (Y : Span D) (ι : Type) where
  π {n} (h : Y.N ≤ n) (i : ι) : QMap (Y.hi h) j.L

def Lyra.Sound {j : Lamp X} {Y : Span D} {ι : Type} [Fintype ι] (l : Lyra j Y ι) : Prop :=
  Presents Y j.L ι l.π

end BSDSpec.Libra

end OAI.NumberTheory.BirchSwinnertonDyer
