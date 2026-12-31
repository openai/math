module

public import OAI.NumberTheory.Langlands.AR.Stationary
public import Mathlib.Data.Finsupp.Order

/-! # Additive realization of a window arithmetic on bundles -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AddEnv

open scoped Ac

set_option autoImplicit false

variable {I : Type} {n : I → ℝ} {G : Ac.{0}} [Abel G]

/-- Ambient data over generic fiber `G`. -/
structure World (G : Ac.{0}) [Abel G] where
  C : Ac.{0}
  [abel : Abel C]
  η : AF C G
  degree : C → ℝ

attribute [instance] World.abel

namespace World
variable (W : World G)

def Torsion (X : W.C) := IsZeroA (W.η X)
def Bundle (X : W.C) := ∀ S : Sb X, W.Torsion S.obj → S = ⊥

/-- Cut degree is the supremum over representatives in the coherent category. -/
def d (X : W.C) (U : Sb (W.η X)) : EReal :=
  ⨆ (S : Sb X) (_ : W.η.sub S = U), (W.degree S.obj : EReal)

def Saturation {X : W.C} (U : Sb (W.η X)) (S : Sb X) :=
  W.η.sub S = U ∧ ∀ T : Sb X, W.η.sub T = U → T ≤ S

/-- Exact fiber, additive degree, positive torsion. -/
structure Basic : Prop where
  exact : W.η.Exact
  degree_exact {X Y Z} {f : Mor X Y} {g : Mor Y Z} :
    ShortExactA f g → W.degree Y = W.degree X + W.degree Z
  positive (X : W.C) : W.Torsion X → ¬ IsZeroA X → 0 < W.degree X

/-- Additive analogue of `amb:coherent`, `amb:cuts` in Paper 1:
no monoidal or ℚ-linearity assumptions. Bundle covers.
Generic completeness for rank distance; usc and boundedness
of cut degrees for all bundles. -/
structure Coherent [Measured G] : Prop extends W.Basic where
  torsion (X : W.C) : ∃ S : Sb X, W.Torsion S.obj ∧ ∀ T : Sb X, W.Torsion T.obj → T ≤ S
  cover (X : W.C) : ∃ Y, W.Bundle Y ∧ ∃ f : Mor Y X, f.Epic
  complete : LengthComplete G
  bounded (X : W.C) : W.Bundle X → ∃ r : ℝ, ∀ U, W.d X U ≤ r
  usc (X : W.C) : W.Bundle X →
    ∀ U (r : ℝ), W.d X U < r → ∃ ε > 0, ∀ V, (len G).sbDist U V < ε → W.d X V < r
  saturation (X : W.C) : W.Bundle X →
    ∀ U, W.d X U ≠ ⊥ → ∃ S, W.Saturation U S ∧ W.d X U = W.degree S.obj

end World

/-- Composable shifts at a family of places. -/
structure Game (I : Type) (W : World G) where
  shift (c : I →₀ ℝ) : AF W.C W.C
  frame (c) : AI ((shift c).seq W.η) W.η
  unit : AI (AF.id W.C) (shift 0)
  glue (a b c) (h : a + b = c) : AI ((shift a).seq (shift b)) (shift c)
  rise {a b} (h : a ≤ b) : AT (shift a) (shift b)

namespace Game

variable {W : World G} (M : Game I W)

abbrev go (v : I) (a : ℝ) := M.shift (Finsupp.single v a)

abbrev step (v : I) {a b : ℝ} (h : a ≤ b) : AT (M.go v a) (M.go v b) :=
  M.rise (Finsupp.single_le_single.mpr h)

/-- Subobject corresponding to the start of a reduction interval. -/
def base (v : I) (X : W.C) {a b : ℝ} (h : a ≤ b) : Sb (M.go v b X) :=
  ((M.step v h).app X).range

/-- Shift action laws. The coherence requirements are presented via frames
and a separation requirement. Separation makes *all* coherence equations automatic:
two natural transformations between fixed composites of shifts agree as soon
as they agree generically. The structural transformations (`unit`, `glue`, `rise`)
act by identity in generic coordinates. -/
structure Valid [Measured G] (n : I → ℝ) : Prop where
  pos (v) : 0 < n v
  exact (c) : (M.shift c).Exact
  bundle (c X) : W.Bundle X → W.Bundle (M.shift c X)
  degree (c X) : W.degree (M.shift c X) =
    W.degree X + c.sum (fun v r => n v * r) * len G (W.η X)
  unit (X) : W.η.map (M.unit.app X).hom ≫ₐ ((M.frame 0).app X).hom = aid _
  glue (a b c h X) :
    W.η.map ((M.glue a b c h).app X).hom ≫ₐ ((M.frame c).app X).hom =
      ((M.frame b).app (M.shift a X)).hom ≫ₐ ((M.frame a).app X).hom
  rise {a b} (h : a ≤ b) (X) :
    W.η.map ((M.rise h).app X) ≫ₐ ((M.frame b).app X).hom = ((M.frame a).app X).hom
  separate (a b) (s t : AT (M.shift a) (M.shift b)) :
    (∀ X, W.η.map (s.app X) = W.η.map (t.app X)) → s = t
  monic {a b} (h : a ≤ b) (X) : W.Bundle X → ((M.rise h).app X).Monic
  coprime (a b X) :
    (((M.rise (le_sup_left : a ≤ a ⊔ b)).app X).range ⊔
      ((M.rise le_sup_right).app X).range) = ⊤

end Game

/-- Realization data:
* A coherent-category candidate (`W`) with shift system.
* An additive functor sending rows to it.
* Identification of windows with actual reduction subobject lattices:
  `read` on a window subobject is the subobject *containing* the initial
  object of the interval.
-/
structure Ledger (R : AR n) where
  W : World R.G
  M : Game I W
  row : AF R.C W.C
  fiber : AI (row.seq W.η) R.gen
  read (v X) {a b} (h : a ≤ b) : Sb (R.win v X a b) ≃o Set.Ici (M.base v (row X) h)

namespace Ledger

variable {R : AR n} (L : Ledger R)

/-- Convert a generic cut to a cut of the coherent representative. -/
abbrev own {X : R.C} (U : Sb (R.gen X)) : Sb (L.W.η (L.row X)) :=
  (L.fiber.app X).inv.push U

/-- Compatibility with a window clock. -/
def Clocked (S : R.Stationary) : Prop :=
  ∀ (v X) {a b} (h : a ≤ b) (t : ℝ) (Z : Sb (R.win v X a b)),
    (L.read v X (add_le_add_left h _) ((S.clock v X).move t Z)).val =
      ((L.M.glue _ _ _ (Finsupp.single_add (a := v) (b₁ := b) (b₂ := t)).symm).app _).hom.push
        ((L.M.go v t).sub (L.read v X h Z).val)

/-- The realization contract. Says all rows become bundles, and realizes their cut
degrees. For windows:

* length is torsion degree over weight, written as a degree difference;
* the push from the window of X to that of Y is pushforward by the shifted
  map; change maps use the natural transitions in the action.
  In both cases, add the initial piece of target interval after taking
  image. This is just taking image in the quotient lattice.
* `sp` on finite-degree cuts is specialization by reducing the saturation.
  Again we give the subobject in the full object, so add the initial piece.

The API also provides `Clocked` compatibility.
-/
structure Real : Prop where
  coherent : L.W.Coherent
  valid : L.M.Valid n
  bundle (X) : L.W.Bundle (L.row X)
  total (X) : R.d X ⊤ = L.W.degree (L.row X)
  cut (X U) : R.d X U = L.W.d (L.row X) (L.own U)
  length (v X) {a b} (h : a ≤ b) (Z) :
    n v * (len (R.L v)).sb Z =
      L.W.degree (L.read v X h Z).val.obj - L.W.degree (L.M.go v a (L.row X))
  push (v) {X Y} (f : Mor X Y) {a b} (h : a ≤ b) (Z) :
    (L.read v Y h ((((R.win v).map f).seg a b).push Z)).val =
      L.M.base v (L.row Y) h ⊔ ((L.M.go v b).map (L.row.map f)).push (L.read v X h Z).val
  change (v X) {a b c d} (h : a ≤ b) (k : c ≤ d) (ac : a ≤ c) (bd : b ≤ d) (Z) :
    (L.read v X k (((R.win v X).ch a b c d).push Z)).val =
      L.M.base v (L.row X) k ⊔ ((L.M.step v bd).app (L.row X)).push (L.read v X h Z).val
  specialize (v X) {a b} (h : a ≤ b) (U) (Y) :
    R.d X U ≠ ⊥ → L.W.Saturation (L.own U) Y →
    (L.read v X h (R.sp v U a b)).val = L.M.base v (L.row X) h ⊔ (L.M.go v b).sub Y

end Ledger

/-- Stationary AR systems admit additive bundle realization. -/
class AddEnvAPI : Prop where
  realize {I : Type} {n : I → ℝ} (R : AR n) (S : R.Stationary) :
    ∃ L : Ledger R, L.Real ∧ L.Clocked S

end OAI.NumberTheory.Langlands.AddEnv
