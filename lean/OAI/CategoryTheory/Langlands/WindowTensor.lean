module

public import OAI.CategoryTheory.Langlands.TailTensor
public import OAI.NumberTheory.Langlands.Star
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Comparison between the two tensor products of windows

Together with `TailTensor`, these are the data and axioms for local models supporting
both products in the central case. See Paper 1, §3.
-/

@[expose] public section

namespace OAI.CategoryTheory.Langlands

open NumberTheory.Langlands

open scoped Ac
open Depths

/-- Prefix product data plus compatibility with the tail product.

`winComp d X Y` is meaningful for objects killed at width d, totalized (e.g. by zero)
for convenience.
-/
class WindowTensor (C : Ac) [Abel C] [TauDepth C] [Measured C] [LocalCore C]
    [SemTensor C] [TailTensor C] [StarTensor C] where
  leftExact (X : C) : (sLeft X).LeftExact
  tau_star (t : ℝ) (X Y : C) : tau t (X ⋆ₒ Y) = X ◁ₛ tau t Y
  profile_star (e : Eval C) (X Y : C) (t : ℝ) :
    (evlen e).profile (X ⋆ₒ Y) t = (evlen e).profile X t * (evlen e).profile Y t

  /-- Inclusion of torsion killed at a given width. -/
  winPref (d : ℝ) (X : C) : Mor (X ⋆ₒ win d (winUnit C)) X
  winPref_mono (d : ℝ) (X : C) : (winPref d X).Monic
  winPref_exact (d : ℝ) (X : C) : ExactA (winPref d X) (tau d X)
  winPref_nat (d : ℝ) {X Y : C} (f : Mor X Y) :
    winPref d X ≫ₐ f = f ▷ₛ win d (winUnit C) ≫ₐ winPref d Y
  winPref_triangle (d : ℝ) (X Y : C) :
    winPref d X ▷ₛ Y =
    (sAssoc X (win d (winUnit C)) Y).hom ≫ₐ
      X ◁ₛ ((sBraid _ Y).hom ≫ₐ winPref d Y)
  up_winPref {d d' : ℝ} (h : d ≤ d') (X : C) :
    X ◁ₛ up (winUnit C) h ≫ₐ winPref d' X = winPref d X

  /-- Comparison (for use only when both objects are killed at the given width). -/
  winComp (d : ℝ) (X Y : C) : Mor (X ⊗ₒ Y) (X ⋆ₒ Y)
  winComp_nat {d : ℝ} {X Y X' Y' : C} (hx : Killed d X) (hy : Killed d Y)
      (hx' : Killed d X') (hy' : Killed d Y') (f : Mor X X') (g : Mor Y Y') :
    winComp d X Y ≫ₐ f ⋆ₐ g = f ⊗ₐ g ≫ₐ winComp d X' Y'
  winComp_braid {d : ℝ} {X Y : C} (hx : Killed d X) (hy : Killed d Y) :
    winComp d X Y ≫ₐ (sBraid X Y).hom = (tBraid X Y).hom ≫ₐ winComp d Y X
  winComp_assoc {d : ℝ} {X Y Z : C} (hx : Killed d X) (hy : Killed d Y) (hz : Killed d Z) :
    winComp d X Y ▷ₐ Z ≫ₐ winComp d (X ⋆ₒ Y) Z ≫ₐ (sAssoc X Y Z).hom =
    (tAssoc X Y Z).hom ≫ₐ X ◁ₐ winComp d Y Z ≫ₐ winComp d X (Y ⋆ₒ Z)
  winComp_unit {d : ℝ} {X : C} (hx : Killed d X) :
    winTail d X ≫ₐ winComp d X (win d (winUnit C)) ≫ₐ winPref d X = aid X
  /-- Subdivision. Here `Y' = D (d'-d) Y`, stated with an epi-mono
  factorization instead of fixing representatives. -/
  winComp_subdivide {d d' : ℝ} {X Y Y' : C} (h : d ≤ d')
      (hx : Killed d X) (hy : Killed d' Y) (hy' : Killed d Y')
      {p : Mor Y Y'} {i : Mor Y' Y} (hp : p.Epic) (hi : i.Monic)
      (hpi : p ≫ₐ i = tau (d' - d) Y) :
    X ◁ₐ p ≫ₐ winComp d X Y' ≫ₐ X ◁ₛ i = winComp d' X Y
  winComp_image (e : Eval C) {d : ℝ} {X Y : C} (hd : 0 ≤ d)
      (hx : Killed d X) (hy : Killed d Y) :
    (evlen e).sb (winComp d X Y).range =
      ∫ t in (0:ℝ)..d, (evlen e).profile X (d-t) * (evlen e).profile Y t

export WindowTensor (tau_star profile_star winPref winPref_mono winPref_exact winPref_nat
  winPref_triangle up_winPref winComp winComp_nat winComp_braid winComp_assoc winComp_unit
  winComp_subdivide winComp_image)

end OAI.CategoryTheory.Langlands
