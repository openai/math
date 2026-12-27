module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Physical
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Betti
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PinIce
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Retune
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Wavelength

/-!
# Arch prefix matching on the nominal scene
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra

open _root_.CategoryTheory CategoryTheory P3.Raw P4 Rect

namespace Chroma

abbrev north : Place ℚ := .infinite ratInf

abbrev page (C : Context) (s : Scene) (r : ℝ) (X : Primary) :=
  ((Backdrop.nominal C).deed X s r).wide C

/-- From high page to scalar arch band by readout and Betti coordinate. -/
abbrev readout (C : Context) (s : Scene) (hs : Here C s.face)
    (r : ℝ) (a : Wide.Pole (Place ℚ)) (ha : 0 ≤ -a north)
    (X : Primary) (hx : (page C s r X).High a)
    (i : X.obj.ι) (k : ℝ) :=
  let h := Ribbon.betaRow_fits ((Backdrop.nominal C).ribbon_valid (s := s) hs) X r i
  (page C s r X).read north k hx ha ≫
    (Ribbon.betaRow C ((Backdrop.nominal C).ribbon s) X r i).app (h.refl 0) (h.refl k)

/-- In reduction, projecting to the root zone U on the scalar band. -/
abbrev screen (C : Context) (s : Scene) (U : Zones north) (k : ℝ) (p : Nat.Primes) (n : ℕ) :=
  let e := (Sheet.base C).evalB s.uniform (Pin.flake p n) north 0 k
  e.inv ≫ (Sheet.base C).shade s.uniform (Pin.flake p n) north U 0 k ≫ e.hom

end Chroma

open Chroma

/-- At one reduction: the arch readout matches after projection and insertion.
This is for depth k; the page itself can be at any width, subject to high and arch bounds. -/
def colored (C : Context) (s : Scene) (hs : Here C s.face)
    (r : ℝ) (a : Wide.Pole (Place ℚ)) (ha : 0 ≤ -a north)
    (X Y : Primary) (hx : (page C s r X).High a) (hy : (page C s r Y).High a)
    (i : X.obj.ι) (j : Y.obj.ι) (U : Zones north)
    (k : ℝ) (p : Nat.Primes) (n : ℕ)
    (f : (Pin.eval C p n).obj ((page C s r X).E a) ⟶ (Pin.eval C p n).obj ((page C s r Y).E a)) :
    Prop :=
  ∀ t, f ≫ (Pin.eval C p n).map (readout C s hs r a ha Y hy t k) =
    if t = j then (Pin.eval C p n).map (readout C s hs r a ha X hx i k) ≫ screen C s U k p n
    else 0

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra
