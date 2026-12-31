module
public import OAI.NumberTheory.Langlands.Fock.Hotel

/-!
# Reel actions on evaluation labels

Supplement to the `HotelLaw` API.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Fock

open DG LatticeModifications _root_.CategoryTheory Filter

namespace Mural

variable {Q : DG.Graph} {α : Type} {d : α → ℕ}
    {C : DGCat.{0}} [Stable C] {I : Type} {B : VenueBook Q d C I}
    {s : Seal B.base} {E : Ac.{0}}
    {wire : Q.Obj → Q.Obj → Type} (u : Mural s wire) (w : Wallpaper E wire (Tick d))

abbrev scope (s : Seal B.base) (t : Levels α) :=
  s.test.h ⋙ Probe.eval ℚ d C t

variable (i : AF E C.triCat.ac)

variable (s) in
abbrev Link (t : Levels α) (y : E) (X : s.S.triCat) :=
  C.triCat.unpack (i y) ⟶ (scope s t).obj X

variable (s) in
abbrev Ink := ∀ a t, Link s i t (w.row a t) (s.gen.ob a)

variable {i w}

/-- Witness `ink` validates `Fits`. -/
structure FitsInk (ink : Ink s w i) : Prop where
  iso (a) : ∀ᶠ x in atTop, IsIso (ink a x)
  line (a) : ∃ z, ∀ ⦃x y : Levels α⦄, z ≤ x → z ≤ y → ∀ r : Tick d x y,
    (i.map (w.line a r)).untri ≫ ink a y =
      ink a x ≫ ((Probe.panel ℚ d C).map r).app (s.test.ob (s.gen.ob a))
  here {a b} (h : wire a b) : ∀ᶠ x in atTop,
    (i.map (w.here h x)).untri ≫ ink b x =
      ink a x ≫ (scope s x).map (u.arrow h)

variable {m : BiAF E E E} (f : w.Move m) (A : Reel E s.S.triCat)

variable (s) in
/-- Vertex identification for a reel. -/
abbrev Notice := ∀ x a, A x (s.gen.ob a) ≅ s.gen.ob (f.dest x a)

variable {f A}

/-- Valid witness for `Plays.on_wire`. -/
def Wired (e : Notice s f A) : Prop :=
  ∀ ⦃x y a b⦄ (g : Mor x y) (h : wire a b),
    A.map g (u.arrow h) ≫ (e y b).hom =
      (e x a).hom ≫ u.arrow (f.send g h)

/-- Action of a reel on all levels, extending high footprint comparators. -/
structure Prism (ink : Ink s w i) (e : Notice s f A) where
  turn (x : E) {t y X} : Link s i t y X → Link s i t (m x y) (A x X)
  iso (x) {t y X} (l : Link s i t y X) : IsIso l → IsIso (turn x l)
  natural {t x x' y y' X X'} (a : Mor x x') (b : Mor y y') (g : X ⟶ X')
    (l : Link s i t y X) (r : Link s i t y' X') :
    (i.map b).untri ≫ r = l ≫ (scope s t).map g →
    (i.map (m.map a b)).untri ≫ turn x' r =
      turn x l ≫ (scope s t).map (A.map a g)
  high (x a) : ∀ᶠ t in atTop,
    (i.map (f.cmp x a t)).untri ≫ ink (f.dest x a) t =
      turn x (ink a t) ≫ (scope s t).map (e x a).hom

end Mural

class PrismLaw : Prop where
  turn {Q : DG.Graph} {α : Type} [Fintype α] {d : α → ℕ}
    {C : DGCat.{0}} [Stable C] {I : Type} {B : VenueBook Q d C I}
    {s : Seal B.base} {E : Ac.{0}} [Abel E] [QLinear E]
    {wire} {u : Mural s wire} {r : Length E ℝ} {w}
    (h : u.Ready r w) {P i} (v : Venue r P i) (t : B.Tuned P)
    {ink : Mural.Ink s w i} (fit : u.FitsInk ink)
    {m : BiAF E E E} (hr : ∀ x y, r (m x y) = r x * r y)
    {f : w.Move m} (hf : f.Valid)
    {A} (hA : u.Plays r f A) {e : Mural.Notice s f A} (he : u.Wired e) :
    Nonempty (Mural.Prism ink e)

end OAI.NumberTheory.Langlands.Fock
