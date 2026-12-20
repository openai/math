module

public import OAI.NumberTheory.BSD.C04.PlaceEnv
public import OAI.NumberTheory.BSD.C03.Strong.Place
public import OAI.NumberTheory.BSD.C03.Regular
public import OAI.NumberTheory.BSD.C04.Slot.Defs

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.PlaceEnv

open ShaFiniteness Stage

variable {A A' : AC} [A.Tensor] [A'.Tensor] {pr : Set Nat.Primes}

/-- Functor compatible with place environments. -/
@[ext] structure Map (V : PlaceEnv A pr) (V' : PlaceEnv A' pr) where
  F : AC.Map A A'
  place (p : pr) : F.PlaceLink (V.place p) (V'.place p)

namespace Map

variable {V : PlaceEnv A pr} {V' : PlaceEnv A' pr} (M : V.Map V')

/-- Generic identification with the image, respecting all reductions. -/
@[ext] structure WeakLink (B : A.Bundle) (b : A'.Bundle) where
  fiber : M.F.G.Link B.fiber b.fiber
  good (p : pr) : (V'.place p).Bireg (M.F.bundle B) b fiber.iso

variable {M}

/-- Induced local link. -/
def WeakLink.red {B b} (l : M.WeakLink B b) (p : pr) (t : ℝ) :
    M.F.C.Link ((V.place p).R t B) ((V'.place p).R t b) :=
  ((M.F.root B).red (M.place p).bare t).relink ((l.good p).redIso t)

variable (M)

/-- Relate restriction families on slots only (no tape relation required).
Slot links respect restrictions, radices, and crossings at crossing parameters. -/
@[ext] structure RLink (X : RDiag A pr) (x : RDiag A' pr) where
  slot (B : Box) (w : ℝ) : M.WeakLink (X.slot B w) (x.slot B w)
  res {B C : Box} (h : C ≤ B) (w : ℝ) :
    (slot B w).fiber.relHom (slot C w).fiber (X.res h w).fiber (x.res h w).fiber
  srad (B : Box) (p : pr) {a b : ℝ} (h : a ≤ b) :
    (slot B a).fiber.relHom (slot B b).fiber (X.srad B p h).fiber (x.srad B p h).fiber
  cross (p : pr) {t B C} (h : CrossSpec p t B C) (w : ℝ) :
    ((slot B w).red p t).relHom ((slot C w).red p t)
      (X.cross (V.place p) t B C w)
      (x.cross (V'.place p) t B C w)

variable {M} {X Y : RDiag A pr} {x y : RDiag A' pr}

/-- Compatibility of restriction-family arrows: checked on generic slots. -/
def RLink.Rel (l : M.RLink X x) (m : M.RLink Y y) (f : X ⟶ᴰ Y) (g : x ⟶ᴰ y) : Prop :=
  ∀ B w, (l.slot B w).fiber.relHom (m.slot B w).fiber (f.slot B w).fiber (g.slot B w).fiber

end Map
end OAI.NumberTheory.BSD.PlaceEnv
