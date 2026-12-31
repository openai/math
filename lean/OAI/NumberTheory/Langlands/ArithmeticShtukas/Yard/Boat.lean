module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Refract
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Hull

/-!
# Boat

Shared hull with two routes into the endpoint:
the dye tests include this endpoint (or at least it shines);
the ferry carries actual cuts and arrows.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard

open scoped Ac
open LatticeModifications Coat Cloud

variable [Wires.ExtensionKit.{0,0}]

namespace Hull

open Filter
open scoped Topology

variable (q : Hull)

/-- Transport of actual families to the common aperture. -/
structure Ferry (w : Height) where
  ship (X : q.N) : q.Bags w X → Sb (q.ev w X)
  load (X Y : q.N) : q.Lines w X Y → q.HE w X Y
  top X : ship X (fun _ => ⊤) = ⊤
  bot X : ship X (fun _ => ⊥) = ⊥
  sup X (p p' : q.Bags w X) : ship X (fun i => p i ⊔ p' i) = ship X p ⊔ ship X p'
  inf X (p p' : q.Bags w X) : ship X (fun i => p i ⊓ p' i) = ship X p ⊓ ship X p'
  mono X {p p' : q.Bags w X} : (∀ᶠ i in q.U.f, p i ≤ p' i) → ship X p ≤ ship X p'
  size X (p : q.Bags w X) : Tendsto (fun i => rk (p i)) q.U.f (𝓝 (rk (ship X p)))
  supports X (p : q.Bags w X) : (∀ i, (q.A.ctrl w).Supports ⊥ (p i)) →
    (q.E.ctrl w).Supports ⊥ (ship X p)
  push X Y (f : q.Lines w X Y) p :
    ship Y (fun i => (f i).push (p i)) = (load X Y f).push (ship X p)
  pull X Y (f : q.Lines w X Y) p :
    ship X (fun i => (f i).pull (p i)) = (load X Y f).pull (ship Y p)
  lcyl X (p : q.Bags w X) (Z : q.N) :
    ship (Z ⊗ₒ X) (fun i => (q.A.socket w).lcyl (q.each Z i) (p i)) =
      (q.E.socket w).lcyl Z (ship X p)
  congr X Y {f g : q.Lines w X Y} : (∀ᶠ i in q.U.f, f i = g i) → load X Y f = load X Y g
  zero X Y : load X Y (fun _ => 0) = 0
  id X : load X X (fun _ => aid _) = aid _
  add X Y (f g : q.Lines w X Y) :
    load X Y (fun i => f i + g i) = load X Y f + load X Y g
  seq X Y Z (f : q.Lines w X Y) (g : q.Lines w Y Z) :
    load X Z (fun i => f i ≫ₐ g i) = load X Y f ≫ₐ load Y Z g
  raw (X Y : q.N₀) (f : Mor X Y) :
    load X Y (fun i => (q.A.eye w).map (q.rawA f i)) = q.rawE w f
  wr X Y (f : q.Lines w X Y) (Z : q.N) :
    load (X ⊗ₒ Z) (Y ⊗ₒ Z) (fun i => (q.A.eye w).active.wr (f i) (q.each Z i)) =
      (q.E.eye w).active.wr (load X Y f) Z
  wl X Y (f : q.Lines w X Y) (Z : q.N) :
    load (Z ⊗ₒ X) (Z ⊗ₒ Y) (fun i => (q.A.eye w).active.wl (q.each Z i) (f i)) =
      (q.E.eye w).active.wl Z (load X Y f)

end Hull

structure Boat extends Hull where
  dye : Dye toHull.d
  ep : toHull.d.Spree toHull.e (.id _)
  shines : dye.Shines ep
  scale_one : ep.scale = 1
  whisk (Z : toHull.N₀) : ep.Whisk Z Z (fun _ => IsoA.refl _)
  move (m) : ep.Move m m
  ferry (w) : toHull.Ferry w

namespace Boat

variable (q : Boat) (w : Height) (X Y : q.N)

abbrev medium := q.dye.medium
abbrev film := q.shines.film

abbrev wash : Wash (q.dv w X) (q.ev w X) :=
  (q.film w).wash X

abbrev ship := (q.ferry w).ship
abbrev load := (q.ferry w).load

abbrev rise (f : q.Fam X Y) :=
  q.load w X Y (fun i => (q.A.eye w).map (f i))

variable {X Y}

abbrev sp : q.D.B.Arr X Y → q.HE w X Y :=
  (q.film w).sp

lemma scale : (q.wash w X).scale = 1 := q.scale_one

lemma rk_wash (b : Sb (q.dv w X)) : rk (q.wash w X b) = rk b := by
  rw [(q.wash w X).rk_apply, scale, one_mul]

lemma rank (X : q.N) : q.E.B.rank X = q.D.B.rank X := by
  have h := q.ep.rank X
  rw [q.scale_one, one_mul] at h
  exact h

end Boat
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
