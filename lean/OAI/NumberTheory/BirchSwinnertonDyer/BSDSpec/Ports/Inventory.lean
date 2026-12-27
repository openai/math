module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Menu
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Test.Fits
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Tape

/-!
# Integral inventory of the port

The inventory has Laurent and quotient streams at every test-star
and log-cutoff, over our integral lattices; and matrices for
projections, sections, movements, and changes of coefficients.
Here the place variable runs over S together with infinity (type V).

It tells us what the archimedean static system on tests is: take Y at
cutoff zero; for a restriction, move to some cutoff high enough and
divide by the cutoff rise. (E.g. no matrix-analytic choice of complements
on top of this inventory is required.) See `Reflects`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports

open CategoryTheory Laurent

variable {P : Plaza} {Λ : Alphabet P}

structure Inventory (M : Menu) (S : Finset Nat.Primes)
    (C : Chamber Λ) (D : Dock C.Z) (V : Type) where
  L : M.Entries S → Test → ℝ → V → Reel C D
  Y : M.Entries S → Test → ℝ → Reel C D
  /-- Projection (one component). -/
  π (X a r v) : Roll (L X a r v) (Y X a r)
  /-- Section (one component). -/
  σ (X a r v) : Roll (Y X a r) (L X a r v)
  /-- Movements (also for cutoff rise). -/
  lmove (X) {a b : Test} (h : a ≤ b) {r s} (g : a.Fits b r s) (v) :
    Roll (L X a r v) (L X b s v)
  ymove (X) {a b : Test} (h : a ≤ b) {r s} (g : a.Fits b r s) :
    Roll (Y X a r) (Y X b s)
  /-- Change of coefficients. -/
  lcoeff {X X'} (f : X ⟶ X') (a r v) : Roll (L X a r v) (L X' a r v)
  ycoeff {X X'} (f : X ⟶ X') (a r) : Roll (Y X a r) (Y X' a r)

namespace Inventory

variable {M : Menu} {S : Finset Nat.Primes}
variable {C : Chamber Λ} {D : Dock C.Z} {V : Type}
variable (I : Inventory M S C D V)

/-- Cutoff rise on Laurent stream. -/
abbrev lrise (X : M.Entries S) (a : Test) {r s : ℝ} (h : r ≤ s) (v : V) :=
  I.lmove X le_rfl (a.fits_self h) v

/-- Cutoff rise on quotient stream. -/
abbrev yrise (X : M.Entries S) (a : Test) {r s : ℝ} (h : r ≤ s) :=
  I.ymove X le_rfl (a.fits_self h)

/-- Basic rules: stream bounds; projection split surjective;
compatible movement and coefficient change; cutoff inversion.
The compatibility and splitting are stated on tapes in all precisions. -/
structure Rules [Fintype V] (Ω : Grain C.R) : Prop where
  niceL (X a r v) : (I.L X a r v).Nice Ω
  niceY (X a r) : (I.Y X a r).Nice Ω
  nonneg (X a r) : (I.Y X a r).Nonneg
  split (X a r p n) :
    ∑ v, (I.σ X a r v).map p n ≫ (I.π X a r v).map p n = 𝟙 _
  move (X) {a b : Test} (h : a ≤ b) {r s} (g : a.Fits b r s) (v p n) :
    (I.lmove X h g v).map p n ≫ (I.π X b s v).map p n =
      (I.π X a r v).map p n ≫ (I.ymove X h g).map p n
  coeff {X X'} (f : X ⟶ X') (a r v p n) :
    (I.lcoeff f a r v).map p n ≫ (I.π X' a r v).map p n =
      (I.π X a r v).map p n ≫ (I.ycoeff f a r).map p n
  iso_lrise (X a) {r s} (h : r ≤ s) (hr : 0 ≤ r) (v) : IsIso (I.lrise X a h v).arch
  iso_yrise (X a) {r s} (h : r ≤ s) (hr : 0 ≤ r) : IsIso (I.yrise X a h).arch

/-- Read the static part of F through inventory. -/
structure Reflects (F : M.Entries S ⥤ Test ⥤ D.Obj) : Prop where
  frame (X a) : (F.obj X).obj a = (I.Y X a 0).room
  step (X) {a b : Test} (h : a ≤ b) {r} (g : a.Fits b 0 r) (hr : 0 ≤ r) :
    D.coeff ((F.obj X).map (homOfLE h)) 0 ≫ eqToHom (frame X b) ≫
      (I.yrise X b hr).arch = eqToHom (frame X a) ≫ (I.ymove X h g).arch
  naturality {X X'} (f : X ⟶ X') (a) :
    (F.map f).app a ≫ eqToHom (frame X' a) =
      eqToHom (frame X a) ≫ (I.ycoeff f a 0).arch

end Inventory
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports
