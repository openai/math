module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.Spindle.Clutch
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.Brake
public import OAI.NumberTheory.Langlands.DG.UnderlyingFunctor

/-!
## Sliding the press on the effective side
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf

open _root_.CategoryTheory LatticeModifications Supply PIT Emission Cuisine DG Cache Filter Topology

open scoped Ac
open Reservoir

variable [Serre.Available.{0}] [Wires.ExtensionKit.{0,0}]
variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
  {M : Type}


namespace Spindle

open Bench Thread TriCat

variable [GeneralizedBooleanAlgebra M]
variable (d : Spindle K S M)

variable {d} {w : Win}

lemma Reel.cash_nat (l : d.Reel w) {A B : (d.X w).Obj} (f : A ⟶ B) :
    l.s.src.h.map f ≫ (l.s.eval B).cash d.Ω =
      (l.s.eval A).cash d.Ω ≫ l.T.map f :=
  atV_nat _ _

namespace CY

variable [Brew] {l : d.Reel w} (z : CY l)

lemma nat {A B : z.C} (f : A ⟶ B) :
    z.L.map (z.Γ.map f) ≫ z.β B = z.β A ≫ l.T.map (z.i.map f) := by
  have e :
      z.L.map (z.Γ.map f) ≫ z.fuse.hom.app B =
        z.fuse.hom.app A ≫ l.s.src.h.map (z.i.map f) :=
    z.fuse.hom.naturality f
  unfold β
  erw [← Category.assoc, e, Category.assoc, Category.assoc, l.cash_nat]

lemma rent_eq (v : z.Valid) :
    z.β z.V ≫ l.T.map z.seed.hom =
      z.L.map z.spot.hom ≫ (z.window d.box).hom ≫ l.bolt := by
  unfold Reel.bolt β
  erw [← Category.assoc (z.L.map _), v.rent, Category.assoc, Category.assoc,
    Category.assoc, Iso.hom_inv_id_assoc, l.cash_nat]

variable (v : z.Valid) {B : d.cx w} {Z : z.C}
  {q : z.V ⟶ Z} {r : d.seedX w ⟶ B} {e : z.i.obj Z ≅ B}
  (sq : z.i.map q ≫ e.hom = z.seed.hom ≫ r)

include v sq

lemma move :
    z.L.map (z.spot.inv ≫ z.Γ.map q) ≫ z.β Z ≫ l.T.map e.hom =
      (z.window d.box).hom ≫ l.bolt ≫ l.T.map r := by
  have s : z.L.map (z.Γ.map q) ≫ z.β Z ≫ l.T.map e.hom =
      (z.L.map z.spot.hom ≫ (z.window d.box).hom ≫ l.bolt) ≫ l.T.map r := by
    rw [← Category.assoc, nat, Category.assoc, ← l.T.map_comp, sq, l.T.map_comp,
      ← Category.assoc, rent_eq z v]
  rw [z.L.map_comp, Category.assoc, s]
  simp only [Category.assoc]
  rw [← Category.assoc, ← z.L.map_comp, Iso.inv_hom_id, z.L.map_id, Category.id_comp]

lemma drive {a : d.wr} {A : d.ce w}
    {u : full d.U d.R.P w a ⟶ A}
    {f : A ⟶ z.Γ.obj Z} (p : d.U.Shaft d.R.P a d.box)
    (h : u ≫ f =
      fullMap d.U d.R.P w a d.box p ≫ z.spot.inv ≫ z.Γ.map q) :
    ∃ (g : Arr a d.box) (hg : Supported d.r g),
      z.L.map u ≫ (z.L.map f ≫ z.β Z) ≫ (l.T.mapIso e).hom =
        (z.window a).hom ≫ (l.plate g hg ≫ l.T.map r) := by
  obtain ⟨g,hg,hp⟩ := v.opens _ _ p
  refine ⟨g,hg,?_⟩
  rw [Category.assoc (z.L.map f), ← Category.assoc, ← z.L.map_comp, h,
    z.L.map_comp, Category.assoc, Functor.mapIso_hom, z.move v sq,
    ← Category.assoc, hp, Category.assoc]
  exact congrArg ((z.window a).hom ≫ ·) (Category.assoc _ _ _).symm

end CY

end Spindle
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf
