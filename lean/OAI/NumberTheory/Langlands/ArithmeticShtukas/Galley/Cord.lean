module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Luff
import OAI.NumberTheory.Langlands.Active.ActiveBasic

/-!
# Luff at unit payload
-/

@[expose] public noncomputable section
set_option backward.isDefEq.lazyProjDelta false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley

open Filter _root_.CategoryTheory
open LatticeModifications Supply PIT Emission Probe DG
open scoped Ac
open Brine

variable {K : Ac} [Tensor K] {S : Store} {I : Type} {U : UFrame I} [Serre.Available.{0}]
    {x : Brine K S U} {z : Bow x} {F : Face} {L : Layout S} {A : Dock z F L}

variable {X Y Z : x.Spool}

namespace Dock

/-- Arrows via spectator wires. -/
def band (A : Dock z F L) (v : z.Y F L) (f : Mor X Y) :
    A.cell v X ⟶ A.cell v Y :=
  A.parcel v (x.Ws.F.map f)

namespace Open

variable [Db.Law]
variable [PrismLaw] [PricingAPI] [InkLaw] [U.CI] [S.Pulls] [Rollout.Tools]
variable (o : A.Open) (v : z.Y F L)
include o

theorem band_aid (X) : A.band v (aid X) = 𝟙 _ := by
  rw [band, AF.map_aid, o.parcel_id]

theorem band_seq (f : Mor X Y) (g : Mor Y Z) :
    A.band v (f ≫ₐ g) = A.band v f ≫ A.band v g := by
  rw [band, AF.map_seq]
  exact o.parcel_seq v (Stored.supports_passive ..) (Stored.supports_passive ..)

@[instance_reducible] def link (e : IsoA X Y) : A.cell v X ≅ A.cell v Y where
  hom := A.band v e.hom
  inv := A.band v e.inv
  hom_inv_id := by rw [← o.band_seq, e.hom_inv, o.band_aid]
  inv_hom_id := by rw [← o.band_seq, e.inv_hom, o.band_aid]

theorem link_hom (e : IsoA X Y) : (o.link v e).hom = A.band v e.hom := rfl

end Open
end Dock

namespace Luff

abbrev unit (v : z.Y F L) (μ : S.Move) : Luff z F L := ⟨v, tUnit _, μ⟩

/-- Cord into the original spectator cell. -/
def cord (A : Dock z F L) (v) (μ) (X : x.Spool) :
    ((unit v μ).send A).ob (wearing X) ⟶ A.cell v X :=
  (unit v μ).line A X ≫ A.band v (tLUnit X).hom

namespace Tight

variable {v} {μ} (h : (unit v μ).Tight A)
include h

theorem stored_move (f : x.Ws.arr X Y) :
    StoredHere L (x.Ws.stored.move (U.std μ) f) :=
  (x.Ws.stored.supports_move _ _).mono (U.std_le.mpr h.small)

variable [Db.Law]
variable [PrismLaw] [PricingAPI] [InkLaw] [U.CI] [S.Pulls] [Rollout.Tools]

@[instance_reducible] def lineUnit (X) :
    ((unit v μ).send A).ob (wearing X) ≅ A.cell v X :=
  h.grip X ≪≫ h.port.link v (tLUnit X)

theorem lineUnit_hom (X) : (h.lineUnit X).hom = cord A v μ X := rfl

theorem cord_iso (X) : IsIso (cord A v μ X) :=
  Iso.isIso_hom (h.lineUnit X)

theorem cord_move (f : x.Ws.arr X Y) :
    ((unit v μ).send A).h.map (dye f) ≫ cord A v μ Y =
      cord A v μ X ≫ A.parcel v (x.Ws.stored.move (U.std μ) f) := by
  rw [cord, ← Category.assoc, h.takes, Category.assoc, cord, Category.assoc, Dock.band, Dock.band]
  congr 1
  rw [← h.port.parcel_seq _ (h.small.take f) (Stored.supports_passive ..),
    ← h.port.parcel_seq _ (Stored.supports_passive ..) (h.stored_move f)]
  exact congrArg (A.parcel v) (Active.wl_unit ..)

theorem cord_passive (f : Mor X Y) :
    ((unit v μ).send A).h.map (dye (x.Ws.F.map f)) ≫ cord A v μ Y =
      cord A v μ X ≫ A.band v f := by
  rw [h.cord_move, Stored.move_passive]
  rfl

/-- Wire readout through the unit cord. -/
theorem cord_sticker {σ : Type} [Fintype σ] {d : σ → ℕ}
    {a : Aperture z F d} {m : S.Move} (w : a.Inked A m) (hm : Bay L m)
    {f g : x.Ws.arr X Y}
    (e : x.Ws.stored.move (U.std m) g = x.Ws.stored.move (U.std μ) f) :
    a.Sticker A m v ((h.lineUnit X).inv ≫
      ((unit v μ).send A).h.map (dye f) ≫ cord A v μ Y) g := by
  rw [h.cord_move, ← h.lineUnit_hom, Iso.inv_hom_id_assoc]
  exact w.parcel hm h.port.valid v (h.stored_move f) e

end Tight
end Luff
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
