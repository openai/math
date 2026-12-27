module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Lane
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pin.Frost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Connect

/-!
# The portal in a cabin

Identify global raw labels with the inserted primary
via effective columns.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.SharedCat.Parts
open P4 Wide

variable {V : Type} [Nonempty V]
variable {C : Type*} [Category* C] [Preadditive C]
variable {I : Type*} {X Y : I → Wide V C} {A B : Wide V C}

lemma fits_diag (P : Parts X A) (Q : Parts Y B)
    (f : ∀ i, X i ⟶ Y i) {t : Fee V}
    (hf : ∀ i, (f i).Fits 1)
    (h : ∀ i, (P.π i).Fits t) (k : ∀ i, (Q.ι i).Fits 1) :
    (P.diag Q f).Fits t := by
  unfold diag desc
  exact Hom.Fits.sum _ _ (fun i => by
    simpa using (h i).comp ((hf i).comp (k i)))

end BSD.SharedCat.Parts

namespace BSD.P3.Raw
open P4 Pin SharedCat

variable {C : Context}

namespace Sheet
variable (D : Sheet C) (a : Spokes)

@[instance_reducible]
def house : FAb ⥤ Wide (Place ℚ) (Curr C) where
  obj := D.wide a
  map := D.coeff a
  map_id := D.coeff_id a
  map_comp := D.coeff_comp a

instance : (D.house a).Additive where
  map_add := D.coeff_add a _ _

abbrev faders (X : Coeff) (p : Nat.Primes) (n : ℕ) :
    Parts (fun _ : X.ι => D.wide a (flake p n)) (D.wide a (X.floe p n)) :=
  (Frost.parts X p n).map (D.house a)

abbrev socket (p : Nat.Primes) (n : ℕ) :
    D.wide a (flake p n) ≅ D.music a 1 p n :=
  D.connect a (flake p n)

end Sheet
namespace Cabin.Covers

variable {b : Cabin C} {D : Sheet C} {a : Spokes} (h : b.Covers D a)
variable (A : Primary) (c : ℝ) (p : Nat.Primes) (n : ℕ)

def gantry : D.wide a (A.obj.floe p n) ≅ D.deck a A c p n :=
  (D.faders a A.obj p n).diagIso (h.lanes A c p n) (fun _ => D.socket a p n)

lemma gantry_fits : (h.gantry A c p n).hom.Fits 1 :=
  (D.faders a A.obj p n).fits_diag (h.lanes A c p n) _
    (fun _ => D.fits_connect_hom a _) (fun _ => D.coeff_fits a _) (h.chime_fits A c p n)

lemma gantry_inv_fits : (h.gantry A c p n).inv.Fits (Wide.Fee.shift (debit A c p n)) :=
  (h.lanes A c p n).fits_diag (D.faders a A.obj p n) _
    (fun _ => D.fits_connect_inv a _) (h.hush_fits A c p n) (fun _ => D.coeff_fits a _)

@[reassoc] lemma gantry_column (j) :
    D.coeff a (Frost.column A.obj p n j) ≫ (h.gantry A c p n).hom =
      (D.socket a p n).hom ≫ h.chime A c p n j :=
  (D.faders a A.obj p n).ι_diag (h.lanes A c p n) (fun _ => (D.socket a p n).hom) j

end Cabin.Covers
end BSD.P3.Raw

end OAI.NumberTheory.BirchSwinnertonDyer
