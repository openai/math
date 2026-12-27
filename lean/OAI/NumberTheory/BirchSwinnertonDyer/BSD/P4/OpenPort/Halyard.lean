module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Ready
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LESCarry


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort
open _root_.CategoryTheory CategoryTheory Limits BSD.P3.Paired BSD.SharedCat

universe v
variable {S : Set Nat.Primes} {C D : Type*} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [Category* D] [Abelian D]

/-- A linear stage for the coefficient action on realized
cohomology. Factor by `send` (in the construction: send each
coefficient to its star system) then `get` (take cohomology of
formal face complexes). Designated pairs of arrows must give long
exact sequences there. -/
structure Yard (M : Entries S ⥤ Pair C ℤ) (H : C ⥤ D) [H.Additive]
    (A : Type) [Category.{v} A] [Preadditive A] [Linear ℂ A] where
  send : Entries S ⥤ A
  surj : Function.Surjective send.obj
  send_add : send.Additive
  get (n : ℤ) : A ⥤ D
  get_add (n) : (get n).Additive
  carry {x y z : Entries S} (f : x ⟶ y) (g : y ⟶ z) :
    Coeff.Designated f.hom.hom g.hom.hom → CarriesLES get (send.map f) (send.map g)
  iso (n : ℤ) (x : Entries S) : (coho H n).obj (M.obj x) ≅ (get n).obj (send.obj x)
  natural (n) {x y} (z : ℂ) (f : x ⟶ y) :
    (coho H n).map (z • M.map f) ≫ (iso n y).hom =
      (iso n x).hom ≫ (get n).map (z • send.map f)

attribute [instance] Yard.get_add Yard.send_add

def Halyard (M : Entries S ⥤ Pair C ℤ) (H : C ⥤ D) [H.Additive] : Prop :=
  ∃ (A : Type) (_ : Category.{v} A) (_ : Preadditive A) (_ : Linear ℂ A),
    Nonempty (Yard M H A)

theorem Halyard.les {M : Entries S ⥤ Pair C ℤ} {H : C ⥤ D} [H.Additive]
    (h : Halyard M H) {x y z : Entries S} (f : x ⟶ y) (g : y ⟶ z)
    (d : Coeff.Designated f.hom.hom g.hom.hom) :
    Nonempty (LES (fun i => (coho H i).map (M.map f)) (fun i => (coho H i).map (M.map g))) := by
  obtain ⟨A,_,_,_,⟨r⟩⟩ := h
  obtain ⟨s,_⟩ := r.carry f g d
  have e (i) {x y} (f : x ⟶ y) :
      (r.iso i x).symm.hom ≫ (coho H i).map (M.map f) =
        (r.get i).map (r.send.map f) ≫ (r.iso i y).symm.hom := by
    rw [Iso.symm_hom, Iso.symm_hom, Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    simpa only [one_smul] using r.natural i 1 f
  exact ⟨s.ofIso (fun i => (r.iso i x).symm) (fun i => (r.iso i y).symm)
    (fun i => (r.iso i z).symm) (fun i => e i f) (fun i => e i g)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort
