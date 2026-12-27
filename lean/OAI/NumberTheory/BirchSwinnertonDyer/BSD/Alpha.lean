module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Tinge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pin.Frost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchSector.Rep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchSector.Place
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchWeight

/-!
# The effective matrix as a root label

The corrected sector rotation at an archimedean place.
On changing root this sees two transports:
* Gaussian reflection on output
* full rotation on input.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Opposite

namespace BSD.P4.Pin
open Common P3.Raw P2 ArchSector

abbrev arch : Place ℚ := .infinite ratInf
abbrev rainbow := PlaceOver arch
abbrev sector (t : rainbow) := (toPlace.symm t).gal

variable (X : Coeff) (p : Nat.Primes) (n : ℕ)

abbrev alpha (t : rainbow) := (X.ice p n).spin (sector t)

lemma lc_alpha : IsLocallyConstant (alpha X p n) :=
  (X.ice p n).lc_spin.comp_continuous <|
    continuous_subtype_val.comp toPlace.symm.continuous

lemma sector_origin (g : GQ) : sector (g • PlaceOver.origin arch) = (ofRep g).gal := by
  rw [← toPlace_ofRep,sector, Homeomorph.symm_apply_apply]

lemma alpha_rotate (g g' : GQ) :
    alpha X p n (g • PlaceOver.origin arch) ≫ (X.ice p n).spin (reflect (g'/g)) =
    (X.ice p n).spin (g'/g) ≫ alpha X p n (g' • PlaceOver.origin arch) := by
  rw [alpha,alpha, ← FRep.spin_mul, ← FRep.spin_mul, sector_origin,sector_origin,
    ofRep_div]

lemma alpha_rc (j k) (t) :
    entry (unit₀ p n) (Frost.column X p n j ≫ alpha X p n t ≫ Frost.row X p n k) =
      red p n (X.act p (sector t) k j) := by
  rw [entry_comp, Frost.column_one, entry_comp,alpha,Frost.spin_vector,Frost.row_vector]
  simp

variable {n} in
lemma alpha_thaw (t) {m} (u : op n ⟶ op m) :
    alpha X p n t ≫ X.thaw p u = X.thaw p u ≫ alpha X p m t :=
  FRep.spin_comm _ _

lemma alpha_floe (t) {Y} (f : X ⟶ Y) :
    alpha X p n t ≫ f.floe p n = f.floe p n ≫ alpha Y p n t :=
  FRep.spin_comm _ _

end BSD.P4.Pin

namespace BSD.P3.Raw.Sheet
open P4 Pin P2 Common ArchSector

variable {C : Context} (D : Sheet C) (a : Wheel C (.laur arch))
variable (X : Coeff) (p : Nat.Primes) (n : ℕ)

abbrev aurora := D.tint a (alpha X p n)

variable {n} in
@[reassoc] lemma aurora_thaw {m} (u : op n ⟶ op m) :
    D.aurora a X p n ≫ (D.V a).map (X.thaw p u) =
      (D.V a).map (X.thaw p u) ≫ D.aurora a X p m :=
  D.tint_map_eq a (lc_alpha _ _ _) (lc_alpha _ _ _) (fun _ => alpha_thaw ..)

@[reassoc] lemma aurora_floe {Y} (f : X ⟶ Y) :
    D.aurora a X p n ≫ (D.V a).map (f.floe p n) =
      (D.V a).map (f.floe p n) ≫ D.aurora a Y p n :=
  D.tint_map_eq a (lc_alpha _ _ _) (lc_alpha _ _ _) (fun _ => alpha_floe ..)

variable {D a} {E : Sheet C} {b : Wheel C (.laur arch)}

def MonoRise (x y : Spokes) (g : GQ) : Prop :=
  ∀ z : Paint, Good y z →
    let r := z y.root * (z x.root)⁻¹
    (X.ice p n).spin r = (X.ice p n).spin g ∧ gaussChar r = gaussChar g

@[reassoc] lemma aurora_move (i : D ≤ E) (j : a.val ≤ b.val)
    {g} (e : MonoRise X p n a.val b.val g) :
    D.aurora a X p n ≫ (move i (le_refl _) j).app _ ≫ (E.V b).map ((X.ice p n).spin (reflect g)) =
    (move i (le_refl _) j).app _ ≫ (E.V b).map ((X.ice p n).spin g) ≫ E.aurora b X p n := by
  refine tint_move_map (lc_alpha _ _ _) (lc_alpha _ _ _) i j _ _ ?_
  intro z hz
  obtain ⟨t,r⟩ := e z hz
  have q : reflect (z b.val.root / z a.val.root) = reflect g := by
    rw [reflect,reflect,div_eq_mul_inv,r]
  rw [← q,← t, ← div_eq_mul_inv]
  exact alpha_rotate ..

end BSD.P3.Raw.Sheet

end OAI.NumberTheory.BirchSwinnertonDyer
