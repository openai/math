module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Air.LaunchAccess

/-!

# Flight on tones and horizontal identifications

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop
open _root_.CategoryTheory CategoryTheory Log Air

variable {C : Context} {D E : Backdrop C} {Y Z : Primary}
variable {p q : Packet} {P : Pool C} {l : Nat.Primes} {j : ℕ}

@[reassoc] theorem fly_tone (b : D ≤ E) (Y : Primary) (h : Contact Y.height p q)
    (hp : Here C p.face) (hq : Here C q.face) (pos : 0 < j) (le : j ≤ Y.height)
    {u} (hu : Y.Silent l (j-1) u) :
    (fly b Y h).toFinite l ≫ E.tone Y hq l j u =
      D.tone Y hp l j u ≫ (plumb b (h.weaken le).spanway).toFinite l := by
  rw [fly_def]
  exact (soaring b Y h).choose_spec hp hq pos le hu

@[reassoc] theorem send_tone (D : Backdrop C) (g : Y ⟶ Z)
    (hp : Here C p.face) (pos : 0 < j) {u} (hu : Z.Silent l (j-1) u) :
    (D.send g p).toFinite l ≫ D.tone Z hp l j u =
      D.tone Y hp l j ((Primary.dRMap l g).dualMap u) := by
  rw [send_def]
  exact (sending D g p).choose_spec hp pos hu

@[reassoc] theorem fly_tether (b : D ≤ E) (Y : Primary) (h : Contact Y.height p q)
    (hp : Here C p.face) (hq : Here C q.face)
    (ep : Free P (D.foot p.face)) (eq : Free P (E.foot q.face))
    (f : (D.stalk p).Links (E.stalk q))
    (pf : ∀ j, 0 < j → ∀ le : j ≤ Y.height, f j = plumb b (h.weaken le).spanway) :
    fly b Y h ≫ (E.tether Y hq eq).hom =
      (D.tether Y hp ep).hom ≫ (D.stalk p).link (E.stalk q) P Y f := by
  rw [Stem.link_congr _ _ _ _ f (breeze D p E q) pf]
  apply (E.fresh hq eq).row_extQ (E.alive hq) default
  intro j pos le u hu
  unfold Proj.Hom.toFinite
  rw [Functor.map_comp,Category.assoc,E.tether_row Y hq eq pos hu,
    fly_tone b Y h hp hq pos le hu,Functor.map_comp,Category.assoc,
    breeze_pair b Y h hp hq ep eq le,D.tether_row_assoc Y hp ep pos hu]

@[reassoc] theorem send_tether (D : Backdrop C) (g : Y ⟶ Z)
    (hp : Here C p.face) (ep : Free P (D.foot p.face)) :
    D.send g p ≫ (D.tether Z hp ep).hom =
      (D.tether Y hp ep).hom ≫ (D.stalk p).hand P g := by
  apply (D.fresh hp ep).row_extQ (D.alive hp) default
  intro j pos _ u hu
  unfold Proj.Hom.toFinite
  rw [Functor.map_comp,Category.assoc,D.tether_row Z hp ep pos hu,
    D.send_tone g hp pos hu,Functor.map_comp,Category.assoc,
    (D.fresh hp ep).hand_row (D.alive hp) g pos hu]
  exact (D.tether_row Y hp ep pos (hu.comp g)).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop
