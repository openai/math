module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Local.Gel.Emulsion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.PinTurn
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Covers.TurnAccessor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Dissolve
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Local.Gel.Spot

/-!
# Cellwise bounds for turns on a band
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Covers
open _root_.CategoryTheory CategoryTheory P4 Local Gel

variable {C : Context} {D E : Sheet C} {a b : Spokes} {r : Cabin C}
variable (h : r.Covers D a)
variable (A : Primary) (c : ℝ) (p : Nat.Primes) (n : ℕ)

def photo : Dye p (D.hull a A c p n) where
  e i := h.sheen p n (A.pitch c) i.spot
  proj i j := by
    rw [← sheen_mul,i.spot_mul]
    split
    · rfl
    · exact map_zero _
  total := by
    change ∑ i : Gel p, h.sheen p n (A.pitch c) i.spot = _
    rw [← map_sum,sum_spot,sheen_one]

variable (i : Gel p) (k : ℕ)

private lemma photo_eq :
    (h.photo A c p n).e i = h.sheen p n (A.pitch c) i.spot := rfl

lemma photo_res (g : r.Covers E b) (de : D ≤ E) (j : a ≤ b)
    (e : a.root = b.root) {d : ℝ} (w : c ≤ d) :
    (h.photo A c p n).e i ≫ (D.deckRes E a b A c d p n).localMap (.finite p) =
      (D.deckRes E a b A c d p n).localMap (.finite p) ≫ (g.photo A d p n).e i :=
  h.sheen_patch A p n g de j e i.spot w

variable {n} in
lemma photo_melt {m : ℕ} (u : Opposite.op n ⟶ Opposite.op m) :
    (h.photo A c p n).e i ≫ (D.deckMelt a A c p u).localMap (.finite p) =
      (D.deckMelt a A c p u).localMap (.finite p) ≫ (h.photo A c p m).e i :=
  h.sheen_drip (A.pitch c) p u i.spot

lemma photo_comm :
    h.turn A c p n k ≫ (h.photo A c p n).e i =
      (h.photo A c p n).e i ≫ h.turn A c p n k := by
  rw [photo_eq,turn_eq_capstan,capstan_hom, ← sheen_mul, mul_comm, sheen_mul]

private lemma photo_fits (t) : ((h.photo A c p n).e i).Allows t t :=
  (h.sheen_tunes p n (A.pitch c) i.spot).fits.refl t

private lemma photo_drive (d : Pin.Drive p) (u : ∀ q ∈ i.event, d.pow q = k) :
    h.turn A c p n k ≫ (h.photo A c p n).e i =
      (h.windlass p n (A.pitch c) d).hom ≫ (h.photo A c p n).e i := by
  rw [photo_eq,turn_eq_capstan,capstan_hom,windlass_hom,
    ← sheen_mul, ← sheen_mul,i.spot_mist k d u]

lemma photo_gain (t) :
    (h.turn A c p n k ≫ (h.photo A c p n).e i).Allows t
      (t + 0.99*i.η*k * Real.log (p : ℕ)) := by
  rw [photo_drive _ _ _ _ _ _ _ _ (i.long_here k)]
  exact (h.windlass_gain ..).comp (h.photo_fits ..)

lemma photo_loss (t : ℝ) :
    ((h.photo A c p n).e i ≫ inv (h.turn A c p n k)).Allows
      (t + 1.01*i.η*k * Real.log (p : ℕ)) t := by
  have e : (h.photo A c p n).e i ≫ inv (h.turn A c p n k) =
      (h.windlass p n (A.pitch c) (i.short k)).inv ≫ (h.photo A c p n).e i := by
    rw [← cancel_mono (h.turn A c p n k), Category.assoc, IsIso.inv_hom_id, Category.comp_id,
      Category.assoc, ← photo_comm,photo_drive _ _ _ _ _ _ _ _ (i.short_here k), Iso.inv_hom_id_assoc]
  rw [e]
  exact (h.windlass_loss ..).comp (h.photo_fits ..)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Covers
