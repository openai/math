module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Stage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.Octave
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.Wharf
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull

/-!
# Compact reference lattices on residues
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.Cloth

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category Subobject
open P2 Rec Depth SharedCat

variable {R : Realization} (p : Nat.Primes)
  {r : Radii} {X : ℤ → Shore R} (L : Loom r X)

abbrev rack := (ridge L).image (keel R p).rev

variable {L} {u : Profile} {E : Envelope L u} (c : E.Good) {t : ℝ}

variable (ht : r.ν ≤ t)

abbrev cloth := (E.trim ht).coat.raiseStrong ((c.trim ht).core.potent _)

def seam (i : ℤ) : (cloth c ht).lane i ≅ ((ridge L).slot t).lane i :=
  raiseIso _ ((c.trim ht).lane.potent i) ((c.trim ht).lane_inv.potent i)

def drape (i : ℤ) : (cloth c ht).term i ≅ ((ridge L).slot t).term i :=
  raiseIso _ (((c.trim ht).term (L.easy_slot _)).potent i)
    (((c.trim ht).term_inv (L.easy_slot _)).potent i)

/-- Reference lattice at a finite cutoff. -/
def refAt (i : ℤ) :
    Subobject ((keel R p).rev.obj (((ridge L).slot t).lane i)) :=
  ((keel R p).wt _).push ((keel R p).rev.map (seam c ht i).hom)

def ref : Rotor (rack p L) := fun t =>
  if ht : r.ν ≤ t then refAt p c ht else fun _ => (keel R p).wt _

lemma ref_eq : ref p c t = refAt p c ht := _root_.dite_eq_left ht

lemma drape_dia (i : ℤ) :
    (drape c ht i).hom = (cloth c ht).dia _ (fun j => (seam c ht j).hom) i := by
  apply viaForget
  rw [Slots.map_dia]
  rfl

private lemma sober (i : ℤ) : (keel R p).Sober ((cloth c ht).sum i).fixed :=
  (obeys R p).sober ((c.trim ht).int.sum i)

lemma plate_eq (i : ℤ) :
    plate (ref p c) t i = ((keel R p).wt _).push ((keel R p).rev.map (drape c ht i).hom) := by
  rw [plate, ref_eq p c ht, drape_dia, Slots.map_dia, (sober p c ht i).wt_bin]
  exact (BinSum.push_map ..).symm

lemma close (t : ℝ) :
    Adic.Close p bill (ref p c t) (fun i => (keel R p).wt (((ridge L).slot t).lane i)) := by
  by_cases ht : r.ν ≤ t
  · rw [ref_eq p c ht]
    have l : (keel R p).Safe bill (fun i => (seam c ht i).hom) :=
      (obeys R p).safe_charge (c.trim ht).lane
    have r : (keel R p).Safe bill (fun i => (seam c ht i).inv) :=
      (obeys R p).safe_charge (c.trim ht).lane_inv
    refine ⟨l, (r.bounded.lighter.push (fun i => (keel R p).rev.map (seam c ht i).hom)).mono_left
      (fun i => ?_)⟩
    rw [← push_comp, ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id, push_id]
  · rw [ref, _root_.dite_eq_right ht]
    exact Adic.Close.refl ..

lemma lie (t : ℝ) : ref p c t 0 = (keel R p).wt (((ridge L).slot t).lane 0) := by
  by_cases ht : r.ν ≤ t
  · have l := ((c.whole_lie_inv ht).comp (L.whole_lie _)).congr
        (by rw [assoc, Iso.inv_hom_id, comp_id] :
          _ = ((E.trim ht).laneIso 0).hom)
    have r := ((L.whole_lie_inv _).comp (c.whole_lie ht)).congr
        (by rw [Iso.inv_hom_id_assoc] :
          _ = ((E.trim ht).laneIso 0).inv)
    have r' : ((keel R p).wt _).push ((keel R p).rev.map (seam c ht 0).inv) ≤ (keel R p).wt _ :=
      (obeys R p).integral r.integral
    rw [ref_eq p c ht, refAt]
    refine le_antisymm ((obeys R p).integral l.integral) (le_trans ?_ (push_mono _ r'))
    rw [← push_comp, ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id, push_id]
  · rw [ref, _root_.dite_eq_right ht]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.Cloth
