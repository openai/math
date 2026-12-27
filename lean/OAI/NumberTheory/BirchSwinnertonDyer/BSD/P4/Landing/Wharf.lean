module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Colonnade
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.Gauge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.Seal

/-!
# Full readings and reference lattices
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Category Limits Subobject
open BSD.SharedCat

namespace BSD.P4.Landing

open Local Rec

variable {C : Type*} [Category C] [Abelian C]
  [HasLimitsOfShape ℕᵒᵖ C] [HasColimitsOfShape ℝ C]
  [HasExactColimitsOfShape ℝ C] [SubobjectComplete C]
  {p : Nat.Primes} {R : Stack C}

structure Bugle (H : CochainComplex C ℤ) (U : ∀ i, Slot p (H.X i)) (r : Reactor R)
    extends Buoy H U where
  readout : toBuoy.netC ⟶ r.arcade

variable {H : CochainComplex C ℤ} {U : ∀ i, Slot p (H.X i)}
  {r : Reactor R} {a l s t : ℝ}

def Bugle.read (b : Bugle H U r) (s t : ℝ) (i : ℤ) :
    ((U i).U s 0 : C) ⟶ (R.slot t).term i :=
  b.set s i ≫ b.readout.f i ≫ R.survey t i

abbrev Rotor (R : Stack C) :=
  ∀ s i, Subobject ((R.slot s).lane i)

def plate (w : Rotor R) (s : ℝ) (i : ℤ) :
    Subobject ((R.slot s).term i) :=
  ((R.slot s).sum i).subobj (w s (i-1)) (w s i)

def slipper (w : Rotor R) (s : ℝ) :=
  Function.update (plate w s) 0 ⊥

structure Wharf (H : CochainComplex C ℤ) (U : ∀ i, Slot p (H.X i)) (r : Reactor R)
    (a l : ℝ) extends Bugle H U r where
  base : R.base ≤ a
  gain : a + R.gain ≤ l
  ref : Rotor R
  ref_pull {s t : ℝ} (h : a ≤ s) (st : s ≤ t) (i) :
    plate ref s i = (plate ref t i).pull (R.slide s t i)
  stage {s : ℝ} (h : a ≤ s) (i) :
    toBugle.read s s i ≫ R.enter s i = toBugle.set s i ≫ readout.f i
  detect {s t : ℝ} (h : a ≤ s) (st : s ≤ t) (i) :
    pull (toBugle.read t t i) (imageSubobject (R.slide s t i)) =
      imageSubobject (ofLE _ _ ((U i).mono st 0))
  high {s t : ℝ} (h : a ≤ s) (st : s ≤ t) (i) :
    imageSubobject (R.slide s t i) ⊔ plate ref t i =
      imageSubobject (R.slide s t i) ⊔ imageSubobject (toBugle.read t t i)

namespace Buoy
variable (b : Buoy H U)

omit [HasExactColimitsOfShape ℝ C] [HasColimitsOfShape ℝ C] [SubobjectComplete C] in
@[reassoc] lemma inc_set (st : s ≤ t) (i) :
    ofLE _ _ ((U i).mono st 0) ≫ b.set t i = b.set s i :=
  ofLE_comp_ofLE ..

omit [HasExactColimitsOfShape ℝ C] [HasColimitsOfShape ℝ C] [SubobjectComplete C] in
lemma set_mono (i) : Monotone (fun t => imageSubobject (b.set t i)) := by
  intro s t h
  dsimp only
  rw [← b.inc_set h, image_comp]
  exact push_le_image ..

omit [HasExactColimitsOfShape ℝ C] [HasColimitsOfShape ℝ C] in
lemma union (i) : ⨆ s, imageSubobject (b.set s i) = ⊤ := by
  apply push_injective (b.net i).arrow
  simp only [push_iSup, ← image_comp, set, ofLE_arrow, push_arrow_top]
  simp only [imageSubobject_mono, mk_arrow]
  exact (b.net_eq _).symm

end Buoy

namespace Wharf
attribute [reassoc] stage
variable (w : Wharf H U r a l)

include w
lemma al : a ≤ l := (le_add_of_nonneg_right R.gain_nonneg).trans w.gain

lemma pull_enter (h : a ≤ s) (i) :
    pull (w.readout.f i) (imageSubobject (R.enter s i)) =
      imageSubobject (w.set s i) := by
  apply le_antisymm
  · rw [← inf_top_eq (a := pull ..), ← w.union i, inf_iSup_of_monotone (w.set_mono i)]
    refine iSup_le fun t => ?_
    rcases le_total t s with ts | st
    · exact le_trans _root_.inf_le_right (w.set_mono i ts)
    · rw [inf_comm, ← push_pull, ← pull_comp, ← w.stage (h.trans st), ← R.slide_enter i st,
        image_comp, pull_comp, pull_push_of_mono, w.detect h st, ← image_comp, w.inc_set st]
  · rw [← push_le_iff_le_pull, ← image_comp, ← w.stage h, image_comp]
    exact push_le_image ..

def seed (i : ℤ) : Subobject (r.arcade.X i) :=
  push (R.enter a i) (slipper w.ref a i)

abbrev frame := shoal r.arcade w.seed

def store (i : ℤ) : Subobject (r.arcade.X i) :=
  w.frame i ⊔ imageSubobject (w.readout.f i)

lemma store_sub : r.arcade.IsSub w.store := by
  refine .mkUp fun i => MapsTo.sup_left_iff.mpr ⟨((shoal_sub _ _) i _).mono_right le_sup_left, ?_⟩
  rw [MapsTo, ← image_comp, w.readout.comm, image_comp]
  exact le_trans (push_le_image ..) le_sup_right

lemma frame_le (ls : l ≤ s) (i) :
    w.frame i ≤ imageSubobject (R.enter s i) := by
  refine shoal_le r.arcade w.seed (fun j => imageSubobject (R.enter s j))
    (fun j => ?_) (fun j => ?_) i
  · rw [seed, ← R.slide_enter j (w.al.trans ls), push_comp]
    exact push_le_image ..
  · rw [seed, MapsTo, ← push_comp, r.enter_d j w.base (w.gain.trans ls), push_comp]
    exact push_le_image ..

def lat (s : ℝ) (i : ℤ) : Subobject ((R.slot s).term i) :=
  (w.store i).pull (R.enter s i)

lemma enter_lat (ls : l ≤ s) (i) :
    push (R.enter s i) (w.lat s i) =
      w.frame i ⊔ imageSubobject (w.set s i ≫ w.readout.f i) := by
  rw [lat, push_pull, store, sup_comm, ← inf_sup_assoc_of_le _ (w.frame_le ls i), sup_comm,
    inf_comm, ← push_pull, w.pull_enter (w.al.trans ls), image_comp]

lemma lat_eq (ls : l ≤ s) (i) :
    w.lat s i = (w.frame i).push (R.survey s i) ⊔ imageSubobject (w.read s s i) := by
  have e := congrArg (push (R.survey s i)) (w.enter_lat ls i)
  rw [← push_comp, R.enter_survey, R.slide_id, push_id, push_sup, ← image_comp, assoc] at e
  exact e

lemma lat_pull (h : s ≤ t) (i) :
    w.lat s i = (w.lat t i).pull (R.slide s t i) := by
  rw [lat, lat, ← pull_comp, R.slide_enter i h]

lemma shadow (ls : l ≤ s) (st : s ≤ t) (i) :
    imageSubobject (R.slide s t i) ⊔ plate w.ref t i =
      imageSubobject (R.slide s t i) ⊔ w.lat t i := by
  have e : push (R.survey t i) (w.frame i) ≤ imageSubobject (R.slide s t i) :=
    (push_mono _ (w.frame_le ls i)).trans (by rw [← image_comp, R.enter_survey])
  rw [w.high (w.al.trans ls) st i, w.lat_eq (ls.trans st), ← sup_assoc,
    sup_eq_left.mpr e]

lemma store_union (i) : w.store i = ⨆ s, push (R.enter s i) (w.lat s i) := by
  refine (R.iSup_inf_enter (w.store i)).symm.trans (iSup_congr fun s => ?_)
  rw [lat, push_pull, inf_comm]

end Wharf
end BSD.P4.Landing

end OAI.NumberTheory.BirchSwinnertonDyer
