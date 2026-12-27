module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.Wharf

/-!
# Installation of a stage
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

variable {H : CochainComplex C ℤ} {U : ∀ i, Slot p (H.X i)}
  {r : Reactor R} {a l s t : ℝ}

def balcony (r : Reactor R) (s : ℝ) : r.arcade ⟶ spool r s :=
  CochainComplex.ofHom (R.survey s) fun i => by
    rw [spool_d, r.arcade_d, r.dh_survey]

namespace Wharf
variable (w : Wharf H U r a l)

abbrev stash := w.store_sub.complex
abbrev inclusion : w.stash ⟶ r.arcade := w.store_sub.ι

@[reassoc] lemma d_arrow (i j) :
    w.stash.d i j ≫ (w.store j).arrow = (w.store i).arrow ≫ r.arcade.d i j :=
  (w.inclusion.comm i j).symm

lemma read_factors (i : ℤ) : (w.store i).Factors (w.readout.f i) :=
  image_le_iff.mp le_sup_right

def cross : w.netC ⟶ w.stash :=
  w.store_sub.lift w.readout w.read_factors

@[reassoc] lemma cross_inclusion : w.cross ≫ w.inclusion = w.readout :=
  w.store_sub.lift_ι ..

@[reassoc] lemma cross_arrow (i) : w.cross.f i ≫ (w.store i).arrow = w.readout.f i :=
  factorThru_arrow _ _ (w.read_factors _)

lemma maps (s i) : MapsTo (R.enter s i) (w.lat s i) (w.store i) :=
  push_le_iff_le_pull.mpr le_rfl

def inlet (s i) : (w.lat s i : C) ⟶ w.stash.X i :=
  (w.maps s i).restrict

@[reassoc] lemma inlet_arrow (s i) :
    w.inlet s i ≫ (w.store i).arrow = (w.lat s i).arrow ≫ R.enter s i :=
  (w.maps s i).restrict_arrow

instance (s i) : Mono (w.inlet s i) := mono_of_mono_fac (w.inlet_arrow s i)

lemma image_inlet (s i) :
    imageSubobject (w.inlet s i) = pull (w.store i).arrow (imageSubobject (R.enter s i)) := by
  apply push_injective (w.store i).arrow
  rw [← image_comp, inlet_arrow, image_comp, push_pull, imageSubobject_mono,
    imageSubobject_mono (w.store i).arrow, mk_arrow, mk_arrow, lat, push_pull, inf_comm]

lemma tack (ls : l ≤ s) (i) :
    pull (w.cross.f i) (imageSubobject (w.inlet s i)) = imageSubobject (w.set s i) := by
  rw [w.image_inlet, ← pull_comp, cross_arrow, w.pull_enter (w.al.trans ls)]

lemma image_push_inlet (s i) :
    push (w.store i).arrow (imageSubobject (w.inlet s i)) = push (R.enter s i) (w.lat s i) := by
  rw [← image_comp, inlet_arrow, image_comp, imageSubobject_mono, mk_arrow]

lemma tack_top (ls : l ≤ s) (i) :
    imageSubobject (w.inlet s i) ⊔ imageSubobject (w.cross.f i) = ⊤ := by
  apply push_injective (w.store i).arrow
  rw [push_arrow_top, push_sup, image_push_inlet, ← image_comp, cross_arrow, w.enter_lat ls,
    store, sup_assoc, image_comp]
  exact congrArg (fun x => w.frame i ⊔ x) (sup_eq_right.mpr (push_le_image ..))

lemma ships (ls : l ≤ s) (i) : Epi (w.cross.f i ≫ (imageSubobject (w.inlet s i)).proj) := by
  rw [← image_eq_top_iff]
  apply pull_injective (imageSubobject (w.inlet s i)).proj
  rw [pull_top, image_comp, pull_push, ← pull_bot, pull_proj_bot, w.tack_top ls]

def port (s : ℝ) : w.stash ⟶ spool r s :=
  w.inclusion ≫ balcony r s

@[reassoc] lemma inlet_port (s i) :
    w.inlet s i ≫ (w.port s).f i = (w.lat s i).arrow := by
  change w.inlet s i ≫ (w.store i).arrow ≫ R.survey s i = _
  rw [inlet_arrow_assoc, R.enter_survey, R.slide_id, comp_id]

lemma swing (ls : l ≤ s) (i)
    (h : MapsTo (H.d i (i+1)) ((U i).U s 0) ((U (i+1)).U t 0)) :
    imageSubobject (w.inlet s i ≫ w.stash.d i (i+1)) ≤
      imageSubobject (w.inlet s (i+1)) ⊔ imageSubobject (w.set t (i+1) ≫ w.cross.f (i+1)) := by
  have e : w.set s i ≫ w.netC.d i (i+1) = h.restrict ≫ w.set t (i+1) := by
    rw [← cancel_mono (w.net (i+1)).arrow]
    simp [Buoy.netC, Buoy.set]
  rw [← push_le_push_iff (w.store (i+1)).arrow, push_sup, image_push_inlet, w.enter_lat ls,
    image_comp, ← push_comp]
  rw [d_arrow, push_comp, image_push_inlet, w.enter_lat ls, push_sup, ← image_comp,
    assoc, w.readout.comm, reassoc_of% e, sup_le_iff]
  constructor
  · exact le_trans (shoal_sub _ _ _ _) (le_sup_left.trans le_sup_left)
  · apply le_trans _ le_sup_right
    rw [← image_comp, assoc, cross_arrow, image_comp]
    exact push_le_image ..

lemma swing_low (ls : l ≤ s) (i) {Z : C} (z : Z ⟶ (w.lat s i : C))
    (hz : z ≫ (w.lat s i).arrow ≫ spill R a s i = 0) :
    imageSubobject (z ≫ w.inlet s i ≫ w.stash.d i (i+1)) ≤
      imageSubobject (w.inlet s (i+1)) := by
  simp only [spill, Preadditive.comp_sub, comp_id, sub_eq_zero] at hz
  rw [image_inlet, ← push_le_iff_le_pull, ← image_comp]
  rw [assoc, assoc, d_arrow, inlet_arrow_assoc, reassoc_of% hz,
    R.slide_enter_assoc _ (w.al.trans ls),
    r.enter_d i w.base (w.gain.trans ls)]
  simp only [← assoc]
  rw [image_comp]
  exact push_le_image ..

variable {c : ℝ}
structure Draft (_w : Wharf H U r a l) (c t : ℝ) : Prop where
  lc : l ≤ c
  ct : c ≤ t
  rat (i : ℤ) : IsIso ((p : ℕ) • 𝟙 ((R.slot c).term i))
  shifts (i : ℤ) : MapsTo (H.d i (i+1)) ((U i).U c 0) ((U (i+1)).U t 0)

@[instance_reducible]
def pledge (d : w.Draft c t) : Seal H U (spool r c) c t where
  toBuoy := w.toBuoy
  ct := d.ct
  rat := d.rat
  shifts := d.shifts
  MC := w.stash
  M := w.lat c
  incl := w.inlet c
  pr := w.port c
  cross := w.cross
  incl_pr := w.inlet_port c
  stitch := w.tack d.lc
  pushes := w.ships d.lc
  shift i := w.swing d.lc i (d.shifts i)

lemma boundary (d : w.Draft c t) (s i) :
    (w.pledge d).boundary s i = w.read s c i := by
  change w.set s i ≫ w.cross.f i ≫ (w.store i).arrow ≫ R.survey c i = _
  rw [cross_arrow_assoc]
  rfl

end Wharf
end BSD.P4.Landing

end OAI.NumberTheory.BirchSwinnertonDyer
