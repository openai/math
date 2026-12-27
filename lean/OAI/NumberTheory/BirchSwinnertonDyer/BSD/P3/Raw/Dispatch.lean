module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Decode
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Seed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Tape

/-!
# Actual scalar comparison in finite frames

One may compute the raw section operations, at any finite coefficient,
in terms of the local actual recordings (studio) at *any* covering cabin.
Here are the formulas, including clearing poles in star moves and
reading finite bands, with compatibility for comparable slots.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Raw.Cabin

open P2 P4

variable {C : Context} {b : Cabin C} {a a' : Spokes} {D E : Sheet C}

/-! Rectangle -/

@[reassoc] lemma Room.rect_increase (h : b.Room D) (h' : b.Room E)
    (d : D ≤ E) (M) :
    (h.rectSec M).hom ≫ (Sheet.inc d).app _ =
      b.res M (b.cover_mono d) ≫ (h'.rectSec M).hom := by
  exact h.rect_increaseImpl h' d M

@[reassoc] lemma Room.rect_coeff (h : b.Room D) {M N : FAb} (f : M ⟶ N) :
    (h.rectSec M).hom ≫ D.W.map f.hom =
      (b.cover D).map (b.change f) ≫ (h.rectSec N).hom := by
  exact h.rect_coeffImpl f

namespace Covers

variable (h : b.Covers D a) (h' : b.Covers E a') (M : FAb)

/-! Meromorphic sends -/

lemma mono_send (o) : Mono (h.send M o) := by
  exact h.mono_sendImpl M o

lemma send_image (o) :
    imageSubobject (h.send M o) = (D.wide a M).cap o := by
  exact h.send_imageImpl M o

@[reassoc] lemma send_coeff {M N : FAb} (f : M ⟶ N) (o) :
    h.send M o ≫ (D.coeff a f).mapTotal =
      (b.upper D a o).map (b.change f) ≫ h.send N o := by
  exact h.send_coeffImpl f o

include h h' in
/-- Move kills old cuts in target slot. -/
lemma receives (s : a ≤ a') : b.Receives M a a' := by
  exact h.receivesImpl h' M s

/-- Compare arbitrary meromorphic tops across a moving face, even root
change, as soon as the actual twists are comparable. -/
@[reassoc] lemma send_shift (d : D ≤ E) (s : a ≤ a')
    {o o'} (t : b.top D a o ≤ b.top E a' o') :
    h.send M o ≫ (D.shift E a a' M).mapTotal =
      ((h.receives h' M s).upper t).res ≫ h'.send M o' := by
  exact h.send_shiftImpl h' M d s t

@[reassoc] lemma res_send {o o'} (e : o ≤ o') :
    b.res M (b.upper_mono D a e) ≫ h.send M o' = h.send M o := by
  have hs := h.send_shift h M le_rfl le_rfl ((b.top_le D a _ _).mpr e)
  rw [Sheet.shift_refl _ h.valid, Wide.Hom.mapTotal_id, Category.comp_id] at hs
  exact hs.symm

lemma mono_sendPage : Mono (h.sendPage M) := by
  have := h.mono_send M 0
  have := isIso_page_upper (b := b) (D := D) (a := a) M
  rw [sendPage_def]; infer_instance

lemma sendPage_image :
    imageSubobject (h.sendPage M) = (D.wide a M).cap 0 := by
  have := isIso_page_upper (b := b) (D := D) (a := a) M
  rw [sendPage_def, imageSubobject_iso_comp, send_image]

@[reassoc] lemma sendPage_shift (d : D ≤ E) (s : a ≤ a') :
    h.sendPage M ≫ (D.shift E a a' M).mapTotal =
      ((h.receives h' M s).page d).res ≫ h'.sendPage M := by
  have t : b.top D a 0 ≤ b.top E a' 0 := by simpa using b.rect_mono d
  rw [sendPage_def, Category.assoc, h.send_shift h' M d s t, sendPage_def,
    Folio.Sends.res_comp_assoc, Folio.Sends.res_comp_assoc]

open Common

omit h in
lemma res_cover_page :
    b.res M (b.cover_le_page D a) =
      (Γmap (SharedCat.QSlot.π (b.X M) (b.spokes a))).app (b.rect D) :=
  Folio.Sends.res_of_proj _

/-- Supply from wiring is by slot projection. -/
@[reassoc] lemma seed :
    (h.room.rectSec M).hom ≫ D.trigger a M =
      b.res M (b.cover_le_page D a) ≫ h.sendPage M := by
  exact h.seedImpl M

/-! Reading marked slots -/

variable (v : Place ℚ)

@[reassoc] lemma tape_coeff {M N : FAb} (f : M ⟶ N) (k l) :
    (h.tape M v k l).hom ≫ ((D.coeff a f).localMap v).app
        ((D.coeff_fits a f v).refl k) ((D.coeff_fits a f v).refl l) =
      (b.slice D a v k l).map (b.change f) ≫ (h.tape N v k l).hom := by
  exact h.tape_coeffImpl v f k l

@[reassoc] lemma tape_tr {k l k' l'} (hk : k' ≤ k) (hl : l' ≤ l) :
    (h.tape M v k l).hom ≫ ((D.wide a M).band v).tr hk hl =
      b.res M (b.slice_anti D a v hk hl) ≫ (h.tape M v k' l').hom := by
  exact h.tape_trImpl M v hk hl

/-- With single pole at v, the Laurent expansion through the jet
is precisely restriction onto marked slots. -/
lemma read (k : ℝ) :
    ∃ f : b.val M (b.upper D a (Finsupp.single v (-k))) ⟶ ((D.wide a M).band v).J k,
      f ≫ ((D.wide a M).band v).jetι k =
        h.send M _ ≫ (D.wide a M).expand v ∧
      ∀ l, f ≫ ((D.wide a M).band v).jetπ k l =
        b.res M (b.upper_slice D a v k l) ≫ (h.tape M v k l).hom := by
  exact h.readImpl M v k

/-- Marked restriction whenever
* the old mark (plus top increase) kills target-marked slot,
* both endpoint transfers are depth-allowed.

Includes same-root case with fixed endpoints (see
`reads_same`) and positive-depth prefix with sharp guard
(see `reads_guard`, together with `Pass.allows_depth` in Travel).
-/
@[reassoc] lemma tape_shift (d : D ≤ E) (s : a ≤ a')
    {k l k' l' : ℝ} (r : b.Reads M D E a a' v k l k' l')
    (hk : ((D.shift E a a' M).localMap v).Allows k k')
    (hl : ((D.shift E a a' M).localMap v).Allows l l') :
    (h.tape M v k l).hom ≫ ((D.shift E a a' M).localMap v).app hk hl =
      (r.sends (h.receives h' M s)).res ≫ (h'.tape M v k' l').hom := by
  exact h.tape_shiftImpl h' M v d s r hk hl

open Rx

-- keep source cabin cover as argument for uniform API with tape_shift;
-- sufficient conditions, not minimizing hypotheses
lemma reads_guard :
    (h : b.Covers D a) → (h' : b.Covers E a') → (M : FAb) → (v : Place ℚ) →
    (d : D ≤ E) → (s : a ≤ a') → (ne : a.root ≠ a'.root) →
    {l l' : ℝ} → (hl : 0 ≤ l) → (hl' : 0 ≤ l') →
    (g : Guards (ofSeam (a'.spoke a.root).profile.transpose)
      (ofX (l' • Pole.atBase v)) (l • Pole.atBase v)) →
    b.Reads M D E a a' v 0 l 0 l' :=
  fun _ h' M v d s ne _ _ hl hl' g => h'.reads_guardImpl M v d s ne hl hl' g

end Covers

lemma page_eq_cover (b : Cabin C) (D : Sheet C)
    (e : a.face = {a.root}) : b.page D a = b.cover D := by
  simp [page,cover,b.spokes_eq_nil a e]


end BSD.P3.Raw.Cabin

namespace BSD.P3.Raw.Sheet
open P4 Common

/-- At a vertex, wire = regular cap. -/
lemma vertex_cap {C : Context} (D : Sheet C) {a : Spokes} (ha : Valid C a)
    (e : a.face = {a.root}) (M : FAb) :
    Mono (D.trigger a M) ∧ imageSubobject (D.trigger a M) = (D.wide a M).cap 0 := by
  obtain ⟨b,h⟩ := (Cabin.eventually_covers D ha).exists
  have := h.mono_sendPage M
  have : IsIso (b.res M (b.cover_le_page D a)) :=
    P2.Folio.Sends.res_iso _ (P2.Folio.sends _ (b.page_eq_cover D e).le)
  have q : D.trigger a M =
      (h.room.rectSec M).inv ≫ b.res M (b.cover_le_page D a) ≫ h.sendPage M := by
    rw [← h.seed M,Iso.inv_hom_id_assoc]
  rw [q]
  exact ⟨inferInstance, by rw [imageSubobject_iso_comp, imageSubobject_iso_comp, h.sendPage_image]⟩

end BSD.P3.Raw.Sheet

end OAI.NumberTheory.BirchSwinnertonDyer
