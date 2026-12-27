module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Capacity
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Label
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Digits

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

/-!
# Digit balls on the rectangle groups
-/

namespace BSD.P2.Realization

open Probe RAb Stone Privacy
open P3 P3.CoeffMod

variable (R : Realization)
variable {D E : R.Rect} {m n : ℕ}

/-- Box with alphabet `0,...,⌊r⌋₊`, coefficient `ℤ/m`, on the rectangle group. -/
def digitBall (D : R.Rect) (m : ℕ) (r : ℝ) :
    ((R.label D).obj (cyc m)).Part :=
  ((R.field D).mbox R.q.up m ⌊r⌋₊).preimage (R.embed D (cyc m))

variable (D)
variable (m)

lemma embed_image_injective (M : ModuleCat ℤ) :
    Function.Injective (fun a => Part.image a (R.embed D M)) :=
  (show Function.LeftInverse (fun b => Part.preimage b _) _
    from fun _ => Part.preimage_image_of_mono ..).injective

theorem digitBall_image (r : ℝ) :
    (R.digitBall D m r).image (R.embed D (cyc m)) = (R.field D).mbox R.q.up m ⌊r⌋₊ := by
  rw [digitBall, Part.image_preimage, inf_eq_right]
  exact box_le_group (S := R.field D) _

theorem digitBall_top (r : ℝ) :
    R.digitBall D m r =
      ((⊤ : R.B.up.Privacy).mbox R.q.up m ⌊r⌋₊).preimage (R.embed D (cyc m)) := by
  apply R.embed_image_injective D (cyc m)
  dsimp only
  rw [Part.image_preimage, inf_comm, digitBall_image]
  exact box_eq_inf_group (R.q_le_field D) _

variable {D} in
theorem preimage_digitBall (r : ℝ) (f : D ⟶ E) :
    (R.digitBall E m r).preimage ((R.labelDiagram (cyc m)).map f) = R.digitBall D m r := by
  rw [digitBall_top, ← Part.preimage_comp, labelDiagram_embed, digitBall_top]

theorem digitBall_mono : Monotone (R.digitBall D m) :=
  fun _ _ h => Part.preimage_mono _ (mbox_mono _ _ _ (Nat.floor_mono h))

theorem digitBall_small {r : ℝ} (hr : r < 1) : R.digitBall D m r = ⊥ := by
  apply R.embed_image_injective D (cyc m)
  dsimp only
  rw [digitBall_image, Nat.floor_eq_zero.mpr hr, mbox_zero, Part.image_bot]

@[simp] theorem digitBall_neg (r : ℝ) :
    -R.digitBall D m r = R.digitBall D m r := by
  apply R.embed_image_injective D (cyc m)
  dsimp only
  rw [Part.image_neg,digitBall_image,neg_mbox]

theorem digitBall_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    R.digitBall D m s + R.digitBall D m t ≤ R.digitBall D m (s+t) := by
  rw [← Part.image_le_image_iff (R.embed D (cyc m)), Part.image_add,
    digitBall_image,digitBall_image,digitBall_image, ← mbox_add]
  exact mbox_mono _ _ _ (Nat.le_floor (by push_cast; exact add_le_add (Nat.floor_le hs) (Nat.floor_le ht)))

theorem digitBall_large [NeZero m] {r : ℝ} (h : m ≤ ⌊r⌋₊ + 1) :
    R.digitBall D m r = ⊤ := by
  apply R.embed_image_injective D (cyc m)
  dsimp only
  rw [digitBall_image,mbox_large _ _ h,← part_group]; rfl

variable {m}

theorem image_digitBall (r : ℝ) (h : m ∣ n) :
    (R.digitBall D n r).image ((R.label D).map (CoeffMod.cast h)) =
      R.digitBall D m r := by
  apply R.embed_image_injective D (cyc m)
  dsimp only
  rw [← Part.image_comp, label_embed, Part.image_comp, digitBall_image,digitBall_image]
  exact image_mbox _ _ h _

theorem digitBall_ibox (r : ℝ) :
    (R.digitBall D 0 r).image (R.embed D (cyc 0)) = (R.field D).ibox R.q.up ⌊r⌋₊ := by
  rw [digitBall_image, mbox, digits]
  change (R.field D).box R.q.up ((fun x : ℤ => (x:ℤ)) '' _) = _
  simp [ibox]

theorem iSup_digitBall (m : ℕ) :
    ⨆ n : ℕ, R.digitBall D m n = ⊤ := by
  rcases eq_or_ne m 0 with rfl | h
  · apply R.embed_image_injective D (cyc 0)
    dsimp only
    simp only [Part.image_iSup, digitBall_ibox, Nat.floor_natCast]
    exact (iSup_ibox _ _).trans (part_group _ _ _).symm
  · have : NeZero m := ⟨h⟩
    exact top_unique ((R.digitBall_large D m (r := m) (by simp)).ge.trans (le_iSup (fun n : ℕ => R.digitBall D m n) m))

variable {D} {r s : ℝ} {U : R.sat.C}

theorem digitBall_zero (h : m ∣ n) (hm : ⌊r⌋₊ < m)
    {x : (R.label D).obj (cyc n) U} (hx : R.digitBall D n r x)
    (e : (R.label D).map (CoeffMod.cast h) x = 0) : x = 0 := by
  apply (RAb.mono_iff (R.embed D (cyc n))).mp inferInstance U
  simp
  let φ := CoeffMod.cast h
  apply (R.field D).push_zero_on_box
    (φ := φ.hom.toAddMonoidHom) (injOn_digits h hm) hx
  change (R.embed D (cyc n) ≫ R.q.up.push φ.hom.toAddMonoidHom) x = 0
  rw [← label_embed R D φ]
  simp [-label_embed,φ,e]

theorem digitBall_inj (h : m ∣ n) (hr : 0 ≤ r) (hs : 0 ≤ s) (hm : ⌊r+s⌋₊ < m)
    {x y : (R.label D).obj (cyc n) U} (hx : R.digitBall D n r x) (hy : R.digitBall D n s y)
    (e : (R.label D).map (CoeffMod.cast h) x = (R.label D).map (CoeffMod.cast h) y) :
    x = y := by
  rw [← sub_eq_zero]
  apply R.digitBall_zero h hm _ (by simp [e])
  apply Part.mono_mem (R.digitBall_add D n hr hs)
  simpa [sub_eq_add_neg] using Part.mem_sub hx hy

theorem digitBall_reflect (h : m ∣ n) (hr : 0 ≤ r) (hs : 0 ≤ s) (hm : ⌊r+s⌋₊ < m) :
    R.digitBall D n r ⊓
      (R.digitBall D m s).preimage ((R.label D).map (CoeffMod.cast h)) ≤ R.digitBall D n s := by
  rw [← R.image_digitBall D s h]
  rintro U x ⟨hx,h'⟩
  rw [Part.preimage_apply, Part.image_apply] at h'
  apply Part.of_loc
  apply h'.mono
  rintro V a ⟨y,hy,e⟩
  rw [← R.digitBall_inj h hs hr (by rwa [add_comm]) hy ((R.digitBall D n r).res a hx)]
  · exact hy
  · exact e.trans (((R.label D).map (CoeffMod.cast h)).natural _ _)


open scoped ENNReal

/-- Cost of imposing a digit ball on the output. -/
def digitCost (f : R.label D ⟶ R.label E) (m : ℕ) (s t : ℝ) : ℝ≥0∞ :=
  h (R.digitBall D m s) ((R.digitBall E m t).preimage (f.app (cyc m)))

lemma digitCost_mono {r' s' : ℝ} (f : R.label D ⟶ R.label E) (m : ℕ)
    (hr : r ≤ r') (hs : s' ≤ s) :
    R.digitCost f m r s ≤ R.digitCost f m r' s' :=
  h_mono (R.digitBall_mono _ _ hr) (Part.preimage_mono _ (R.digitBall_mono _ _ hs))

lemma digitCost_comp {F : R.Rect} (f : R.label D ⟶ R.label E) (g : R.label E ⟶ R.label F)
    (m : ℕ) (r s t : ℝ) :
    R.digitCost (f ≫ g) m r t ≤ R.digitCost f m r s + R.digitCost g m s t := by
  rw [digitCost, NatTrans.comp_app, Part.preimage_comp]
  exact (h_triangle ..).trans (add_le_add le_rfl (h_preimage_le ..))

lemma digitCost_cast (f : R.label D ⟶ R.label E) (hd : m ∣ n) (r s : ℝ) :
    R.digitCost f m r s = h (R.digitBall D n r)
      (((R.digitBall E m s).preimage ((R.label E).map (CoeffMod.cast hd))).preimage
        (f.app (cyc n))) := by
  rw [digitCost, ← R.image_digitBall D r hd, h_image, ← Part.preimage_comp,
    f.naturality, Part.preimage_comp]

lemma digitCost_dvd (f : R.label D ⟶ R.label E) (hd : m ∣ n) (r s : ℝ) :
    R.digitCost f m r s ≤ R.digitCost f n r s := by
  rw [digitCost_cast R f hd]
  exact h_anti_right _ (Part.preimage_mono _ (Part.image_le_iff.mp (R.image_digitBall E s hd).le))

/-- The integer cost is already detected on the finite reductions. -/
theorem digitCost_eq (f : R.label D ⟶ R.label E) (r s : ℝ) (hs : 0 ≤ s) :
    R.digitCost f 0 r s = ⨆ m, ⨆ _ : 1 < m, R.digitCost f m r s := by
  apply le_antisymm _ (iSup_le fun m => iSup_le fun _ => R.digitCost_dvd f (dvd_zero m) _ _)
  rw [digitCost, ← h_image, ← inf_top_eq ((R.digitBall D 0 r).image (f.app (cyc 0))),
    ← R.iSup_digitBall E 0, inf_iSup_eq, h_iSup]
  refine iSup_le fun k => ?_
  let m := ⌊k+s⌋₊ + 2
  apply le_iSup_of_le m
  apply le_iSup_of_le (show 1 < m by dsimp [m]; omega)
  rw [R.digitCost_cast f (dvd_zero m), ← h_image]
  refine (h_anti_right _ (R.digitBall_reflect (dvd_zero m)
    (Nat.cast_nonneg k) hs (by dsimp [m]; omega))).trans ?_
  rw [h_inf_of_le inf_le_right]
  exact h_mono_left inf_le_left _

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
