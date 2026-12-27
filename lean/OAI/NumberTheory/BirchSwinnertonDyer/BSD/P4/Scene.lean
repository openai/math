module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TreeWireValid

/-!
# Geometry for the window calculations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat

namespace WX.WireBox

variable {C : Context} {W : WX C} (x : W.WireBox)

/-- The section cell. -/
abbrev secE (a : W.Cap) := (x.boxE a).sec

/-- Sections of a marked slot. -/
abbrev secR (v : W.Plc) (a : W.Cap) (t : W.Depth) := (x.boxR v a t).sec

/-- The band cell. -/
abbrev secB (v : W.Plc) (k l : W.Depth) := (x.boxB v k l).sec


variable {a b : W.Cap} (v : W.Plc) {k l m k' l' : W.Depth}

/-- Restriction geometry of inclusion. -/
lemma refinesE (ab : a ≤ b) : (x.boxE a).Refines (x.boxE b) :=
  (.shift_mono (.refl _) (OrderHomClass.monotone x.pole ab))

lemma refinesER (t) (ab : a ≤ b) : (x.boxE a).Refines (x.boxR v b t) :=
  (x.refinesE ab).cut_right _

/-- Increase (including away increases) at fixed mark length. -/
lemma refinesR (t) (ab : a ≤ b) : (x.boxR v a t).Refines (x.boxR v b t) :=
  (x.refinesE ab).cut _


lemma cap_sub_mark (ha : v.get a = -k) (l) :
    a - v.single (max (l-k) 0) = v.set a (-(max l k)) := by
  rw [Places.set_eq,ha, show -max l k - -k = -(max l k - k) by abel,
    sup_sub, sub_self, Places.single_neg, sub_eq_add_neg a]

lemma d_sub_mark (ha : v.get a = -k) (l) :
    (x.boxE a).d - (x.mark v (l-k)).val =
      x.base.d + x.pole (v.set a (-(max l k))) := by
  rw [← cap_sub_mark v ha l,map_sub,boxE_d,add_sub_assoc]
  rfl

/-- Restriction geometry for band operations. -/
lemma refines_mark (ab : a ≤ b) (ha : v.get a = -k) (hb : v.get b = -k')
    (hl : l' ≤ l) :
    (x.boxR v a (l-k)).Refines (x.boxR v b (l'-k')) := by
  have hk : k' ≤ k := neg_le_neg_iff.mp (by rw [← ha,← hb]; exact v.get_mono ab)
  apply (x.refinesE ab).cut_of
  rw [d_sub_mark _ _ ha,d_sub_mark _ _ hb]
  exact add_le_add le_rfl (OrderHomClass.monotone _ (v.set_mono ab
    (neg_le_neg (sup_le_sup hl hk))))

lemma refinesB (hk : k' ≤ k) (hl : l' ≤ l) :
    (x.boxB v k l).Refines (x.boxB v k' l') :=
  x.refines_mark v (by simp [hk]) (v.get_single _) (v.get_single _) hl


lemma sub_mark (ha : v.get a = -k) (h : k ≤ l) :
    (x.boxE (v.set a (-l))) = (x.boxE a).shift (-(x.mark v (l-k)).val) := by
  exact Box.ext rfl rfl (by
    rw [Box.shift_d, ← sub_eq_add_neg, d_sub_mark _ _ ha, sup_eq_left.mpr h, boxE_d])

/-- Geometry for bump exactness. -/
lemma segmentE (ha : v.get a = -k) (h : k ≤ l) :
    (x.boxE (v.set a (-l))).Segment (x.boxE a) (x.boxR v a (l-k)) := by
  rw [x.sub_mark v ha h]
  exact .insert _ _ (.refl _) (.refl _) (.refl _)

lemma segmentR (ha : v.get a = -k) (hk : k ≤ l) (hl : l ≤ m) :
    (x.boxR v (v.set a (-l)) (m-l)).Segment (x.boxR v a (m-k)) (x.boxR v a (l-k)) := by
  have e : x.mark v (m-k) = x.mark v (l-k) + x.mark v (m-l) := by
    rw [show m-k = (l-k) + (m-l) by abel]
    exact W.pin_add _ _ (sub_nonneg.mpr hk) (sub_nonneg.mpr hl)
  rw [boxR,boxR,e,x.sub_mark v ha hk]
  exact .shrink _ _ _ (.refl _) (.refl _) (.refl _)

/-- Geometry for band exactness. -/
lemma segmentB (hk : k ≤ l) (hl : l ≤ m) :
    (x.boxB v l m).Segment (x.boxB v k m) (x.boxB v k l) := by
  have h := x.segmentR v (v.get_single _) hk hl
  rw [Places.set_single] at h
  exact h


variable {x v}

lemma Valid.blankE (h : x.Valid) (a) : (x.boxE a).Blank := h.blank

lemma Valid.blankB (h : x.Valid) (v k l) : (x.boxB v k l).Blank := (h.band ..).blank

lemma Valid.blankR (h : x.Valid) (v a t) : (x.boxR v a t).Blank := by
  have g := h.blankB v 0 t
  simpa only [boxR_tray,boxB_tray,sub_zero] using g

end WX.WireBox

namespace TreeWireData

variable (X : TreeWireData)

/-- Address of the common target in the read operation. -/
def readCell (v : Place ℚ) (k l : ℝ) (a : Wide.Pole (Place ℚ)) : TCell :=
  (X.cellE (a ⊔ Finsupp.single v (-k))).cut (X.mark v k l)

end TreeWireData

namespace WX.WireBox
variable {C : Context} {W : WX C} (x : W.WireBox)
variable (v : W.Plc) (k l : W.Depth) (a : W.Cap)

/-- Common target in the read operation. -/
abbrev readBox := x.boxR v (a ⊔ v.single (-k)) (l-k)

lemma read_get (hk : k ≤ -v.get a) :
    v.get (a ⊔ v.single (-k)) = -k := by
  rw [Places.get_sup,Places.get_single,sup_eq_right]
  exact neg_le_neg_iff.mp (by simpa only [neg_neg])

lemma refines_readE : (x.boxE a).Refines (x.readBox v k l a) :=
  x.refinesER v _ le_sup_left

lemma refines_readB : (x.boxB v k l).Refines (x.readBox v k l a) :=
  x.refinesR v _ le_sup_right


variable {x} {X : W.α → TreeWireData}

lemma Shows.addr_read (h : x.Shows X) (i) :
    (x.readBox v k l a).addr i = (X i).readCell (v i) (k i) (l i) (a i) := by
  rw [readBox,boxR, Box.cut_addr,h.addrE,h.mark]
  rfl


section Const

variable {Y : TreeWireData}

lemma Shows.const_high (h : x.Shows (fun _ => Y))
    {p : Wide.Pole (Place ℚ)} (hp : Y.High p) :
    x.High (Ctrl.const _ p) :=
  (h.high _).mpr fun _ => hp

lemma Shows.const_low (h : x.Shows (fun _ => Y))
    {p : Wide.Pole (Place ℚ)} (hp : Y.Low p) :
    x.Low (Ctrl.const _ p) :=
  (h.low _).mpr fun _ => hp

end Const
end WX.WireBox
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
