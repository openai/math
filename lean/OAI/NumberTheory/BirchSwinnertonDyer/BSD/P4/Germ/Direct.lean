module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Extract
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.GermTint
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Germ.Height
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameBasic

/-!
# Seeds from a direct catalog model

* Direct wire and marker rigs from the catalog when given the word.
  Marker agrees with germ rig if the model has `BleachHas`
  through the corresponding duration.
* Range criterion for zero-baton certificates.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Germ
open P2 Log SharedCat Short ShelfSpot

variable {R : Realization} [R.World]
variable {α : Type} {b : Budget α} {B : α → AxBlock ℝ Unit} {w : α → Wrd Unit}
variable {x y : OTb b Unit} {s m l t : Cut (Ctrl b.u ℝ)}

variable {M : ModelPlan} {n : ℕ∞} {C : Catalog R M n} {p : Boot C b B w}

structure Direct (C : Catalog R M n) (b : Budget α) (B : α → AxBlock ℝ Unit)
    (w : α → Wrd Unit) : Prop where
  ok : M.OK n b B w

namespace Direct

variable (h : Direct C b B w)
include h

lemma slot : (C.station b B).Slot [] w :=
  Panel.safe_nil.slot C h.ok

lemma pinSlot (t : Cut (Ctrl b.u ℝ)) :
    (C.station b B).Slot (pinPanel t).cuts w :=
  (safe t).slot C h.ok

abbrev wire (x : OTb b Unit) : Rig (saw R b B) (Wire R B w x) :=
  h.slot.seatRig .nil x

abbrev pin (x : OTb b Unit) (t : Cut (Ctrl b.u ℝ)) : Rig (saw R b B) (Pin R B w x t) :=
  (h.pinSlot t).seatRig (pinPanel t) x

abbrev cost : Ctrl b.u ℝ := h.ok.margin ()

lemma hot (hw : h.cost ≤ x.width ()) : (C.station b B).HotSeat w x .nil := by
  refine ⟨h.slot, (C.frame h.ok).toInertia.concentrated ?_⟩
  have hn : x.Null := by rintro ⟨⟩ ⟨⟩; simp
  exact hn.wideWith_iff.mpr (fun _ => hw)

lemma wire_repr (hw : h.cost ≤ x.width ()) : (h.wire x).Represented :=
  (h.hot hw).represented

lemma wire_zero (hw : x.width () ≤ -h.cost) : IsZero (h.wire x).rep :=
  let hg := (C.frame h.ok).toInertia.ge_one_of_width hw
  ((CochainComplex.isGE_iff _ _).mp hg 0 (by decide)).isZero_homology.of_iso (Γzero _ _).symm

lemma pin_repr (x : OTb b Unit) (t : Cut (Ctrl b.u ℝ)) : (h.pin x t).Represented :=
  ((safe t).warm_all C h.ok (armed t)).represented

lemma lift (x : OTb b Unit) (t : Cut (Ctrl b.u ℝ)) :
    (h.wire x).Lift (h.pin x t) (read R B w x t) :=
  (ShelfSpot.step R B (rd () x t)).lift h.slot (h.pinSlot t)

lemma lsm (hw : h.cost ≤ x.width ()) (hd : x.width () + h.cost ≤ t.val) :
    (h.wire x).LSM (h.pin x t) (read R B w x t) :=
  (bar_cut (sub_add_cancel x _)).stripe.lsm (h.hot hw) (h.pinSlot t)
    (h.wire_zero (by
      erw [width_sub x t]; rwa [sub_le_iff_le_add', ← sub_eq_add_neg, le_sub_iff_add_le]))

lemma lse (hd : t.val + h.cost ≤ x.width ()) :
    (h.wire x).LSE (h.pin x t) (read R B w x t) :=
  ((bar_cut (sub_add_cancel x _)).stripe.rig_split
    (h.hot (by erw [width_sub x t]; exact le_sub_iff_add_le'.mpr hd)) h.slot (h.pinSlot t)).2

variable (p : Boot C b B w)
variable (hb : (C.station b B).BleachHas)
variable {c : α → ℝ} (hc : Bound.Lin b.u c) (ha : ∀ j, (w j).All (WW.Bleaching () (c j)))

include hb hc ha

lemma same (hs : Slate c t.val) (x : OTb b Unit) : (h.pin x t).Same (p.rig x t) := by
  have hg : (pinPanel t).Guard (archMark () t) :=
    Panel.guard_mem (by simp [pinPanel,iarch_eq])
  have l : (h.pin x t).LIso (p.seatRig x t) (wipeIso R B w x t) :=
    C.lIso_read hb hc (safe t) hg hs (h.pinSlot t) ha (p.hot x t).slot x
  simpa [Rig.Same] using l.trans (p.lIso x t).symm

lemma cert (sm : s ≤ m) (ml : m ≤ l) (sl : Slate c l.val)
    (short : (h.wire x).LSE (h.pin x s) (read R B w x s))
    (mid : (h.wire x).LSM (h.pin x m) (read R B w x m)) :
    Nonempty (Cert p 0 x s m l) :=
  let e := (h.wire x).lIso_refl
  of_split sm ml
    (short.replace e (h.same p hb hc ha (sl.of_le (sm.trans ml)) x))
    (mid.replace e (h.same p hb hc ha (sl.of_le ml) x))
    ((h.lift x l).replace e (h.same p hb hc ha sl x))

lemma cert_of_range {g : ℝ} (hg : h.cost ≤ hc.mult g)
    {a : Ctrl b.u ℝ} (r : Range (-g) g c a s m l) :
    Nonempty (Cert p 0 (iheft () a) s m l) := by
  apply h.cert p hb hc ha r.sm r.ml r.bound (h.lse ?_) (h.lsm ?_ ?_)
  · rw [width_iheft]
    refine (add_le_add le_rfl hg).trans (fun j => ?_)
    change s.val j + g * Real.exp (c j) ≤ a j
    rw [← le_sub_iff_add_le, sub_eq_add_neg, ← neg_mul]
    exact r.short j
  · rw [width_iheft]; exact hg.trans (fun j => r.lower_symm j)
  · rw [width_iheft]
    exact (add_le_add le_rfl hg).trans (fun j => r.detect j)

end Direct

end BSD.P4.Germ

end OAI.NumberTheory.BirchSwinnertonDyer
