module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Section
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CellDress
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TCell.OriginAccess

/-!
# Readiness in singleton windows

Test regularity and concentration on every singleton cover of a cell.
Good cells thereby have raw coordinates over their own support.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat
open _root_.CategoryTheory CategoryTheory Limits

namespace TCell

variable (X : TCell) (C : Context) (s : Set ℝ)

lemma ready_iff :
    X.Ready C s ↔
      ∀ {W : WX C} {i}, W.Covers s i →
        ∀ x : W.Box, x.addr i = X → x.Sound := by
  rw [ready_eq]; rfl

lemma dark_iff :
    X.Dark C s ↔
      ∀ {W : WX C} {i}, W.Covers s i →
        ∀ x : W.Box, x.addr i = X → x.Blank ∧ IsZero x.sec := by
  rw [dark_eq]; rfl

variable {X C s}

lemma Ready.good (h : X.Ready C s) (hb : C.Block s) (hf : X.Fits C.R.ref s) :
    X.Good C s := by
    refine ⟨hb,hf,h,?_⟩
    rw [raw_eq]
    exact (Origin.projective X C s).property.over


lemma good (hb : C.Block s) (hf : X.Fits C.R.ref s)
    (h : ∀ {W : WX C} {i}, W.Covers s i →
        ∀ x : W.Box, x.addr i = X → x.Sound) :
    X.Good C s :=
  ((ready_iff ..).mpr h).good hb hf

lemma Good.sound (h : X.Good C s) {W : WX C} {i} (c : W.Covers s i)
    {x : W.Box} (e : x.addr i = X) :
    x.Sound :=
  (ready_iff ..).mp h.ready c x e

lemma Good.exists_sound (h : X.Good C s) {W : WX C} {i} (c : W.Covers s i) :
    ∃ x : W.Box, x.addr i = X ∧ x.Sound :=
  have e := W.addr_pack i c.one X (h.fits.mono c.subset)
  ⟨_,e,h.sound c e⟩

lemma good_of_exists (hb : C.Block s)
    (h : ∀ {W : WX C} {i}, W.Covers s i →
        ∃ x : W.Box, x.addr i = X ∧ x.Sound) :
    X.Good C s := by
  apply good hb
  · obtain ⟨x,e,_⟩ := h (WX.covers_basis hb)
    simpa only [WX.range_basis,e] using x.fits ()
  · intro W i c x ex
    obtain ⟨y,ey,hy⟩ := h c
    exact hy.same (.of_addr c.one (ey.trans ex.symm))

lemma dark_of_exists
    (h : ∀ {W : WX C} {i}, W.Covers s i →
      ∃ x : W.Box, x.addr i = X ∧ x.Blank ∧ IsZero x.sec) :
    X.Dark C s := by
  refine (dark_iff ..).mpr ?_
  intro W i c x ex
  obtain ⟨y,ey,hy,hz⟩ := h c
  have e : y.Same x := .of_addr c.one (ey.trans ex.symm)
  exact ⟨hy.same e.toSame,WX.Box.isZero_same e hz⟩

lemma Good.mono (h : X.Good C s) {t : Set ℝ} (e : s ⊆ t) (ht : C.Block t) :
    X.Good C t :=
  good_of_exists ht fun c => h.exists_sound (c.mono e)

end TCell
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
