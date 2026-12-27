module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.SectionMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WireBox.Records.Lifted
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Inverted

/-!
# Comparison of two wire boxes sharing a tray

When the degree increase admits division (slide), paying a given
guard pole, the map on sections admits an inverse up to paying
that pole. Both composites are natural enlargements.
-/

@[expose] public section
noncomputable section

/-!
## Inverting a restriction of Wide systems, paying a shift

Test on individual pairs of caps; no naturality requirement.
Given strict f : X → Y, writing fₐ for the induced section map at a jointly high a:

* For each such a, some enlargement of sections at X factors
  through fₐ (guaranteeing it mono).
* And enlargement at Y always lifts through f at the target cap,
  provided we pay shift g and the target is high at X.

This gives iso; the inverse has fee shift g.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Wide

open _root_.CategoryTheory CategoryTheory

variable {V : Type} {C : Type*} [Category* C] [Preadditive C]
variable {X Y : Wide V C} {f : X ⟶ Y} {g : Pole V}

/-- Strict injection test and lifting after shift. -/
structure Returnable (f : X ⟶ Y) (g : Pole V) : Prop where
  fits : f.Fits 1
  fee : 0 ≤ g
  anchor {a} (hx : X.High a) (hy : Y.High a) :
    ∃ b, ∃ ab : a ≤ b, ∃ z, f.onE hx hy (fits.refl _) ≫ z = X.inc hx ab
  lift {a b} (hy : Y.High a) (hx : X.High b) (pay : a + g ≤ b)
      (ab : a ≤ b) :
    ∃ z, z ≫ f.onE hx (hy.mono ab) (fits.refl _) = Y.inc hy ab

namespace Returnable

variable {a b : Pole V} (h : Returnable f g)
include h

lemma mono (hx : X.High a) (hy : Y.High a) : Mono (f.onE hx hy (h.fits.refl _)) := by
  obtain ⟨b, ab, z, e⟩ := h.anchor hx hy
  have := X.mono_inc hx ab
  constructor
  intro _ k l eq
  rw [← cancel_mono (X.inc hx ab), ← e, ← Category.assoc, eq, Category.assoc]

lemma le (pay : a + g ≤ b) : a ≤ b := (le_add_of_nonneg_right h.fee).trans pay

def back (hy : Y.High a) (hx : X.High b) (pay : a + g ≤ b) : Y.E a ⟶ X.E b :=
  (h.lift hy hx pay (h.le pay)).choose

lemma back_onE (hy : Y.High a) (hx : X.High b) (pay : a + g ≤ b) :
    h.back hy hx pay ≫ f.onE hx (hy.mono (h.le pay)) (h.fits.refl _) =
    Y.inc hy (h.le pay) :=
  (h.lift hy hx pay (h.le pay)).choose_spec

variable [Nontrivial V]

lemma natural {a' b'} (hy : Y.High a) (hx : X.High b)
    (aa : a ≤ a') (bb : b ≤ b')
    (p : a + g ≤ b) (q : a' + g ≤ b') :
    Y.inc hy aa ≫ h.back (hy.mono aa) (hx.mono bb) q =
      h.back hy hx p ≫ X.inc hx bb := by
  have := h.mono (hx.mono bb) ((hy.mono aa).mono (h.le q))
  rw [← cancel_mono (f.onE (hx.mono bb) ((hy.mono aa).mono (h.le q)) (h.fits.refl _)),
    Category.assoc, back_onE, Category.assoc, Hom.inc_onE,
    ← Hom.onE_inc _ _ (hy.mono (h.le p)) (h.fits.refl _) bb, ← Category.assoc,
    back_onE, Data.inc_inc, Data.inc_inc]

def sectionMap : SectionMap Y X (Fee.shift g) where
  app hy hx pay := h.back hy hx (by rwa [Fee.shift_pay] at pay)
  natural hy hx aa bb _ _ := h.natural hy hx aa bb _ _

def inverse : Y ⟶ X := h.sectionMap.hom

lemma inverse_fits : h.inverse.Fits (Fee.shift g) := h.sectionMap.fits

lemma inverse_back (hy : Y.High a) (hx : X.High b) (pay : a + g ≤ b) :
    h.inverse.onE hy hx (h.inverse_fits.allows (by rwa [Fee.shift_pay])) = h.back hy hx pay :=
  h.sectionMap.onE _ _ (by rwa [Fee.shift_pay])

lemma inverse_eq (hy : Y.High a) (hx : X.High b) (pay : a + g ≤ b)
    (z : Y.E a ⟶ X.E b)
    (hz : z ≫ f.onE hx (hy.mono (h.le pay)) (h.fits.refl _) = Y.inc hy (h.le pay)) :
    z = h.inverse.onE hy hx (h.inverse_fits.allows (by rwa [Fee.shift_pay])) := by
  rw [h.inverse_back _ _ pay]
  have := h.mono hx (hy.mono (h.le pay))
  rw [← cancel_mono (f.onE hx (hy.mono (h.le pay)) (h.fits.refl _)), hz, back_onE]

lemma right : h.inverse ≫ f = 𝟙 Y := by
  refine Hom.ext_E _ _ (fun a => ?_)
  obtain ⟨c, hy, ac⟩ := Y.exists_high_ge a
  obtain ⟨b, hx, pay⟩ := X.exists_high_ge (c + g)
  have p := h.inverse_fits.allows (a := c) (b := b) (by rwa [Fee.shift_pay])
  refine ⟨c, b, ac, hy, hy.mono (h.le pay), p.comp (h.fits.refl _), .id Y (h.le pay), ?_⟩
  rw [← Hom.onE_onE _ hx _ p (h.fits.refl _), Hom.onE_id _ _ (h.le pay),
    h.inverse_back _ _ pay, back_onE]

lemma left : f ≫ h.inverse = 𝟙 X := by
  refine Hom.ext_E _ _ (fun a => ?_)
  obtain ⟨c₀, hx₀, ac₀⟩ := X.exists_high_ge a
  obtain ⟨c, hy, cc⟩ := Y.exists_high_ge c₀
  have hx := hx₀.mono cc
  obtain ⟨b, hb, pay⟩ := X.exists_high_ge (c + g)
  have p := h.inverse_fits.allows (a := c) (b := b) (by rwa [Fee.shift_pay])
  refine ⟨c, b, ac₀.trans cc, hx, hb, (h.fits.refl _).comp p, .id X (h.le pay), ?_⟩
  have := h.mono hb (hy.mono (h.le pay))
  rw [← Hom.onE_onE _ hy _ (h.fits.refl _) p, Hom.onE_id _ _ (h.le pay),
    h.inverse_back _ _ pay,
    ← cancel_mono (f.onE hb (hy.mono (h.le pay)) (h.fits.refl _)),
    Category.assoc, back_onE, Hom.onE_inc, Hom.inc_onE]

end Returnable

end BSD.P4.Wide

/-!
## Ferry
-/

namespace BSD.P4.WX

open _root_.CategoryTheory CategoryTheory P2 SharedCat
open scoped Cut
variable {C : Context} {W : WX C}

private lemma res_eq_map {t : W.Tray} {a b : W.T} (r : (t.box a).Refines (t.box b)) :
    r.hom = (Γ t.slot).map (homOfLE r.d) :=
  r.sends.hom_eq_map

private lemma ferry_sec_aux {t : W.Tray} {a b a' b' d : W.T} {p : Cut W.T}
    (r : (t.box a).Refines (t.box b)) (r' : (t.box a').Refines (t.box b'))
    (s : (t.box a).Refines (t.box a')) (s' : (t.box b).Refines (t.box b'))
    (slide : Sat.Slides t.slot d p)
    (ab : a + p ≤ b) (ab' : a' + p ≤ b') (pay : b + d ≤ a') :
    ∃ z, r.hom ≫ z = s.hom ∧ z ≫ r'.hom = s'.hom := by
  have h : Sat.Slides (Γ t.slot) d p := slide.map (sections W.I _)
  rw [res_eq_map, res_eq_map, res_eq_map, res_eq_map]
  exact ⟨_, h.inverted.left_app ab pay, h.inverted.right_app pay ab'⟩

namespace WireBox

/-- Degree difference on a common tray is divisible with guard cost. -/
def Ferry (x y : W.WireBox) (g : W.Cap) : Prop :=
  x.base.toTray = y.base.toTray ∧
    ∃ p : Cut W.T, x.base.d + p = y.base.d ∧
      Sat.Slides x.base.slot (x.pole g - p) p

variable {x y : W.WireBox} (r : x.Refines y) {a b g : W.Cap}

lemma ferry_sec (h : x.Ferry y g) (pay : a + g ≤ b) (ab : a ≤ b) :
    ∃ z, (r.boxE a).hom ≫ z = (x.refinesE ab).hom ∧
      z ≫ (r.boxE b).hom = (y.refinesE ab).hom := by
  obtain ⟨tray, p, e, slide⟩ := h
  have eq (c : W.Cap) : (x.boxE c).d + p = (y.boxE c).d := by
    rw [boxE_d, boxE_d, add_right_comm, e, pole, r.root, pole]
  have le : (y.boxE a).d + (x.pole g - p) ≤ (x.boxE b).d := by
    rw [← eq, add_assoc, add_sub_cancel, boxE_d, boxE_d, add_assoc, ← map_add]
    exact add_le_add le_rfl ((W.pole_le ..).mpr pay)
  have s := y.refinesE ab
  obtain ⟨⟨t, d⟩, _⟩ := y
  change _ = t at tray
  subst t
  exact ferry_sec_aux (t := x.base.toTray) (a := (x.boxE a).d) (a' := (x.boxE b).d)
    (r.boxE a) (r.boxE b) (x.refinesE ab) s slide (eq _).le (eq _).le le

end WireBox

end BSD.P4.WX

/-!
## Returning across a ferry

Carry the local slot inverse through dresses, obtaining first a pointwise
returnable restriction, then the fact that its inverse lifts.
-/

namespace BSD.P4.WX.WireBox.Records

open _root_.CategoryTheory CategoryTheory Wide

variable {C : Context} {W : WX C} {x y : W.WireBox} {X Y : W.α → TreeWire C}
variable (u : x.Records X) (v : y.Records Y) (r : x.Refines y)
    {g : W.Cap} (n : (0 : W.Cap) ≤ g) (h : x.Ferry y g)

include u v r

section
variable {a b : W.Cap} (i : W.α)

private lemma across
    (ay : (Y i).wide.High (a i)) (bx : (X i).wide.High (b i))
    (ab : a ≤ b)
    {z : (y.boxE a).sec ⟶ (x.boxE b).sec}
    (t : z ≫ (r.boxE b).hom = (y.refinesE ab).hom) :
    ((v.seesE a i ay).send (u.seesE b i bx) z) ≫
      ((X i).res (Y i)).onE bx (ay.mono (ab i)) ((u.fits v r i).refl _) =
    (Y i).wide.inc ay (ab i) := by
  erw [← u.send_onE v r (show b ≤ b from le_rfl),
    ← Box.SeesG.send_comp]
  erw [t]
  exact v.send_inc ab i ay

include h

private lemma back
    (ay : (Y i).wide.High (a i)) (ax : (X i).wide.High (a i))
    (pay : a + g ≤ b) (ab : a ≤ b) :
    ∃ z, ((X i).res (Y i)).onE ax ay ((u.fits v r i).refl _) ≫ z =
      (X i).wide.inc ax (ab i) := by
  obtain ⟨z, t, _⟩ := ferry_sec r h pay ab
  refine ⟨(v.seesE a i ay).send (u.seesE b i (ax.mono (ab i))) z, ?_⟩
  erw [← u.send_onE v r (show a ≤ a from le_rfl), ← Box.SeesG.send_comp, t]
  exact u.send_inc ab i ax
end

include n h

lemma returnable (i : W.α) : Returnable ((X i).res (Y i)) (g i) where
  fits := u.fits v r i
  fee := n i
  anchor {a} ax ay := by
    let A := P2.Ctrl.const W.b.u a
    have le : A ≤ A + g := le_add_of_nonneg_right n
    exact ⟨_, le i, u.back v r h i ay ax le_rfl le⟩
  lift {a b} ay bx pay ab := by
    let A := P2.Ctrl.const W.b.u a
    let B := (A + g) ⊔ P2.Ctrl.const W.b.u b
    have eq : B i = b := sup_eq_right.mpr pay
    have e : A ≤ B := le_sup_of_le_left (le_add_of_nonneg_right n)
    obtain ⟨z, _, t⟩ := ferry_sec r h le_sup_left e
    revert bx ab
    rw [← eq]
    intro bx _
    exact ⟨_, u.across v r i ay bx e t⟩

lemma lifts_inverse {a b : W.Cap} (ay : y.High a) (bx : x.High b)
    (pay : a + g ≤ b)
    (ret : ∀ i, Returnable ((X i).res (Y i)) (g i))
    (ok : ∀ i, (ret i).inverse.Allows (a i) (b i)) :
    ∃ z, (v.capturesE a ay).Lifts (u.capturesE b bx) z
      (fun i => (ret i).inverse.onE ((v.high _).mp ay i) ((u.high _).mp bx i) (ok i)) := by
  have ab := (le_add_of_nonneg_right n).trans pay
  obtain ⟨z, _, t⟩ := ferry_sec r h pay ab
  exact ⟨z, fun i => (ret i).inverse_eq _ _ (pay i) _ (u.across v r i _ _ ab t)⟩

end BSD.P4.WX.WireBox.Records

end OAI.NumberTheory.BirchSwinnertonDyer
