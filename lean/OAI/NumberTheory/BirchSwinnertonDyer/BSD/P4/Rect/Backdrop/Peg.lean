module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Anchor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Over
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.StarPilot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Over
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Valid.Support
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Fetch

/-!
# Gauge implementation lemmas

On available stars, the step and reading in `Tenor` use the
integral layer and its rational pilot, at the actual bottom endpoint.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
open _root_.CategoryTheory CategoryTheory Limits
open P3.Stars

namespace Backdrop
open Wide Log

variable {C : Context} (D : Backdrop C) (Y : Primary)
variable {s : Scene} (hs : Here C s.face)

abbrev track : Calm C.R := (D.ribbon_valid hs).calm Y
abbrev drive : (D.track Y hs).QPilot := (D.ribbon_valid hs).pilot Y

variable (I : Slab)

theorem literal {q} (h : q = I.bottom) :
    D.stepZ Y s I = (D.track Y hs).step q I.hi := by
  subst q
  exact D.morning Y s hs I

def key {q} (h : q = I.bottom) :
    D.step Y s I ≅ (payQ C).obj ((D.track Y hs).step q I.hi) :=
  eqToIso (congrArg (payQ C).obj (D.literal Y hs I h))

@[reassoc] theorem see_key {q} (h : q = I.bottom) (le : q ≤ I.hi)
    (c) {a} (ha : (D.wide Y s c).High a) :
    D.see Y s I c ha ≫ (D.key Y hs I h).hom =
    ((D.drive Y hs).read le).atE c ha := by
  subst q
  exact D.morning_see Y s hs I c ha

theorem literal_lo :
    D.stepZ Y s I = (D.track Y hs).step I.lo I.hi := by
  rw [D.literal Y hs I rfl]
  exact congrArg (fun b => b.K)
    ((D.track Y hs).berth'_eq (Raw.pack _) I.bottom_hi)


include hs
theorem literal_zero (hle : I.hi ≤ I.lo) : IsZero (D.step Y s I) := by
  apply (payQ C).map_isZero
  change IsZero (D.stepZ Y s I)
  rw [D.literal_lo Y hs]
  exact XTide.isZero_layer _ _ hle


@[reassoc] theorem peg_inc (c) {a b}
    (ha : (D.wide Y s c).High a) (hab : a ≤ b) :
    (payQ C).map ((D.wide Y s c).inc ha hab) ≫ D.see Y s I c (ha.mono hab)
    = D.see Y s I c ha := by
  rw [← cancel_mono (D.key Y hs I rfl).hom,Category.assoc,
    see_key _ _ _ _ _ I.bottom_hi,see_key _ _ _ _ _ I.bottom_hi]
  exact ((D.drive Y hs).read I.bottom_hi).inc_atE c ha hab

abbrev summit {c d} (e : c ≤ d) {a} (ha : (D.wide Y s c).High a)
    (hb : (D.wide Y s d).High a) :
    (payQ C).obj ((D.wide Y s c).E a) ⟶ (payQ C).obj ((D.wide Y s d).E a) :=
  (payQ C).map ((D.track Y hs).alpha e ha hb)

@[reassoc] theorem summit_see {c d} (e : c ≤ d) {a} (ha : (D.wide Y s c).High a)
    (hb : (D.wide Y s d).High a) :
    D.summit Y hs e ha hb ≫ D.see Y s I d hb = D.see Y s I c ha := by
  rw [← cancel_mono (D.key Y hs I rfl).hom,Category.assoc,
    see_key _ _ _ _ _ I.bottom_hi,see_key _ _ _ _ _ I.bottom_hi]
  rw [summit,← Tide.push_alpha]
  exact ((D.drive Y hs).read I.bottom_hi).alpha_atE e ha hb

@[reassoc] theorem peg_mu {q} (h : q = I.bottom) (c) {a b}
    (ha : (((D.deed Y s c).minus q I.hi Y.height).wide C).High a)
    (hb : (D.wide Y s c).High b)
    (allow : ((D.deed Y s c).mu C q I.hi Y.height).Allows a b) :
    (payQ C).map (((D.deed Y s c).mu C q I.hi Y.height).onE ha hb allow) ≫
    D.see Y s I c hb = 0 := by

  subst q
  rw [← cancel_mono (D.key Y hs I rfl).hom,Category.assoc,
    see_key _ _ _ _ _ I.bottom_hi,zero_comp]
  exact (D.ribbon_valid hs).mu_pilot Y I.bottom_hi c ha hb allow

theorem peg_bottom {a} (ha : (D.wide Y s I.bottom).High a) : D.see Y s I I.bottom ha = 0 := by
  rw [← cancel_mono (D.key Y hs I rfl).hom,see_key _ _ _ _ _ I.bottom_hi,zero_comp]
  exact (D.drive Y hs).lo I.bottom_hi ha

theorem peg_zero {c} (hc : c ≤ I.lo) {a} (ha : (D.wide Y s c).High a) :
    D.see Y s I c ha = 0 := by
  rcases le_total I.hi I.lo with he|he
  · exact (D.literal_zero Y hs I he).eq_of_tgt _ _
  obtain ⟨b,hb,ab⟩ := (D.wide Y s I.bottom).exists_high_ge a
  rw [← D.peg_inc Y hs I c ha ab,
    ← D.summit_see Y hs I (d := I.bottom) (le_min hc (hc.trans he)) (ha.mono ab) hb,
    D.peg_bottom Y hs I hb, comp_zero, comp_zero]


omit hs in
private theorem castKey {R : Type} [Ring R] {A B Z Z' : Raw R}
    {f : A ⟶ B} {g : B ⟶ Z} {g' : B ⟶ Z'} {S : Subring R}
    (e : Z = Z') (eqn : g ≫ (eqToIso e).hom = g')
    (o : g'.over S) (s : ∃ w : Splitting f g', w.Over S) :
    g.over S ∧ ∃ w : Splitting f g, w.Over S := by
  subst Z'
  change g ≫ 𝟙 _ = g' at eqn
  rw [Category.comp_id] at eqn
  subst g'
  exact ⟨o,s⟩


theorem peg_upper {q} (h : q = I.bottom) (le : q ≤ I.hi)
    {a} (ha : (D.wide Y s q).High a) (hb : (D.wide Y s I.hi).High a) :
    (D.see Y s I I.hi hb).over (C.inBlockQ (D.foot s.face)) ∧
    ∃ w : Splitting (D.summit Y hs le ha hb) (D.see Y s I I.hi hb),
      w.Over (C.inBlockQ (D.foot s.face)) :=
  castKey _ (D.see_key Y hs I h le I.hi hb)
    ((D.ribbon_valid hs).upper_over Y (D.drive Y hs) le hb)
    ((D.ribbon_valid hs).upper_splits_over Y (D.drive Y hs) le ha hb)


theorem peg_splits {q r} (le : q ≤ r) {a}
    (ha : (D.wide Y s q).High a) (hb : (D.wide Y s r).High a) :
    ∃ w : Splitting ((payQ C).map ((Ribbon.res C (D.deed Y s q) (D.deed Y s r)).onE ha hb
      ((Ribbon.primary_le_fits (D.ribbon_valid hs) le Y).refl _)))
      (D.see Y s ⟨q,r⟩ r hb), w.Over (C.inBlockQ (D.foot s.face)) :=
  (D.peg_upper Y hs ⟨q,r⟩ (min_eq_left le).symm le ha hb).2


end Backdrop
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
