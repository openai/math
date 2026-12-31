module

public import OAI.NumberTheory.Langlands.AG.QIdeal.Stamp.Regular
public import OAI.NumberTheory.Langlands.AG.LinePic
public import OAI.NumberTheory.Langlands.AG.FlatDefs
public import OAI.NumberTheory.Langlands.Fpqc
public import OAI.NumberTheory.Langlands.AG.SpaceRed

/-! # Effective Cartier divisors and their line bundles -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space QC

namespace QIdeal

variable {k : Type} [CommRing k] {X Y : Space k}

/-- On schemes: cut out locally by a nonzerodivisor. -/
def Cartier (I : QIdeal X) : Prop :=
  ∀ x : X.Pt, ∃ (A : CommAlgCat.{0} k) (y : X A), IsChart y ∧ x ∈ Set.range (point y) ∧
    ∃ t : A, IsRegular t ∧ I.val y = Ideal.span {t}

/-- Presented by a regular stamp. -/
def Stamped (I : QIdeal X) : Prop :=
  ∃ s : Stamp X, s.Regular ∧ s.ideal = I

lemma Stamped.regular {I : QIdeal X} (h : I.Stamped) (s : Stamp X) (hs : s.ideal = I) :
    s.Regular := by
  obtain ⟨t, ht, e⟩ := h
  exact ht.transfer (hs.trans e.symm)

open Classical in
/-- Class of O(D) for the Cartier divisor defined by I
(arbitrary if not Cartier). -/
def pic (I : QIdeal X) : Pic X :=
  if h : I.Stamped then -h.choose.L.cls else 0

lemma Stamped.pic_eq {I : QIdeal X} (h : I.Stamped) (s : Stamp X) (hs : s.ideal = I) :
    I.pic = -s.L.cls := by
  rw [pic, dite_eq_left h]
  exact congrArg Neg.neg (Line.cls_eq ((h.regular s hs).iso (h.choose_spec.2.trans hs.symm)))

lemma Stamp.Regular.pic_eq {s : Stamp X} (h : s.Regular) :
    s.ideal.pic = -s.L.cls :=
  Stamped.pic_eq ⟨s,h,rfl⟩ s rfl

lemma Stamped.pull_pic {I : QIdeal X} (h : I.Stamped) (f : Y ⟶ X) (hf : (I.pull f).Stamped) :
    Pic.pull f I.pic = (I.pull f).pic := by
  obtain ⟨s,hs,e⟩ := h
  subst I
  rw [hs.pic_eq, hf.pic_eq (s.pull f) rfl]
  rfl

end QIdeal

class CartierAPI : Prop where
  atlas {k : Type} [CommRing k] {U X : Space k} [IsScheme U]
    {p : U ⟶ X} (hp : Flat p) (hs : FpqcSurj p)
    {I : QIdeal X} (hI : (I.pull p).Cartier) : I.Stamped
  scheme {k : Type} [CommRing k] {X : Space k} [IsScheme X]
    {I : QIdeal X} (hI : I.Cartier) : I.Stamped
  dense {k : Type} [CommRing k] {X : Space k} [IsScheme X]
    {I : QIdeal X} (hr : Reduced X) (hf : I.FG) (hp : I.Principal) (hd : Dense I.good) :
    I.Cartier

namespace QIdeal

variable [CartierAPI] {k : Type} [CommRing k] {X : Space k} [IsScheme X]

lemma Cartier.stamped {I : QIdeal X} (h : I.Cartier) : I.Stamped := CartierAPI.scheme h

lemma Stamp.regular_of_dense (s : Stamp X) (hr : Reduced X) (hd : Dense s.ideal.good) :
    s.Regular :=
  (CartierAPI.dense hr s.fg s.principal hd).stamped.regular s rfl

end QIdeal
end OAI.NumberTheory.Langlands.AG
