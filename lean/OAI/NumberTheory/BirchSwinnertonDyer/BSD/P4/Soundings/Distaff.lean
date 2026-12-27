module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Soundings.Bobbin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Adic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BinSum.BinSum

/-!
# Realizing the paired omission band at p
-/

@[expose] public section
noncomputable section
set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category

namespace BSD.P4.Soundings
open P2 Log P3.Vol P3.Paired

section
variable (R : Realization) (p : Nat.Primes)

abbrev toBand := Lat.evalRaw R.W.actAQ

abbrev toAdic := toBand R ⋙ Lat.adicFunctor _ p

abbrev vat (A : Raw R.W.AQ) : Subobject ((toAdic R p).obj A) :=
  (Subobject.mk (((toBand R).obj A).unitι p) :
    Subobject (((toBand R).obj A).adic p))

end

variable {R : Realization} (s : Soundings) (X : Pair (Shore R) ℤ) (p : Nat.Primes)

abbrev strand (i : ℤ) := (toAdic R p).obj (s.yarn X p i)
abbrev distaff : Sums (s.strand X p) :=
  fun i => (s.skein X p i).image (toAdic R p)

abbrev staple (i : ℤ) : Subobject (s.strand X p i) :=
  vat R p (s.yarn X p i)

variable {s X p}

/-- Actual degree+1 map. -/
abbrev Runs.d (h : s.Runs X p) : ∀ i, (s.distaff X p i).pt ⟶ (s.distaff X p (i+1)).pt :=
  fun i => (toAdic R p).map (h.wind.d (s.skein X p) i)

open Subobject

private lemma across {C : Type*} [Category C] [Abelian C]
    {A B X Y : C} {x : A ⟶ X} {y : B ⟶ Y} [Mono x] [Mono y]
    {f : X ⟶ Y} {g : A ⟶ B} (h : x ≫ f = g ≫ y) :
    MapsTo f (Subobject.mk x) (Subobject.mk y) := by
  rw [mapsTo_iff_factors]
  have : (Subobject.mk x).arrow ≫ f = (underlyingIso x).hom ≫ g ≫ y := by
    rw [← h]
    simp
  rw [this]
  simp
  exact ⟨(underlyingIso x).hom ≫ g, assoc ..⟩

open Shore
variable (p)

private lemma unit_adic {P : Probe} [P.Saturated] {A B : Lat P}
    (f : A ⟶ B) (hf : f.Integral) :
    MapsTo (f.adic p) (Subobject.mk (A.unitι p)) (Subobject.mk (B.unitι p)) :=
  across (Lat.unitι_adic p _ hf)

lemma maps_vat {A B : Raw R.W.AQ} (f : A ⟶ B) (hf : ((toBand R).map f).Integral) :
    MapsTo ((toAdic R p).map f) (vat R p A) (vat R p B) :=
  unit_adic p _ hf

lemma maps_vat_rat {A B : Raw R.A} (f : A ⟶ B) :
    MapsTo ((toAdic R p).map ((rat R).map f)) (vat R p _) (vat R p _) :=
  maps_vat p _ (R.W.integral_evalA f)


variable (s X)

lemma pair_staple (i : ℤ) :
    (s.distaff X p i).subobj (s.staple X p (i-1)) (s.staple X p i) =
      vat R p (s.skein X p i).pt := by
  let q := s.bobbins X p i
  refine le_antisymm (MapsTo.id_iff.mp ?_) (MapsTo.id_iff.mp ?_)
  · rw [BinSum.mapsTo_subobj_left, comp_id, comp_id]
    exact ⟨maps_vat_rat p q.inl, maps_vat_rat p q.inr⟩
  · refine (s.distaff X p i).mapsTo_subobj_right.mpr ?_
    erw [id_comp, id_comp]
    exact ⟨maps_vat_rat p q.fst, maps_vat_rat p q.snd⟩

end BSD.P4.Soundings

end OAI.NumberTheory.BirchSwinnertonDyer
