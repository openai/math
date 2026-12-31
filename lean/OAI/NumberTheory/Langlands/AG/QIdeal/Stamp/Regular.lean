module

public import OAI.NumberTheory.Langlands.AG.QIdeal.Stamp
import OAI.NumberTheory.Langlands.AG.QC.IsIsoOf
import OAI.NumberTheory.Langlands.HasRankExact

/-!
# Regular stamps

The formal Cartier property needed: the map from the line embeds it as
the corresponding ideal sheaf. On schemes this is equivalent to a
non-zero-divisor condition on charts.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG
open Space

variable {k : Type} [CommRing k] {X Y Z : Space k} {A B : CommAlgCat.{0} k}

namespace QIdeal.Stamp
open QC

/-- Represents the ideal sheaf, including quotient property.

`detect`: surjective onto the line if sections generate the ideal.
-/
structure Regular (s : Stamp X) : Prop where
  mono : Mono s.e
  factor {M : QC X} (f : M ⟶ unit X) (h : imageIdeal f ≤ s.ideal) :
    ∃ g, g ≫ s.e = f
  detect {M : QC X} (g : M ⟶ s.L.sheaf) (h : imageIdeal (g ≫ s.e) = s.ideal) :
    Surjective g

variable {s t : Stamp X} {M : QC X} (hs : s.Regular)

namespace Regular
include hs

lemma hom_ext {g g' : M ⟶ s.L.sheaf} (h : g ≫ s.e = g' ≫ s.e) : g = g' :=
  hs.mono.right_cancellation _ _ h

def div (f : M ⟶ unit X) (h : imageIdeal f ≤ s.ideal) : M ⟶ s.L.sheaf :=
  (hs.factor f h).choose

@[reassoc (attr := simp)]
lemma div_e (f : M ⟶ unit X) (h : imageIdeal f ≤ s.ideal) : hs.div f h ≫ s.e = f :=
  (hs.factor f h).choose_spec

lemma surjective_div (f : M ⟶ unit X) (h : imageIdeal f = s.ideal) :
    Surjective (hs.div f h.le) :=
  hs.detect _ (by rwa [div_e])

lemma isIso_div (h : t.ideal = s.ideal) : IsIso (hs.div t.e h.le) := by
  apply isIso_of_app_bijective
  intro A x
  have q : Function.Surjective ((hs.div t.e h.le).appL x) := hs.surjective_div _ h x
  exact ⟨(t.L.isLine x).injective_of_surjective (s.L.isLine x) q, q⟩

def iso (h : t.ideal = s.ideal) : t.L.sheaf ≅ s.L.sheaf :=
  letI := hs.isIso_div h
  asIso (hs.div t.e h.le)

@[reassoc (attr := simp)]
lemma iso_hom (h : t.ideal = s.ideal) : (hs.iso h).hom ≫ s.e = t.e :=
  hs.div_e _ h.le

@[reassoc (attr := simp)]
lemma iso_inv (h : t.ideal = s.ideal) : (hs.iso h).inv ≫ t.e = s.e := by
  rw [← hs.iso_hom h, Iso.inv_hom_id_assoc]

lemma transfer (h : t.ideal = s.ideal) : t.Regular where
  mono := by rw [← hs.iso_hom h]; have := hs.mono; infer_instance
  factor f hf := ⟨hs.div f (hf.trans h.le) ≫ (hs.iso h).inv, by simp⟩
  detect g hg := by
    have q := hs.detect (g ≫ (hs.iso h).hom) (by simp [hg,h])
    simpa using q.comp (Surjective.of_isIso (hs.iso h).inv)

end Regular
end QIdeal.Stamp
end OAI.NumberTheory.Langlands.AG
