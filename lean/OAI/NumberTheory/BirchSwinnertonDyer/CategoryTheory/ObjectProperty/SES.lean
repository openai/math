module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.ObjectProperty.Extensions
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts

/-!
# Short exact sequences in an object property

This file supports e.g. the determinant API; the sequences are exact
in ambient abelian category `C`, and required to have terms in `P`.
-/

@[expose] public section

universe v u v' u'

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace CategoryTheory.ObjectProperty
open _root_.CategoryTheory.ObjectProperty

variable {C : Type u} [Category.{v} C] [Abelian C] (P : ObjectProperty C)
  {X Y Z X' Y' Z' : C}

/-- Short exact sequence in `P`. -/
structure SES (f : X ⟶ Y) (g : Y ⟶ Z) : Prop where
  left : P X
  mid : P Y
  right : P Z
  zero : f ≫ g = 0
  shortExact : (ShortComplex.mk f g zero).ShortExact

/-- Isomorphism in `P`. -/
structure GoodIso (f : X ⟶ Y) : Prop where
  left : P X
  right : P Y
  isIso : IsIso f

variable {P} {f : X ⟶ Y} {g : Y ⟶ Z}

section
omit [Abelian C]

lemma GoodIso.comp (hf : P.GoodIso f) (hg : P.GoodIso g) : P.GoodIso (f ≫ g) :=
  ⟨hf.left, hg.right, by have := hf.isIso; have := hg.isIso; infer_instance⟩

lemma goodIso_id (P : ObjectProperty C) (hX : P X) : P.GoodIso (𝟙 X) :=
  ⟨hX, hX, by infer_instance⟩

lemma GoodIso.inv [IsIso f] (hf : P.GoodIso f) : P.GoodIso (inv f) :=
  ⟨hf.right, hf.left, by infer_instance⟩

lemma goodIso_of_left (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms]
    (f : X ⟶ Y) [IsIso f] (hX : P X) : P.GoodIso f :=
  ⟨hX, P.prop_of_iso (asIso f) hX, by infer_instance⟩

lemma goodIso_of_right (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms]
    (f : X ⟶ Y) [IsIso f] (hY : P Y) : P.GoodIso f :=
  ⟨P.prop_of_iso (asIso f).symm hY, hY, by infer_instance⟩

end

namespace SES

attribute [reassoc] zero

lemma mono (h : P.SES f g) : Mono f := h.shortExact.mono_f
lemma epi (h : P.SES f g) : Epi g := h.shortExact.epi_g
lemma exact (h : P.SES f g) : (ShortComplex.mk f g h.zero).Exact := h.shortExact.exact

lemma of_shortExact {s : ShortComplex C} (hs : s.ShortExact)
    (hX : P s.X₁) (hY : P s.X₂) (hZ : P s.X₃) : P.SES s.f s.g :=
  ⟨hX, hY, hZ, s.zero, hs⟩

lemma goodIso_f (h : P.SES f g) (hZ : IsZero Z) : P.GoodIso f :=
  ⟨h.left, h.mid, h.shortExact.isIso_f_iff.mpr hZ⟩
lemma goodIso_g (h : P.SES f g) (hX : IsZero X) : P.GoodIso g :=
  ⟨h.mid, h.right, h.shortExact.isIso_g_iff.mpr hX⟩

lemma of_goodIso (h : P.SES f g) {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'}
    {a : X ⟶ X'} {b : Y ⟶ Y'} {c : Z ⟶ Z'}
    (ha : P.GoodIso a) (hb : P.GoodIso b) (hc : P.GoodIso c)
    (wa : a ≫ f' = f ≫ b) (wb : b ≫ g' = g ≫ c) : P.SES f' g' := by
  have := ha.isIso
  have := hb.isIso
  have := hc.isIso
  refine ⟨ha.right, hb.right, hc.right, ?_, ?_⟩
  · rw [← cancel_epi a, ← Category.assoc, wa, Category.assoc, wb, h.zero_assoc, zero_comp, comp_zero]
  · refine ShortComplex.shortExact_of_iso ?_ h.shortExact
    exact ShortComplex.isoMk (asIso a) (asIso b) (asIso c) wa wb

lemma of_iso [P.IsClosedUnderIsomorphisms] (h : P.SES f g) {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'}
    (a : X ⟶ X') (b : Y ⟶ Y') (c : Z ⟶ Z') [IsIso a] [IsIso b] [IsIso c]
    (wa : a ≫ f' = f ≫ b) (wb : b ≫ g' = g ≫ c) : P.SES f' g' :=
  h.of_goodIso (P.goodIso_of_left a h.left) (P.goodIso_of_left b h.mid)
    (P.goodIso_of_left c h.right) wa wb

end SES

lemma GoodIso.ses_left (hf : P.GoodIso f) (hz : IsZero Z) (hZ : P Z) :
    P.SES f (0 : Y ⟶ Z) := by
  have := hf.isIso
  refine ⟨hf.left, hf.right, hZ, comp_zero, ShortComplex.ShortExact.mk' ?_ ?_ ?_⟩
  · exact (ShortComplex.exact_iff_epi _ rfl).mpr (inferInstanceAs (Epi f))
  · exact inferInstanceAs (Mono f)
  · exact ⟨fun _ _ _ ↦ hz.eq_of_src _ _⟩

lemma GoodIso.ses_right (hg : P.GoodIso g) (hx : IsZero X) (hX : P X) :
    P.SES (0 : X ⟶ Y) g := by
  have := hg.isIso
  refine ⟨hX, hg.left, hg.right, zero_comp, ShortComplex.ShortExact.mk' ?_ ?_ ?_⟩
  · exact (ShortComplex.exact_iff_mono _ rfl).mpr (inferInstanceAs (Mono g))
  · exact ⟨fun _ _ _ ↦ hx.eq_of_tgt _ _⟩
  · exact inferInstanceAs (Epi g)

variable (P)

lemma prop_biprod_of_closed [P.IsClosedUnderBinaryProducts] (hX : P X) (hY : P Y) :
    P (X ⊞ Y) :=
  P.prop_of_isLimit_binaryFan (BinaryBiproduct.isLimit X Y) hX hY

lemma closed_of_biprod [P.IsClosedUnderIsomorphisms]
    (h : ∀ {X Y : C}, P X → P Y → P (X ⊞ Y)) :
    P.IsClosedUnderBinaryProducts := by
  apply IsClosedUnderLimitsOfShape.mk'
  rintro _ ⟨F,hF⟩

  refine P.prop_of_iso (HasLimit.isoOfNatIso (diagramIsoPair F)).symm ?_
  exact P.prop_of_iso (biprod.isoProd _ _) (h (hF _) (hF _))

lemma ses_inl' (hX : P X) (hY : P Y) (hXY : P (X ⊞ Y)) :
    P.SES (biprod.inl : X ⟶ X ⊞ Y) biprod.snd :=
  .of_shortExact (ShortComplex.Splitting.ofHasBinaryBiproduct X Y).shortExact hX hXY hY

lemma ses_inl [P.IsClosedUnderBinaryProducts] (hX : P X) (hY : P Y) :
    P.SES (biprod.inl : X ⟶ X ⊞ Y) biprod.snd :=
  P.ses_inl' hX hY (P.prop_biprod_of_closed hX hY)

lemma ses_inr' (hX : P X) (hY : P Y) (hXY : P (X ⊞ Y)) :
    P.SES (biprod.inr : Y ⟶ X ⊞ Y) biprod.fst := by
  refine ⟨hY, hXY, hX, by simp, ShortComplex.Splitting.shortExact ?_⟩
  exact ⟨biprod.snd, biprod.inl, by simp, by simp, (add_comm _ _).trans biprod.total⟩

lemma ses_inr [P.IsClosedUnderBinaryProducts] (hX : P X) (hY : P Y) :
    P.SES (biprod.inr : Y ⟶ X ⊞ Y) biprod.fst :=
  P.ses_inr' hX hY (P.prop_biprod_of_closed hX hY)

variable {D : Type u'} [Category.{v'} D] [Abelian D] (Q : ObjectProperty D)

/-- Restriction of a functor preserves short exact sequences. -/
structure ExactInto (F : C ⥤ D) : Prop where
  obj : ∀ {X}, P X → Q (F.obj X)
  ses : ∀ {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}, P.SES f g → Q.SES (F.map f) (F.map g)

lemma exactInto_of_exact (F : C ⥤ D)
    [F.PreservesZeroMorphisms] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (h : ∀ {X}, P X → Q (F.obj X)) : P.ExactInto Q F :=
  ⟨h, fun e ↦ .of_shortExact (e.shortExact.map_of_exact F) (h e.left) (h e.mid) (h e.right)⟩

lemma exactInto_self : P.ExactInto P (𝟭 C) :=
  ⟨fun e ↦ e, fun e ↦ e⟩

namespace ExactInto

variable {P Q} {F : C ⥤ D}

lemma iso (h : P.ExactInto Q F) (hf : P.GoodIso f) : Q.GoodIso (F.map f) :=
  ⟨h.obj hf.left, h.obj hf.right, by have := hf.isIso; infer_instance⟩

lemma comp {T : Type*} [Category* T] [Abelian T] {R : ObjectProperty T}
    {G : D ⥤ T} (h : P.ExactInto Q F) (k : Q.ExactInto R G) :
    P.ExactInto R (F ⋙ G) :=
  ⟨fun e ↦ k.obj (h.obj e), fun e ↦ k.ses (h.ses e)⟩

end ExactInto

end CategoryTheory.ObjectProperty

end OAI.NumberTheory.BirchSwinnertonDyer
