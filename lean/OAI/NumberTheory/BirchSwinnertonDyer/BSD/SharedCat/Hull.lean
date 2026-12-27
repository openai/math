module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Frac.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic.Scale
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic.Linear
public import Mathlib.Data.Nat.Prime.Basic

/-!
# Localization lattices

Arrows exhibiting inversion of integers; subobjects spanning after localization.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category
namespace BSD.SharedCat.Frac
universe v u

variable {C : Type u} [Category.{v} C] [HasColimitsOfShape ℕ C] {A B D E : C}
variable {p : Option ℕ}

section
variable [Preadditive C]

/-- This arrow exhibits localization. -/
structure Hull (p : Option ℕ) (f : A ⟶ B) : Prop where
  loc : IsLocal p B
  isIso : IsIso ((functor p).map f)

lemma hull_ι (p) (A : C) : Hull p (ι p A) := ⟨isLocal_obj p A, inferInstance⟩

namespace Hull
variable {f : A ⟶ B}

def iso (h : Hull p f) : obj p A ≅ B := by
  have := h.isIso
  have := h.loc.isIso_ι
  exact asIso ((functor p).map f) ≪≫ (asIso (ι p B)).symm

@[reassoc] lemma iso_inv (h : Hull p f) :
    f ≫ h.iso.inv = ι p A := by
  have := h.isIso
  change f ≫ ι p B ≫ inv ((functor p).map f) = _
  rw [← assoc, ← ι_map, assoc, IsIso.hom_inv_id, comp_id]

@[reassoc (attr := simp)] lemma ι_iso (h : Hull p f) : ι p A ≫ h.iso.hom = f := by
  rw [← h.iso_inv, assoc, Iso.inv_hom_id, comp_id]

lemma ext (h : Hull p f) (hd : IsLocal p D) {g g' : B ⟶ D} (e : f ≫ g = f ≫ g') :
    g = g' := by
  apply (cancel_epi h.iso.hom).mp
  exact hom_ext hd (by simpa)

lemma pre (h : Hull p f) (g : D ⟶ A) (hg : IsIso ((functor p).map g)) : Hull p (g ≫ f) :=
  ⟨h.loc, by have := h.isIso; rw [Functor.map_comp]; infer_instance⟩

lemma post (h : Hull p f) (e : B ≅ D) : Hull p (f ≫ e.hom) :=
  ⟨h.loc.of_iso e, by have := h.isIso; rw [Functor.map_comp]; infer_instance⟩

def desc (h : Hull p f) (hd : IsLocal p D) (g : A ⟶ D) : B ⟶ D :=
  h.iso.inv ≫ Frac.desc hd g

@[reassoc (attr := simp)] lemma comp_desc (h : Hull p f) (hd : IsLocal p D) (g : A ⟶ D) :
    f ≫ h.desc hd g = g := by simp [desc,h.iso_inv_assoc]

/-- In the square below, express the bottom map (after localization)
via the top map. No hull assumption on the right.
Useful when a marked fraction lands in the span of a possibly non-full lattice. -/
@[reassoc]
lemma iso_inv_map {i : D ⟶ E} (h : Hull p f) (a : A ⟶ D) (b : B ⟶ E)
    (e : a ≫ i = f ≫ b) :
    h.iso.inv ≫ (functor p).map a ≫ (functor p).map i = b ≫ ι p E :=
  h.ext (isLocal_obj p E) (by rw [h.iso_inv_assoc, ← Functor.map_comp, e,
    ι_map, assoc])

end Hull

@[reassoc] lemma comp_iso {f : A ⟶ B} {g : D ⟶ E} (h : Hull p f) (k : Hull p g)
    (i : A ⟶ D) (j : B ⟶ E) (e : i ≫ g = f ≫ j) :
    (functor p).map i ≫ k.iso.hom = h.iso.hom ≫ j :=
  hom_ext k.loc (by simpa)
end
variable [Abelian C]
open Subobject

/-- This lattice spans after localization. -/
def Spans (p : Option ℕ) (S : Subobject A) : Prop :=
  Epi ((functor p).map S.arrow)

variable {S T : Subobject A}

lemma spans_top (p) (A : C) : Spans p (⊤ : Subobject A) := by unfold Spans; infer_instance

lemma spans_of_factors (f : B ⟶ A) (hf : Epi ((functor p).map f)) (h : S.Factors f) : Spans p S := by
  unfold Spans
  exact epi_of_epi_fac (show (functor p).map (S.factorThru f h) ≫ (functor p).map S.arrow = _
    by rw [← Functor.map_comp, factorThru_arrow])

lemma spans_imageSubobject (f : B ⟶ A) (hf : Epi ((functor p).map f)) :
    Spans p (imageSubobject f) := spans_of_factors f hf (image_le_iff.mp le_rfl)

lemma Spans.epi (h : Spans p S) : Epi ((functor p).map S.arrow) := h

lemma Spans.mono (h : Spans p S) (k : S ≤ T) : Spans p T :=
  spans_of_factors S.arrow h (by rwa [← image_le_iff, imageSubobject_mono, mk_arrow])

lemma Spans.push' (h : Spans p S) (f : A ⟶ B) (hf : Epi ((functor p).map f)) :
    Spans p (S.push f) := by
  apply spans_imageSubobject
  have := h.epi
  rw [Functor.map_comp]
  infer_instance

lemma Spans.push (h : Spans p S) (f : A ⟶ B) [Epi f] : Spans p (S.push f) :=
  h.push' f (by infer_instance)

lemma Spans.isIso [HasExactColimitsOfShape ℕ C] (h : Spans p S) :
    IsIso ((functor p).map S.arrow) := by have := h.epi; exact isIso_of_mono_of_epi _

lemma Spans.hull [HasExactColimitsOfShape ℕ C] (h : Spans p S) (k : IsLocal p A) :
    Hull p S.arrow := ⟨k,h.isIso⟩

lemma Hull.spans (h : Hull p S.arrow) : Spans p S := by
  have := h.isIso
  unfold Spans
  infer_instance

lemma Hull.image (f : B ⟶ A) (h : Hull p f) : Spans p (imageSubobject f) := by
  have := h.isIso
  exact spans_imageSubobject f (by infer_instance)

lemma Hull.mk_spans (f : B ⟶ A) [Mono f] (h : Hull p f) : Spans p (Subobject.mk f) := by
  rw [← imageSubobject_mono]
  exact h.image f

open Adic in
lemma Spans.scale {q : ℕ} (h : Spans (some q) S) (i : ℤ) : Spans (some q) (scale q i S) := by
  cases le_total i 0 with
  | inl h' => exact h.mono (le_scale q h' S)
  | inr h' =>
    lift i to ℕ using h'
    rw [scale_nat]
    apply h.push'
    rw [Functor.map_nsmul, (functor _).map_id]
    have : IsIso (q ^ i • 𝟙 (obj (some q) A)) := by
      simpa using (isLocal_obj (some q) A).isIso_block 0 i
    infer_instance

end BSD.SharedCat.Frac

namespace BSD.SharedCat.Adic
open Preadditive Frac
universe v u
variable {C : Type u} [Category.{v} C] [Abelian C] {A B : C} {p : ℕ}

lemma isIso_nsmul {q : ℕ} (h : p • 𝟙 A = 0) (c : p.Coprime q) : IsIso (q • 𝟙 A) := by
  have hq : (p.gcdB q) • q • 𝟙 A = 𝟙 A := by
    have e := congrArg (· • 𝟙 A) (Nat.gcd_eq_gcd_ab p q)
    rw [mul_comm (p:ℤ), mul_comm (q:ℤ)] at e
    rwa [show p.gcd q = 1 from c, Nat.cast_one, one_smul, add_smul, mul_smul, mul_smul,
      Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, h, smul_zero, zero_add, eq_comm] at e
  exact ⟨(p.gcdB q) • 𝟙 A, by simp [hq], by simp; rwa [smul_comm]⟩

variable [HasLimitsOfShape ℕᵒᵖ C]

lemma Complete.transport (h : Complete p A) (e : A ≅ B) : Complete p B := by
  have : IsIso (e.hom ≫ Adic.ι p B) := by
    have := h.isIso
    rw [← Hat.ι_map]
    have : IsIso (Hat.map p e.hom) :=
      inferInstanceAs (IsIso ((Hat.functor p).map e.hom))
    infer_instance
  exact IsIso.of_isIso_comp_left e.hom _

lemma Complete.isIso_coprime (h : Complete p A) {q : ℕ} (c : p.Coprime q) : IsIso (q • 𝟙 A) := by
  apply isIso_of_red_pow _ h h.separated
  intro n
  change IsIso ((Red.functor _).map _)
  rw [Functor.map_nsmul, (Red.functor _).map_id]
  exact isIso_nsmul (Red.nsmul_id ..) (c.pow_left _)

lemma Complete.local_frac [HasColimitsOfShape ℕ C] (h : Complete p A) (hp : p.Prime) :
    IsLocal none (obj (some p) A) := by
  rw [isLocal_none_iff]
  intro n hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hd : p ∣ n
    · obtain ⟨k,rfl⟩ := hd
      have kpos : 0 < k := Nat.pos_of_mul_pos_left hn
      have i := ih k (lt_mul_of_one_lt_left kpos hp.one_lt) kpos
      have := (isLocal_some_iff _ _).mp (isLocal_obj (some p) A)
      rw [show (p*k) • 𝟙 (obj (some p) A) = (p • 𝟙 _) ≫ (k • 𝟙 _) from by rw [nsmul_comp, id_comp, mul_smul]]
      infer_instance
    · have := h.isIso_coprime (hp.coprime_iff_not_dvd.mpr hd)
      simpa [Functor.map_nsmul] using (inferInstance : IsIso ((functor (some p)).map (n • 𝟙 A)))

end BSD.SharedCat.Adic

end OAI.NumberTheory.BirchSwinnertonDyer
