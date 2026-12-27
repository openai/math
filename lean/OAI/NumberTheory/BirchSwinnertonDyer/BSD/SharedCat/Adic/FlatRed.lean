module

public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair

/-!
# Flat reduction in abelian categories
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic

open _root_.CategoryTheory CategoryTheory Limits Category Preadditive

variable {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]
  {q k : ℕ} {X Y X' Y' : C} {π : X ⟶ Y} {π' : X' ⟶ Y'} {f : X ⟶ X'} {g : Y ⟶ Y'}

/-- The second morphism exhibits the quotient modulo q. -/
structure IsReduction (q : ℕ) (π : X ⟶ Y) : Prop where
  epi : Epi π
  pair : ExactPair (q • 𝟙 X) π

/-- Flat reduction of X (modulo q) with multiplier k.
Use e.g. k=q^(n-1) for X over ℤ/q^n. -/
structure FlatRed (q k : ℕ) (π : X ⟶ Y) : Prop extends IsReduction q π where
  factor : ∃ i : Y ⟶ X, π ≫ i = k • 𝟙 X ∧ Mono i ∧ ExactPair i (q • 𝟙 X)

namespace IsReduction

variable (h : IsReduction q π) (h' : IsReduction q π')
include h

lemma kill : q • 𝟙 Y = 0 := by
  have := h.epi
  rw [← cancel_epi π, comp_nsmul, comp_id, ← id_comp π,
      ← nsmul_comp, h.pair.zero, comp_zero]

lemma map (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    IsReduction q (F.map π) := by
  have := h.epi
  exact ⟨inferInstance, by simpa only [F.map_nsmul, F.map_id] using h.pair.map F⟩

lemma of_iso (e : X ≅ X') (d : Y ≅ Y') (w : e.hom ≫ π' = π ≫ d.hom) :
    IsReduction q π' := by
  have := h.epi
  exact ⟨epi_of_epi_fac w, h.pair.of_iso e e d (by rw [nsmul_comp, comp_nsmul, id_comp, comp_id]) w⟩

def desc {Z : C} (t : X ⟶ Z) (ht : q • t = 0) : Y ⟶ Z :=
  have := h.epi
  h.pair.desc t (by rw [nsmul_comp, id_comp, ht])

@[reassoc] lemma fac {Z : C} (t : X ⟶ Z) (ht : q • t = 0) :
    π ≫ h.desc t ht = t :=
  have := h.epi
  h.pair.g_desc _ _

include h' in
lemma epi_iff (w : f ≫ π' = π ≫ g) (n : ℕ) (hn : q^n • 𝟙 X' = 0) :
    Epi f ↔ Epi g := by
  have := h.epi
  have := h'.epi
  constructor
  · intro _
    exact epi_of_epi_fac w.symm
  intro _
  apply epi_of_cancel_zero
  intro Z t ft
  suffices aux : ∀ i : ℕ, q^i • t = 0 → t = 0 from
    aux n (by rw [← id_comp t, ← nsmul_comp, hn, zero_comp])
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', mul_smul]
    intro hi
    have : h'.desc _ hi = 0 := by
      rw [← cancel_epi (π ≫ g), ← w, assoc, fac, comp_nsmul, ft, smul_zero, comp_zero]
    apply ih
    rw [← h'.fac _ hi, this, comp_zero]

end IsReduction

namespace FlatRed

variable (h : FlatRed q k π) (h' : FlatRed q k π')
include h

/-- Inclusion as q-kernel. -/
def inc : Y ⟶ X := h.factor.choose

@[reassoc] lemma fac : π ≫ h.inc = k • 𝟙 X := h.factor.choose_spec.1

instance : Mono h.inc := h.factor.choose_spec.2.1

lemma inc_pair : ExactPair h.inc (q • 𝟙 X) := h.factor.choose_spec.2.2

include h' in
@[reassoc] lemma inc_comm (w : f ≫ π' = π ≫ g) : h.inc ≫ f = g ≫ h'.inc := by
  have := h.epi
  rw [← cancel_epi π, fac_assoc, ← assoc, ← w, assoc, fac, nsmul_comp, comp_nsmul,
    id_comp, comp_id]

lemma ann : (q*k) • 𝟙 X = 0 := by
  rw [mul_smul, ← fac h, ← nsmul_comp]
  rw [show q • π = 0 by rw [← id_comp π, ← nsmul_comp, h.pair.zero], zero_comp]

lemma zero_of_dvd {t : ℕ} (d : q*k ∣ t) : t • 𝟙 X = 0 := by
  obtain ⟨l,rfl⟩ := d
  rw [mul_comm, mul_smul, h.ann, smul_zero]

lemma op : FlatRed q k h.inc.op := by
  have := h.epi
  exact ⟨⟨inferInstance, h.inc_pair.op⟩, π.op, congrArg Quiver.Hom.op h.fac,
    inferInstance, h.pair.op⟩

lemma map (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    FlatRed q k (F.map π) := by
  refine ⟨h.toIsReduction.map F, F.map h.inc, ?_, inferInstance, ?_⟩
  · rw [← F.map_comp, fac, F.map_nsmul, F.map_id]
  · simpa only [F.map_nsmul, F.map_id] using h.inc_pair.map F

lemma of_iso (e : X ≅ X') (d : Y ≅ Y') (w : e.hom ≫ π' = π ≫ d.hom) :
    FlatRed q k π' := by
  refine ⟨h.toIsReduction.of_iso e d w, d.inv ≫ h.inc ≫ e.hom, ?_, inferInstance, ?_⟩
  · rw [← cancel_epi e.hom, ← assoc, w, assoc, d.hom_inv_id_assoc, fac_assoc, comp_nsmul,
      nsmul_comp, comp_id, id_comp]
  · exact h.inc_pair.of_iso d e e (by simp) (by rw [comp_nsmul,nsmul_comp,id_comp,comp_id])

include h'

theorem epi_iff (w : f ≫ π' = π ≫ g) (n : ℕ) (d : q*k ∣ q^n) : Epi f ↔ Epi g :=
  h.toIsReduction.epi_iff h'.toIsReduction w n (h'.zero_of_dvd d)

theorem mono_iff (w : f ≫ π' = π ≫ g) (n : ℕ) (d : q*k ∣ q^n) : Mono f ↔ Mono g := by
  have e {A B : C} (a : A ⟶ B) : Mono a ↔ Epi a.op :=
    ⟨fun _ ↦ inferInstance, fun _ ↦ inferInstanceAs (Mono a.op.unop)⟩
  rw [e, e]
  exact epi_iff h'.op h.op (congrArg Quiver.Hom.op (h.inc_comm h' w)) n d

theorem isIso_iff (w : f ≫ π' = π ≫ g) (n : ℕ) (d : q*k ∣ q^n) : IsIso f ↔ IsIso g := by
  rw [isIso_iff_mono_and_epi, isIso_iff_mono_and_epi, mono_iff h h' w n d, epi_iff h h' w n d]

end FlatRed

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic
