module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Variety

/-!

Adapted from `OAI.NumberTheory.Transcendence.MixedTate.AV.NFProof`, with notation for working
with varieties in the OAI.AlgebraicGeometry.ZilberPink project over number fields.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi

open OAI.NumberTheory.Transcendence _root_.AlgebraicGeometry CategoryTheory

/-- A number field in ℂ. -/
structure Fieldlet where
  E : IntermediateField ℚ ℂ
  fd : FiniteDimensional ℚ E

attribute [instance] Fieldlet.fd

namespace Fieldlet

instance : Preorder Fieldlet := Preorder.lift E

instance : Nonempty Fieldlet := ⟨⟨⊥, by infer_instance⟩⟩

instance : IsDirectedOrder Fieldlet where
  directed i j :=
    ⟨⟨i.E ⊔ j.E, by infer_instance⟩,
      le_sup_left (a := i.E) (b := j.E),
      le_sup_right (a := i.E) (b := j.E)⟩

variable {k l m : Fieldlet}

/-- ℚ̅ to k on spectra. -/
def top (k : Fieldlet) : Sp qbar ⟶ Sp k.E := Sp.map (inclAlg _)

/-- l to k on spectra. -/
def forget (h : k ≤ l) : Sp l.E ⟶ Sp k.E := Sp.map (inc h)

@[reassoc] lemma top_forget (h : k ≤ l) : l.top ≫ forget h = k.top :=
  (Sp.map_comp ..).symm

@[reassoc] lemma forget_comp (h : k ≤ l) (g : l ≤ m) : forget g ≫ forget h = forget (h.trans g) :=
  (Sp.map_comp ..).symm

abbrev pin (k : Fieldlet) : (Sp k.E).pt ℂ := Sp.pt (algebraMap k.E ℂ)
abbrev pinTop : (Sp qbar).pt ℂ := Sp.pt (algebraMap qbar ℂ)

lemma forget_pin (h : k ≤ l) : (forget h).pt l.pin = k.pin := by
  rw [forget, pin, Sp.map_pt, Sp.toRingHom_pt]; rfl

lemma top_pin : k.top.pt pinTop = k.pin := by
  rw [top, pinTop, Sp.map_pt, Sp.toRingHom_pt]; rfl

variable {K L : Type} [Field K] [Field L] [Algebra ℚ K] [Algebra ℚ L] [FiniteDimensional ℚ L]

lemma fet [CharZero K] (f : K →+* L) : IsFinite (Sp.map f) ∧ Etale (Sp.map f) := by
  let := f.toAlgebra
  have := FiniteDimensional.right ℚ K L
  have : Algebra.FormallyEtale K L := .of_isSeparable ..
  have : Algebra.FinitePresentation K L := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : Algebra.Etale K L := .mk
  exact ⟨(IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance),
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)⟩

instance (h : k ≤ l) : IsFinite (forget h) := (fet _).1
instance (h : k ≤ l) : Etale (forget h) := (fet _).2

lemma mem_eventually {z : ℂ} (hz : z ∈ qbar) :
    ∀ᶠ k : Fieldlet in Filter.atTop, z ∈ k.E := by
  let e := IntermediateField.adjoin ℚ ({z} : Set ℂ)
  let k : Fieldlet := ⟨e, IntermediateField.adjoin.finiteDimensional hz⟩
  have hk : z ∈ k.E := IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)
  exact (Filter.eventually_ge_atTop k).mono fun _ h => h hk

end Fieldlet

/-- A model of a variety over ℚ̅. -/
structure Model (X : SchFT qbar) (k : Fieldlet) where
  V : SchFT k.E
  cart : SFT.Cart k.top X V

end OAI.AlgebraicGeometry.ZilberPink.Jacobi
