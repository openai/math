module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleCat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormMap

/-!
# R.gen: structural arrows and forms on images

Links between the category of bundles and the forms API.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

noncomputable section

variable (R : Arith)

/-- Bundle on a bundle-category object. -/
abbrev asBundle (A : R.B) : R.Bundle := A

variable {A B C D : R.B}

@[simp] theorem gen_map_tMap (f : Mor A C) (g : Mor B D) :
    R.gen.map (f ⊗ₐ g) = R.gen.map f ⊗ₐ R.gen.map g :=
  Bundle.map_tensor A B C D f g

@[simp] theorem gen_map_tAssoc_hom (A B C : R.B) :
    R.gen.map (tAssoc A B C).hom = (tAssoc (R.gen A) (R.gen B) (R.gen C)).hom :=
  Bundle.map_tAssoc_hom A B C

@[simp] theorem gen_map_tAssoc_inv (A B C : R.B) :
    R.gen.map (tAssoc A B C).inv = (tAssoc (R.gen A) (R.gen B) (R.gen C)).inv :=
  Bundle.map_tAssoc_inv A B C

@[simp] theorem gen_map_tBraid_hom (A B : R.B) :
    R.gen.map (tBraid A B).hom = (tBraid (R.gen A) (R.gen B)).hom :=
  Bundle.map_tBraid_hom A B

@[simp] theorem gen_map_tBraid_inv (A B : R.B) :
    R.gen.map (tBraid A B).inv = (tBraid (R.gen A) (R.gen B)).inv :=
  Bundle.map_tBraid_inv A B

@[simp] theorem gen_map_tLUnit_hom (A : R.B) :
    R.gen.map (tLUnit A).hom = (tLUnit (R.gen A)).hom :=
  Bundle.map_tLUnit_hom A

@[simp] theorem gen_map_tLUnit_inv (A : R.B) :
    R.gen.map (tLUnit A).inv = (tLUnit (R.gen A)).inv :=
  Bundle.map_tLUnit_inv A

@[simp] theorem gen_map_tRUnit_hom (A : R.B) :
    R.gen.map (tRUnit A).hom = (tRUnit (R.gen A)).hom :=
  Bundle.map_tRUnit_hom A

@[simp] theorem gen_map_tRUnit_inv (A : R.B) :
    R.gen.map (tRUnit A).inv = (tRUnit (R.gen A)).inv :=
  Bundle.map_tRUnit_inv A

@[simp] theorem gen_map_inl (A B : R.B) :
    R.gen.map (bip.inl : Mor A (bip A B)) = bip.inl := Bundle.map_inl A B

@[simp] theorem gen_map_inr (A B : R.B) :
    R.gen.map (bip.inr : Mor B (bip A B)) = bip.inr := Bundle.map_inr A B

@[simp] theorem gen_map_fst (A B : R.B) :
    R.gen.map (bip.fst : Mor (bip A B) A) = bip.fst := Bundle.map_fst A B

@[simp] theorem gen_map_snd (A B : R.B) :
    R.gen.map (bip.snd : Mor (bip A B) B) = bip.snd := Bundle.map_snd A B

theorem gen_bipIso (A B : R.B) :
    R.gen.bipIso A B = IsoA.refl _ := by
  apply IsoA.ext
  apply bip.ext_in
  · rw [AF.bipIso_hom_fst, IsoA.refl_hom]
    exact (R.gen_map_fst A B).trans (Mor.aid_seq _).symm
  · rw [AF.bipIso_hom_snd, IsoA.refl_hom]
    exact (R.gen_map_snd A B).trans (Mor.aid_seq _).symm

/-- The form on a bundle-category object. -/
def genForm (A : R.B) : Form (R.gen A) := Bundle.form A

theorem genForm_bip (A B : R.B) :
    R.genForm (bip A B) = (R.genForm A).bip (R.genForm B) :=
  (Bundle.bip_form A B).symm

theorem genForm_tensor (A B : R.B) :
    R.genForm (A ⊗ₒ B) = (R.genForm A).tensor (R.genForm B) :=
  (Bundle.tensor_form A B).symm

theorem genForm_integral (f : Mor (R.gen A) (R.gen B)) :
    (R.genForm A).Integral (R.genForm B) f ↔ ∃ g : Mor A B, R.gen.map g = f :=
  Bundle.integral_form A B f

theorem integral_gen_map (f : Mor A B) :
    (R.genForm A).Integral (R.genForm B) (R.gen.map f) :=
  (R.genForm_integral _).mpr ⟨f, rfl⟩

@[simp] theorem reframe_gen_iso (e : IsoA A B) :
    (R.genForm A).reframe (R.gen.iso e) = R.genForm B := by
  rw [Form.reframe_eq_iff]
  exact ⟨R.integral_gen_map e.hom, R.integral_gen_map e.inv⟩

theorem reframe_genForm_eq_iff (e : IsoA (R.gen A) (R.gen B)) :
    (R.genForm A).reframe e = R.genForm B ↔ ∃ g : IsoA A B, R.gen.iso g = e := by
  refine ⟨fun h => ?_, ?_⟩
  · rw [Form.reframe_eq_iff, genForm_integral, genForm_integral] at h
    rcases h with ⟨⟨f, hf⟩, ⟨g, hg⟩⟩
    refine ⟨⟨f, g, ?_, ?_⟩, IsoA.ext hf⟩
    · exact R.faithful_gen (by rw [AF.map_seq, AF.map_aid, hf, hg, IsoA.hom_inv])
    · exact R.faithful_gen (by rw [AF.map_seq, AF.map_aid, hf, hg, IsoA.inv_hom])
  · rintro ⟨g, rfl⟩
    exact R.reframe_gen_iso g

end

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
