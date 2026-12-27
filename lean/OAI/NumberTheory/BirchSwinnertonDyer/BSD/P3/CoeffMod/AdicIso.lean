module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.EW.Generators
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.CoeffMod.CoeffMod
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic.Basic

/-!
# Cyclic coefficient reduction
-/
@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSD.P3.CoeffMod
open SharedCat
def toCyc (m : ℕ) : EW.Z ⟶ cyc m := cast (dvd_zero m)

instance (m : ℕ) : Epi (toCyc m) := inferInstanceAs (Epi (cast (dvd_zero m)))

@[reassoc]
lemma toCyc_cast {m n : ℕ} (h : m ∣ n) : toCyc n ≫ cast h = toCyc m :=
  cast_cast (dvd_zero _) h

variable {C : Type*} [Category C] [Abelian C] (F : ModuleCat.{0} ℤ ⥤ C)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

lemma exists_adicIso (m : ℕ) :
    ∃ e : Adic.Red m (F.obj EW.Z) ≅ F.obj (cyc m),
      Adic.mk m _ ≫ e.hom = F.map (toCyc m) := by
  let q := F.map (toCyc m)
  have hz : m • q = 0 := by
    rw [← Category.comp_id q, ← Preadditive.comp_nsmul, map_char, comp_zero]
  let S := ShortComplex.mk (m • 𝟙 _) q (by rw [Preadditive.nsmul_comp,Category.id_comp,hz])
  have ex : S.Exact := by
    unfold S
    generalize_proofs h
    revert h
    rw [← F.map_id, ← F.map_nsmul]
    intro
    exact (seq_exact (dvd_zero m)).map F
  have : Epi S.g := show Epi q from inferInstance
  have h : S.f ≫ Adic.mk m _ = 0 := Adic.condition m _
  refine ⟨⟨Adic.Red.desc _ q hz,ex.desc _ h,?_,?_⟩,Adic.Red.mk_desc _ _ hz⟩
  · rw [← cancel_epi (Adic.mk m _), Adic.Red.mk_desc_assoc, Category.comp_id]
    exact ex.g_desc _ h
  · rw [← cancel_epi S.g, ex.g_desc_assoc, Category.comp_id]
    exact Adic.Red.mk_desc _ _ hz

def adicIso (m : ℕ) : Adic.Red m (F.obj EW.Z) ≅ F.obj (cyc m) :=
  (exists_adicIso F m).choose

@[reassoc]
lemma mk_adicIso (m : ℕ) :
    Adic.mk m _ ≫ (adicIso F m).hom = F.map (toCyc m) :=
  (exists_adicIso F m).choose_spec

@[reassoc]
lemma restrict_adicIso {m n : ℕ} (h : m ∣ n) :
    Adic.Red.restrict h _ ≫ (adicIso F m).hom =
      (adicIso F n).hom ≫ F.map (cast h) := by
  rw [← cancel_epi (Adic.mk n _), Adic.Red.mk_restrict_assoc, mk_adicIso,
    mk_adicIso_assoc, ← F.map_comp, toCyc_cast]

variable (G : ModuleCat.{0} ℤ ⥤ C)
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

@[reassoc]
lemma adicIso_natural (f : F ⟶ G) (m : ℕ) :
    Adic.Red.map m (f.app EW.Z) ≫ (adicIso G m).hom =
      (adicIso F m).hom ≫ f.app (cyc m) := by
  rw [← cancel_epi (Adic.mk m _), Adic.Red.mk_map_assoc, mk_adicIso,
    mk_adicIso_assoc, f.naturality]

end BSD.P3.CoeffMod

end OAI.NumberTheory.BirchSwinnertonDyer
