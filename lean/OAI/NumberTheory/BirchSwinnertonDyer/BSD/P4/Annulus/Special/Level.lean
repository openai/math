module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Annulus.Special.Special

/-!
# Annulus levels

A p-adic complex of completed Laurent extensions reduces to a complex
of ordinary Laurent extensions. Cohomology as image across levels
under bounded torsion.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Annulus.Special

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Preadditive _root_.HomologicalComplex HomologicalComplex
open SharedCat Adic Weft

attribute [local instance_reducible] Hat.functor Red.functor

variable {C : Type*} [Category* C] [Abelian C]
  [HasCoproductsOfShape ℤ C] (p : ℕ)

abbrev red (k : ℕ) : C ⥤ C :=
  Red.functor (p^k) ⋙ Pols

@[instance_reducible]
def z (k : ℕ) : red p k (C:=C) ⟶ red p k :=
  Functor.whiskerLeft _ Pols.z

def factor (n : ℕ) (A : C) : Red n (Pols.obj A) ⟶ Pols.obj (Red n A) :=
  Red.desc _ (Pols.map (mk n A)) (by rw [← Pols.map_nsmul, nsmul_mk, Pols.map_zero])

@[reassoc]
lemma mk_factor (n : ℕ) (A : C) :
    mk n (Pols.obj A) ≫ factor n A = Pols.map (mk n A) := Red.mk_desc ..

variable [HasLimitsOfShape ℕᵒᵖ C]

def cut (k : ℕ) (A : C) : (base p).obj A ⟶ (red p k).obj A :=
  Hat.π p (Pols.obj A) k ≫ factor _ _

lemma map_cut (k : ℕ) {A B : C} (f : A ⟶ B) :
    (base p).map f ≫ cut p k B = cut p k A ≫ (red p k).map f := by
  change Hat.map p (Pols.map f) ≫ _ = _ ≫ Pols.map (Red.map _ f)
  rw [cut, cut, Hat.map_π_assoc, Category.assoc]
  congr 1
  rw [← cancel_epi (mk _ _), Red.mk_map_assoc, mk_factor, mk_factor_assoc,
    ← Pols.map_comp, ← Pols.map_comp, Red.mk_map]

lemma action_cut (k : ℕ) (A : C) :
    (action p).app A ≫ cut p k A = cut p k A ≫ (z p k).app A := by
  change Hat.map p (Pols.z.app A) ≫ _ = _ ≫ Pols.z.app (Red _ A)
  rw [cut, Hat.map_π_assoc, Category.assoc]
  congr 1
  rw [← cancel_epi (mk _ _), Red.mk_map_assoc, mk_factor, mk_factor_assoc, Pols.z.naturality]

section

variable [HasExactColimitsOfShape (Discrete ℤ) C]

omit [HasLimitsOfShape ℕᵒᵖ C] in
lemma pols_ses (n : ℕ) {A : C} (h : TF n A) :
    IsSES (n • 𝟙 (Pols.obj A)) (Pols.map (mk n A)) := by
  have t : IsSES (n • 𝟙 A) (mk n A) :=
    letI := h.mono
    IsSES.cokernel _
  have := t.map Pols
  rwa [Pols.map_nsmul, Pols.map_id] at this

omit [HasLimitsOfShape ℕᵒᵖ C] in
lemma factor_iso (n : ℕ) {A : C} (h : TF n A) : IsIso (factor n A) := by
  have t := pols_ses n h
  refine ⟨t.desc _ (condition _ _), ?_, ?_⟩
  · rw [← cancel_epi (mk _ _), mk_factor_assoc, t.g_desc, Category.comp_id]
  · have := t.epi
    rw [← cancel_epi (Pols.map (mk n A)), t.g_desc_assoc, mk_factor, Category.comp_id]

lemma cut_ses (k : ℕ) {A : C} (h : TF p A) :
    IsSES (p^k • 𝟙 _) (cut p k A) := by
  have t : TF p (Pols.obj A) := (pols_ses p h).mono
  have b : IsSES (p^k • 𝟙 _) (Hat.π p (Pols.obj A) k) :=
    ⟨(t.flatTower.exact_limit k).pair, (t.hat.pow k).mono, inferInstance⟩
  have := factor_iso _ (h.pow k)
  exact b.of_iso (.refl _) (.refl _) (asIso (factor _ _))
    (by simp) (by rw [Iso.refl_hom, Category.id_comp]; rfl)

end

/-! ## Level complexes -/

variable {X : ℤ → C} (D : Ink X)

abbrev level (k : ℕ) := atZ D (z p k)

abbrev spin (k : ℕ) := act D (z p k)

def proj (k : ℕ) : whole D p ⟶ level p D k :=
  between D _ _ (fun i => cut p k (X i)) (fun _ _ => map_cut p k) (fun _ => action_cut p k _)

lemma shift_proj (k : ℕ) :
    shift D p ≫ proj p D k = proj p D k ≫ spin p D k := by
  ext i
  exact action_cut p k (X i)

def drop {k l : ℕ} (hk : k ≤ l) : level p D l ⟶ level p D k :=
  between D _ _ (fun i => Pols.map (Red.restrict (pow_dvd_pow p hk) (X i)))
    (fun _ _ f => by
      change Pols.map (Red.map _ f) ≫ _ = _ ≫ Pols.map (Red.map _ f)
      rw [← Pols.map_comp, ← Pols.map_comp, Red.map_restrict])
    (fun i => (Pols.z.naturality (Red.restrict _ (X i))).symm)

lemma proj_drop {k l : ℕ} (hk : k ≤ l) :
    proj p D l ≫ drop p D hk = proj p D k := by
  ext i
  change cut p l (X i) ≫ Pols.map _ = cut p k (X i)
  rw [cut, cut, ← Hat.π_restrict _ _ hk, Category.assoc, Category.assoc]
  congr 1
  rw [← cancel_epi (mk _ _), mk_factor_assoc, Red.mk_restrict_assoc, mk_factor,
    ← Pols.map_comp, Red.mk_restrict]

variable [HasExactColimitsOfShape (Discrete ℤ) C] (h : ∀ i, TF p (X i))
include h

lemma proj_ses (k : ℕ) :
    IsSES (p^k • 𝟙 (whole D p)) (proj p D k) := by
  refine .of_f fun i => ?_
  exact cut_ses p k (h i)

/-! ## Cohomology as cross-image -/

omit [HasExactColimitsOfShape (Discrete ℤ) C] h in
private lemma homology_mul (n : ℕ) (i : ℤ) :
    homologyMap (n • 𝟙 (whole D p)) i = n • 𝟙 _ := by
  refine Eq.trans ((homologyFunctor C (.up ℤ) i).map_nsmul (f:=𝟙 (whole D p)) (n:=n)) ?_
  exact congrArg (n • ·) (homologyMap_id _ _)

lemma cross (i : ℤ) (k b : ℕ)
    (hk : p^k • 𝟙 ((whole D p).homology i) = 0)
    (hb : p^b • 𝟙 ((whole D p).homology (i+1)) = 0) :
    Mono (homologyMap (proj p D k) i) ∧
    ∃ q : (level p D (k+b)).homology i ⟶ (whole D p).homology i,
      Epi q ∧
      q ≫ homologyMap (proj p D k) i = homologyMap (drop p D (Nat.le_add_right k b)) i ∧
      homologyMap (spin p D (k+b)) i ≫ q = q ≫ homologyMap (shift D p) i := by
  have s := proj_ses p D h k
  have t := proj_ses p D h (k+b)
  have m : Mono (homologyMap (proj p D k) i) :=
    (s.exact₂ i).mono_iff.mpr (by rw [homology_mul, hk])
  let d := drop p D (Nat.le_add_right k b)
  have f := t.δ_natural s (p^b • 𝟙 _) (𝟙 _) d
    (by rw [comp_nsmul, Category.comp_id, Category.comp_id, ← mul_smul, pow_add])
    (by rw [Category.id_comp, proj_drop]) i
  rw [homology_mul, hb, comp_zero] at f
  let q := (s.exact₃ i).lift _ f
  have e : q ≫ homologyMap (proj p D k) i = homologyMap d i := (s.exact₃ i).lift_f _ _
  refine ⟨m, q, ?_, e, ?_⟩
  · refine epi_of_epi_fac (show homologyMap (proj p D (k+b)) i ≫ q = 𝟙 _ from ?_)
    rw [← cancel_mono (homologyMap (proj p D k) i), Category.id_comp, Category.assoc, e,
      ← homologyMap_comp, proj_drop]
  · rw [← cancel_mono (homologyMap (proj p D k) i), Category.assoc, Category.assoc, e,
      homologyMap_square (shift_proj p D k), reassoc_of% e]
    apply homologyMap_square
    ext j
    exact (Pols.z.naturality (Red.restrict _ (X j))).symm

variable [LengthInf C] [SubobjectComplete C] [LengthInf.Continuous C]
  [HasColimitsOfShape ℕ C] [HasExactColimitsOfShape ℕ C]
  {U : Set (𝟭 C ⟶ 𝟭 C)}

/-- The cross-image is a z-equivariant subquotient of a level term. -/
lemma flat (kill : ∀ i, ∃ k : ℕ, p^k • 𝟙 ((whole D p).homology i) = 0)
    (i : ℤ) (hf : ∀ k : ℕ, elen (Red (p^k) (X i)) ≠ ⊤)
    (hu : ∀ (k : ℕ) (s : U), IsIso (s.val.app (Red (p^k) (X i)))) :
    FlatIndex U (homologyMap (shift D p) i) := by
  obtain ⟨k,hk⟩ := kill i
  obtain ⟨b,hb⟩ := kill (i+1)
  obtain ⟨_,q,_,_,e⟩ := cross p D h i k b hk hb
  let K := level p D (k+b)
  refine Pols.flatIndex_of_subquotient (hu (k+b)) (hf _) (K.iCycles i)
    (K.homologyπ i ≫ q) (cyclesMap (spin p D (k+b)) i) (cyclesMap_i ..) ?_
  rw [Category.assoc, ← e, homologyπ_naturality_assoc]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Annulus.Special
