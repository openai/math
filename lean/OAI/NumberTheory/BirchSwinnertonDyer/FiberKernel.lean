module
public import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.mappingFiber.LES

/-!
# Comparing fibers with kernels and cokernels

For a short exact sequence with maps `f g`:
* `kernelMap f g` is a quasi-isomorphism to the fiber of `g`.
* `cokernelMap f g` is a quasi-isomorphism from the fiber of `f` to
  the loop on the last term.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex
open scoped ZeroObject

namespace CategoryTheory.IsSES

variable {C : Type*} [Category* C] [Abelian C] {X Y Z : C}

lemma of_split {f : X ⟶ Y} {g : Y ⟶ Z} (r : Y ⟶ X) (s : Z ⟶ Y)
    (w : f ≫ g = 0) (fr : f ≫ r = 𝟙 _) (sg : s ≫ g = 𝟙 _)
    (id : r ≫ f + g ≫ s = 𝟙 _) :
    IsSES f g :=
  let spl : (ShortComplex.mk f g w).Splitting := ⟨r,s,fr,sg,id⟩
  spl.shortExact.ses

lemma biprod_inl (X Y : C) : IsSES (biprod.inl : X ⟶ X ⊞ Y) biprod.snd :=
  of_split biprod.fst biprod.inr biprod.inl_snd biprod.inl_fst biprod.inr_snd biprod.total

lemma biprod_inr (X Y : C) : IsSES (biprod.inr : Y ⟶ X ⊞ Y) biprod.fst :=
  of_split biprod.snd biprod.inl biprod.inr_fst biprod.inr_snd biprod.inl_fst
    ((add_comm ..).trans biprod.total)

lemma id_zero (X : C) : IsSES (𝟙 X) (0 : X ⟶ 0) :=
  of_split (𝟙 X) 0 (by simp) (by simp) ((isZero_zero C).eq_of_src _ _) (by simp)

lemma zero_id (X : C) : IsSES (0 : 0 ⟶ X) (𝟙 X) :=
  of_split 0 (𝟙 X) (by simp) ((isZero_zero C).eq_of_src _ _) (by simp) (by simp)

variable {K L M : CochainComplex C ℤ} {f : K ⟶ L} {g : L ⟶ M}

lemma quasiIso_f_iff (h : IsSES f g) : QuasiIso f ↔ M.Acyclic := by
  refine ⟨h.shortExact.acyclic_X₃, fun ha => ⟨fun i => ?_⟩⟩
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have := (h.exact₁' (i-1) i (by omega)).mono_iff.mpr
    ((ha (i-1)).isZero_homology.eq_of_src _ _)
  have := (h.exact₂ i).epi_iff.mpr ((ha i).isZero_homology.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

lemma quasiIso_g_iff (h : IsSES f g) : QuasiIso g ↔ K.Acyclic := by
  refine ⟨h.shortExact.acyclic_X₁, fun ha => ⟨fun i => ?_⟩⟩
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have := (h.exact₂ i).mono_iff.mpr ((ha i).isZero_homology.eq_of_src _ _)
  have := (h.exact₃ i).epi_iff.mpr ((ha (i+1)).isZero_homology.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

end CategoryTheory.IsSES

namespace CochainComplex.mappingFiber
open _root_.CochainComplex

variable {C : Type*} [Category* C] [Abelian C]
  {X Y Z : CochainComplex C ℤ}
  (f : X ⟶ Y) (g : Y ⟶ Z) (h : f ≫ g = 0)

/-- A map to a fiber with second component zero. -/
def kernelMap : X ⟶ mappingFiber g :=
  lift g f (fun _ _ _ => 0) <| by
    intro i _ _ _ _
    simpa using congrArg (fun a => a.f i) h

@[reassoc (attr := simp)]
lemma kernelMap_f_fst (i : ℤ) :
    (kernelMap f g h).f i ≫ fst g i = f.f i := by simp [kernelMap]

@[reassoc (attr := simp)]
lemma kernelMap_f_snd (i j : ℤ) (hji : j + 1 = i) :
    (kernelMap f g h).f i ≫ snd g i j hji = 0 := by simp [kernelMap]

@[reassoc (attr := simp)]
lemma kernelMap_π : kernelMap f g h ≫ π g = f := by ext; simp

lemma map_from_zero_target :
    map (0 : X ⟶ 0) g f 0 (by simp [h]) =
      π _ ≫ kernelMap f g h := by
  ext i
  apply hom_ext g (i-1) (by omega) <;> simp

lemma π_isIso_of_isZero (u : X ⟶ Y) (hy : IsZero Y) :
    IsIso (π u) := by
  refine ⟨kernelMap (𝟙 X) u (hy.eq_of_tgt _ _), ?_, kernelMap_π ..⟩
  ext i
  apply hom_ext u (i-1) (by omega)
  · simp
  · exact ((eval C (ComplexShape.up ℤ) (i-1)).map_isZero hy).eq_of_tgt _ _

instance : IsIso (π (0 : X ⟶ 0)) := π_isIso_of_isZero _ (isZero_zero _)

lemma ses_kernelMap (e : IsSES f g) :
    IsSES (kernelMap f g e.zero) (map g (𝟙 Z) g (𝟙 Z) rfl) := by
  have e' : IsSES (map (0 : X ⟶ 0) g f 0 (by simp [e.zero]))
      (map g (𝟙 Z) g (𝟙 Z) rfl) :=
    isSES_map e (.zero_id _)
  apply e'.of_iso (asIso (π _)) (Iso.refl _) (Iso.refl _)
  · simp [map_from_zero_target _ _ e.zero]
  · simp

lemma quasiIso_kernelMap (e : IsSES f g) :
    QuasiIso (kernelMap f g e.zero) :=
  (ses_kernelMap f g e).quasiIso_f_iff.mpr (acyclic_id Z)

/-- Canonical map from the fiber to the loop of a cokernel. -/
abbrev cokernelMap : mappingFiber f ⟶ loop Z :=
  map _ _ 0 g (by simp [h])

lemma ses_cokernelMap (e : IsSES f g) :
    IsSES (map (𝟙 X) f (𝟙 X) f rfl) (cokernelMap f g e.zero) :=
  isSES_map (.id_zero _) e

lemma quasiIso_cokernelMap (e : IsSES f g) :
    QuasiIso (cokernelMap f g e.zero) :=
  (ses_cokernelMap f g e).quasiIso_g_iff.mpr (acyclic_id X)

section
variable {X' Y' Z' : CochainComplex C ℤ}
  (f' : X' ⟶ Y') (g' : Y' ⟶ Z') (h' : f' ≫ g' = 0)
  (a : X ⟶ X') (b : Y ⟶ Y') (c : Z ⟶ Z')
  (hf : a ≫ f' = f ≫ b) (hg : b ≫ g' = g ≫ c)

include hf in
@[reassoc]
lemma kernelMap_natural :
    a ≫ kernelMap f' g' h' = kernelMap f g h ≫ map g g' b c hg := by
  ext i
  apply hom_ext g' (i-1) (by omega)
  · simpa using congrArg (fun z => z.f i) hf
  · simp

include hg in
@[reassoc]
lemma cokernelMap_natural :
    map f f' a b hf ≫ cokernelMap f' g' h' = cokernelMap f g h ≫ loopMap c := by
  simp only [cokernelMap, loopMap, ← map_comp, comp_zero, zero_comp, hg]

end

lemma quasiIso_loopMap_iff :
    QuasiIso (loopMap f) ↔ QuasiIso f :=
  ⟨fun hm => quasiIso_right _ _ _ _ _ hm (by infer_instance),
    fun _ => by unfold loopMap; infer_instance⟩

lemma quasiIso_ι (hx : X.Acyclic) : QuasiIso (ι f) :=
  (ses f).quasiIso_f_iff.mpr hx

lemma quasiIso_π_iff : QuasiIso (π f) ↔ Y.Acyclic := by
  rw [(ses f).quasiIso_g_iff, loop, acyclic_iff, quasiIso_iff]
  exact forall_congr' fun i => quasiIsoAt_iff_exactAt _ i
    (.of_isZero ((eval C (ComplexShape.up ℤ) i).map_isZero (isZero_zero _)))

end CochainComplex.mappingFiber

end OAI.NumberTheory.BirchSwinnertonDyer
