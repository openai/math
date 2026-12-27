module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.SliceFiber
public import OAI.NumberTheory.BirchSwinnertonDyer.FiberKernel
public import OAI.NumberTheory.BirchSwinnertonDyer.LongExact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Preservation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.CohomTotal

/-!
# Slicing and exactness

For a direction `u` of a cell, we have the LES between the whole and
the two faces orthogonal to `u`. In particular exactness propagates
under composition in direction `u`.

If the direction maps are surjective, the complex is quasi-isomorphic
to that of the kernel (for finite cellular indexing).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

universe w w' v u

namespace BSD.SharedCat

open _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex

variable {C : Type*} [Category* C]

namespace LES

variable [Abelian C]
  {A B D A' B' D' : CochainComplex C ℤ}
  {g : B ⟶ D} {g' : B' ⟶ D'}
  (e : A ≅ mappingFiber g) (e' : A' ≅ mappingFiber g')

/-- LES of a mapping fiber. -/
def ofFiber : ComplexLES (e.hom ≫ mappingFiber.π g) g where
  δ' i j h := mappingFiber.δ' g i j h ≫ homologyMap e.inv j
  exact₁' i j h := by
    refine (exactPair_iff (𝟙 _) (homologyMap e.inv j) (𝟙 _) (by rw [Category.id_comp]) ?_).mp
      (mappingFiber.exact₁' g i j h)
    rw [Category.comp_id, ← homologyMap_comp, Iso.inv_hom_id_assoc]
  exact₂ i := by
    rw [homologyMap_comp, exactPair_epi_comp_iff]
    exact mappingFiber.exact₂ g i
  exact₃' i j h := (exactPair_comp_mono_iff _).mpr (mappingFiber.exact₃' g i j h)

lemma ladder_ofFiber (a : A ⟶ A') (b : B ⟶ B') (d : D ⟶ D') (h : b ≫ g' = g ≫ d)
    (w : a ≫ e'.hom = e.hom ≫ mappingFiber.map _ _ _ _ h) :
    (ofFiber e).ComplexLadder (ofFiber e') a b d where
  comm₁ i := by
    rw [← homologyMap_comp, ← homologyMap_comp, ← Category.assoc, w,
      Category.assoc, mappingFiber.map_π, Category.assoc]
  comm₂ i := by
    rw [← homologyMap_comp, ← homologyMap_comp, h]
  comm₃' i j hij := by
    simp only [ofFiber]
    rw [mappingFiber.δ'_natural_assoc _ _ _ _ h, Category.assoc,
      ← homologyMap_comp, ← homologyMap_comp]
    have : mappingFiber.map _ _ _ _ h ≫ e'.inv = e.inv ≫ a := by
      rw [← cancel_mono e'.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
        Category.assoc, w, Iso.inv_hom_id_assoc]
    rw [this]

lemma exactAt₁_iff {f : A ⟶ B} (s : ComplexLES f g) (n) :
    A.ExactAt n ↔ Epi (homologyMap g (n-1)) ∧ Mono (homologyMap g n) :=
  (exactAt_iff_isZero_homology ..).trans (s.isZero₁_iff n)

end LES

/-- Composite up to isomorphisms. -/
def Composes {A₁ B₁ A₂ B₂ A B : C}
    (f₁ : A₁ ⟶ B₁) (f₂ : A₂ ⟶ B₂) (f : A ⟶ B) : Prop :=
  ∃ (e : A ≅ A₁) (i : B₁ ≅ A₂) (j : B₂ ≅ B),
    f = e.hom ≫ f₁ ≫ i.hom ≫ f₂ ≫ j.hom

namespace Composes

variable {A₁ B₁ A₂ B₂ A B : C}
    {f₁ : A₁ ⟶ B₁} {f₂ : A₂ ⟶ B₂} {f : A ⟶ B}

lemma of_eq {f₂ : B₁ ⟶ B} {f : A₁ ⟶ B} (h : f₁ ≫ f₂ = f) :
    Composes f₁ f₂ f :=
  ⟨.refl _, .refl _, .refl _, by simp [h]⟩

lemma of_maps (e : A ⟶ A₁) (i : B₁ ⟶ A₂) (j : B₂ ⟶ B) [IsIso e] [IsIso i] [IsIso j]
    (h : f = e ≫ f₁ ≫ i ≫ f₂ ≫ j) : Composes f₁ f₂ f :=
  ⟨asIso e, asIso i, asIso j, h⟩

lemma map (h : Composes f₁ f₂ f) {D : Type*} [Category* D] (F : C ⥤ D) :
    Composes (F.map f₁) (F.map f₂) (F.map f) := by
  obtain ⟨e,i,j,rfl⟩ := h
  exact ⟨F.mapIso e, F.mapIso i, F.mapIso j, by simp⟩

lemma epi (h : Composes f₁ f₂ f) (h₁ : Epi f₁) (h₂ : Epi f₂) : Epi f := by
  obtain ⟨e,i,j,rfl⟩ := h
  infer_instance

lemma mono (h : Composes f₁ f₂ f) (h₁ : Mono f₁) (h₂ : Mono f₂) : Mono f := by
  obtain ⟨e,i,j,rfl⟩ := h
  infer_instance

end Composes

namespace Cell.Direction

variable {I J : Type*} [Preorder I] [Preorder J] {c : Cell I} {d : Cell J}
  (u : c.Direction d) [Abelian C]

section cochain
variable [c.HasCochain C] [d.HasCochain C]

def cochainLES (X : I ⥤ C) :
    ComplexLES (u.cochainProj X) (d.cochainMap (u.transition X)) :=
  LES.ofFiber (u.cochainIsoFiber X)

lemma cochainLadder {X Y : I ⥤ C} (a : X ⟶ Y) :
    (u.cochainLES X).ComplexLadder (u.cochainLES Y)
      (c.cochainMap a) (d.cochainMap (u.loMap a)) (d.cochainMap (u.hiMap a)) :=
  LES.ladder_ofFiber _ _ _ _ _ _ (u.cochainIsoFiber_naturality a)

lemma cochain_exactAt_iff (X : I ⥤ C) (n) :
    (c.cochain X).ExactAt n ↔
      Epi (homologyMap (d.cochainMap (u.transition X)) (n-1)) ∧
      Mono (homologyMap (d.cochainMap (u.transition X)) n) :=
  (u.cochainLES X).exactAt₁_iff n

lemma cochain_acyclic_iff (X : I ⥤ C) :
    (c.cochain X).Acyclic ↔ QuasiIso (d.cochainMap (u.transition X)) :=
  (u.cochainLES X).quasiIso_g_iff.symm

lemma cochain_acyclic (X : I ⥤ C) (h : IsIso (u.transition X)) : (c.cochain X).Acyclic := by
  rw [u.cochain_acyclic_iff]
  change QuasiIso (d.cochainFunctor.map _)
  infer_instance

lemma cochain_exactAt_comp {X Y Z : I ⥤ C}
    (h : Composes (u.transition X) (u.transition Y) (u.transition Z)) (n)
    (hx : (c.cochain X).ExactAt n) (hy : (c.cochain Y).ExactAt n) :
    (c.cochain Z).ExactAt n := by
  rw [u.cochain_exactAt_iff] at hx hy ⊢
  have h' i := (h.map d.cochainFunctor).map (homologyFunctor C _ i)
  exact ⟨(h' _).epi hx.1 hy.1, (h' _).mono hx.2 hy.2⟩

variable (X : I ⥤ C) {K : J ⥤ C} (a : K ⟶ u.lo X) (h : a ≫ u.transition X = 0)

omit [c.HasCochain C] in
include h in
lemma cochain_zero :
    d.cochainMap a ≫ d.cochainMap (u.transition X) = 0 := by
  let F := d.cochainFunctor (C := C)
  change F.map _ ≫ F.map _ = _
  rw [← F.map_comp, h, F.map_zero]

def kernelIncl : d.cochain K ⟶ c.cochain X :=
  mappingFiber.kernelMap _ _ (u.cochain_zero X a h) ≫ (u.cochainIsoFiber X).inv

@[reassoc] lemma kernelIncl_cochainProj :
    u.kernelIncl X a h ≫ u.cochainProj X = d.cochainMap a := by
  rw [kernelIncl, cochainProj, Category.assoc, Iso.inv_hom_id_assoc,
    mappingFiber.kernelMap_π]

@[reassoc] lemma kernelIncl_bottom (n j) :
    (u.kernelIncl X a h).f n ≫ c.π X n (u.bottom j) =
    (u.sign ⟨false,j⟩ : ℤ) • (d.π K n j ≫ a.app j) := by
  rw [kernelIncl, comp_f, Category.assoc, cochainIsoFiber_inv_bottom]
  erw [Preadditive.comp_zsmul, mappingFiber.kernelMap_f_fst_assoc, Cell.cochainMap_π]

@[reassoc] lemma kernelIncl_top (n j) :
    (u.kernelIncl X a h).f n ≫ c.π X n (u.top j) = 0 := by
  rw [kernelIncl, comp_f, Category.assoc,
    cochainIsoFiber_inv_top _ _ _ (n-1) (by omega)]
  erw [Preadditive.comp_zsmul, mappingFiber.kernelMap_f_snd_assoc, zero_comp, smul_zero]

@[reassoc] lemma kernelIncl_naturality
    (Y : I ⥤ C) {L : J ⥤ C} (b : L ⟶ u.lo Y) (h' : b ≫ u.transition Y = 0)
    (s : X ⟶ Y) (t : K ⟶ L) (w : t ≫ b = a ≫ u.loMap s) :
    d.cochainMap t ≫ u.kernelIncl Y b h' =
    u.kernelIncl X a h ≫ c.cochainMap s := by
  have hw : d.cochainMap t ≫ d.cochainMap b =
      d.cochainMap a ≫ d.cochainMap (u.loMap s) := by
    have := congrArg d.cochainFunctor.map w
    rw [Functor.map_comp, Functor.map_comp] at this
    exact this
  rw [kernelIncl, kernelIncl, ← cancel_mono (u.cochainIsoFiber Y).hom]
  simp only [Category.assoc, cochainIsoFiber_naturality, Iso.inv_hom_id,
    Category.comp_id, Iso.inv_hom_id_assoc]
  exact mappingFiber.kernelMap_natural _ _ _ _ _ _ _ _ _ hw (u.cochainSquare s)

variable {X a} [PreservesFiniteColimits (d.cochainFunctor (C := C))]

lemma quasiIso_kernelIncl (hs : IsSES a (u.transition X)) :
    QuasiIso (u.kernelIncl X a hs.zero) := by
  unfold kernelIncl
  have h : IsSES (d.cochainMap a) (d.cochainMap (u.transition X)) :=
    hs.map d.cochainFunctor
  have := mappingFiber.quasiIso_kernelMap _ _ h
  infer_instance

lemma exactAt_kernel_iff (hs : IsSES a (u.transition X)) (n) :
    (d.cochain K).ExactAt n ↔ (c.cochain X).ExactAt n := by
  have := u.quasiIso_kernelIncl hs
  exact exactAt_iff_of_quasiIsoAt (u.kernelIncl X a hs.zero) n

end cochain

section total
variable [HasLimitsOfShape (Discrete I) C] [HasLimitsOfShape (Discrete J) C]

def totalLES (X : ChDiagram I C) :
    ComplexLES (u.totalProj X) (d.totalMap (u.transition X)) :=
  LES.ofFiber (u.totalIsoFiber X)

lemma totalLadder {X Y : ChDiagram I C} (a : X ⟶ Y) :
    (u.totalLES X).ComplexLadder (u.totalLES Y)
      (c.totalMap a) (d.totalMap (u.loMap a)) (d.totalMap (u.hiMap a)) :=
  LES.ladder_ofFiber _ _ _ _ _ _ (u.totalIsoFiber_naturality a)

lemma total_exactAt_iff (X : ChDiagram I C) (n) :
    (c.total X).ExactAt n ↔
      Epi (homologyMap (d.totalMap (u.transition X)) (n-1)) ∧
      Mono (homologyMap (d.totalMap (u.transition X)) n) :=
  (u.totalLES X).exactAt₁_iff n

lemma total_acyclic_iff (X : ChDiagram I C) :
    (c.total X).Acyclic ↔ QuasiIso (d.totalMap (u.transition X)) :=
  (u.totalLES X).quasiIso_g_iff.symm

lemma total_acyclic (X : ChDiagram I C) (h : IsIso (u.transition X)) : (c.total X).Acyclic := by
  rw [u.total_acyclic_iff]
  change QuasiIso (d.totalFunctor.map _)
  infer_instance

lemma total_exactAt_comp {X Y Z : ChDiagram I C}
    (h : Composes (u.transition X) (u.transition Y) (u.transition Z)) (n)
    (hx : (c.total X).ExactAt n) (hy : (c.total Y).ExactAt n) :
    (c.total Z).ExactAt n := by
  rw [u.total_exactAt_iff] at hx hy ⊢
  have h' i := (h.map d.totalFunctor).map (homologyFunctor C _ i)
  exact ⟨(h' _).epi hx.1 hy.1, (h' _).mono hx.2 hy.2⟩

variable (X : ChDiagram I C) {K : ChDiagram J C} (a : K ⟶ u.lo X) (h : a ≫ u.transition X = 0)

omit [HasLimitsOfShape (Discrete I) C] in
include h in
lemma total_zero :
    d.totalMap a ≫ d.totalMap (u.transition X) = 0 := by
  let F := d.totalFunctor (C := C)
  change F.map _ ≫ F.map _ = _
  rw [← F.map_comp, h, F.map_zero]

def totalKernelIncl : d.total K ⟶ c.total X :=
  mappingFiber.kernelMap _ _ (u.total_zero X a h) ≫ (u.totalIsoFiber X).inv

@[reassoc] lemma totalKernelIncl_totalProj :
    u.totalKernelIncl X a h ≫ u.totalProj X = d.totalMap a := by
  rw [totalKernelIncl, totalProj, Category.assoc, Iso.inv_hom_id_assoc,
    mappingFiber.kernelMap_π]

@[reassoc] lemma totalKernelIncl_bottom (n q j) :
    (u.totalKernelIncl X a h).f n ≫ c.totalπ X n q (u.bottom j) =
    (u.sign ⟨false,j⟩ : ℤ) • (d.totalπ K n q j ≫ (a.app j).f q) := by
  rw [totalKernelIncl, comp_f, Category.assoc, totalIsoFiber_inv_bottom]
  erw [Preadditive.comp_zsmul, mappingFiber.kernelMap_f_fst_assoc, Cell.totalMap_totalπ]

@[reassoc] lemma totalKernelIncl_top (n q j) :
    (u.totalKernelIncl X a h).f n ≫ c.totalπ X n q (u.top j) = 0 := by
  rw [totalKernelIncl, comp_f, Category.assoc,
    totalIsoFiber_inv_top _ _ _ (n-1) (by omega)]
  erw [Preadditive.comp_zsmul, mappingFiber.kernelMap_f_snd_assoc, zero_comp, smul_zero]

@[reassoc] lemma totalKernelIncl_naturality
    (Y : ChDiagram I C) {L : ChDiagram J C} (b : L ⟶ u.lo Y) (h' : b ≫ u.transition Y = 0)
    (s : X ⟶ Y) (t : K ⟶ L) (w : t ≫ b = a ≫ u.loMap s) :
    d.totalMap t ≫ u.totalKernelIncl Y b h' =
    u.totalKernelIncl X a h ≫ c.totalMap s := by
  have hw : d.totalMap t ≫ d.totalMap b =
      d.totalMap a ≫ d.totalMap (u.loMap s) := by
    have := congrArg d.totalFunctor.map w
    rw [Functor.map_comp, Functor.map_comp] at this
    exact this
  rw [totalKernelIncl, totalKernelIncl, ← cancel_mono (u.totalIsoFiber Y).hom]
  simp only [Category.assoc, totalIsoFiber_naturality, Iso.inv_hom_id,
    Category.comp_id, Iso.inv_hom_id_assoc]
  exact mappingFiber.kernelMap_natural _ _ _ _ _ _ _ _ _ hw (u.totalSquare s)

variable {X a} [PreservesFiniteColimits (d.totalFunctor (C := C))]

lemma quasiIso_totalKernelIncl (hs : IsSES a (u.transition X)) :
    QuasiIso (u.totalKernelIncl X a hs.zero) := by
  unfold totalKernelIncl
  have h : IsSES (d.totalMap a) (d.totalMap (u.transition X)) :=
    hs.map d.totalFunctor
  have := mappingFiber.quasiIso_kernelMap _ _ h
  infer_instance

lemma total_exactAt_kernel_iff (hs : IsSES a (u.transition X)) (n) :
    (d.total K).ExactAt n ↔ (c.total X).ExactAt n := by
  have := u.quasiIso_totalKernelIncl hs
  exact exactAt_iff_of_quasiIsoAt (u.totalKernelIncl X a hs.zero) n

end total

lemma total_acyclic_of_quasiIso [HasLimitsOfShape (Discrete I) C] [Finite J]
    (X : ChDiagram I C) (h : ∀ j, QuasiIso ((u.transition X).app j)) :
    (c.total X).Acyclic :=
  (u.total_acyclic_iff X).mpr (d.quasiIso_totalMap _ h)

end Cell.Direction
end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
