module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.StdD.Tower
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TunnelUnit

/-! Hauling bounded derived objects along constant embedding. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tide

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category SharedCat CochainComplex DerivedCategory

attribute [local instance] HasDerivedCategory.standard

variable {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]

def tack (n : ℤ) : CochainComplex C ℤ ⥤ StdD C :=
  (ComplexShape.embeddingUpIntLE n).truncLEFunctor C ⋙ locD

instance (n : ℤ) : (tack (C := C) n).Additive where
  map_add {X Y} f g := by
    change locD.map (truncLEMap (f + g) n) =
      locD.map (truncLEMap f n) + locD.map (truncLEMap g n)
    rw [← locD.map_add]
    congr 1
    have : Mono (Y.ιTruncLE n) := inferInstanceAs
      (Mono (HomologicalComplex.ιTruncLE Y (ComplexShape.embeddingUpIntLE n)))
    rw [← cancel_mono (Y.ιTruncLE n), ιTruncLE_naturality, Preadditive.add_comp,
      ιTruncLE_naturality, ιTruncLE_naturality, Preadditive.comp_add]

lemma tack_iso {X Y : CochainComplex C ℤ} {n : ℤ} (f : X ⟶ Y) :
    IsIso ((tack n).map f) ↔ ∀ i ≤ n, QuasiIsoAt f i :=
  (isIso_Q_map_iff_quasiIso C (truncLEMap f n)).trans (quasiIso_truncLEMap_iff f n)

abbrev heart (C : Type*) [Category* C] [Abelian C] (i : ℤ) : StdD C ⥤ C :=
  homologyFunctor C i

def heartTack (X : CochainComplex C ℤ) {i n : ℤ} (h : i ≤ n) :
    (heart C i).obj ((tack n).obj X) ≅ X.homology i :=
  have := (quasiIsoAt_iff_isIso_homologyMap (X.ιTruncLE n) i).mp (X.quasiIsoAt_ιTruncLE n i h)
  (homologyFunctorFactors C i).app (X.truncLE n) ≪≫
    @asIso _ _ _ _ (HomologicalComplex.homologyMap (X.ιTruncLE n) i) this

def Band (n : ℤ) (X : StdD C) : Prop :=
  IsGE X 0 ∧ IsLE X n

lemma tack_band (X : CochainComplex C ℤ) (h : X.IsGE 0) (n : ℤ) :
    Band n ((tack n).obj X) := by
  change Band n (Q.obj (X.truncLE n))
  have := StdD.keptGE X 0 n
  exact ⟨inferInstance, inferInstance⟩

section

variable (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

abbrev haul : StdD C ⥤ StdD D := F.mapDerivedCategory

def haulTack (X : CochainComplex C ℤ) (n : ℤ) :
    (haul F).obj ((tack n).obj X) ≅ (tack n).obj ((StdD.send F).obj X) :=
  StdD.factor F _ ≪≫ StdD.cutPush F _ _

lemma Band.send {n : ℤ} {X : StdD C} (h : Band n X) : Band n ((haul F).obj X) := by
  obtain ⟨_,_⟩ := h
  obtain ⟨K,_,_,⟨e⟩⟩ := X.exists_iso_Q_obj_of_isGE_of_isLE 0 n
  let i := (haul F).mapIso e ≪≫ StdD.factor F K
  have := StdD.sentGE F K 0
  have := StdD.sentLE F K n
  exact ⟨TStructure.t.isGE_of_iso i.symm 0, TStructure.t.isLE_of_iso i.symm n⟩

def heartHaul (X : StdD C) (i : ℤ) :
    (heart D i).obj ((haul F).obj X) ≅ F.obj ((heart C i).obj X) :=
  let K := Q.objPreimage X
  let e := Q.objObjPreimageIso X
  (heart D i).mapIso ((haul F).mapIso e.symm ≪≫ StdD.factor F K) ≪≫
    (homologyFunctorFactors D i).app _ ≪≫ K.mapHomologyIso F i ≪≫
      F.mapIso (((homologyFunctorFactors C i).app K).symm ≪≫ (heart C i).mapIso e)

variable {F} (H : StdD.BddFF F)
include H

private lemma ff {n : ℤ} {X Y : StdD C} (h : Band n X) (k : Band n Y) :
    Function.Bijective ((haul F).map (X := X) (Y := Y)) := by
  obtain ⟨_,_⟩ := h
  obtain ⟨_,_⟩ := k
  exact (StdD.bddFF_iff F).mp H X Y 0 n 0 n

lemma haul_iso {n : ℤ} {X Y : StdD C} (h : Band n X) (k : Band n Y)
    (e : (haul F).obj X ≅ (haul F).obj Y) : Nonempty (X ≅ Y) := by
  obtain ⟨f,a⟩ := (ff H h k).surjective e.hom
  obtain ⟨g,b⟩ := (ff H k h).surjective e.inv
  refine ⟨f, g, (ff H h h).injective ?_, (ff H k k).injective ?_⟩
  · rw [Functor.map_comp, a, b, e.hom_inv_id, (haul F).map_id]
  · rw [Functor.map_comp, a, b, e.inv_hom_id, (haul F).map_id]

theorem descend {A : Type*} [Category* A] [Preadditive A]
    (M : A ⥤ StdD D) [M.Additive] (n : ℤ)
    (b : ∀ a, Band n (M.obj a))
    (v : ∀ a i, i ≤ n → F.essImage ((heart D i).obj (M.obj a))) :
    ∃ N : A ⥤ StdD C, N.Additive ∧ (∀ a, Band n (N.obj a)) ∧
      Nonempty (N ⋙ haul F ≅ M) := by
  have this (a : A) : ∃ X, Band n X ∧ Nonempty ((haul F).obj X ≅ M.obj a) := by
    obtain ⟨_,_⟩ := b a
    obtain ⟨X,h,g,e⟩ := ((StdD.bddFF_iff F).mp H).hit (M.obj a) 0 n (fun i _ => v a i)
    exact ⟨X,⟨h,g⟩,e⟩
  choose X h e using this
  let i a := (e a).some
  have p {a c} := ff H (h a) (h c)
  choose g w using fun a c (f : a ⟶ c) =>
    p.surjective ((i a).hom ≫ M.map f ≫ (i c).inv)
  let N : A ⥤ StdD C :=
    { obj := X
      map := g _ _
      map_id a := p.injective (by rw [(haul F).map_id, w, M.map_id, id_comp, Iso.hom_inv_id])
      map_comp f f' := p.injective (by
        rw [w, Functor.map_comp, Functor.map_comp, w, w, assoc, assoc,
          assoc, Iso.inv_hom_id_assoc]) }
  refine ⟨N, ⟨?_⟩, h, ⟨NatIso.ofComponents i (fun f => ?_)⟩⟩
  · intro a c f f'
    apply p.injective
    change (haul F).map (g _ _ _) = (haul F).map (g _ _ f + g _ _ f')
    rw [(haul F).map_add, w, w, w, M.map_add, Preadditive.add_comp, Preadditive.comp_add]
  · change (haul F).map (g _ _ f) ≫ _ = _
    rw [w, assoc, assoc, Iso.inv_hom_id, comp_id]

end

abbrev moor : StdD C ⥤ StdD (PIP C) := haul PIP.const

def haulDouble {E : Type*} [Category* E] [Abelian E]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (G : D ⥤ E) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    {X : StdD C} {K : CochainComplex C ℤ} (e : Q.obj K ≅ X) :
    (haul G).obj ((haul F).obj X) ≅ locD.obj ((StdD.send G).obj ((StdD.send F).obj K)) :=
  (haul G).mapIso ((haul F).mapIso e.symm ≪≫ StdD.factor F _) ≪≫ StdD.factor G _

universe v
def chute {A B : Type*} [Category.{v} A] [Abelian A] [Category.{v} B] [Abelian B]
    (F : Tunnel A B) (X : StdD A) :
    moor.obj ((haul F.base).obj X) ≅ (haul F.pip).obj (moor.obj X) :=
  let e := Q.objObjPreimageIso X
  haulDouble F.base PIP.const e ≪≫
    (locD.mapIso (asIso (F.putChain (K := Q.objPreimage X) (𝟙 _)))).symm ≪≫
    (haulDouble PIP.const F.pip e).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tide
