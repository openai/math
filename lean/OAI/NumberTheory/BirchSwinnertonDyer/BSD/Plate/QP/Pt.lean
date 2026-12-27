module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TotalMaps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GeometryQP
public import Mathlib.Topology.Category.TopCat.Basic

/-!
# Point and total space functors on QP
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD

open Common Plate
open scoped Common.Analytic


set_option autoImplicit false
open scoped ComplexConjugate

namespace Plate.QP

variable {R S : Type} [CommRing R] [CommRing S]
  {X Y : QP R} {r s t : R →+* ℂ}

@[instance_reducible]
def ptFunctor (r : R →+* ℂ) : QP R ⥤ TopCat.{0} where
  obj X := .of (X.space.pt r)
  map u := TopCat.ofHom ⟨_, u.hom.continuous_app r⟩
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev pt (X : QP R) (r : R →+* ℂ) : TopCat.{0} :=
  (ptFunctor r).obj X

abbrev Hom.pt (u : X ⟶ Y) (r : R →+* ℂ) : X.pt r ⟶ Y.pt r :=
  (ptFunctor r).map u

lemma ptFunctor_bc (a : R →+* S) (q : S →+* ℂ) :
    baseChange a ⋙ ptFunctor q = ptFunctor (q.comp a) := rfl

@[instance_reducible]
def ptMap (i : ℂ →+* ℂ) (h : i.comp r = s) (hi : Continuous i) :
    ptFunctor r ⟶ ptFunctor s where
  app X := TopCat.ofHom ⟨_, X.space.continuous_map i h hi⟩
  naturality _ _ u := TopCat.ext fun _ => (u.hom.naturality _ _ _).symm

lemma ptMap_bc (a : R →+* S) {b c : S →+* ℂ}
    (i : ℂ →+* ℂ) (h : i.comp b = c) (hi : Continuous i) :
    Functor.whiskerLeft (baseChange a) (ptMap i h hi) =
      ptMap i (r := b.comp a) (s := c.comp a) (right_whisker a h) hi :=
  rfl

lemma ptMap_id (r : R →+* ℂ) :
    ptMap (.id _) (r := r) (s := r) rfl continuous_id = 𝟙 (ptFunctor r) :=
  NatTrans.ext (funext fun X => TopCat.ext fun _ => X.space.map_id _)

lemma ptMap_comp (i j : ℂ →+* ℂ)
    (h : i.comp r = s) (k : j.comp s = t) (hi : Continuous i) (hj : Continuous j) :
    ptMap i h hi ≫ ptMap j k hj =
      ptMap (j.comp i) (by rw [RingHom.comp_assoc, h, k]) (hj.comp hi) :=
  NatTrans.ext (funext fun X => TopCat.ext fun _ => X.space.map_map ..)
lemma ptMap_cancel (i : ℂ →+* ℂ)
    (h : i.comp r = s) (k : i.comp s = r) (hi : Continuous i) :
    ptMap i h hi ≫ ptMap i k hi = 𝟙 _ :=
  NatTrans.ext (funext fun X => TopCat.ext fun _ =>
    (X.space.map_map_eq (Sch.inv_complex i hi) _).trans (X.space.map_id _))

@[instance_reducible]
def ptMapIso (i : ℂ →+* ℂ) (h : i.comp r = s) (hi : Continuous i) :
    ptFunctor r ≅ ptFunctor s where
  hom := ptMap i h hi
  inv := ptMap i (by rw [← h, ← RingHom.comp_assoc, Sch.inv_complex i hi]; rfl) hi
  hom_inv_id := ptMap_cancel ..
  inv_hom_id := ptMap_cancel ..

instance (i : ℂ →+* ℂ) (h : i.comp r = s) (hi : Continuous i) :
    IsIso (ptMap i h hi) :=
  inferInstanceAs (IsIso (ptMapIso i h hi).hom)

@[instance_reducible]
def ptTransport (h : r = s) : ptFunctor r ≅ ptFunctor s :=
  ptMapIso (.id _) h continuous_id

@[instance_reducible]
def ptConj (h : (starRingEnd ℂ).comp r = s) : ptFunctor r ≅ ptFunctor s :=
  ptMapIso conj h Complex.continuous_conj

lemma ptTransport_rfl (r : R →+* ℂ) :
    ptTransport (r := r) rfl = Iso.refl (ptFunctor r) :=
  Iso.ext (ptMap_id r)

lemma ptTransport_eq (h : r = s) :
    ptTransport h = eqToIso (congrArg ptFunctor h) := by
  cases h
  exact ptTransport_rfl _

variable {B C E : Type} [TopologicalSpace B] [TopologicalSpace C] [TopologicalSpace E]
  {σ : Param R B} {τ : Param R C} {ω : Param R E}

@[instance_reducible]
def totalFunctor (σ : Param R B) : QP R ⥤ TopCat.{0} where
  obj X := .of (X.space.total σ)
  map u := TopCat.ofHom ⟨_, u.hom.continuous_total σ⟩
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev total (X : QP R) (σ : Param R B) : TopCat.{0} :=
  (totalFunctor σ).obj X

abbrev Hom.total (u : X ⟶ Y) (σ : Param R B) : X.total σ ⟶ Y.total σ :=
  (totalFunctor σ).map u

lemma totalFunctor_bc (a : R →+* S) (η : Param S B) :
    baseChange a ⋙ totalFunctor η = totalFunctor (η.pre a) := rfl

@[instance_reducible]
def ptIncl (σ : Param R B) (b : B) : ptFunctor (σ b) ⟶ totalFunctor σ where
  app X := TopCat.ofHom ⟨_, X.space.continuous_incl σ b⟩
  naturality _ _ _ := rfl

@[instance_reducible]
def ptIncl' (σ : Param R B) (b : B) (h : r = σ b) :
    ptFunctor r ⟶ totalFunctor σ :=
  (ptTransport h).hom ≫ ptIncl σ b

lemma ptIncl'_rfl (σ : Param R B) (b : B) :
    ptIncl' σ b rfl = ptIncl σ b := by
  rw [ptIncl', ptTransport_rfl]; rfl

lemma ptIncl'_bc (a : R →+* S) (η : Param S B) (b : B)
    {v : S →+* ℂ} (h : v = η b) :
    Functor.whiskerLeft (baseChange a) (ptIncl' η b h) =
      ptIncl' (η.pre a) b (r := v.comp a) (by cases h; rfl) := rfl

@[instance_reducible]
def pullTotal (σ : Param R B) (g : C → B) (hg : Continuous g) :
    totalFunctor (σ.pull g hg) ⟶ totalFunctor σ where
  app X := TopCat.ofHom ⟨_, X.space.continuous_pullTotal σ g hg⟩
  naturality _ _ _ := rfl

lemma ptIncl'_pullTotal (σ : Param R B) (g : C → B) (hg : Continuous g)
    (c : C) (h : r = σ (g c)) :
    ptIncl' (σ.pull g hg) c h ≫ pullTotal σ g hg =
      ptIncl' σ (g c) h :=
  rfl

variable (g : B → C) (i : ℂ →+* ℂ) (h : ∀ b, i.comp (σ b) = τ (g b))

@[instance_reducible]
def mapTotal (h : ∀ b, i.comp (σ b) = τ (g b))
    (hg : Continuous g) (hi : Continuous i) :
    totalFunctor σ ⟶ totalFunctor τ where
  app X := TopCat.ofHom ⟨_, X.space.continuous_mapTotal g i h hg hi⟩
  naturality X _ u := TopCat.ext fun _ =>
    (X.space.mapTotal_naturality g i h u.hom _).symm

lemma ptIncl_mapTotal (hg : Continuous g) (hi : Continuous i) (b : B) :
    ptIncl σ b ≫ mapTotal g i h hg hi =
      ptMap i (h b) hi ≫ ptIncl τ (g b) :=
  rfl

lemma ptIncl'_mapTotal (hg : Continuous g) (hi : Continuous i)
    (b : B) (c : C) (e : g b = c)
    (k : i.comp r = s) (hb : r = σ b) (hc : s = τ c) :
    ptIncl' σ b hb ≫ mapTotal g i h hg hi =
      ptMap i k hi ≫ ptIncl' τ c hc := by
  subst c
  cases hb
  cases hc
  rw [ptIncl'_rfl, ptIncl'_rfl]
  exact ptIncl_mapTotal ..

lemma mapTotal_id (σ : Param R B) :
    mapTotal id (.id _) (σ := σ) (τ := σ) (fun _ => rfl) continuous_id continuous_id =
      𝟙 _ :=
  NatTrans.ext (funext fun X => TopCat.ext fun _ => X.space.mapTotal_id _)

lemma mapTotal_comp (g' : C → E) (j : ℂ →+* ℂ)
    (k : ∀ b, j.comp (τ b) = ω (g' b))
    (hg : Continuous g) (hi : Continuous i) (hg' : Continuous g') (hj : Continuous j) :
    mapTotal g i h hg hi ≫ mapTotal g' j k hg' hj =
      mapTotal (g' ∘ g) (j.comp i)
        (fun b => by rw [RingHom.comp_assoc, h]; exact k _)
        (hg'.comp hg) (hj.comp hi) :=
  NatTrans.ext (funext fun X => TopCat.ext fun _ => X.space.mapTotal_comp g i h g' j k _)

lemma isIso_mapTotal (hg : Continuous g) (hi : Continuous i) (hg' : IsHomeomorph g) :
    IsIso (mapTotal g i h hg hi) := by
  have (X : QP R) : IsIso ((mapTotal g i h hg hi).app X) :=
    (TopCat.isIso_iff_isHomeomorph _).mpr
      ((X.space.topPB_mapTotal g i h hg hi).isHomeomorph_fst hg')
  exact NatIso.isIso_of_isIso_app _

@[instance_reducible]
def totalSnd (B : Type) [TopologicalSpace B] (r : R →+* ℂ) :
    totalFunctor (.const B r) ⟶ ptFunctor r where
  app X := TopCat.ofHom ⟨_, (X.space.constTotal B r).continuous.snd⟩
  naturality _ _ _ := rfl

lemma ptIncl_totalSnd (b : B) (r : R →+* ℂ) :
    ptIncl (.const B r) b ≫ totalSnd B r = 𝟙 _ := rfl

end Plate.QP
end BSD

end OAI.NumberTheory.BirchSwinnertonDyer
