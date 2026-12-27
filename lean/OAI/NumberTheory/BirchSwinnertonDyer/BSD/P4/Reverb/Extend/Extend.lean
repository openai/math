module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Reverb.Signal
import Mathlib.CategoryTheory.Filtered.Final
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPairLimit

/-!
# Exact amplification by filtered extension

`Extend`: to produce this structure it suffices to know exactness on finite
type modules (over a Noetherian ring), given AB5. We extend over a module
by taking a filtered colimit over finite type submodules.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex BSD.SharedCat
namespace BSD.P4.Reverb
open Common Strict

namespace Extend

variable {R : Type} [CommRing R]
  {X Y Z : ModuleCat.{0} R}

abbrev I (X : ModuleCat.{0} R) := {M : Submodule R X // M.FG}

instance : Nonempty (I X) := ⟨⟨⊥,Submodule.fg_bot⟩⟩
instance : IsDirectedOrder (I X) where
  directed i j := ⟨⟨_,i.2.sup j.2⟩, (le_sup_left : i.val ≤ _), (le_sup_right : j.val ≤ _)⟩

abbrev fam (X : ModuleCat.{0} R) : I X ⥤ ModuleCat R where
  obj i := ModuleCat.of R i.val
  map u := ModuleCat.ofHom (Submodule.inclusion (leOfHom u))
  map_id _ := rfl
  map_comp _ _ := rfl


lemma fg (i : I X) : Module.Finite R ((fam X).obj i) :=
  Module.Finite.iff_fg.mpr i.2

abbrev sub (i : I X) : (fam X).obj i ⟶ X := ModuleCat.ofHom i.val.subtype

abbrev push (f : X ⟶ Y) : I X ⥤ I Y where
  obj i := ⟨_,i.2.map f.hom⟩
  map u := homOfLE (Submodule.map_mono (leOfHom u))

abbrev Fits (f : X ⟶ Y) (i : I X) (j : I Y) : Prop :=
  ∀ x ∈ i.val, f x ∈ j.val

lemma fits (f : X ⟶ Y) (i : I X) : Fits f i ((push f).obj i) :=
  fun _ h => ⟨_,h,rfl⟩

abbrev onSub {f : X ⟶ Y} {i : I X} {j : I Y} (h : Fits f i j) :
    (fam X).obj i ⟶ (fam Y).obj j :=
  ModuleCat.ofHom (f.hom.restrict h)

variable {A : Type*} [Category* A] [HasFilteredColimitsOfSize.{0,0} A]
  (T : ModuleCat.{0} R ⥤ A)

abbrev obj (X : ModuleCat.{0} R) := colimit (fam X ⋙ T)

abbrev ι (i : I X) := colimit.ι (fam X ⋙ T) i

def cocone (f : X ⟶ Y) : Cocone (fam X ⋙ T) where
  pt := obj T Y
  ι :=
    { app := fun i => T.map (onSub (fits f i)) ≫ ι T _
      naturality := fun i j u => by
        unfold ι
        erw [Functor.const_obj_map, Category.comp_id,
          ← colimit.w (fam Y ⋙ T) ((push f).map u),
          ← Category.assoc, ← Category.assoc,
          Functor.comp_map, Functor.comp_map, ← T.map_comp, ← T.map_comp]
        rfl }

def map (f : X ⟶ Y) : obj T X ⟶ obj T Y :=
  colimit.desc _ (cocone T f)

@[reassoc]
lemma ι_map {f : X ⟶ Y} {i j} (h : Fits f i j) :
    ι T i ≫ map T f = T.map (onSub h) ≫ ι T j := by
  refine (colimit.ι_desc (cocone T f) i).trans ?_
  let u : (push f).obj i ⟶ j := homOfLE (by rintro _ ⟨x,hx,rfl⟩; exact h x hx)
  change T.map _ ≫ ι T _ = _
  unfold ι
  erw [← colimit.w (fam Y ⋙ T) u,
    ← Category.assoc, Functor.comp_map, ← T.map_comp]
  rfl

abbrev along : ModuleCat.{0} R ⥤ A where
  obj := obj T
  map := map T
  map_id X := by
    apply colimit.hom_ext
    intro i
    have h : Fits (𝟙 X) i i := fun _ e => e
    rw [ι_map T h, show onSub h = 𝟙 _ from rfl, T.map_id, Category.id_comp,
      Category.comp_id]
  map_comp f g := by
    apply colimit.hom_ext
    intro i
    have h : Fits (f ≫ g) i _ := fun x e => fits g _ _ (fits f i x e)
    rw [ι_map T h, ι_map_assoc T (fits f i), ι_map T (fits g _), ← Category.assoc,
      ← T.map_comp]
    rfl

def target (X : ModuleCat.{0} R) : Cocone (fam X ⋙ T) where
  pt := T.obj X
  ι :=
    { app := fun i => T.map (sub i)
      naturality := fun _ _ u => by
        erw [Functor.const_obj_map, Category.comp_id, Functor.comp_map, ← T.map_comp]
        rfl }

def back (X : ModuleCat.{0} R) : obj T X ⟶ T.obj X := colimit.desc _ (target T X)

@[reassoc]
lemma ι_back (i : I X) :
    ι T i ≫ back T X = T.map (sub i) :=
  colimit.ι_desc ..

def counit : along T ⟶ T where
  app X := back T X
  naturality X Y f := by
    apply colimit.hom_ext
    intro i
    erw [ι_map_assoc T (fits f i), ι_back, ι_back_assoc, ← T.map_comp, ← T.map_comp]
    rfl

instance (X : ModuleCat.{0} R) [Module.Finite R X] : IsIso (back T X) := by
  let t : I X := ⟨⊤, Module.Finite.fg_top⟩
  let b : X ⟶ (fam X).obj t := ModuleCat.ofHom (LinearMap.id.codRestrict _ (fun _ => trivial))
  refine ⟨T.map b ≫ ι T t, ?_, ?_⟩
  · apply colimit.hom_ext
    intro i
    erw [ι_back_assoc, ← Category.assoc, ← T.map_comp, Category.comp_id]
    exact colimit.w (fam X ⋙ T) (homOfLE (show i ≤ t from (le_top : i.val ≤ ⊤)))
  · erw [Category.assoc, ι_back, ← T.map_comp]
    exact T.map_id _

instance [Abelian A] [T.Additive] : (along T).Additive where
  map_add {X Y f g} := by
    apply colimit.hom_ext; intro i
    obtain ⟨j,hf,hg⟩ := exists_ge_ge ((push f).obj i) ((push g).obj i)
    have a : Fits f i j := fun x e => hf (fits f i x e)
    have b : Fits g i j := fun x e => hg (fits g i x e)
    have c : Fits (f + g) i j := fun x e => j.val.add_mem (a x e) (b x e)
    rw [Preadditive.comp_add, ι_map T a, ι_map T b, ι_map T c,
      ← Preadditive.add_comp, ← T.map_add]
    rfl

instance (g : Y ⟶ Z) [Epi g] : (push g).Final := by
  rw [Functor.final_iff_of_isFiltered]
  refine ⟨fun i => ?_, fun _ _ => ⟨_, 𝟙 _, Subsingleton.elim ..⟩⟩
  obtain ⟨s,hs⟩ := i.prop
  choose f hf using (ModuleCat.epi_iff_surjective g).mp inferInstance
  classical
  let t := s.image f
  refine ⟨⟨_, Submodule.fg_span t.finite_toSet⟩, ⟨homOfLE ?_⟩⟩
  change i.val ≤ _
  rw [← hs, Submodule.span_le]
  exact fun x hx => ⟨f x, Submodule.subset_span (Finset.mem_image_of_mem _ hx), hf x⟩

variable [IsNoetherianRing R]

abbrev pre (f : X ⟶ Y) [Mono f] : I Y ⥤ I X where
  obj j :=
    ⟨j.val.comap f.hom, Submodule.fg_of_fg_map_injective f.hom
      ((ModuleCat.mono_iff_injective _).mp inferInstance)
      (j.prop.of_le (Submodule.map_comap_le _ _))⟩
  map u := homOfLE (Submodule.comap_mono (leOfHom u))

instance (f : X ⟶ Y) [Mono f] : (pre f).Final := by
  rw [Functor.final_iff_of_isFiltered]
  exact ⟨fun i => ⟨(push f).obj i, ⟨homOfLE (fits f i)⟩⟩,
    fun _ _ => ⟨_, 𝟙 _, Subsingleton.elim ..⟩⟩

lemma fits_pre (f : X ⟶ Y) [Mono f] (j : I Y) :
    Fits f ((pre f).obj j) j := fun _ => id

lemma ses_piece (f : X ⟶ Y) [Mono f] (g : Y ⟶ Z) (h : IsSES f g) (j : I Y) :
    IsSES (onSub (fits_pre f j)) (onSub (fits g j)) := by
  refine .of_module ?_ ?_ ?_
  · exact fun _ _ e => Subtype.ext
      ((ModuleCat.mono_iff_injective f).mp h.mono (congrArg Subtype.val e))
  · intro y
    rw [Subtype.ext_iff]
    change g y.val = 0 ↔ _
    rw [h.toExactPair.ex]
    constructor
    · rintro ⟨x,hx⟩
      exact ⟨⟨x, show f x ∈ _ from hx.symm ▸ y.prop⟩,Subtype.ext hx⟩
    · rintro ⟨x,rfl⟩
      exact ⟨_,rfl⟩
  · rintro ⟨_,x,hx,rfl⟩; exact ⟨⟨x,hx⟩,rfl⟩

variable [Abelian A] [AB5OfSize.{0,0} A]

def FinExact : Prop :=
  ∀ {X Y Z : ModuleCat R} (f : X ⟶ Y) (g : Y ⟶ Z),
    Module.Finite R X → Module.Finite R Y → Module.Finite R Z →
      IsSES f g → IsSES (T.map f) (T.map g)

lemma ses (hT : FinExact T) (f : X ⟶ Y) (g : Y ⟶ Z) (h : IsSES f g) :
    IsSES ((along T).map f) ((along T).map g) := by
  have := h.mono
  have := h.epi
  let a : pre f ⋙ fam X ⟶ fam Y :=
    { app := fun j => onSub (fits_pre f j)
      naturality := fun _ _ _ => rfl }
  let b : fam Y ⟶ push g ⋙ fam Z :=
    { app := fun j => onSub (fits g j)
      naturality := fun _ _ _ => rfl }
  exact IsSES.of_isColimit
    ((Functor.Final.isColimitWhiskerEquiv (pre f) _).symm (colimit.isColimit (fam X ⋙ T)))
    (colimit.isColimit (fam Y ⋙ T))
    ((Functor.Final.isColimitWhiskerEquiv (push g) _).symm (colimit.isColimit (fam Z ⋙ T)))
    (Functor.whiskerRight a T) (Functor.whiskerRight b T)
    (fun j => hT (onSub (fits_pre f j)) (onSub (fits g j))
      (fg _) (fg _) (fg _) (ses_piece f g h j))
    (fun j => ι_map T (fits_pre f j)) (fun j => ι_map T (fits g j))


omit [AB5OfSize.{0,0} A] [IsNoetherianRing R] [HasFilteredColimitsOfSize.{0,0} A] in
lemma free_ext [T.Additive] (n : ℕ) {B : A}
    {a b : T.obj (ModuleCat.of R (Fin n → R)) ⟶ B}
    (h : ∀ x, T.map (vector x) ≫ a = T.map (vector x) ≫ b) : a = b := by
  let N := ModuleCat.of R (Fin n → R)
  let v (i : Fin n) : N := Pi.single i 1
  let π (i : Fin n) : N ⟶ ModuleCat.of R R := ModuleCat.ofHom (LinearMap.proj i)
  have e : ∑ i : Fin n, π i ≫ vector (v i) = 𝟙 N := by
    refine ModuleCat.hom_ext (LinearMap.ext (fun x => ?_))
    let funEval : (N ⟶ N) →+ (Fin n → R) := ⟨⟨fun φ => φ x,rfl⟩,fun _ _ => rfl⟩
    change funEval _ = x
    rw [map_sum]
    refine Eq.trans (Finset.sum_congr rfl (fun i _ => ?_)) (Finset.univ_sum_single x)
    change x i • Pi.single i (1:R) = _
    ext j
    by_cases h : j = i <;> simp [h]
  rw [← Category.id_comp a, ← Category.id_comp b, ← T.map_id, ← e,
    Functor.map_sum, Preadditive.sum_comp, Preadditive.sum_comp]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [T.map_comp, Category.assoc, Category.assoc, h]


omit [AB5OfSize.{0,0} A] [IsNoetherianRing R] [Abelian A] in
lemma factor (i : I X) : ∃ r, r ≫ map T (sub i) = ι T i := by
  have := fg i
  let t : I ((fam X).obj i) := ⟨⊤, Module.Finite.fg_top⟩
  let b := ModuleCat.ofHom (LinearMap.id.codRestrict t.val (fun _ => trivial))
  have h : Fits (sub i) t i := fun x _ => x.prop
  exact ⟨T.map b ≫ ι T t, by
    erw [Category.assoc, ι_map T h, ← Category.assoc, ← T.map_comp,
      show b ≫ onSub h = 𝟙 _ from rfl, T.map_id, Category.id_comp]⟩

variable [T.Additive]

theorem exists_extend (hT : FinExact T) : Nonempty (Extend T) := by
  obtain ⟨l,r⟩ := ((along T).exact_tfae.out 1 4).mp
    (fun (S : ShortComplex _) (h : S.ShortExact) => (ses T hT _ _ h.ses).shortExact)
  refine ⟨{ U := along T, ρ := counit T, iso := fun _ => ?_, ext := ?_ }⟩
  · intro
    change IsIso (back T _)
    infer_instance
  intro X B a b h
  apply colimit.hom_ext
  intro i
  have := fg i
  obtain ⟨n,F,hF⟩ := Module.Finite.exists_fin' R ((fam X).obj i)
  let f := ModuleCat.ofHom F
  have : Epi f := (ModuleCat.epi_iff_surjective _).mpr hF
  obtain ⟨s,e⟩ := factor T i
  change ι T i ≫ a = ι T i ≫ b
  rw [← e, Category.assoc, Category.assoc]
  congr 1
  have : Epi ((along T).map f) := (ses T hT _ _ (IsSES.kernel f)).epi
  rw [← cancel_epi ((along T).map f)]
  apply free_ext
  intro x
  have e : vector x ≫ f ≫ sub i = vector (sub i (f x)) := by
    refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    exact Eq.trans (congrArg (fun t => sub i (f t)) (vector_one x)) (vector_one _).symm
  erw [← (along T).map_comp_assoc f (sub i), ← (along T).map_comp_assoc f (sub i),
    ← (along T).map_comp_assoc, ← (along T).map_comp_assoc, e]
  exact h _

end Extend
end BSD.P4.Reverb

end OAI.NumberTheory.BirchSwinnertonDyer
