module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Cyl.Retains.Piece

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank

/-!
## Tensor product on pieces

Tensoring pieces gives rectangles; on arrows, take any array arrows
representing and tensor. Structural isomorphisms from the array category.
-/

@[expose] public section

noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category MonoidalCategory BraidedCategory

namespace BSD.H.Bundles.Cyl.Retains

open SharedCat

variable {R A : Type u}
  [SmallCategory R] [Preadditive R] [HasBinaryBiproducts R]
  [MonoidalCategory R] [SymmetricCategory R] [MonoidalPreadditive R]
  [SmallCategory A] [Abelian A] [Length A]
  {F : R ⥤ A} [F.Additive]
  {c : Cyl F} {K : ∀ X : R, Set (Subobject (F.obj X))}
  (h : c.Retains K)
  {X Y Z : R}

namespace Piece

open Subobject

variable {h} {S S' T T' U U' : Piece h}

abbrev tensor (S T : Piece h) : Piece h := ofCut h (h.rect S.mem T.mem)

lemma Rep.of_diff {f : S ⟶ T} {r} (p : Rep f r) (s)
    (e : MapsTo (F.map (r-s)) S.cut ⊥) : Rep f s := by
  rw [mapsTo_iff_le_pull, pull_bot, le_kernel_iff, F.map_sub, Preadditive.comp_sub,
    sub_eq_zero] at e
  exact p.w.trans e

lemma maps_wl (T : Piece h) {Y} {r : S.obj ⟶ Y} {a} (m : MapsTo (F.map r) S.cut a) :
    MapsTo (F.map (T.obj ◁ r)) (tensor T S).cut (c.rect T.cut a) := by
  rw [← id_tensorHom]
  exact c.rect_maps (by rw [F.map_id]; exact .id _) m

lemma wl (T : Piece h) (f : S ⟶ S') :
    ∃ g : tensor T S ⟶ tensor T S', ∀ r, Rep f r → Rep g (T.obj ◁ r) := by
  obtain ⟨r,p⟩ := exists_rep f
  refine ⟨restrict _ (maps_wl T p.mapsTo), fun s q ↦ (restrict_rep ..).of_diff _ ?_⟩
  have := maps_wl T ((p.eq_iff q).mp rfl)
  rw [show T.obj ◁ (r-s) = _ from (tensorLeft T.obj).map_sub, c.rect_bot] at this
  exact this

lemma maps_wr (T : Piece h) {Y} {r : S.obj ⟶ Y} {a} (m : MapsTo (F.map r) S.cut a) :
    MapsTo (F.map (r ▷ T.obj)) (tensor S T).cut (c.rect a T.cut) := by
  rw [← tensorHom_id]
  exact c.rect_maps m (by rw [F.map_id]; exact .id _)

lemma wr (T : Piece h) (f : S ⟶ S') :
    ∃ g : tensor S T ⟶ tensor S' T, ∀ r, Rep f r → Rep g (r ▷ T.obj) := by
  obtain ⟨r,p⟩ := exists_rep f
  refine ⟨restrict _ (maps_wr T p.mapsTo), fun s q ↦ (restrict_rep ..).of_diff _ ?_⟩
  have := maps_wr T ((p.eq_iff q).mp rfl)
  rw [show (r-s) ▷ T.obj = _ from (tensorRight T.obj).map_sub, c.bot_rect] at this
  exact this

instance : MonoidalCategoryStruct (Piece h) where
  tensorObj := tensor
  whiskerLeft S _ _ f := (wl S f).choose
  whiskerRight f S := (wr S f).choose
  tensorUnit := (whole h).obj (𝟙_ R)
  associator S T U := iso (α_ _ _ _) (c.rect_assoc ..)
  leftUnitor S := iso (λ_ _) (by
    change (c.rect ⊤ S.cut).push _ = _
    rw [c.top_rect]; exact c.right_unit _)
  rightUnitor S := iso (ρ_ _) (by
    change (c.rect S.cut ⊤).push _ = _
    rw [c.rect_top]; exact c.left_unit _)

lemma Rep.left {f : S ⟶ S'} {r} (p : Rep f r) (T) :
    Rep (T ◁ f) (T.obj ◁ r) := (wl _ _).choose_spec _ p

lemma Rep.right {f : S ⟶ S'} {r} (p : Rep f r) (T) :
    Rep (f ▷ T) (r ▷ T.obj) := (wr _ _).choose_spec _ p

lemma Rep.tensor {f : S ⟶ S'} {g : T ⟶ T'} {r s}
    (p : Rep f r) (q : Rep g s) : Rep (f ⊗ₘ g) (r ⊗ₘ s) := by
  rw [tensorHom_def]
  exact (p.right T).comp (q.left S')

lemma assoc_rep (S T U : Piece h) :
    Rep (α_ S T U).hom (α_ _ _ _).hom := restrict_rep ..

lemma assocInv_rep (S T U : Piece h) :
    Rep (α_ S T U).inv (α_ _ _ _).inv := restrict_rep ..

lemma left_rep (S : Piece h) :
    Rep (λ_ S).hom (λ_ _).hom := restrict_rep ..

lemma right_rep (S : Piece h) :
    Rep (ρ_ S).hom (ρ_ _).hom := restrict_rep ..

instance : MonoidalCategory (Piece h) where
  tensorHom_def _ _ := rfl
  id_tensorHom_id S T :=
    ((Rep.id S).tensor (.id T)).eq (.id _) (id_tensorHom_id ..)
  tensorHom_comp_tensorHom f g f' g' := by
    obtain ⟨r,p⟩ := exists_rep f
    obtain ⟨s,q⟩ := exists_rep g
    obtain ⟨r',p'⟩ := exists_rep f'
    obtain ⟨s',q'⟩ := exists_rep g'
    exact ((p.tensor q).comp (p'.tensor q')).eq ((p.comp p').tensor (q.comp q'))
      (tensorHom_comp_tensorHom ..)
  whiskerLeft_id _ _ := ((Rep.id _).left _).eq (.id _) (whiskerLeft_id ..)
  id_whiskerRight _ _ := ((Rep.id _).right _).eq (.id _) (id_whiskerRight ..)
  associator_naturality f g k := by
    obtain ⟨r,p⟩ := exists_rep f
    obtain ⟨s,q⟩ := exists_rep g
    obtain ⟨t,v⟩ := exists_rep k
    exact (((p.tensor q).tensor v).comp (assoc_rep ..)).eq
      ((assoc_rep ..).comp (p.tensor (q.tensor v))) (associator_naturality ..)
  leftUnitor_naturality f := by
    obtain ⟨r,p⟩ := exists_rep f
    exact ((p.left _).comp (left_rep _)).eq ((left_rep _).comp p) (leftUnitor_naturality ..)
  rightUnitor_naturality f := by
    obtain ⟨r,p⟩ := exists_rep f
    exact ((p.right _).comp (right_rep _)).eq ((right_rep _).comp p) (rightUnitor_naturality ..)
  pentagon _ _ _ _ :=
    (((assoc_rep ..).right _).comp ((assoc_rep ..).comp ((assoc_rep ..).left _))).eq
      ((assoc_rep ..).comp (assoc_rep ..)) (pentagon ..)
  triangle _ _ :=
    ((assoc_rep ..).comp ((left_rep _).left _)).eq ((right_rep _).right _) (triangle ..)

def braid (S T : Piece h) : S ⊗ T ≅ T ⊗ S :=
  iso (β_ _ _) (c.rect_braid ..)

lemma braid_rep (S T : Piece h) :
    Rep (braid S T).hom (β_ _ _).hom := restrict_rep ..

instance : SymmetricCategory (Piece h) where
  braiding := braid
  braiding_naturality_right _ _ _ f := by
    obtain ⟨r,p⟩ := exists_rep f
    exact ((p.left _).comp (braid_rep ..)).eq
      ((braid_rep ..).comp (p.right _)) (braiding_naturality_right ..)
  braiding_naturality_left f _ := by
    obtain ⟨r,p⟩ := exists_rep f
    exact ((p.right _).comp (braid_rep ..)).eq
      ((braid_rep ..).comp (p.left _)) (braiding_naturality_left ..)
  hexagon_forward _ _ _ :=
    ((assoc_rep ..).comp ((braid_rep ..).comp (assoc_rep ..))).eq
      (((braid_rep ..).right _).comp ((assoc_rep ..).comp ((braid_rep ..).left _)))
      (hexagon_forward ..)
  hexagon_reverse _ _ _ :=
    ((assocInv_rep ..).comp ((braid_rep ..).comp (assocInv_rep ..))).eq
      (((braid_rep ..).left _).comp ((assocInv_rep ..).comp ((braid_rep ..).right _)))
      (hexagon_reverse ..)
  symmetry _ _ :=
    ((braid_rep ..).comp (braid_rep ..)).eq (.id _) (SymmetricCategory.symmetry ..)

open MonoidalPreadditive in
instance : MonoidalPreadditive (Piece h) where
  whiskerLeft_zero := ((Rep.zero ..).left _).eq (.zero ..) whiskerLeft_zero
  zero_whiskerRight := ((Rep.zero ..).right _).eq (.zero ..) zero_whiskerRight
  whiskerLeft_add f g := by
    obtain ⟨r,p⟩ := exists_rep f
    obtain ⟨s,q⟩ := exists_rep g
    exact ((p.add q).left _).eq ((p.left _).add (q.left _)) (whiskerLeft_add ..)
  add_whiskerRight f g := by
    obtain ⟨r,p⟩ := exists_rep f
    obtain ⟨s,q⟩ := exists_rep g
    exact ((p.add q).right _).eq ((p.right _).add (q.right _)) (add_whiskerRight ..)

variable (h)

def μIso (X Y : R) :
    (whole h).obj X ⊗ (whole h).obj Y ≅ (whole h).obj (X ⊗ Y) :=
  iso (.refl _) (by
    change (c.rect ⊤ ⊤).push (F.map (𝟙 (X ⊗ Y))) = ⊤
    simp)

lemma μIso_rep (X Y : R) : Rep (μIso h X Y).hom (𝟙 (X ⊗ Y)) :=
  restrict_rep ..

variable {h}
@[local simp] lemma whole_obj (h : c.Retains K) (X : R) : ((whole h).obj X).obj = X := rfl
@[local simp] lemma tensor_obj (S T : Piece h) : (S ⊗ T).obj = S.obj ⊗ T.obj := rfl
@[local simp] lemma unit_obj (h : c.Retains K) : (𝟙_ (Piece h)).obj = 𝟙_ R := rfl

variable (h)
instance : (whole h).Monoidal := Functor.CoreMonoidal.toMonoidal {
  εIso := .refl _
  μIso := μIso h
  μIso_hom_natural_left f _ :=
    (((whole_rep h f).right _).comp (μIso_rep ..)).eq
      ((μIso_rep ..).comp (whole_rep ..)) (by simp)
  μIso_hom_natural_right _ f :=
    (((whole_rep h f).left _).comp (μIso_rep ..)).eq
      ((μIso_rep ..).comp (whole_rep ..)) (by simp)
  associativity _ _ _ :=
    (((μIso_rep ..).right _).comp ((μIso_rep ..).comp (whole_rep ..))).eq
      ((assoc_rep ..).comp (((μIso_rep ..).left _).comp (μIso_rep ..))) (by simp)
  left_unitality _ :=
    (left_rep _).eq (((Rep.id _).right _).comp ((μIso_rep ..).comp (whole_rep ..))) (by simp)
  right_unitality _ :=
    (right_rep _).eq (((Rep.id _).left _).comp ((μIso_rep ..).comp (whole_rep ..))) (by simp)
}

instance : (whole h).Braided :=
  .mk fun _ _ ↦
    ((μIso_rep ..).comp (whole_rep ..)).eq
      ((braid_rep ..).comp (μIso_rep ..)) (by simp)

open Functor.LaxMonoidal

lemma tensor_ι (S T : Piece h) :
    (S.ι ⊗ₘ T.ι) ≫ μ (whole h) S.obj T.obj = (S ⊗ T).ι :=
  ((S.ι_rep.tensor T.ι_rep).comp (μIso_rep ..)).eq (ι_rep _) (by simp)

variable {h}

lemma ι_trivial (h : c.Retains K) (X) : ((whole h).obj X).ι = 𝟙 _ :=
  (ι_rep _).eq (.id _) rfl

lemma ι_tensor_left (S : Piece h) (Y) :
    S.ι ▷ (whole h).obj Y ≫ μ (whole h) S.obj Y =
      (S ⊗ (whole h).obj Y).ι :=
  ((S.ι_rep.right _).comp (μIso_rep ..)).eq (ι_rep _) (by simp)

lemma ι_tensor_right (X) (T : Piece h) :
    (whole h).obj X ◁ T.ι ≫ μ (whole h) X T.obj =
      ((whole h).obj X ⊗ T).ι :=
  ((T.ι_rep.left _).comp (μIso_rep ..)).eq (ι_rep _) (by simp)

lemma len_tensor (S T : Piece h) :
    len ((val h).obj (S ⊗ T)) = len ((val h).obj S) * len ((val h).obj T) :=
  h.size_rect S.mem T.mem

lemma kernel_tensor (f : S ⟶ T) (U : Piece h) :
    size (kernelSubobject ((val h).map (f ▷ U))) =
      size (kernelSubobject ((val h).map f)) * len ((val h).obj U) := by
  obtain ⟨r,p⟩ := exists_rep f
  rw [← size_push_of_mono (S ⊗ U).cut.arrow, (p.right U).kernel,
    ← size_push_of_mono S.cut.arrow, p.kernel]
  rw [← c.left_kernel]

  change size (c.rect S.cut U.cut ⊓ c.left _ (kernelSubobject (F.map r))) = _
  rw [← c.rect_top, c.rect_inf_rect, inf_top_eq]
  exact h.size_rect (S.kerCut r) U.mem

lemma rk_tensor (f : S ⟶ T) (U : Piece h) :
    rk ((val h).map (f ▷ U)) = rk ((val h).map f) * len ((val h).obj U) := by
  refine add_left_cancel (a := size (kernelSubobject ((val h).map (f ▷ U)))) ?_
  rw [size_kernel_add_rk, kernel_tensor, ← add_mul, size_kernel_add_rk, len_tensor]

lemma tensor_short (U : Piece h) (s : ShortComplex (Piece h))
    (hs : (s.map (val h)).ShortExact) :
    ((s.map (tensorRight U)).map (val h)).ShortExact where
  exact := by
    have e : rk ((val h).map s.f) + rk ((val h).map s.g) = len ((val h).obj s.X₂) :=
      exact_iff_rk_add_rk.mp hs.exact
    apply exact_iff_rk_add_rk.mpr
    change rk ((val h).map (s.f ▷ U)) + rk ((val h).map (s.g ▷ U)) =
      len ((val h).obj (_ ⊗ _))
    rw [rk_tensor, rk_tensor, ← add_mul, e, len_tensor]
  mono_f := by
    change Mono ((val h).map (s.f ▷ U))
    rw [← rk_eq_len_source_iff, rk_tensor, len_tensor,
      (rk_eq_len_source_iff ((val h).map s.f)).mpr hs.mono_f]
  epi_g := by
    change Epi ((val h).map (s.g ▷ U))
    rw [← rk_eq_len_target_iff, rk_tensor, len_tensor,
      (rk_eq_len_target_iff ((val h).map s.g)).mpr hs.epi_g]

end Piece

end BSD.H.Bundles.Cyl.Retains

end OAI.NumberTheory.BirchSwinnertonDyer
