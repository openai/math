module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Cyl.Retains.Piece.PieceTensor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Cyl.Hull
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Metric
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Tactic.Ring

import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Functor

/-!
## Realizing cuts by tensorization

Take the pieces of retained array cuts and their abelian monoidal hull.
By spanning, the subobjects seen on each piece are precisely all the
retained subcuts. We use this also for multiplicativity on the hull:
take quotients of two pieces, the tensor is quotient by a sum inside
the product piece. This sum is a union of two rectangles, and the
length is determined by the rectangle product formula.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category MonoidalCategory BraidedCategory

namespace BSD.H.Bundles.Cyl

open SharedCat Subobject

section

variable {G : Type*} [Category* G] [Abelian G] [MonoidalCategory G]
  [TensorRightExact G]
  {U X X' V Y Y' : G} {i : U ⟶ X} {p : X ⟶ X'}
  {j : V ⟶ Y} {q : Y ⟶ Y'}

omit [MonoidalCategory G] [TensorRightExact G] in
private lemma rex (h : IsSES i p)
    (F : G ⥤ G) [F.Additive] [PreservesFiniteColimits F] :
    imageSubobject (F.map i) = kernelSubobject (F.map p) :=
  (h.sc.map F).exact_iff_image_eq_kernel.mp
    ((F.preservesFiniteColimits_iff_forall_exact_map_and_epi).mp inferInstance
      _ h.shortExact).1

lemma ker_tensor (h : IsSES i p) (k : IsSES j q) :
    kernelSubobject (p ⊗ₘ q) =
      imageSubobject (i ▷ Y) ⊔ imageSubobject (X ◁ j) := by
  have := h.epi
  have e : (imageSubobject (X ◁ j)).push (p ▷ Y) = kernelSubobject (X' ◁ q) := by
    rw [← image_comp, whisker_exchange, image_comp, image_eq_top_iff.mpr inferInstance, push_top]
    exact rex k (tensorLeft X')
  have d : imageSubobject (i ▷ Y) = kernelSubobject (p ▷ Y) := rex h (tensorRight Y)
  rw [tensorHom_def, kernel_comp, ← e, pull_push, d]

lemma num_exact [BraidedCategory G] [Length G]
    (h : ∀ (x y : G), len (x ⊗ y) = len x * len y) : TensorExact G where
  flat y := by
    have : PreservesFiniteLimits (tensorRight y) := by
      rw [Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono]
      intro s hs
      let t := s.map (tensorRight y)
      obtain ⟨e,hg⟩ := ((tensorRight y).preservesFiniteColimits_iff_forall_exact_map_and_epi).mp
        inferInstance _ hs
      refine ⟨e,(rk_eq_len_source_iff t.f).mp ?_⟩
      have w : len t.X₂ = len t.X₁ + len t.X₃ := by
        change len (s.X₂ ⊗ y) = len (s.X₁ ⊗ y) + len (s.X₃ ⊗ y)
        rw [h,h,h,len_shortExact hs, add_mul]
      change Epi t.g at hg
      rw [← exact_iff_rk_add_rk.mp (show t.Exact from e),
        rk_of_epi t.g] at w
      exact add_right_cancel w
    exact ⟨preservesFiniteLimits_of_natIso (tensorLeftIsoTensorRight y).symm, this⟩

end

namespace Hull

open Retains Retains.Piece

attribute [local simp] whole_obj Piece.tensor_obj unit_obj

universe u

variable {R A : Type u}
  [SmallCategory R] [Preadditive R] [HasBinaryBiproducts R]
  [MonoidalCategory R] [SymmetricCategory R] [MonoidalPreadditive R]
  [SmallCategory A] [Abelian A] [Length A]
  {F : R ⥤ A} [F.Additive]
  {c : Cyl F} {K : ∀ X : R, Set (Subobject (F.obj X))}
  {h : c.Retains K}
  (H : Hull (Piece.val h))
  {S T : Piece h}

/-- Inclusion at ambient array. -/
def incl (S : Piece h) : H.π.obj (H.j.obj S) ⟶ F.obj S.obj :=
  H.val.hom.app S ≫ S.cut.arrow

instance (S : Piece h) : Mono (H.incl S) := by unfold incl; infer_instance

lemma image_incl (S : Piece h) : imageSubobject (H.incl S) = S.cut := by
  rw [incl, image_comp, image_eq_top_iff.mpr inferInstance, push_arrow_top]

@[reassoc] lemma rep_incl {f : S ⟶ T} {r} (p : Rep f r) :
    H.π.map (H.j.map f) ≫ H.incl T = H.incl S ≫ F.map r := by
  unfold incl
  rw [← Functor.comp_map, H.val.hom.naturality_assoc, p.w, assoc]

/-- Realized subcut. -/
def read (a : Subobject (H.j.obj S)) : Subobject (F.obj S.obj) :=
  (a.fmap H.π).push (H.incl S)


lemma read_sup (a b : Subobject (H.j.obj S)) :
    H.read (a ⊔ b) = H.read a ⊔ H.read b := by
  simp only [read, fmap_sup, push_sup]

lemma read_inf (a b : Subobject (H.j.obj S)) :
    H.read (a ⊓ b) = H.read a ⊓ H.read b := by
  simp only [read, fmap_inf, push_inf]

lemma read_le (a : Subobject (H.j.obj S)) : H.read a ≤ S.cut :=
  (push_le_image ..).trans (H.image_incl S).le

lemma read_size (a : Subobject (H.j.obj S)) : size (H.read a) = size a := by
  rw [read, size_push_of_mono, H.len_π.size_fmap]

lemma isometry : Isometry (H.read (S := S)) := Isometry.of_dist_eq fun a b => by
  rw [LengthLattice.dist_eq, ← read_sup, ← read_inf, read_size, read_size,
    LengthLattice.dist_eq]

lemma read_image {f : S ⟶ T} {r} (p : Rep f r) :
    H.read (imageSubobject (H.j.map f)) = S.cut.push (F.map r) := by
  rw [read, fmap_image, ← image_comp, H.rep_incl p, image_comp, image_incl]

lemma read_piece {a : Subobject (F.obj S.obj)} (ha : a ∈ K S.obj) (le : a ≤ S.cut) :
    H.read (imageSubobject (H.j.map (Piece.incl ha le))) = a := by
  rw [H.read_image (incl_rep ..), F.map_id, push_id]

lemma mono_piece {a} (ha) (le : a ≤ S.cut) : Mono (H.j.map (Piece.incl ha le)) :=
  H.π.mono_of_mono_map (mono_of_mono_fac (H.rep_incl (incl_rep ..)))

lemma mono_ι (S : Piece h) : Mono (H.j.map S.ι) :=
  H.π.mono_of_mono_map (mono_of_mono_fac (H.rep_incl S.ι_rep))

lemma read_mem (a : Subobject (H.j.obj S)) : H.read a ∈ K S.obj := by
  obtain ⟨T,p,f,ep,e⟩ := H.spans a.arrow
  obtain ⟨r,q⟩ := exists_rep f
  have b := H.read_image q
  rw [← e, image_comp, image_eq_top_iff.mpr ep, push_arrow_top] at b
  rw [b]
  exact h.push _ T.mem

abbrev realize (a : Subobject (H.j.obj S)) : Piece h := ofCut h (H.read_mem a)

def into (a : Subobject (H.j.obj S)) : H.realize a ⟶ S :=
  Piece.incl _ (H.read_le a)

lemma into_rep (a : Subobject (H.j.obj S)) : Rep (H.into a) (𝟙 _) :=
  incl_rep ..

lemma image_into (a : Subobject (H.j.obj S)) :
    imageSubobject (H.j.map (H.into a)) = a :=
  H.isometry.injective (H.read_piece ..)

lemma cover (X : H.G) : ∃ (S : Piece h) (p : H.j.obj S ⟶ X), Epi p := by
  obtain ⟨S,p,_,e,_⟩ := H.spans (0 : X ⟶ H.j.obj (𝟙_ _))
  exact ⟨S,p,e⟩

lemma len_j (S : Piece h) :
    BSD.SharedCat.len (H.j.obj S) = size S.cut :=
  (H.len_π _).symm.trans (len_iso (H.val.app S))

lemma complete [Length.Complete A] : Length.Complete H.G := by
  apply Length.Complete.of_completeSpace
  intro X
  obtain ⟨S,p,ep⟩ := H.cover X
  have : CompleteSpace (Subobject (H.j.obj S)) := by
    apply H.isometry.isUniformInducing.completeSpace
    have e : Set.range (H.read (S := S)) = K S.obj ∩ Set.Iic S.cut :=
      Set.Subset.antisymm
        (Set.range_subset_iff.mpr fun a ↦ ⟨H.read_mem a,H.read_le a⟩)
        (fun _ ht ↦ ⟨_, H.read_piece ht.1 ht.2⟩)
    rw [e]
    exact ((h.closed _).inter isClosed_Iic).isComplete
  apply (Isometry.of_dist_eq (dist_pull_of_epi p)).isUniformInducing.completeSpace
  have e : Set.range (Subobject.pull p) = Set.Ici (kernelSubobject p) :=
    Set.Subset.antisymm
      (Set.range_subset_iff.mpr fun _ ↦ kernel_le_pull ..)
      (fun _ le ↦ ⟨_,pull_push_of_le le⟩)
  rw [e]
  exact isClosed_Ici.isComplete

lemma present {X : H.G} (p : H.j.obj S ⟶ X) [Epi p] :
    IsSES (H.j.map (H.into (kernelSubobject p))) p := by
  have e := H.image_into (kernelSubobject p)
  exact ⟨⟨image_le_kernel_iff.mp e.le,
    (ShortComplex.exact_iff_image_eq_kernel _).mpr e⟩,
    H.mono_piece .., inferInstance⟩

lemma len_quot {X : H.G} (p : H.j.obj S ⟶ X) [Epi p] :
    len X = size S.cut - size (H.read (kernelSubobject p)) := by
  rw [read_size, ← len_j, ← size_kernel_add_rk p, rk_of_epi, add_sub_cancel_left]

open Functor.LaxMonoidal

private lemma read_left (a : Subobject (H.j.obj S)) (T : Piece h) :
    H.read ((imageSubobject (H.j.map (H.into a) ▷ H.j.obj T)).push (μ H.j S T)) =
      c.rect (H.read a) T.cut := by
  rw [← image_comp, μ_natural_left, image_comp,
    image_eq_top_iff.mpr inferInstance, push_top,
    H.read_image ((H.into_rep a).right T), id_whiskerRight]
  change (c.rect (H.read a) T.cut).push (F.map (𝟙 (S.obj ⊗ T.obj))) = _
  rw [F.map_id, push_id]

private lemma read_right (S : Piece h) (b : Subobject (H.j.obj T)) :
    H.read ((imageSubobject (H.j.obj S ◁ H.j.map (H.into b))).push (μ H.j S T)) =
      c.rect S.cut (H.read b) := by
  rw [← image_comp, μ_natural_right, image_comp,
    image_eq_top_iff.mpr inferInstance, push_top,
    H.read_image ((H.into_rep b).left S), whiskerLeft_id]
  change (c.rect S.cut (H.read b)).push (F.map (𝟙 (S.obj ⊗ T.obj))) = _
  rw [F.map_id, push_id]

private lemma rectangles (a : Subobject (H.j.obj S)) (b : Subobject (H.j.obj T)) :
    size (c.rect (H.read a) T.cut ⊔ c.rect S.cut (H.read b)) =
      size (H.read a) * size T.cut + size S.cut * size (H.read b) -
        size (H.read a) * size (H.read b) := by
  have e := size_inf_add_size_sup (c.rect (H.read a) T.cut) (c.rect S.cut (H.read b))
  rw [c.rect_inf_rect, inf_eq_left.mpr (H.read_le a), inf_eq_right.mpr (H.read_le b),
    h.size_rect (H.read_mem a) (H.read_mem b), h.size_rect (H.read_mem a) T.mem,
    h.size_rect S.mem (H.read_mem b)] at e
  rw [← e, add_sub_cancel_left]

lemma len_tensor (X Y : H.G) : len (X ⊗ Y) = len X * len Y := by
  obtain ⟨S,p,hp⟩ := H.cover X
  obtain ⟨T,q,hq⟩ := H.cover Y
  have e := size_kernel_add_rk (p ⊗ₘ q)
  rw [rk_of_epi, len_iso (asIso (μ H.j S T)), H.len_j,
    ← size_push_of_mono (μ H.j S T), ← H.read_size, ker_tensor (H.present p) (H.present q),
    push_sup, H.read_sup, H.read_left, H.read_right, H.rectangles] at e
  rw [H.len_quot p, H.len_quot q, ← sub_eq_iff_eq_add'.mpr e.symm]
  rw [show size (S ⊗ T).cut = _ from h.size_rect S.mem T.mem]
  ring

instance : TensorExact H.G := num_exact H.len_tensor

abbrev E := whole h ⋙ H.j

lemma incl_iso (X) : IsIso (H.incl ((whole h).obj X)) := by
  have : Epi (H.incl ((whole h).obj X)) := image_eq_top_iff.mp (H.image_incl _)
  exact isIso_of_mono_of_epi _

attribute [local instance] incl_iso

def e : H.E ⋙ H.π ≅ F := NatIso.ofComponents
  (fun X ↦ asIso (H.incl ((whole h).obj X)))
  (fun _ ↦ H.rep_incl (whole_rep ..))

lemma subquot (Y : H.G) :
    ∃ (X : R) (W : H.G) (i : W ⟶ H.E.obj X) (p : W ⟶ Y), Mono i ∧ Epi p := by
  obtain ⟨S,p,e⟩ := H.cover Y
  exact ⟨S.obj,_,_,p,H.mono_ι S,e⟩

instance : Length.Multiplicative H.G :=
  ⟨H.len_tensor, (len_iso (asIso (ε H.E))).trans <|
    (H.len_π _).symm.trans ((len_iso (H.e.app _)).trans h.len_unit)⟩

lemma read_push {f : S ⟶ T} {r} (p : Rep f r) (a : Subobject (H.j.obj S)) :
    H.read (a.push (H.j.map f)) = (H.read a).push (F.map r) := by
  simp only [read, fmap_push, ← push_comp, H.rep_incl p]

abbrev see {X : R} (a : Subobject (H.E.obj X)) : Subobject (F.obj X) :=
  H.read (S := (whole h).obj X) a

lemma see_μ (X Y) (a : Subobject (H.E.obj X ⊗ H.E.obj Y)) :
    H.see (a.push (μ H.E X Y)) = H.read (a.push (μ H.j ((whole h).obj X) ((whole h).obj Y))) := by
  rw [comp_μ, push_comp, see]
  have p : Rep (μ (whole h) X Y) (𝟙 _) := μIso_rep ..
  rw [H.read_push p, F.map_id, push_id]

private lemma image_same (a : Subobject (H.j.obj S)) (T : H.G ⥤ H.G)
    [T.PreservesEpimorphisms] :
    imageSubobject (T.map a.arrow) = imageSubobject (T.map (H.j.map (H.into a))) := by
  rw [← fmap_image, ← fmap_image, image_arrow, image_into]

lemma left {X} (Y) (a : Subobject (H.E.obj X)) :
    H.see (leftCut H.E Y a) = c.left Y (H.see a) := by
  have e : imageSubobject (a.arrow ▷ H.E.obj Y) =
      imageSubobject (H.j.map (H.into (S := (whole h).obj X) a) ▷ H.E.obj Y) :=
    H.image_same _ (tensorRight _)
  rw [leftCut, image_comp, e, H.see_μ]
  exact (H.read_left ..).trans (c.rect_top ..)

lemma right (X) {Y} (b : Subobject (H.E.obj Y)) :
    H.see (rightCut H.E X b) = c.right X (H.see b) := by
  have e : imageSubobject (H.E.obj X ◁ b.arrow) =
      imageSubobject (H.E.obj X ◁ H.j.map (H.into (S := (whole h).obj Y) b)) :=
    H.image_same _ (tensorLeft _)
  rw [rightCut, image_comp, e, H.see_μ]
  exact (H.read_right ..).trans (c.top_rect ..)

theorem finish_tensor [Length.Complete A] (H : Hull (Piece.val h)) :
    ∃ T : c.Tensorization, T.cuts = K := by
  refine ⟨{
    G := H.G
    complete := H.complete
    E := H.E
    subquot := H.subquot
    π := H.π
    len_π := H.len_π
    e := H.e
    compat_left := H.left
    compat_right := H.right
  }, ?_⟩
  funext X
  change Set.range (H.read (S := (whole h).obj X)) = _
  exact Set.Subset.antisymm (Set.range_subset_iff.mpr H.read_mem)
    (fun _ hx ↦ ⟨_, H.read_piece hx le_top⟩)

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Cyl.Retains.tensorize_impl [Length.Complete A] (h : c.Retains K) :
    ∃ T : c.Tensorization, T.cuts = K :=
  finish_tensor (Hull.exists_of (F := Piece.val h) (fun X s ↦ Piece.tensor_short X s)).some

end Hull
end BSD.H.Bundles.Cyl

end OAI.NumberTheory.BirchSwinnertonDyer
