module
public import OAI.NumberTheory.BSD.C03.Place.Link
public import OAI.NumberTheory.BSD.C03.Place.Tensor
public import OAI.NumberTheory.BSD.C03.Strong.Amp
public import OAI.NumberTheory.BSD.C03.TensorMaps
import OAI.NumberTheory.BSD.C03.Strong.Sat
import OAI.NumberTheory.BSD.Cat.Grid.CutFlat
import OAI.NumberTheory.BSD.Cat.IsoCut

/-!
# Amplification and cylinders

Tensoring with a bundle is an arithmetic map preserving every place.
Here we identify the corresponding map on subobjects of reductions:
it is cylinder. Consequently cylinder respects lattice operations
and scales local lengths.

We also prove specialization rules, including the rectangle rule on
good cuts. The key length calculation is `dlen_cyl_inf_sp`.
-/

noncomputable section
public section
open OAI.NumberTheory.ShaFiniteness Stage Obj Function OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.BSD.AC

variable {A : AC} [A.Tensor]
namespace BarePlace
variable (v : A.BarePlace) [v.IsMonoidal] (t : ℝ) (B D : A.Bundle)

/-! ## Right- and left-handed twists -/

def twTens' : v.tw t (B ⊗ᵦ D) ≅ᵦ B ⊗ᵦ v.tw t D :=
  (v.twIso t (B.braid D)).trans
    ((v.twTens t D B).trans ((v.tw t D).braid B))

@[simp] theorem twTens'_fiber :
    (v.twTens' t B D).fiber = .refl (B.fiber ⊗ₒ D.fiber) := by
  apply Iso.ext_hom
  exact braid_braid B.fiber D.fiber

theorem enter_tens' {t : ℝ} (ht : t ≤ 0) (B D : A.Bundle) :
    v.enter ht (B.obj ⊗ₒ D.obj) =
      B.obj.id ⊗ₕ v.enter ht D.obj ∘ₒ (v.twTens' t B D).obj.hom := by
  have h : v.enterHom ht (B ⊗ᵦ D) =
      B.id ⊗ₕᵦ v.enterHom ht D ∘ᵦ (v.twTens' t B D).hom := by
    apply Bundle.Hom.ext_fiber
    change (B.fiber ⊗ₒ D.fiber).id =
      B.fiber.id ⊗ₕ D.fiber.id ∘ₒ (v.twTens' t B D).fiber.hom
    rw [twTens'_fiber, id_tens_id]
    rfl
  exact congrArg Bundle.Hom.obj h

private theorem tensRightTwFiber :
    ((D.tensRightLink (v.tw t B)).relink (v.twTens t B D).symm).fiber =
      (D.tensRightLink B).fiber := by
  change (D.tensRightLink B).fiber.relink (v.twTens t B D).fiber.symm = _
  erw [twTens_fiber, Iso.symm_refl]
  rfl

theorem barePlaceLink_tensRight : D.tensRight.BarePlaceLink v v :=
  D.tensRight.barePlaceLink_of_test v v rfl fun s E =>
    ⟨_, _, _, v.tensRightTwFiber s E D⟩

theorem tw_tensRightLink :
    (D.tensRightLink B).tw (v.barePlaceLink_tensRight D) t =
      (D.tensRightLink (v.tw t B)).relink (v.twTens t B D).symm :=
  (v.barePlaceLink_tensRight D).tw_unique _ _ _ (v.tensRightTwFiber t B D)

private theorem tensLeftTwFiber :
    ((B.tensLeftLink (v.tw t D)).relink (v.twTens' t B D).symm).fiber =
      (B.tensLeftLink D).fiber := by
  change (B.tensLeftLink D).fiber.relink (v.twTens' t B D).fiber.symm = _
  erw [twTens'_fiber, Iso.symm_refl]
  rfl

theorem barePlaceLink_tensLeft : B.tensLeft.BarePlaceLink v v :=
  B.tensLeft.barePlaceLink_of_test v v rfl fun s E =>
    ⟨_, _, _, v.tensLeftTwFiber s B E⟩

theorem tw_tensLeftLink :
    (B.tensLeftLink D).tw (v.barePlaceLink_tensLeft B) t =
      (B.tensLeftLink (v.tw t D)).relink (v.twTens' t B D).symm :=
  (v.barePlaceLink_tensLeft B).tw_unique _ _ _ (v.tensLeftTwFiber t B D)

/-! ## Reduction link -/

theorem red_tensRight (X : A.C.Obj) :
    (v.barePlaceLink_tensRight D).red t (D.tensRight.C.root X) =
      ⟨(v.redLeft t X D.obj).symm⟩ := by
  apply Map.BarePlaceLink.red_unique
  apply (AddFun.Link.relHom_iff ..).mpr
  change (v.redLeft t X D.obj).symm.hom ∘ₒ v.proj t X ⊗ₕ D.obj.id = _
  rw [← redLeft_comp_proj, ← Hom.assoc, Iso.symm_hom_comp]
  rfl

theorem red_tensRightLink :
    (D.tensRightLink B).red (v.barePlaceLink_tensRight D) t =
      ⟨(v.redLeft t B.obj D.obj).symm⟩ :=
  v.red_tensRight t D B.obj

theorem rel_cyl (X : (v.R t B).Cut) :
    ((D.tensRightLink B).red (v.barePlaceLink_tensRight D) t).relCut X (v.cyl t B D X) := by
  have r := (v.barePlaceLink_tensRight D).proj t (D.tensRightLink B).obj
  have h := r.map (AddFun.root_rel_cut _ ((v.proj t B.obj).comap X))
  rw [Hom.map_comap_of_surjective (v.proj_surjective t B.obj)] at h
  exact h

theorem red_tensLeft (X : A.C.Obj) :
    (v.barePlaceLink_tensLeft B).red t (B.tensLeft.C.root X) =
      ⟨(v.redRight t B.obj X).symm⟩ := by
  apply Map.BarePlaceLink.red_unique
  apply (AddFun.Link.relHom_iff ..).mpr
  change (v.redRight t B.obj X).symm.hom ∘ₒ B.obj.id ⊗ₕ v.proj t X = _
  rw [← redRight_comp_proj, ← Hom.assoc, Iso.symm_hom_comp]
  rfl

theorem red_tensLeftLink :
    (B.tensLeftLink D).red (v.barePlaceLink_tensLeft B) t =
      ⟨(v.redRight t B.obj D.obj).symm⟩ :=
  v.red_tensLeft t B D.obj

theorem rel_cyl' (X : (v.R t D).Cut) :
    ((B.tensLeftLink D).red (v.barePlaceLink_tensLeft B) t).relCut X (v.cyl' t B D X) := by
  have r := (v.barePlaceLink_tensLeft B).proj t (B.tensLeftLink D).obj
  have h := r.map (AddFun.root_rel_cut _ ((v.proj t D.obj).comap X))
  rw [Hom.map_comap_of_surjective (v.proj_surjective t D.obj)] at h
  exact h

/-! ## Lattice and length properties -/

theorem cyl_mono : Monotone (v.cyl t B D) :=
  fun X Y => (v.rel_cyl t B D X).le (v.rel_cyl t B D Y)

@[simp] theorem cyl_top : v.cyl t B D ⊤ = ⊤ :=
  (v.rel_cyl t B D ⊤).eq.symm.trans (AddFun.Link.cut_top _)

@[simp] theorem cyl_bot : v.cyl t B D ⊥ = ⊥ :=
  (v.rel_cyl t B D ⊥).eq.symm.trans (AddFun.Link.cut_bot _)

theorem cyl_inf (X Y : (v.R t B).Cut) :
    v.cyl t B D (X ⊓ Y) = v.cyl t B D X ⊓ v.cyl t B D Y :=
  (v.rel_cyl t B D (X ⊓ Y)).eq.symm.trans ((v.rel_cyl t B D X).inf (v.rel_cyl t B D Y))

theorem cyl_sup (X Y : (v.R t B).Cut) :
    v.cyl t B D (X ⊔ Y) = v.cyl t B D X ⊔ v.cyl t B D Y :=
  (v.rel_cyl t B D (X ⊔ Y)).eq.symm.trans ((v.rel_cyl t B D X).sup (v.rel_cyl t B D Y))

theorem cyl'_mono : Monotone (v.cyl' t B D) :=
  fun X Y => (v.rel_cyl' t B D X).le (v.rel_cyl' t B D Y)

@[simp] theorem cyl'_top : v.cyl' t B D ⊤ = ⊤ :=
  (v.rel_cyl' t B D ⊤).eq.symm.trans (AddFun.Link.cut_top _)

@[simp] theorem cyl'_bot : v.cyl' t B D ⊥ = ⊥ :=
  (v.rel_cyl' t B D ⊥).eq.symm.trans (AddFun.Link.cut_bot _)

theorem cyl'_inf (X Y : (v.R t D).Cut) :
    v.cyl' t B D (X ⊓ Y) = v.cyl' t B D X ⊓ v.cyl' t B D Y :=
  (v.rel_cyl' t B D (X ⊓ Y)).eq.symm.trans ((v.rel_cyl' t B D X).inf (v.rel_cyl' t B D Y))

theorem cyl'_sup (X Y : (v.R t D).Cut) :
    v.cyl' t B D (X ⊔ Y) = v.cyl' t B D X ⊔ v.cyl' t B D Y :=
  (v.rel_cyl' t B D (X ⊔ Y)).eq.symm.trans ((v.rel_cyl' t B D X).sup (v.rel_cyl' t B D Y))

theorem dlen_cyl (X : (v.R t B).Cut) :
    A.dlen (v.cyl t B D X) = D.rank * A.dlen X := by
  rw [D.tensRight_degree.dlen _ (v.rel_cyl t B D X), v.len_red, mul_zero, add_zero]

theorem ddist_cyl (X Y : (v.R t B).Cut) :
    A.ddist (v.cyl t B D X) (v.cyl t B D Y) = D.rank * A.ddist X Y := by
  rw [ddist, ddist, ← cyl_sup, ← cyl_inf, dlen_cyl, dlen_cyl, mul_sub]

theorem dlen_cyl' (X : (v.R t D).Cut) :
    A.dlen (v.cyl' t B D X) = B.rank * A.dlen X := by
  rw [B.tensLeft_degree.dlen _ (v.rel_cyl' t B D X), v.len_red, mul_zero, add_zero]

theorem ddist_cyl' (X Y : (v.R t D).Cut) :
    A.ddist (v.cyl' t B D X) (v.cyl' t B D Y) = B.rank * A.ddist X Y := by
  rw [ddist, ddist, ← cyl'_sup, ← cyl'_inf, dlen_cyl', dlen_cyl', mul_sub]

/-! ## Action of maps -/

section
variable {B D} {B' D' : A.Bundle}

theorem map_cyl_le (f : B ⟶ᵦ B') (g : D ⟶ᵦ D') (X : (v.R t B).Cut) :
    ((v.red t).map (f.obj ⊗ₕ g.obj)).map (v.cyl t B D X) ≤
      v.cyl t B' D' (((v.red t).map f.obj).map X) := by
  apply (v.redTens t B'.obj D'.obj).hom_map_le_map.mp
  rw [← Hom.comp_map, redTens_natural, Hom.comp_map, redTens_cyl, redTens_cyl,
    tensRight_cut, tensRight_cut, Hom.map_tens]
  exact Cut.tens_mono le_rfl le_top

theorem map_cyl (f : B ⟶ᵦ B') (g : D ⟶ᵦ D')
    (hg : Surjective ((v.red t).map g.obj)) (X : (v.R t B).Cut) :
    ((v.red t).map (f.obj ⊗ₕ g.obj)).map (v.cyl t B D X) =
      v.cyl t B' D' (((v.red t).map f.obj).map X) := by
  apply (v.redTens t B'.obj D'.obj).hom_map_injective
  rw [← Hom.comp_map, redTens_natural, Hom.comp_map, redTens_cyl, redTens_cyl,
    tensRight_cut, tensRight_cut, Hom.map_tens, Hom.map_top,
    Hom.range_eq_top.mpr hg]

theorem map_cyl'_le (f : B ⟶ᵦ B') (g : D ⟶ᵦ D') (X : (v.R t D).Cut) :
    ((v.red t).map (f.obj ⊗ₕ g.obj)).map (v.cyl' t B D X) ≤
      v.cyl' t B' D' (((v.red t).map g.obj).map X) := by
  apply (v.redTens t B'.obj D'.obj).hom_map_le_map.mp
  rw [← Hom.comp_map, redTens_natural, Hom.comp_map, redTens_cyl', redTens_cyl',
    tensLeft_cut, tensLeft_cut, Hom.map_tens]
  exact Cut.tens_mono le_top le_rfl

theorem map_cyl' (f : B ⟶ᵦ B') (g : D ⟶ᵦ D')
    (hf : Surjective ((v.red t).map f.obj)) (X : (v.R t D).Cut) :
    ((v.red t).map (f.obj ⊗ₕ g.obj)).map (v.cyl' t B D X) =
      v.cyl' t B' D' (((v.red t).map g.obj).map X) := by
  apply (v.redTens t B'.obj D'.obj).hom_map_injective
  rw [← Hom.comp_map, redTens_natural, Hom.comp_map, redTens_cyl', redTens_cyl',
    tensLeft_cut, tensLeft_cut, Hom.map_tens, Hom.map_top,
    Hom.range_eq_top.mpr hf]

end

theorem rel_red_tensRight (B' : A.Bundle) (f : B.obj ⟶ₒ B'.obj) :
    ((D.tensRightLink B).red (v.barePlaceLink_tensRight D) t).relHom
      ((D.tensRightLink B').red (v.barePlaceLink_tensRight D) t)
      ((v.red t).map f) ((v.red t).map (f ⊗ₕ D.obj.id)) :=
  (v.barePlaceLink_tensRight D).red_map t (AddFun.root_rel_map _ f)

theorem cyl_comap (B' : A.Bundle) (f : B.obj ⟶ₒ B'.obj) (X : (v.R t B').Cut) :
    v.cyl t B D (((v.red t).map f).comap X) =
      ((v.red t).map (f ⊗ₕ D.obj.id)).comap (v.cyl t B' D X) :=
  (v.rel_cyl t B D _).eq.symm.trans ((v.rel_red_tensRight t B D B' f).comap (v.rel_cyl t B' D X))

theorem cyl_ker (B' : A.Bundle) (f : B.obj ⟶ₒ B'.obj) :
    v.cyl t B D ((v.red t).map f).ker = ((v.red t).map (f ⊗ₕ D.obj.id)).ker :=
  (v.rel_cyl t B D _).eq.symm.trans (v.rel_red_tensRight t B D B' f).ker

theorem rel_red_tensLeft (D' : A.Bundle) (f : D.obj ⟶ₒ D'.obj) :
    ((B.tensLeftLink D).red (v.barePlaceLink_tensLeft B) t).relHom
      ((B.tensLeftLink D').red (v.barePlaceLink_tensLeft B) t)
      ((v.red t).map f) ((v.red t).map (B.obj.id ⊗ₕ f)) :=
  (v.barePlaceLink_tensLeft B).red_map t (AddFun.root_rel_map _ f)

theorem cyl'_comap (D' : A.Bundle) (f : D.obj ⟶ₒ D'.obj) (X : (v.R t D').Cut) :
    v.cyl' t B D (((v.red t).map f).comap X) =
      ((v.red t).map (B.obj.id ⊗ₕ f)).comap (v.cyl' t B D' X) :=
  (v.rel_cyl' t B D _).eq.symm.trans ((v.rel_red_tensLeft t B D D' f).comap (v.rel_cyl' t B D' X))

theorem cyl'_ker (D' : A.Bundle) (f : D.obj ⟶ₒ D'.obj) :
    v.cyl' t B D ((v.red t).map f).ker = ((v.red t).map (B.obj.id ⊗ₕ f)).ker :=
  (v.rel_cyl' t B D _).eq.symm.trans (v.rel_red_tensLeft t B D D' f).ker

/-! ## Suffix maps -/

theorem shorter_cyl {s t} (h : s ≤ t) (B D : A.Bundle) (X : (v.R t B).Cut) :
    (v.shorter h _).map (v.cyl t B D X) = v.cyl s B D ((v.shorter h _).map X) :=
  ((v.barePlaceLink_tensRight D).shorter h _ |>.map (v.rel_cyl t B D X)).eq.symm.trans
    (v.rel_cyl s B D _)

theorem shorter_comap_cyl {s t} (h : s ≤ t) (B D : A.Bundle) (X : (v.R s B).Cut) :
    (v.shorter h _).comap (v.cyl s B D X) = v.cyl t B D ((v.shorter h _).comap X) :=
  ((v.barePlaceLink_tensRight D).shorter h _ |>.comap (v.rel_cyl s B D X)).eq.symm.trans
    (v.rel_cyl t B D _)

theorem shorter_cyl' {s t} (h : s ≤ t) (B D : A.Bundle) (X : (v.R t D).Cut) :
    (v.shorter h _).map (v.cyl' t B D X) = v.cyl' s B D ((v.shorter h _).map X) :=
  ((v.barePlaceLink_tensLeft B).shorter h _ |>.map (v.rel_cyl' t B D X)).eq.symm.trans
    (v.rel_cyl' s B D _)

theorem shorter_comap_cyl' {s t} (h : s ≤ t) (B D : A.Bundle) (X : (v.R s D).Cut) :
    (v.shorter h _).comap (v.cyl' s B D X) = v.cyl' t B D ((v.shorter h _).comap X) :=
  ((v.barePlaceLink_tensLeft B).shorter h _ |>.comap (v.rel_cyl' s B D X)).eq.symm.trans
    (v.rel_cyl' t B D _)

/-! ## A mixed length calculation -/

/-- Project both cylinders through `id ⊗ f`. The right cylinder is
exactly the kernel, and the left one maps onto the corresponding cylinder.
Length in their intersection therefore lives over the lost rank. -/
theorem dlen_cyl_inf_ker {D' : A.Bundle} (X : (v.R t B).Cut)
    (f : D ⟶ᵦ D') (h : Surjective ((v.red t).map f.obj)) :
    A.dlen (v.cyl t B D X ⊓ v.cyl' t B D ((v.red t).map f.obj).ker) =
      A.dlen X * (D.rank - D'.rank) := by
  have e := A.dlen_rank ((v.red t).map (B.id.obj ⊗ₕ f.obj)) (v.cyl t B D X)
  rw [v.map_cyl t B.id f h, Bundle.id_obj, AddFun.map_id, Hom.id_map,
    dlen_cyl, dlen_cyl] at e
  rw [v.cyl'_ker t B D D' f.obj, mul_comm, sub_mul, eq_sub_iff_add_eq, add_comm]
  exact e

theorem dlen_cyl_inf_sp (X : (v.R t B).Cut) {Y : D.Cut} (hy : D.Good Y) :
    A.dlen (v.cyl t B D X ⊓ v.cyl' t B D (v.sp t D Y)) =
      A.dlen X * len Y := by
  have h := v.dlen_cyl_inf_ker t B D X (D.proj Y hy)
    ((v.red t).map_surjective (D.sat Y).proj_surjective)
  rw [Bundle.rank_quot, sub_sub_cancel] at h
  rw [← v.red_ker_proj t D]
  exact h

omit [v.IsMonoidal] in
theorem braid_cyl' (Y : (v.R t D).Cut) :
    ((v.red t).map (B.obj.braid D.obj).hom).map (v.cyl' t B D Y) =
      v.cyl t D B Y := by
  rw [← braid_cyl, ← Hom.comp_map, ← AddFun.map_comp, braid_braid, AddFun.map_id, Hom.id_map]

omit [v.IsMonoidal] in
theorem dlen_cyl_inf_swap (X : (v.R t B).Cut) (Y : (v.R t D).Cut) :
    A.dlen (v.cyl t B D X ⊓ v.cyl' t B D Y) =
      A.dlen (v.cyl t D B Y ⊓ v.cyl' t D B X) := by
  rw [inf_comm, ← A.dlen_iso_map ((v.red t).mapIso (B.obj.braid D.obj)),
    Iso.hom_map_inf]
  rw [← v.braid_cyl t B D, ← v.braid_cyl' t B D]
  rfl

theorem dlen_sp_inf_cyl' {X : B.Cut} (hx : B.Good X) (Y : (v.R t D).Cut) :
    A.dlen (v.cyl t B D (v.sp t B X) ⊓ v.cyl' t B D Y) =
      len X * A.dlen Y := by
  rw [dlen_cyl_inf_swap, v.dlen_cyl_inf_sp t D B Y hx, mul_comm]

/-! ## Rational specialization -/

theorem good_fiber_cyl {X : B.Cut} (hx : B.Good X) :
    (B ⊗ᵦ D).Good (D.fiber.tensRight.cut X) := by
  rw [← AddFun.root_cut]
  exact (D.tensRightLink B).good hx

theorem sp_cyl {X : B.Cut} (hx : B.Good X) :
    v.sp t (B ⊗ᵦ D) (D.fiber.tensRight.cut X) = v.cyl t B D (v.sp t B X) :=
  ((v.barePlaceLink_tensRight D).sp t (D.tensRightLink B) hx
    (AddFun.root_rel_cut _ X)).eq.symm.trans (v.rel_cyl t B D _)

theorem good_fiber_cyl' {X : D.Cut} (hx : D.Good X) :
    (B ⊗ᵦ D).Good (B.fiber.tensLeft.cut X) := by
  rw [← AddFun.root_cut]
  exact (B.tensLeftLink D).good hx

theorem sp_cyl' {X : D.Cut} (hx : D.Good X) :
    v.sp t (B ⊗ᵦ D) (B.fiber.tensLeft.cut X) = v.cyl' t B D (v.sp t D X) :=
  ((v.barePlaceLink_tensLeft B).sp t (B.tensLeftLink D) hx
    (AddFun.root_rel_cut _ X)).eq.symm.trans (v.rel_cyl' t B D _)

theorem sp_rect {X : B.Cut} {Y : D.Cut} (hx : B.Good X) (hy : D.Good Y) :
    v.sp t (B ⊗ᵦ D) (D.fiber.tensRight.cut X ⊓ B.fiber.tensLeft.cut Y) =
      v.sp t (B ⊗ᵦ D) (D.fiber.tensRight.cut X) ⊓
      v.sp t (B ⊗ᵦ D) (B.fiber.tensLeft.cut Y) := by
  have h := good_fiber_cyl B D hx
  have h' := good_fiber_cyl' B D hy
  apply v.red_eq_of_dlen
    (le_inf (v.sp_mono t h inf_le_left) (v.sp_mono t h' inf_le_right))
  rw [v.dlen_sp t (h.inf h'), v.sp_cyl t B D hx, v.sp_cyl' t B D hy,
    v.dlen_cyl_inf_sp t B D _ hy, v.dlen_sp t hx,
    tensRight_cut, tensLeft_cut, ← Cut.tens_eq_inf, Cut.len_tens, ← mul_assoc]

end BarePlace

/-! ## Extended specialization -/

namespace Place
variable (v : A.Place) (t : ℝ) (B D : A.Bundle)

theorem spec_cyl' (Y : D.Cut) :
    v.spec t (B ⊗ᵦ D) (B.fiber.tensLeft.cut Y) = v.cyl' t B D (v.spec t D Y) := by
  have h := v.spec_map_iso t (D.braid B) (B.fiber.tensRight.cut Y)
  rw [spec_cyl, Bundle.braid_obj, BarePlace.braid_cyl, Bundle.braid_fiber,
    tensRight_cut, map_braid_tens] at h
  rw [tensLeft_cut]; exact h

theorem placeLink_tensRight : D.tensRight.PlaceLink v v := by
  apply Map.placeLink_of_test _ _ _ (v.barePlaceLink_tensRight D)
  intro s E X
  refine ⟨_, D.tensRightLink E, D.fiber.tensRight.cut X, AddFun.root_rel_cut _ X, ?_⟩
  rw [v.spec_cyl]
  exact v.rel_cyl s E D _

theorem placeLink_tensLeft : B.tensLeft.PlaceLink v v := by
  apply Map.placeLink_of_test _ _ _ (v.barePlaceLink_tensLeft B)
  intro s E X
  refine ⟨_, B.tensLeftLink E, B.fiber.tensLeft.cut X, AddFun.root_rel_cut _ X, ?_⟩
  rw [v.spec_cyl']
  exact v.rel_cyl' s B E _

theorem dlen_cyl_spec_inf (X : B.Cut) (Y : D.Cut) :
    A.dlen (v.cyl t B D (v.spec t B X) ⊓ v.cyl' t B D (v.spec t D Y)) =
      v.n * (max t 0) * (len X * len Y) := by
  rw [← v.spec_cyl, ← v.spec_cyl', ← v.spec_rect, dlen_spec,
    tensRight_cut, tensLeft_cut, ← Cut.tens_eq_inf, Cut.len_tens]

end Place
end OAI.NumberTheory.BSD.AC
