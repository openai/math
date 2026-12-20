module
public import OAI.NumberTheory.BSD.C03.Place.Defs
public import OAI.NumberTheory.BSD.C03.Place.Local
import OAI.NumberTheory.BSD.Cat.TensorBasic
import OAI.NumberTheory.BSD.Cat.LinkCut

/-!
# Reduction of tensor products

For monoidal places, reduction respects tensor products (also in each
variable separately). We first check the formula for the ideal on bundle
products, then pass to all objects by covers.
-/

noncomputable section
public section
open OAI.NumberTheory.ShaFiniteness Stage Obj Function
namespace OAI.NumberTheory.BSD.AC.BarePlace

section
variable {C : Stage} [C.Tensor] {X X' Y Y' : C.Obj}

private theorem map_right (f : X ⟶ₒ X') {g : Y ⟶ₒ Y'} (hg : Surjective g) (U : X.Cut) :
    (f ⊗ₕ g).map (Y.tensRight.cut U) = Y'.tensRight.cut (f.map U) := by
  change (f ⊗ₕ g).map (U.incl ⊗ₕ Y.id).range = _
  rw [← Hom.range_comp, Hom.tens_comp_tens, Hom.comp_id, Hom.tens_gf,
    Hom.range_comp, Hom.range_eq_top.mpr (Hom.id_tens_surjective hg _), Hom.map_top,
    ← tensRight_map, ← AddFun.cut_range, Hom.range_comp, Cut.range_incl]

private theorem map_left {f : X ⟶ₒ X'} (hf : Surjective f) (g : Y ⟶ₒ Y') (U : Y.Cut) :
    (f ⊗ₕ g).map (X.tensLeft.cut U) = X'.tensLeft.cut (g.map U) := by
  change (f ⊗ₕ g).map (X.id ⊗ₕ U.incl).range = _
  rw [← Hom.range_comp, Hom.tens_comp_tens, Hom.comp_id, Hom.tens_fg,
    Hom.range_comp, Hom.range_eq_top.mpr (Hom.tens_id_surjective hf _), Hom.map_top,
    ← tensLeft_map, ← AddFun.cut_range, Hom.range_comp, Cut.range_incl]

private theorem braid_right (U : X.Cut) (Y : C.Obj) :
    (X.braid Y).hom.map (Y.tensRight.cut U) = Y.tensLeft.cut U := by
  change (X.braid Y).hom.map (U.incl ⊗ₕ Y.id).range = _
  rw [← Hom.range_comp, braid_nat, Hom.range_comp,
    Hom.range_eq_top.mpr (braid _ _).bijective.2, Hom.map_top]
  rfl

end

variable {A : AC} [A.Tensor] (v : A.BarePlace) [v.IsMonoidal]
  {s t : ℝ} {X X' Y Y' : A.C.Obj}


@[expose] def twTens (t : ℝ) (B D : A.Bundle) :
    v.tw t (B ⊗ᵦ D) ≅ᵦ v.tw t B ⊗ᵦ D :=
  have h := IsMonoidal.form_tw_tens (v := v) t B D
  Bundle.ofIntegralIso _ _ (.refl (B.fiber ⊗ₒ D.fiber))
    ((Bundle.form_integral ..).mp (Form.le_def.mp h.le))
    (by erw [Iso.symm_refl]; exact (Bundle.form_integral ..).mp (Form.le_def.mp h.ge))

@[simp] theorem twTens_fiber (t : ℝ) (B D : A.Bundle) :
    (v.twTens t B D).fiber = .refl (B.fiber ⊗ₒ D.fiber) := rfl

theorem enter_tens (ht : t ≤ 0) (B D : A.Bundle) :
    v.enter ht (B.obj ⊗ₒ D.obj) =
      v.enter ht B.obj ⊗ₕ D.obj.id ∘ₒ (v.twTens t B D).obj.hom := by
  apply (v.tw t (B ⊗ᵦ D)).gen_injective (B ⊗ᵦ D)
  have h : ((v.tw t B) ⊗ᵦ D).gen (B ⊗ᵦ D) (v.enter ht B.obj ⊗ₕ D.obj.id) =
      (v.tw t B).gen B (v.enter ht B.obj) ⊗ₕ D.gen D D.obj.id :=
    AddFun.Link.map_tens ..
  erw [gen_enter, Bundle.gen_comp _ (v.tw t B ⊗ᵦ D), Bundle.Iso.gen_obj, twTens_fiber,
      h, gen_enter, Bundle.gen_id, id_tens_id]
  rfl

private theorem ideal_bundle (t : ℝ) (B D : A.Bundle) :
    v.ideal t (B.obj ⊗ₒ D.obj) = D.obj.tensRight.cut (v.ideal t B.obj) := by
  unfold ideal
  rw [enter_tens, Hom.range_comp,
    Hom.range_eq_top.mpr (v.twTens _ B D).obj.bijective.2, Hom.map_top,
    AddFun.cut_range, tensRight_map]

theorem ideal_tens (t : ℝ) (X Y : A.C.Obj) :
    v.ideal t (X ⊗ₒ Y) = Y.tensRight.cut (v.ideal t X) := by
  obtain ⟨X', hX, f, hf⟩ := A.exists_cover X
  obtain ⟨Y', hY, g, hg⟩ := A.exists_cover Y
  have h : v.ideal t (X' ⊗ₒ Y') = Y'.tensRight.cut (v.ideal t X') :=
    ideal_bundle v t (.mkObj A X' hX) (.mkObj A Y' hY)
  rw [← v.map_ideal t (Hom.tens_surjective hf hg), h, map_right f hg, v.map_ideal t hf]

theorem ideal_tens' (t : ℝ) (X Y : A.C.Obj) :
    v.ideal t (X ⊗ₒ Y) = X.tensLeft.cut (v.ideal t Y) := by
  rw [← v.map_ideal t (Y.braid X).bijective.2, ideal_tens, braid_right]

section
variable {v}

theorem Killed.tens (h : v.Killed t X) (Y : A.C.Obj) : v.Killed t (X ⊗ₒ Y) := by
  rw [Killed, ideal_tens, h.ideal_eq_bot, AddFun.cut_bot]

theorem Killed.tens' (h : v.Killed t Y) (X : A.C.Obj) : v.Killed t (X ⊗ₒ Y) :=
  (h.tens X).iso (Y.braid X)

theorem IsLocal.tens (h : v.IsLocal X) (Y : A.C.Obj) : v.IsLocal (X ⊗ₒ Y) := by
  obtain ⟨_, h⟩ := h
  exact (h.tens Y).isLocal

theorem IsLocal.tens' (h : v.IsLocal Y) (X : A.C.Obj) : v.IsLocal (X ⊗ₒ Y) :=
  (h.tens X).iso (Y.braid X)

end

/-! ## The three isomorphisms -/

omit [A.Tensor] [v.IsMonoidal] in
private theorem seq (t : ℝ) (X : A.C.Obj) :
    (v.ideal t X).incl.RExact (v.proj t X) :=
  ⟨(Cut.range_incl _).trans (v.ker_proj t X).symm, v.proj_surjective t X⟩

theorem ker_proj_tens_id (t : ℝ) (X Y : A.C.Obj) :
    (v.proj t X ⊗ₕ Y.id).ker = v.ideal t (X ⊗ₒ Y) := by
  rw [ideal_tens]
  exact ((seq v t X).tens_id Y).1.symm

theorem ker_id_tens_proj (t : ℝ) (X Y : A.C.Obj) :
    (X.id ⊗ₕ v.proj t Y).ker = v.ideal t (X ⊗ₒ Y) := by
  rw [ideal_tens']
  exact ((seq v t Y).id_tens X).1.symm

theorem Killed.proj_tens {v : A.BarePlace} [v.IsMonoidal] (h : v.Killed t Y) (X : A.C.Obj) :
    Bijective (v.proj t X ⊗ₕ Y.id) :=
  ⟨Hom.ker_eq_bot.mp ((v.ker_proj_tens_id t X Y).trans (h.tens' X).ideal_eq_bot),
   Hom.tens_id_surjective (v.proj_surjective t X) Y⟩

theorem Killed.tens_proj {v : A.BarePlace} [v.IsMonoidal] (h : v.Killed t X) (Y : A.C.Obj) :
    Bijective (X.id ⊗ₕ v.proj t Y) :=
  ⟨Hom.ker_eq_bot.mp ((v.ker_id_tens_proj t X Y).trans (h.tens Y).ideal_eq_bot),
   Hom.id_tens_surjective (v.proj_surjective t Y) X⟩

theorem ker_proj_tens_proj (t : ℝ) (X Y : A.C.Obj) :
    (v.proj t X ⊗ₕ v.proj t Y).ker = v.ideal t (X ⊗ₒ Y) := by
  rw [Hom.tens_fg, Hom.ker_comp,
    Hom.ker_eq_bot.mpr ((v.killed_red t X).tens_proj Y).1, Hom.comap_bot,
    ker_proj_tens_id]


def redLeft (t : ℝ) (X Y : A.C.Obj) :
    (v.red t).obj (X ⊗ₒ Y) ≅ₒ (v.red t).obj X ⊗ₒ Y :=
  Hom.quotIso _ (Hom.tens_id_surjective (v.proj_surjective t X) Y)
    (v.ker_proj_tens_id t X Y)

@[simp] theorem redLeft_proj (t : ℝ) (X Y : A.C.Obj) (x) :
    v.redLeft t X Y (v.proj t _ x) = (v.proj t X ⊗ₕ Y.id) x :=
  Hom.quotIso_proj ..

theorem redLeft_comp_proj (t : ℝ) (X Y : A.C.Obj) :
    (v.redLeft t X Y).hom ∘ₒ v.proj t _ = v.proj t X ⊗ₕ Y.id :=
  Hom.ext (v.redLeft_proj t X Y)

theorem redLeft_natural (t : ℝ) (f : X ⟶ₒ X') (g : Y ⟶ₒ Y') :
    (v.redLeft t X' Y').hom ∘ₒ (v.red t).map (f ⊗ₕ g) =
      (v.red t).map f ⊗ₕ g ∘ₒ (v.redLeft t X Y).hom := by
  apply (Hom.cancel_right (v.proj_surjective t _)).mp
  rw [Hom.assoc, Hom.assoc, redLeft_comp_proj, red_map_comp_proj,
      ← Hom.assoc, redLeft_comp_proj, Hom.tens_comp_tens, Hom.tens_comp_tens]
  rfl

theorem redLeft_shorter (h : s ≤ t) (X Y : A.C.Obj) :
    (v.redLeft s X Y).hom ∘ₒ v.shorter h (X ⊗ₒ Y) =
      v.shorter h X ⊗ₕ Y.id ∘ₒ (v.redLeft t X Y).hom := by
  apply (Hom.cancel_right (v.proj_surjective t _)).mp
  rw [Hom.assoc, Hom.assoc, redLeft_comp_proj, shorter_comp_proj,
      redLeft_comp_proj, Hom.tens_comp_tens]
  rfl

def redRight (t : ℝ) (X Y : A.C.Obj) :
    (v.red t).obj (X ⊗ₒ Y) ≅ₒ X ⊗ₒ (v.red t).obj Y :=
  Hom.quotIso _ (Hom.id_tens_surjective (v.proj_surjective t Y) X)
    (v.ker_id_tens_proj t X Y)

@[simp] theorem redRight_proj (t : ℝ) (X Y : A.C.Obj) (x) :
    v.redRight t X Y (v.proj t _ x) = (X.id ⊗ₕ v.proj t Y) x :=
  Hom.quotIso_proj ..

theorem redRight_comp_proj (t : ℝ) (X Y : A.C.Obj) :
    (v.redRight t X Y).hom ∘ₒ v.proj t _ = X.id ⊗ₕ v.proj t Y :=
  Hom.ext (v.redRight_proj t X Y)

theorem redRight_natural (t : ℝ) (f : X ⟶ₒ X') (g : Y ⟶ₒ Y') :
    (v.redRight t X' Y').hom ∘ₒ (v.red t).map (f ⊗ₕ g) =
      f ⊗ₕ (v.red t).map g ∘ₒ (v.redRight t X Y).hom := by
  apply (Hom.cancel_right (v.proj_surjective t _)).mp
  rw [Hom.assoc, Hom.assoc, redRight_comp_proj, red_map_comp_proj,
      ← Hom.assoc, redRight_comp_proj, Hom.tens_comp_tens, Hom.tens_comp_tens]
  rfl

theorem redRight_shorter (h : s ≤ t) (X Y : A.C.Obj) :
    (v.redRight s X Y).hom ∘ₒ v.shorter h (X ⊗ₒ Y) =
      X.id ⊗ₕ v.shorter h Y ∘ₒ (v.redRight t X Y).hom := by
  apply (Hom.cancel_right (v.proj_surjective t _)).mp
  rw [Hom.assoc, Hom.assoc, redRight_comp_proj, shorter_comp_proj,
      redRight_comp_proj, Hom.tens_comp_tens]
  rfl

def redTens (t : ℝ) (X Y : A.C.Obj) :
    (v.red t).obj (X ⊗ₒ Y) ≅ₒ (v.red t).obj X ⊗ₒ (v.red t).obj Y :=
  Hom.quotIso _ (Hom.tens_surjective (v.proj_surjective t X) (v.proj_surjective t Y))
    (v.ker_proj_tens_proj t X Y)

@[simp] theorem redTens_proj (t : ℝ) (X Y : A.C.Obj) (x) :
    v.redTens t X Y (v.proj t _ x) = (v.proj t X ⊗ₕ v.proj t Y) x :=
  Hom.quotIso_proj ..

theorem redTens_comp_proj (t : ℝ) (X Y : A.C.Obj) :
    (v.redTens t X Y).hom ∘ₒ v.proj t _ = v.proj t X ⊗ₕ v.proj t Y :=
  Hom.ext (v.redTens_proj t X Y)

theorem redTens_natural (t : ℝ) (f : X ⟶ₒ X') (g : Y ⟶ₒ Y') :
    (v.redTens t X' Y').hom ∘ₒ (v.red t).map (f ⊗ₕ g) =
      (v.red t).map f ⊗ₕ (v.red t).map g ∘ₒ (v.redTens t X Y).hom := by
  apply (Hom.cancel_right (v.proj_surjective t _)).mp
  rw [Hom.assoc, Hom.assoc, redTens_comp_proj, red_map_comp_proj,
      ← Hom.assoc, redTens_comp_proj, Hom.tens_comp_tens, Hom.tens_comp_tens]
  rfl

theorem redTens_shorter (h : s ≤ t) (X Y : A.C.Obj) :
    (v.redTens s X Y).hom ∘ₒ v.shorter h (X ⊗ₒ Y) =
      v.shorter h X ⊗ₕ v.shorter h Y ∘ₒ (v.redTens t X Y).hom := by
  apply (Hom.cancel_right (v.proj_surjective t _)).mp
  rw [Hom.assoc, Hom.assoc, redTens_comp_proj, shorter_comp_proj,
      redTens_comp_proj, Hom.tens_comp_tens]
  rfl

theorem redTens_left (t : ℝ) (X Y : A.C.Obj) :
    (v.redTens t X Y).hom =
      ((v.red t).obj X).id ⊗ₕ v.proj t Y ∘ₒ (v.redLeft t X Y).hom := by
  apply (Hom.cancel_right (v.proj_surjective t _)).mp
  rw [Hom.assoc, redTens_comp_proj, redLeft_comp_proj, Hom.tens_comp_tens]
  rfl

theorem redTens_right (t : ℝ) (X Y : A.C.Obj) :
    (v.redTens t X Y).hom =
      v.proj t X ⊗ₕ ((v.red t).obj Y).id ∘ₒ (v.redRight t X Y).hom := by
  apply (Hom.cancel_right (v.proj_surjective t _)).mp
  rw [Hom.assoc, redTens_comp_proj, redRight_comp_proj, Hom.tens_comp_tens]
  rfl

/-! ## Coherence -/

theorem redTens_braid (t : ℝ) (X Y : A.C.Obj) :
    (v.redTens t Y X).hom ∘ₒ (v.red t).map (X.braid Y).hom =
      (braid _ _).hom ∘ₒ (v.redTens t X Y).hom := by
  apply (Hom.cancel_right (v.proj_surjective t _)).mp
  rw [Hom.assoc, Hom.assoc, redTens_comp_proj, red_map_comp_proj, ← Hom.assoc,
    redTens_comp_proj, braid_nat]

theorem redTens_assoc (t : ℝ) (X Y Z : A.C.Obj) :
    ((v.red t).obj X).id ⊗ₕ (v.redTens t Y Z).hom ∘ₒ
      (v.redTens t X (Y ⊗ₒ Z)).hom ∘ₒ (v.red t).map (X.assoc Y Z).hom =
    (assoc _ _ _).hom ∘ₒ (v.redTens t X Y).hom ⊗ₕ ((v.red t).obj Z).id ∘ₒ
      (v.redTens t (X ⊗ₒ Y) Z).hom := by
  apply (Hom.cancel_right (v.proj_surjective t _)).mp
  simp only [Hom.assoc, red_map_comp_proj, redTens_comp_proj, Hom.tens_comp_tens, Hom.id_comp]
  rw [← Hom.assoc (v.redTens ..).hom, redTens_comp_proj, ← Hom.assoc, Hom.tens_comp_tens,
    Hom.id_comp, redTens_comp_proj, assoc_nat]

theorem red_unitLeft (t : ℝ) (X : A.C.Obj) :
    (v.red t).map X.unitLeft.hom =
      (unitLeft _).hom ∘ₒ (v.redRight t A.C.unit X).hom := by
  apply (Hom.cancel_right (v.proj_surjective t _)).mp
  rw [Hom.assoc, red_map_comp_proj, redRight_comp_proj, unitLeft_nat]

theorem red_unitRight (t : ℝ) (X : A.C.Obj) :
    (v.red t).map X.unitRight.hom =
      (unitRight _).hom ∘ₒ (v.redLeft t X A.C.unit).hom := by
  apply (Hom.cancel_right (v.proj_surjective t _)).mp
  rw [Hom.assoc, red_map_comp_proj, redLeft_comp_proj, unitRight_nat]

/-! ## Cylinders -/

theorem redTens_cyl (t : ℝ) (B D : A.Bundle) (U : (v.R t B).Cut) :
    (v.redTens t B.obj D.obj).hom.map (v.cyl t B D U) =
      (v.R t D).tensRight.cut U := by
  rw [cyl, ← Hom.comp_map, redTens_comp_proj,
    map_right _ (v.proj_surjective _ _),
    Hom.map_comap_of_surjective (v.proj_surjective _ _)]

theorem redTens_cyl' (t : ℝ) (B D : A.Bundle) (U : (v.R t D).Cut) :
    (v.redTens t B.obj D.obj).hom.map (v.cyl' t B D U) =
      (v.R t B).tensLeft.cut U := by
  rw [cyl', ← Hom.comp_map, redTens_comp_proj,
    map_left (v.proj_surjective _ _),
    Hom.map_comap_of_surjective (v.proj_surjective _ _)]

theorem redLeft_cyl (t : ℝ) (B D : A.Bundle) (U : (v.R t B).Cut) :
    (v.redLeft t B.obj D.obj).hom.map (v.cyl t B D U) = D.obj.tensRight.cut U := by
  rw [cyl, ← Hom.comp_map, redLeft_comp_proj, ← tensRight_map, ← AddFun.cut_map,
    Hom.map_comap_of_surjective (v.proj_surjective _ _)]

theorem redRight_cyl' (t : ℝ) (B D : A.Bundle) (U : (v.R t D).Cut) :
    (v.redRight t B.obj D.obj).hom.map (v.cyl' t B D U) = B.obj.tensLeft.cut U := by
  rw [cyl', ← Hom.comp_map, redRight_comp_proj, ← tensLeft_map, ← AddFun.cut_map,
    Hom.map_comap_of_surjective (v.proj_surjective _ _)]

omit [v.IsMonoidal] in
theorem braid_cyl (t : ℝ) (B D : A.Bundle) (U : (v.R t B).Cut) :
    ((v.red t).map (B.obj.braid D.obj).hom).map (v.cyl t B D U) = v.cyl' t D B U := by
  rw [cyl, cyl', ← Hom.comp_map, red_map_comp_proj, Hom.comp_map, braid_right]

end OAI.NumberTheory.BSD.AC.BarePlace
