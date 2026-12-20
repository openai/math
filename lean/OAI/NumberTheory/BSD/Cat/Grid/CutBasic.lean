module
public import OAI.NumberTheory.BSD.Cat.Grid.CutDefs
public import OAI.NumberTheory.BSD.Cat.TensorBasic
public import OAI.NumberTheory.BSD.Cat.LinkCut

/-!
# Boxes and crosses under right exact tensor products

Binary API; `Stage.Tensor` only, not flat. Images, kernels, finite joins,
quotient iso, coherence and links. Box = `U ⊗ₛ V`. Cross unfolds to the
join of two boxes; consider the box API first.

Box coherence: e.g. `simp [Hom.comp_map, Hom.range_comp, Iso.trans_hom]` should reindex
boxes along structural isos in either direction (inserting units uses
vacant top). For crosses use individual lemmas (including
`Hom.map_cross_of_surjective` for tensors of arrows) or expand
`[Cut.cross, Hom.map_sup, Cut.sup_tens, Cut.tens_sup]`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage
open Obj
open Function

variable {C : Stage} [C.Tensor]
variable {X X' Y Y' Z : C.Obj}

namespace Obj

@[simp] theorem Hom.range_tens (f : X ⟶ₒ X') (g : Y ⟶ₒ Y') :
    (f ⊗ₕ g).range = f.range ⊗ₛ g.range := by
  have h := Hom.range_eq_top.mpr (tens_surjective f.toRange_surjective g.toRange_surjective)
  calc
    _ = ((f.range.incl ⊗ₕ g.range.incl) ∘ₒ (f.toRange ⊗ₕ g.toRange)).range := by
      rw [tens_comp_tens]
      rfl
    _ = _ := by rw [range_comp, h]; rfl

@[simp] theorem Hom.map_tens (f : X ⟶ₒ X') (g : Y ⟶ₒ Y') (U : X.Cut) (V : Y.Cut) :
    (f ⊗ₕ g).map (U ⊗ₛ V) = f.map U ⊗ₛ g.map V := by
  rw [Cut.tens, ← range_comp, tens_comp_tens, range_tens, range_comp, range_comp,
    Cut.range_incl, Cut.range_incl]

namespace Cut

@[simp] theorem top_tens_top : (⊤ : X.Cut) ⊗ₛ (⊤ : Y.Cut) = ⊤ := by
  rw [← Hom.range_id (X := X), ← Hom.range_id (X := Y), ← Hom.range_tens,
    id_tens_id, Hom.range_id]

variable (U U' : X.Cut) (V V' : Y.Cut)

@[simp] theorem bot_tens : (⊥ : X.Cut) ⊗ₛ V = ⊥ := by
  rw [← Hom.range_zero (X := X), ← V.range_incl, ← Hom.range_tens,
    Hom.zero_tens, Hom.range_zero]

@[simp] theorem tens_bot : U ⊗ₛ (⊥ : Y.Cut) = ⊥ := by
  rw [← Hom.range_zero (X := Y), ← U.range_incl, ← Hom.range_tens,
    Hom.tens_zero, Hom.range_zero]

end Cut

theorem tensLeft_cut (X : C.Obj) (V : Y.Cut) :
    X.tensLeft.cut V = ⊤ ⊗ₛ V := by
  change (X.id ⊗ₕ V.incl).range = _
  simp

theorem tensRight_cut (U : X.Cut) (Y : C.Obj) :
    Y.tensRight.cut U = U ⊗ₛ ⊤ := by
  change (U.incl ⊗ₕ Y.id).range = _
  simp

section BoxCoherence

variable (U : X.Cut) (V : Y.Cut) (W : Z.Cut)

@[simp] theorem map_assoc_tens :
    (X.assoc Y Z).hom.map ((U ⊗ₛ V) ⊗ₛ W) = U ⊗ₛ V ⊗ₛ W := by
  rw [← U.range_incl, ← V.range_incl, ← W.range_incl]
  simp only [← Hom.range_tens]
  rw [← Hom.range_comp, assoc_nat, Hom.range_comp, Iso.range_hom, Hom.map_top]

@[simp] theorem map_assoc_symm_tens :
    (X.assoc Y Z).symm.hom.map (U ⊗ₛ V ⊗ₛ W) = (U ⊗ₛ V) ⊗ₛ W := by
  rw [← map_assoc_tens, Iso.symm_hom_map]

@[simp] theorem map_assoc_top_tens :
    (X.assoc Y Z).hom.map (⊤ ⊗ₛ W) = ⊤ ⊗ₛ ⊤ ⊗ₛ W := by
  rw [← Cut.top_tens_top, map_assoc_tens]

@[simp] theorem map_assoc_symm_tens_top :
    (X.assoc Y Z).symm.hom.map (U ⊗ₛ ⊤) = (U ⊗ₛ ⊤) ⊗ₛ ⊤ := by
  rw [← Cut.top_tens_top, map_assoc_symm_tens]

@[simp] theorem map_braid_tens :
    (X.braid Y).hom.map (U ⊗ₛ V) = V ⊗ₛ U := by
  rw [Cut.tens, ← Hom.range_comp, braid_nat, Hom.range_comp, Iso.range_hom, Hom.map_top]
  rfl

@[simp] theorem map_unitLeft_tens :
    X.unitLeft.hom.map (⊤ ⊗ₛ U) = U := by
  rw [← Hom.range_id, ← U.range_incl, ← Hom.range_tens, ← Hom.range_comp, unitLeft_nat,
    Hom.range_comp, Iso.range_hom, Hom.map_top]

@[simp] theorem map_unitRight_tens :
    X.unitRight.hom.map (U ⊗ₛ ⊤) = U := by
  rw [← Hom.range_id, ← U.range_incl, ← Hom.range_tens, ← Hom.range_comp, unitRight_nat,
    Hom.range_comp, Iso.range_hom, Hom.map_top]

@[simp] theorem map_unitLeft_symm :
    X.unitLeft.symm.hom.map U = ⊤ ⊗ₛ U := by
  calc
    _ = X.unitLeft.symm.hom.map (X.unitLeft.hom.map (⊤ ⊗ₛ U)) := by rw [map_unitLeft_tens]
    _ = _ := by rw [Iso.symm_hom_map]

@[simp] theorem map_unitRight_symm :
    X.unitRight.symm.hom.map U = U ⊗ₛ ⊤ := by
  calc
    _ = X.unitRight.symm.hom.map (X.unitRight.hom.map (U ⊗ₛ ⊤)) := by rw [map_unitRight_tens]
    _ = _ := by rw [Iso.symm_hom_map]

end BoxCoherence

namespace Cut

variable (U U' : X.Cut) (V V' : Y.Cut)

/-- Spell a box by first taking the right factor as a cut
(in a product with the left factor as whole object). -/
theorem tens_eq_map_left :
    U ⊗ₛ V = (U.incl ⊗ₕ Y.id).map (⊤ ⊗ₛ V) := by simp

theorem tens_eq_map_right :
    U ⊗ₛ V = (X.id ⊗ₕ V.incl).map (U ⊗ₛ ⊤) := by simp

theorem sup_tens : (U ⊔ U') ⊗ₛ V = U ⊗ₛ V ⊔ U' ⊗ₛ V := by
  have h := V.sub.tensRight.cut_sup U U'
  simp only [tensRight_cut] at h
  rw [tens_eq_map_right, h]
  simp [Hom.map_sup]

theorem tens_sup : U ⊗ₛ (V ⊔ V') = U ⊗ₛ V ⊔ U ⊗ₛ V' := by
  have h := U.sub.tensLeft.cut_sup V V'
  simp only [tensLeft_cut] at h
  rw [tens_eq_map_left, h]
  simp [Hom.map_sup]

@[gcongr] theorem tens_mono {U U' : X.Cut} {V V' : Y.Cut}
    (h : U ≤ U') (k : V ≤ V') : U ⊗ₛ V ≤ U' ⊗ₛ V' := by
  refine le_trans (b := U' ⊗ₛ V) ?_ ?_
  · rw [← sup_eq_right, ← sup_tens, sup_eq_right.mpr h]
  · rw [← sup_eq_right, ← tens_sup, sup_eq_right.mpr k]

theorem finset_sup_tens {ι : Type*} (s : Finset ι) (U : ι → X.Cut) :
    (s.sup U) ⊗ₛ V = s.sup (fun i => U i ⊗ₛ V) := by
  classical
  induction s using Finset.induction_on <;> simp [sup_tens, *]

theorem tens_finset_sup {ι : Type*} (s : Finset ι) (V : ι → Y.Cut) :
    U ⊗ₛ (s.sup V) = s.sup (fun i => U ⊗ₛ V i) := by
  classical
  induction s using Finset.induction_on <;> simp [tens_sup, *]

@[simp] theorem cross_top : U.cross (⊤ : Y.Cut) = ⊤ := by simp [cross]
@[simp] theorem top_cross : (⊤ : X.Cut).cross V = ⊤ := by simp [cross]
@[simp] theorem cross_bot : U.cross (⊥ : Y.Cut) = U ⊗ₛ ⊤ := by simp [cross]
@[simp] theorem bot_cross : (⊥ : X.Cut).cross V = ⊤ ⊗ₛ V := by simp [cross]

theorem cross_sup_sup : (U ⊔ U').cross (V ⊔ V') = U.cross V ⊔ U'.cross V' := by
  rw [cross, sup_tens, tens_sup, sup_sup_sup_comm]
  rfl

theorem sup_cross : (U ⊔ U').cross V = U.cross V ⊔ U'.cross V := by rw [← cross_sup_sup, sup_idem]
theorem cross_sup : U.cross (V ⊔ V') = U.cross V ⊔ U.cross V' := by rw [← cross_sup_sup, sup_idem]

@[gcongr] theorem cross_mono {U U' : X.Cut} {V V' : Y.Cut}
    (h : U ≤ U') (k : V ≤ V') : U.cross V ≤ U'.cross V' :=
  sup_le_sup (tens_mono h le_rfl) (tens_mono le_rfl k)

theorem tens_le_cross_left : U ⊗ₛ V ≤ U.cross V' :=
  (tens_mono le_rfl le_top).trans le_sup_left

theorem tens_le_cross_right : U ⊗ₛ V ≤ U'.cross V :=
  (tens_mono le_top le_rfl).trans le_sup_right

end Cut

section CrossCoherence

variable (U : X.Cut) (V : Y.Cut) (W : Z.Cut)

theorem map_assoc_cross :
    (X.assoc Y Z).hom.map ((U.cross V).cross W) = U.cross (V.cross W) := by
  simp [Cut.cross, Cut.sup_tens, Cut.tens_sup, Hom.map_sup, sup_assoc]

theorem map_assoc_symm_cross :
    (X.assoc Y Z).symm.hom.map (U.cross (V.cross W)) = (U.cross V).cross W := by
  rw [← map_assoc_cross, Iso.symm_hom_map]

theorem map_braid_cross :
    (X.braid Y).hom.map (U.cross V) = V.cross U := by
  simp [Cut.cross, Hom.map_sup, sup_comm]

theorem map_unitLeft_cross :
    X.unitLeft.hom.map ((⊥ : C.unit.Cut).cross U) = U := by simp

theorem map_unitRight_cross :
    X.unitRight.hom.map (U.cross ⊥) = U := by simp

theorem map_unitLeft_symm_cross :
    X.unitLeft.symm.hom.map U = (⊥ : C.unit.Cut).cross U := by simp

theorem map_unitRight_symm_cross :
    X.unitRight.symm.hom.map U = U.cross ⊥ := by simp

end CrossCoherence

namespace Hom

variable {f : X ⟶ₒ X'} {g : Y ⟶ₒ Y'}

theorem map_cross_of_surjective (hf : Surjective f) (hg : Surjective g)
    (U : X.Cut) (V : Y.Cut) :
    (f ⊗ₕ g).map (U.cross V) = (f.map U).cross (g.map V) := by
  simp [Cut.cross, map_sup, range_eq_top.mpr hf, range_eq_top.mpr hg]

theorem map_cross_le (f : X ⟶ₒ X') (g : Y ⟶ₒ Y') (U : X.Cut) (V : Y.Cut) :
    (f ⊗ₕ g).map (U.cross V) ≤ (f.map U).cross (g.map V) := by
  simp only [Cut.cross, map_sup, map_tens]
  gcongr <;> exact le_top

theorem map_tens_le_tens {U : X.Cut} {V : Y.Cut} {U' : X'.Cut} {V' : Y'.Cut}
    (hf : f.map U ≤ U') (hg : g.map V ≤ V') :
    (f ⊗ₕ g).map (U ⊗ₛ V) ≤ U' ⊗ₛ V' := by
  rw [map_tens]
  exact Cut.tens_mono hf hg

theorem map_cross_le_cross {U : X.Cut} {V : Y.Cut} {U' : X'.Cut} {V' : Y'.Cut}
    (hf : f.map U ≤ U') (hg : g.map V ≤ V') :
    (f ⊗ₕ g).map (U.cross V) ≤ U'.cross V' :=
  (map_cross_le ..).trans (Cut.cross_mono hf hg)

theorem cross_le_comap (f : X ⟶ₒ X') (g : Y ⟶ₒ Y') (U : X'.Cut) (V : Y'.Cut) :
    (f.comap U).cross (g.comap V) ≤ (f ⊗ₕ g).comap (U.cross V) :=
  map_le.mp (map_cross_le_cross ((f.gc _ _).mpr le_rfl) ((g.gc _ _).mpr le_rfl))

theorem cross_le_ker (f : X ⟶ₒ X') (g : Y ⟶ₒ Y') :
    f.ker.cross g.ker ≤ (f ⊗ₕ g).ker := by
  simpa using cross_le_comap f g ⊥ ⊥

theorem ker_tens_id_of_surjective (hf : Surjective f) (Y : C.Obj) :
    (f ⊗ₕ Y.id).ker = f.ker ⊗ₛ ⊤ := by
  have h : f.ker.incl.RExact f := ⟨f.ker.range_incl, hf⟩
  rw [← (h.tens_id Y).exact.range]
  simp

theorem ker_id_tens_of_surjective (hg : Surjective g) (X : C.Obj) :
    (X.id ⊗ₕ g).ker = ⊤ ⊗ₛ g.ker := by
  have h : g.ker.incl.RExact g := ⟨g.ker.range_incl, hg⟩
  rw [← (h.id_tens X).exact.range]
  simp

theorem ker_tens_of_surjective (hf : Surjective f) (hg : Surjective g) :
    (f ⊗ₕ g).ker = f.ker.cross g.ker := by
  rw [tens_fg, ker_comp, ker_id_tens_of_surjective hg]
  have h : (⊤ : X'.Cut) ⊗ₛ g.ker = (f ⊗ₕ Y.id).map (⊤ ⊗ₛ g.ker) := by
    simp [range_eq_top.mpr hf]
  rw [h, comap_map, ker_tens_id_of_surjective hf]
  rfl

end Hom

namespace Cut

variable (U : X.Cut) (V : Y.Cut)

@[simp] theorem ker_proj_tens_proj :
    (U.proj ⊗ₕ V.proj).ker = U.cross V := by
  rw [Hom.ker_tens_of_surjective U.proj_surjective V.proj_surjective, ker_proj, ker_proj]

@[simp] theorem ker_proj_tens_id (Y : C.Obj) :
    (U.proj ⊗ₕ Y.id).ker = U ⊗ₛ ⊤ := by
  rw [Hom.ker_tens_id_of_surjective U.proj_surjective, ker_proj]

@[simp] theorem ker_id_tens_proj (X : C.Obj) :
    (X.id ⊗ₕ V.proj).ker = ⊤ ⊗ₛ V := by
  rw [Hom.ker_id_tens_of_surjective V.proj_surjective, ker_proj]

end Cut

theorem Hom.comap_cross_of_surjective {f : X ⟶ₒ X'} {g : Y ⟶ₒ Y'}
    (hf : Surjective f) (hg : Surjective g) (U : X'.Cut) (V : Y'.Cut) :
    (f ⊗ₕ g).comap (U.cross V) = (f.comap U).cross (g.comap V) := by
  rw [← U.ker_proj_tens_proj, ← ker_comp, tens_comp_tens,
    ker_tens_of_surjective (show Surjective (U.proj ∘ₒ f) from U.proj_surjective.comp hf)
      (show Surjective (V.proj ∘ₒ g) from V.proj_surjective.comp hg),
    ker_comp, ker_comp, Cut.ker_proj, Cut.ker_proj]

namespace Cut

variable (U : X.Cut) (V : Y.Cut)

/-- The quotient by a cross is the tensor of the quotients. -/
def crossQuotIso : (U.cross V).quot ≅ₒ U.quot ⊗ₒ V.quot :=
  (U.proj ⊗ₕ V.proj).quotIso (Hom.tens_surjective U.proj_surjective V.proj_surjective)
    (U.ker_proj_tens_proj V)

@[simp] theorem crossQuotIso_proj (x) :
    U.crossQuotIso V ((U.cross V).proj x) = (U.proj ⊗ₕ V.proj) x :=
  Hom.quotIso_proj ..

@[simp] theorem crossQuotIso_comp_proj :
    (U.crossQuotIso V).hom ∘ₒ (U.cross V).proj = U.proj ⊗ₕ V.proj :=
  Hom.ext (crossQuotIso_proj U V)

theorem crossQuotIso_sq (U' : X'.Cut) (V' : Y'.Cut)
    {f : X ⟶ₒ X'} {g : Y ⟶ₒ Y'} (hf : f.map U ≤ U') (hg : g.map V ≤ V') :
    Sq (U.crossQuotIso V).hom (U'.crossQuotIso V').hom
      ((f ⊗ₕ g).quotMap _ _ (Hom.map_cross_le_cross hf hg))
      (f.quotMap U U' hf ⊗ₕ g.quotMap V V' hg) := by
  apply Sq.of_apply
  intro y
  obtain ⟨x,rfl⟩ := (U.cross V).proj_surjective y
  simp
  rfl

theorem crossQuotIso_map_tens (W : X.Cut) (Z : Y.Cut) :
    (U.crossQuotIso V).hom.map ((U.cross V).proj.map (W ⊗ₛ Z)) =
      U.proj.map W ⊗ₛ V.proj.map Z := by
  rw [← Hom.comp_map, crossQuotIso_comp_proj, Hom.map_tens]

theorem crossQuotIso_map_cross (W : X.Cut) (Z : Y.Cut) :
    (U.crossQuotIso V).hom.map ((U.cross V).proj.map (W.cross Z)) =
      (U.proj.map W).cross (V.proj.map Z) := by
  rw [← Hom.comp_map, crossQuotIso_comp_proj]
  exact Hom.map_cross_of_surjective U.proj_surjective V.proj_surjective _ _

/-- Canonical map onto the box subobject. -/
def tensSub : U.sub ⊗ₒ V.sub ⟶ₒ (U ⊗ₛ V).sub :=
  (U.incl ⊗ₕ V.incl).toRange

@[simp] theorem incl_tensSub (x) :
    (U ⊗ₛ V).incl (U.tensSub V x) = (U.incl ⊗ₕ V.incl) x := rfl

@[simp] theorem incl_comp_tensSub :
    (U ⊗ₛ V).incl ∘ₒ U.tensSub V = U.incl ⊗ₕ V.incl := rfl

theorem tensSub_surjective : Surjective (U.tensSub V) :=
  Hom.toRange_surjective _

theorem tensSub_sq (U' : X'.Cut) (V' : Y'.Cut)
    {f : X ⟶ₒ X'} {g : Y ⟶ₒ Y'} (hf : f.map U ≤ U') (hg : g.map V ≤ V') :
    Sq (U.tensSub V) (U'.tensSub V')
      (f.subMap U U' hf ⊗ₕ g.subMap V V' hg)
      ((f ⊗ₕ g).subMap _ _ (Hom.map_tens_le_tens hf hg)) := by
  apply Sq.of_apply
  intro x
  apply (U' ⊗ₛ V').incl_injective
  simp
  rfl

theorem tensSub_map_tens (u : U.sub.Cut) (v : V.sub.Cut) :
    (U.tensSub V).map (u ⊗ₛ v) =
      (U ⊗ₛ V).incl.comap (U.incl.map u ⊗ₛ V.incl.map v) := by
  rw [← Hom.map_tens, ← incl_comp_tensSub, Hom.comp_map]
  exact (Hom.comap_map_of_injective (U ⊗ₛ V).incl_injective _).symm

theorem incl_map_tensSub_map_cross (u : U.sub.Cut) (v : V.sub.Cut) :
    (U ⊗ₛ V).incl.map ((U.tensSub V).map (u.cross v)) =
      U.incl.map u ⊗ₛ V ⊔ U ⊗ₛ V.incl.map v := by
  rw [← Hom.comp_map, incl_comp_tensSub]
  simp [cross, Hom.map_sup]

end Cut

end Obj

/-! ## Transfer -/

namespace AddFun

variable {D : Stage} [D.Tensor] {F : AddFun C D} [F.Monoidal]
variable {x y : D.Obj} {l : F.Link X x} {m : F.Link Y y}
variable {U : X.Cut} {V : Y.Cut} {u : x.Cut} {v : y.Cut}

namespace Link

/-- The forward inclusion does not require right exactness. -/
theorem tens_le_cut_tens (l : F.Link X x) (m : F.Link Y y)
    (U : X.Cut) (V : Y.Cut) :
    l.cut U ⊗ₛ m.cut V ≤ (l.tens m).cut (U ⊗ₛ V) := by
  let k := F.root U.sub
  let k' := F.root V.sub
  rw [l.cut_eq_map_incl k, m.cut_eq_map_incl k', ← Hom.range_tens]
  exact ((k.rel_map l _).tens (k'.rel_map m _)).range_le ((l.tens m).rel_cut _) le_rfl

theorem cross_le_cut_cross (l : F.Link X x) (m : F.Link Y y)
    (U : X.Cut) (V : Y.Cut) :
    (l.cut U).cross (m.cut V) ≤ (l.tens m).cut (U.cross V) := by
  rw [Cut.cross, ← m.cut_top, ← l.cut_top]
  exact sup_le ((l.tens_le_cut_tens m ..).trans ((l.tens m).cut_mono le_sup_left))
    ((l.tens_le_cut_tens m ..).trans ((l.tens m).cut_mono le_sup_right))

theorem relCut.tens_of_injective (hu : l.relCut U u) (hv : m.relCut V v)
    (h : Injective (U.incl ⊗ₕ V.incl)) :
    (l.tens m).relCut (U ⊗ₛ V) (u ⊗ₛ v) := by
  let k := F.root U.sub
  let k' := F.root V.sub
  rw [← hu.eq, ← hv.eq, l.cut_eq_map_incl k, m.cut_eq_map_incl k', ← Hom.range_tens]
  exact ((k.rel_map l _).tens (k'.rel_map m _)).range_of_injective h

variable [F.RExact]

@[xfer] theorem relCut.tens (hu : l.relCut U u) (hv : m.relCut V v) :
    (l.tens m).relCut (U ⊗ₛ V) (u ⊗ₛ v) := by
  let k := F.root U.sub
  let k' := F.root V.sub
  rw [← hu.eq, ← hv.eq, l.cut_eq_map_incl k, m.cut_eq_map_incl k', ← Hom.range_tens]
  exact ((k.rel_map l _).tens (k'.rel_map m _)).range

@[xfer] theorem relCut.cross (hu : l.relCut U u) (hv : m.relCut V v) :
    (l.tens m).relCut (U.cross V) (u.cross v) :=
  (hu.tens m.rel_top).sup (l.rel_top.tens hv)

@[simp] theorem cut_tens (l : F.Link X x) (m : F.Link Y y)
    (U : X.Cut) (V : Y.Cut) :
    (l.tens m).cut (U ⊗ₛ V) = l.cut U ⊗ₛ m.cut V :=
  (l.rel_cut U).tens (m.rel_cut V)

@[simp] theorem cut_cross (l : F.Link X x) (m : F.Link Y y)
    (U : X.Cut) (V : Y.Cut) :
    (l.tens m).cut (U.cross V) = (l.cut U).cross (m.cut V) :=
  (l.rel_cut U).cross (m.rel_cut V)

@[xfer] theorem relCut.crossQuotIso (hu : l.relCut U u) (hv : m.relCut V v) :
    ((l.tens m).quot (hu.cross hv)).relIso ((l.quot hu).tens (m.quot hv))
      (U.crossQuotIso V) (u.crossQuotIso v) :=
  show relHom _ _ _ _ from
    ((l.rel_proj hu).tens (m.rel_proj hv)).descend (hu.cross hv)
      (U.ker_proj_tens_proj V).ge

@[xfer] theorem relCut.tensSub [F.LExact] (hu : l.relCut U u) (hv : m.relCut V v) :
    ((l.sub hu).tens (m.sub hv)).relHom ((l.tens m).sub (hu.tens hv))
      (U.tensSub V) (u.tensSub v) :=
  ((l.rel_incl hu).tens (m.rel_incl hv)).toRange

end Link

variable (F) [F.RExact]

theorem map_tensIso_tens (U : X.Cut) (V : Y.Cut) :
    (F.tensIso X Y).hom.map (F.cut (U ⊗ₛ V)) = F.cut U ⊗ₛ F.cut V := by
  simpa [Link.relCut, Link.cut, Link.tens] using
    ((F.root_rel_cut U).tens (F.root_rel_cut V))

theorem map_tensIso_cross (U : X.Cut) (V : Y.Cut) :
    (F.tensIso X Y).hom.map (F.cut (U.cross V)) = (F.cut U).cross (F.cut V) := by
  simpa [Link.relCut, Link.cut, Link.tens] using
    ((F.root_rel_cut U).cross (F.root_rel_cut V))

theorem cut_tens (U : X.Cut) (V : Y.Cut) :
    F.cut (U ⊗ₛ V) = (F.tensIso X Y).symm.hom.map (F.cut U ⊗ₛ F.cut V) := by
  rw [← map_tensIso_tens, Iso.symm_hom_map]

theorem cut_cross (U : X.Cut) (V : Y.Cut) :
    F.cut (U.cross V) = (F.tensIso X Y).symm.hom.map ((F.cut U).cross (F.cut V)) := by
  rw [← map_tensIso_cross, Iso.symm_hom_map]

end AddFun

end OAI.NumberTheory.ShaFiniteness.Stage
