module

public import OAI.NumberTheory.BSD.C14.Dual.TensorDefs
public import OAI.NumberTheory.BSD.C14.Dual.Basic
public import OAI.NumberTheory.BSD.Cat.Grid.RectDefs
import OAI.NumberTheory.BSD.Cat.Grid.CutBasic
import OAI.NumberTheory.BSD.C14.Box.Stretch

/-!
# Binary tensors of dual cuts

Throughout we assume only right-exact tensor products. See
`OAI.NumberTheory.BSD.Cat.Grid.CutBasic` for the primal API; here we give a number of
direct dualizations. In the dual orientation:

* The box `U ⊗ᵈ V` is the intersection of the cylinders.
* Image along a tensor maps a box into the box of images; equality
  for tensor of dual-injective (primal-surjective) arrows.
* Length of a box is volume of tensor of primal quotients.
* If tensor respects volume, box length is multiplicative.
  In a strict category this gives a rectangle law `Obj.drect`.

The cross is dual of primal box; beware that **it need not be the join
of cylinders** absent flatness.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OrderDual
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen

namespace OAI.NumberTheory.ShaFiniteness.Stage

variable {C : Stage} [C.Tensor] {X Y Z X' Y' : C.Obj}

namespace Obj

namespace DCut

variable (U U' : X.DCut) (V V' : Y.DCut)

/-! ## Lattice and length -/

@[simp] theorem tens_bot : U ⊗ᵈ (⊥ : Y.DCut) = ⊥ :=
  congrArg toDual (Cut.cross_top (ofDual U))

@[simp] theorem bot_tens : (⊥ : X.DCut) ⊗ᵈ V = ⊥ :=
  congrArg toDual (Cut.top_cross (ofDual V))

@[simp] theorem top_tens_top : (⊤ : X.DCut) ⊗ᵈ (⊤ : Y.DCut) = ⊤ := by
  apply ofDual.injective
  simp

theorem inf_tens_inf :
    (U ⊓ U') ⊗ᵈ (V ⊓ V') = U ⊗ᵈ V ⊓ U' ⊗ᵈ V' :=
  congrArg toDual (Cut.cross_sup_sup (ofDual U) (ofDual U') (ofDual V) (ofDual V'))

theorem inf_tens : (U ⊓ U') ⊗ᵈ V = U ⊗ᵈ V ⊓ U' ⊗ᵈ V := by
  rw [← inf_tens_inf, inf_idem]

theorem tens_inf : U ⊗ᵈ (V ⊓ V') = U ⊗ᵈ V ⊓ U ⊗ᵈ V' := by
  rw [← inf_tens_inf, inf_idem]

theorem tens_eq_inf :
    U ⊗ᵈ V = U ⊗ᵈ ⊤ ⊓ ⊤ ⊗ᵈ V := by
  rw [← inf_tens_inf, inf_top_eq, top_inf_eq]

theorem finset_inf_tens_finset_inf {ι : Type*} (s : Finset ι)
    (U : ι → X.DCut) (V : ι → Y.DCut) :
    (s.inf U) ⊗ᵈ (s.inf V) = s.inf (fun i => U i ⊗ᵈ V i) := by
  classical
  induction s using Finset.induction_on <;> simp [inf_tens_inf, *]

theorem len_tens_eq_vol :
    len (U ⊗ᵈ V) = ((ofDual U).quot ⊗ₒ (ofDual V).quot).vol := by
  rw [← ((ofDual U).crossQuotIso (ofDual V)).vol_eq, Cut.vol_quot, len_def, ofDual_tens]

@[simp] theorem len_tens [C.TensorVol] (U : X.DCut) (V : Y.DCut) :
    len (U ⊗ᵈ V) = len U * len V := by
  rw [len_tens_eq_vol, TensorVol.vol_tens, Cut.vol_quot, Cut.vol_quot,
    len_def U, len_def V]

@[simp] theorem cross_top : U.cross (⊤ : Y.DCut) = ⊤ :=
  congrArg toDual (Cut.tens_bot (ofDual U))

@[simp] theorem top_cross : (⊤ : X.DCut).cross V = ⊤ :=
  congrArg toDual (Cut.bot_tens (ofDual V))

@[simp] theorem cross_bot : U.cross (⊥ : Y.DCut) = U ⊗ᵈ ⊤ :=
  congrArg toDual (Cut.cross_bot (ofDual U)).symm

@[simp] theorem bot_cross : (⊥ : X.DCut).cross V = ⊤ ⊗ᵈ V :=
  congrArg toDual (Cut.bot_cross (ofDual V)).symm

theorem cross_inf : U.cross (V ⊓ V') = U.cross V ⊓ U.cross V' :=
  congrArg toDual (Cut.tens_sup (ofDual U) (ofDual V) (ofDual V'))

theorem inf_cross : (U ⊓ U').cross V = U.cross V ⊓ U'.cross V :=
  congrArg toDual (Cut.sup_tens (ofDual U) (ofDual U') (ofDual V))

theorem tens_le_cross_left : U ⊗ᵈ V ≤ U.cross V' :=
  Cut.tens_le_cross_left (ofDual U) (ofDual V') (ofDual V)

theorem tens_le_cross_right : U ⊗ᵈ V ≤ U'.cross V :=
  Cut.tens_le_cross_right (ofDual U') (ofDual U) (ofDual V)

variable {U U' V V'}

@[gcongr] theorem tens_mono (hu : U ≤ U') (hv : V ≤ V') :
    U ⊗ᵈ V ≤ U' ⊗ᵈ V' :=
  Cut.cross_mono (U := ofDual U') (V := ofDual V') hu hv

@[gcongr] theorem cross_mono (hu : U ≤ U') (hv : V ≤ V') :
    U.cross V ≤ U'.cross V' :=
  Cut.tens_mono (U := ofDual U') (V := ofDual V') hu hv

end DCut

/-! ## Naturality -/

namespace Hom

open Function

variable (f : X ⟶ₒ X') (g : Y ⟶ₒ Y')

@[simp] theorem dker_tens :
    (f ⊗ₕ g).dker = f.dker.cross g.dker :=
  congrArg toDual (range_tens f g)

theorem dker_tens_id (Y : C.Obj) :
    (f ⊗ₕ Y.id).dker = f.dker ⊗ᵈ ⊤ := by
  rw [dker_tens, show Y.id.dker = ⊥ from Hom.id_dcomap _, DCut.cross_bot]

theorem dker_id_tens (X : C.Obj) :
    (X.id ⊗ₕ g).dker = ⊤ ⊗ᵈ g.dker := by
  rw [dker_tens, show X.id.dker = ⊥ from Hom.id_dcomap _, DCut.bot_cross]

theorem dcomap_cross (U : X.DCut) (V : Y.DCut) :
    (f ⊗ₕ g).dcomap (U.cross V) = (f.dcomap U).cross (g.dcomap V) :=
  congrArg toDual (map_tens f g (ofDual U) (ofDual V))

theorem dcomap_tens_top (U : X.DCut) :
    (f ⊗ₕ g).dcomap (U ⊗ᵈ ⊤) = (f.dcomap U).cross g.dker := by
  rw [← DCut.cross_bot, dcomap_cross, dcomap_bot]

theorem dcomap_top_tens (V : Y.DCut) :
    (f ⊗ₕ g).dcomap (⊤ ⊗ᵈ V) = f.dker.cross (g.dcomap V) := by
  rw [← DCut.bot_cross, dcomap_cross, dcomap_bot]

theorem dcomap_tens_eq_inf_cross (U : X.DCut) (V : Y.DCut) :
    (f ⊗ₕ g).dcomap (U ⊗ᵈ V) =
      (f.dcomap U).cross g.dker ⊓ f.dker.cross (g.dcomap V) := by
  rw [DCut.tens_eq_inf, dcomap_inf, dcomap_tens_top, dcomap_top_tens]

theorem dcomap_tens_id_tens_top (U : X.DCut) (Y : C.Obj) :
    (f ⊗ₕ Y.id).dcomap (U ⊗ᵈ ⊤) = f.dcomap U ⊗ᵈ ⊤ := by
  rw [dcomap_tens_top, show Y.id.dker = ⊥ from Hom.id_dcomap _, DCut.cross_bot]

theorem dcomap_id_tens_top_tens (V : Y.DCut) (X : C.Obj) :
    (X.id ⊗ₕ g).dcomap (⊤ ⊗ᵈ V) = ⊤ ⊗ᵈ g.dcomap V := by
  rw [dcomap_top_tens, show X.id.dker = ⊥ from Hom.id_dcomap _, DCut.bot_cross]

theorem dmap_tens_le (U : X'.DCut) (V : Y'.DCut) :
    (f ⊗ₕ g).dmap (U ⊗ᵈ V) ≤ f.dmap U ⊗ᵈ g.dmap V :=
  cross_le_comap f g (ofDual U) (ofDual V)

theorem tens_le_dcomap (U : X.DCut) (V : Y.DCut) :
    f.dcomap U ⊗ᵈ g.dcomap V ≤ (f ⊗ₕ g).dcomap (U ⊗ᵈ V) :=
  map_cross_le f g (ofDual U) (ofDual V)

theorem drange_tens_le :
    (f ⊗ₕ g).drange ≤ f.drange ⊗ᵈ g.drange :=
  cross_le_ker f g

theorem dmap_cross_le (U : X'.DCut) (V : Y'.DCut) :
    (f ⊗ₕ g).dmap (U.cross V) ≤ (f.dmap U).cross (g.dmap V) := by
  rw [dmap_le_iff_le_dcomap, dcomap_cross]
  exact DCut.cross_mono (f.dgc.le_u_l U) (g.dgc.le_u_l V)

variable {f g}

theorem dmap_tens_epi (hf : Surjective f) (hg : Surjective g)
    (U : X'.DCut) (V : Y'.DCut) :
    (f ⊗ₕ g).dmap (U ⊗ᵈ V) = f.dmap U ⊗ᵈ g.dmap V :=
  congrArg toDual (comap_cross_of_surjective hf hg (ofDual U) (ofDual V))

theorem dcomap_tens_epi (hf : Surjective f) (hg : Surjective g)
    (U : X.DCut) (V : Y.DCut) :
    (f ⊗ₕ g).dcomap (U ⊗ᵈ V) = f.dcomap U ⊗ᵈ g.dcomap V :=
  congrArg toDual (map_cross_of_surjective hf hg (ofDual U) (ofDual V))

theorem drange_tens_epi (hf : Surjective f) (hg : Surjective g) :
    (f ⊗ₕ g).drange = f.drange ⊗ᵈ g.drange :=
  congrArg toDual (ker_tens_of_surjective hf hg)

theorem dmap_cross_epi (hf : Surjective f) (hg : Surjective g)
    (U : X'.DCut) (V : Y'.DCut) :
    (f ⊗ₕ g).dmap (U.cross V) =
      (f ⊗ₕ g).drange ⊓ (f.dmap U).cross (g.dmap V) := by
  rw [← dmap_dcomap, dcomap_cross,
    dcomap_dmap_of_injective (injective_dapply.mpr hf),
    dcomap_dmap_of_injective (injective_dapply.mpr hg)]

end Hom

/-! ## Coherence -/

section

variable (U : X.DCut) (V : Y.DCut) (W : Z.DCut)

theorem Iso.dmap_tens (e : X ≅ₒ X') (f : Y ≅ₒ Y') (U : X'.DCut) (V : Y'.DCut) :
    (e.hom ⊗ₕ f.hom).dmap (U ⊗ᵈ V) = e.hom.dmap U ⊗ᵈ f.hom.dmap V :=
  Hom.dmap_tens_epi e.surjective f.surjective ..

omit [C.Tensor] in
private theorem dmap_of_dcomap (e : X ≅ₒ Y) {U : X.DCut} {V : Y.DCut}
    (h : e.hom.dcomap U = V) : e.hom.dmap V = U := by rw [← h, Iso.dmap_dcomap]

theorem dmap_assoc_tens :
    (X.assoc Y Z).hom.dmap (U ⊗ᵈ (V ⊗ᵈ W)) = (U ⊗ᵈ V) ⊗ᵈ W :=
  dmap_of_dcomap _ (congrArg toDual (map_assoc_cross (ofDual U) (ofDual V) (ofDual W)))

theorem dmap_assoc_symm_tens :
    (X.assoc Y Z).symm.hom.dmap ((U ⊗ᵈ V) ⊗ᵈ W) = U ⊗ᵈ (V ⊗ᵈ W) :=
  dmap_of_dcomap _ (congrArg toDual (map_assoc_symm_cross (ofDual U) (ofDual V) (ofDual W)))

theorem dmap_braid_tens :
    (X.braid Y).hom.dmap (V ⊗ᵈ U) = U ⊗ᵈ V :=
  dmap_of_dcomap _ (congrArg toDual (map_braid_cross (ofDual U) (ofDual V)))

theorem dmap_unitLeft_tens :
    X.unitLeft.hom.dmap U = ⊤ ⊗ᵈ U :=
  dmap_of_dcomap _ (congrArg toDual (map_unitLeft_cross (ofDual U)))

theorem dmap_unitLeft_symm_tens :
    X.unitLeft.symm.hom.dmap (⊤ ⊗ᵈ U) = U :=
  dmap_of_dcomap _ (congrArg toDual (map_unitLeft_symm_cross (ofDual U)))

theorem dmap_unitRight_tens :
    X.unitRight.hom.dmap U = U ⊗ᵈ ⊤ :=
  dmap_of_dcomap _ (congrArg toDual (map_unitRight_cross (ofDual U)))

theorem dmap_unitRight_symm_tens :
    X.unitRight.symm.hom.dmap (U ⊗ᵈ ⊤) = U :=
  dmap_of_dcomap _ (congrArg toDual (map_unitRight_symm_cross (ofDual U)))

theorem dmap_assoc_cross :
    (X.assoc Y Z).hom.dmap (DCut.cross U (DCut.cross V W)) =
      DCut.cross (DCut.cross U V) W :=
  dmap_of_dcomap _ (congrArg toDual (map_assoc_tens (ofDual U) (ofDual V) (ofDual W)))

theorem dmap_assoc_symm_cross :
    (X.assoc Y Z).symm.hom.dmap (DCut.cross (DCut.cross U V) W) =
      DCut.cross U (DCut.cross V W) :=
  dmap_of_dcomap _ (congrArg toDual (map_assoc_symm_tens (ofDual U) (ofDual V) (ofDual W)))

theorem dmap_braid_cross :
    (X.braid Y).hom.dmap (DCut.cross V U) = DCut.cross U V :=
  dmap_of_dcomap _ (congrArg toDual (map_braid_tens (ofDual U) (ofDual V)))

theorem dmap_unitLeft_cross :
    X.unitLeft.hom.dmap U = DCut.cross ⊥ U :=
  dmap_of_dcomap _ (congrArg toDual (map_unitLeft_tens (ofDual U)))

theorem dmap_unitLeft_symm_cross :
    X.unitLeft.symm.hom.dmap (DCut.cross ⊥ U) = U :=
  dmap_of_dcomap _ (congrArg toDual (map_unitLeft_symm (ofDual U)))

theorem dmap_unitRight_cross :
    X.unitRight.hom.dmap U = DCut.cross U ⊥ :=
  dmap_of_dcomap _ (congrArg toDual (map_unitRight_tens (ofDual U)))

theorem dmap_unitRight_symm_cross :
    X.unitRight.symm.hom.dmap (DCut.cross U ⊥) = U :=
  dmap_of_dcomap _ (congrArg toDual (map_unitRight_symm (ofDual U)))

end

/-! ## Volume-respecting case -/

section

variable [C.Strict] [C.TensorVol] (X Y : C.Obj)

/-- Rectangle of dual cuts of a tensor product. -/
def drect : BSD.Rect X.DCut Y.DCut (X ⊗ₒ Y).DCut where
  left :=
    { toFun := fun U => U ⊗ᵈ ⊤
      map_sup' := by
        have h : BSD.BoxStretch Y.vol (fun U : X.DCut => U ⊗ᵈ (⊤ : Y.DCut)) :=
          BSD.BoxStretch.of_inf_len (fun _ _ => DCut.inf_tens ..)
            (fun _ => by rw [DCut.len_tens, DCut.len_top, mul_comm])
        exact h.sup
      map_inf' := fun _ _ => DCut.inf_tens ..
      map_top' := DCut.top_tens_top
      map_bot' := DCut.bot_tens _ }
  right :=
    { toFun := fun V => ⊤ ⊗ᵈ V
      map_sup' := by
        have h : BSD.BoxStretch X.vol (fun V : Y.DCut => (⊤ : X.DCut) ⊗ᵈ V) :=
          BSD.BoxStretch.of_inf_len (fun _ _ => DCut.tens_inf ..)
            (fun _ => by rw [DCut.len_tens, DCut.len_top])
        exact h.sup
      map_inf' := DCut.tens_inf ⊤
      map_top' := DCut.top_tens_top
      map_bot' := DCut.tens_bot _ }
  box := DCut.tens
  box_eq_inf := DCut.tens_eq_inf
  len_box := DCut.len_tens
  len_bot_left := DCut.len_bot
  len_bot_right := DCut.len_bot

theorem drect_box (U : X.DCut) (V : Y.DCut) :
    (X.drect Y).box U V = U ⊗ᵈ V := rfl

theorem drect_left (U : X.DCut) : (X.drect Y).left U = U ⊗ᵈ ⊤ := rfl

theorem drect_right (V : Y.DCut) : (X.drect Y).right V = ⊤ ⊗ᵈ V := rfl

end

end Obj

/-! ## Transfer -/

open Obj

namespace AddFun

variable {D : Stage} [D.Tensor] {F : AddFun C D} [F.Monoidal] [F.RExact]

theorem Link.dcut_tens {x y : D.Obj} (l : F.Link X x) (m : F.Link Y y)
    (U : X.DCut) (V : Y.DCut) :
    (l.tens m).dcut (U ⊗ᵈ V) = l.dcut U ⊗ᵈ m.dcut V :=
  congrArg toDual (l.cut_cross m (ofDual U) (ofDual V))

theorem Link.dcut_cross {x y : D.Obj} (l : F.Link X x) (m : F.Link Y y)
    (U : X.DCut) (V : Y.DCut) :
    (l.tens m).dcut (U.cross V) = (l.dcut U).cross (m.dcut V) :=
  congrArg toDual (l.cut_tens m (ofDual U) (ofDual V))

variable (F) (U : X.DCut) (V : Y.DCut)

theorem dcomap_tensIso_tens :
    (F.tensIso X Y).hom.dcomap (F.dcut (U ⊗ᵈ V)) = F.dcut U ⊗ᵈ F.dcut V :=
  congrArg toDual (F.map_tensIso_cross (ofDual U) (ofDual V))

theorem dcomap_tensIso_cross :
    (F.tensIso X Y).hom.dcomap (F.dcut (U.cross V)) = (F.dcut U).cross (F.dcut V) :=
  congrArg toDual (F.map_tensIso_tens (ofDual U) (ofDual V))

theorem dcut_tens :
    F.dcut (U ⊗ᵈ V) = (F.tensIso X Y).hom.dmap (F.dcut U ⊗ᵈ F.dcut V) := by
  rw [← dcomap_tensIso_tens, Iso.dmap_dcomap]

theorem dcut_cross :
    F.dcut (U.cross V) = (F.tensIso X Y).hom.dmap ((F.dcut U).cross (F.dcut V)) := by
  rw [← dcomap_tensIso_cross, Iso.dmap_dcomap]

end AddFun
end OAI.NumberTheory.ShaFiniteness.Stage
