module
public import OAI.NumberTheory.BSD.Cat.Grid.CutBasic

/-!
# Flat tensor and size lemmas for cuts

Three varieties of estimates:

* With `Stage.TensorVol`, length formulas for boxes and crosses. No
  flatness, no strictness required.
* With certain individual flatness or injectivity hypotheses, meet
  formulas etc. Use these for coherent categories, reductions, etc.
* With `Stage.TensorFlat`, full suite of size-free box/cross exactness.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage

variable {C : Stage} [C.Tensor]
variable {X X' Y Y' Z : C.Obj}

namespace Obj

namespace Cut

section Volume

open HeckeWeil.AR

variable [C.TensorVol] (U U' : X.Cut) (V V' : Y.Cut)

theorem codim_cross :
    (X ⊗ₒ Y).vol - len (U.cross V) = (X.vol - len U) * (Y.vol - len V) := by
  have h := Hom.vol_eq (U.crossQuotIso V).bijective
  simpa only [vol_quot, TensorVol.vol_tens] using h

theorem len_cross :
    len (U.cross V) = len U * Y.vol + X.vol * len V - len U * len V := by
  rw [← sub_sub_cancel (X ⊗ₒ Y).vol (len _), codim_cross, TensorVol.vol_tens]
  ring

theorem len_tens_top : len (U ⊗ₛ (⊤ : Y.Cut)) = len U * Y.vol := by
  rw [← cross_bot, len_cross]
  simp

theorem len_top_tens : len ((⊤ : X.Cut) ⊗ₛ V) = X.vol * len V := by
  rw [← bot_cross, len_cross]
  simp

@[simp] theorem len_tens : len (U ⊗ₛ V) = len U * len V := by
  have h : len ((U.incl ⊗ₕ Y.id).map ⊤) = len (⊤ : (U.sub ⊗ₒ Y).Cut) := by
    simp [len_tens_top]
  rw [tens_eq_map_left, Hom.len_map_eq_of_le h le_top, len_top_tens, vol_sub]

@[simp] theorem gap_tens_cross :
    gap (U ⊗ₛ V) (U'.cross V') = gap U U' * gap V V' := by
  rw [← ker_proj_tens_proj, ← Hom.len_map, Hom.map_tens, len_tens, len_proj_map, len_proj_map]

theorem gap_tens_left :
    gap (U ⊗ₛ V) (U' ⊗ₛ V) = gap U U' * len V := by
  rw [gap_eq_sup, ← sup_tens, len_tens, len_tens, ← sub_mul, ← gap_eq_sup]

theorem gap_tens_right :
    gap (U ⊗ₛ V) (U ⊗ₛ V') = len U * gap V V' := by
  rw [gap_eq_sup, ← tens_sup, len_tens, len_tens, ← mul_sub, ← gap_eq_sup]

theorem gap_cross_left :
    gap (U.cross V) (U'.cross V) = gap U U' * (Y.vol - len V) := by
  rw [gap_eq_sup, ← sup_cross, len_cross, len_cross, gap_eq_sup]
  ring

theorem gap_cross_right :
    gap (U.cross V) (U.cross V') = (X.vol - len U) * gap V V' := by
  rw [gap_eq_sup, ← cross_sup, len_cross, len_cross, gap_eq_sup]
  ring

end Volume

end Cut

open Function

namespace Cut

variable (U U' : X.Cut) (V V' : Y.Cut)

theorem cross_eq_comap_left :
    U.cross V = (U.proj ⊗ₕ Y.id).comap (⊤ ⊗ₛ V) := by
  rw [← ker_proj_tens_proj, ← ker_id_tens_proj, ← Hom.ker_comp]
  simp

theorem cross_eq_comap_right :
    U.cross V = (X.id ⊗ₕ V.proj).comap (U ⊗ₛ ⊤) := by
  rw [← ker_proj_tens_proj, ← ker_proj_tens_id, ← Hom.ker_comp]
  simp

theorem inf_tens_top_of_flat (hY : Y.Flat) :
    (U ⊓ U') ⊗ₛ (⊤ : Y.Cut) = U ⊗ₛ ⊤ ⊓ U' ⊗ₛ ⊤ := by
  let := hY.rightExact
  simpa only [tensRight_cut] using Y.tensRight.cut_inf U U'

theorem top_tens_inf_of_flat (hX : X.Flat) :
    (⊤ : X.Cut) ⊗ₛ (V ⊓ V') = ⊤ ⊗ₛ V ⊓ ⊤ ⊗ₛ V' := by
  let := hX.leftExact
  simpa only [tensLeft_cut] using X.tensLeft.cut_inf V V'

theorem inf_cross_of_flat (hV : V.quot.Flat) :
    (U ⊓ U').cross V = U.cross V ⊓ U'.cross V := by
  simp only [cross_eq_comap_right, inf_tens_top_of_flat U U' hV, Hom.comap_inf]

theorem cross_inf_of_flat (hU : U.quot.Flat) :
    U.cross (V ⊓ V') = U.cross V ⊓ U.cross V' := by
  simp only [cross_eq_comap_left, top_tens_inf_of_flat V V' hU, Hom.comap_inf]

end Cut

namespace Hom

theorem comap_top_tens_of_flat (g : Y ⟶ₒ Y') (V : Y'.Cut) (hX : X.Flat) :
    (X.id ⊗ₕ g).comap (⊤ ⊗ₛ V) = ⊤ ⊗ₛ g.comap V := by
  let := hX.leftExact
  simpa only [tensLeft_cut, tensLeft_map] using (X.tensLeft.cut_comap g V).symm

theorem comap_tens_top_of_flat (f : X ⟶ₒ X') (U : X'.Cut) (hY : Y.Flat) :
    (f ⊗ₕ Y.id).comap (U ⊗ₛ ⊤) = f.comap U ⊗ₛ ⊤ := by
  let := hY.rightExact
  simpa only [tensRight_cut, tensRight_map] using (Y.tensRight.cut_comap f U).symm

theorem ker_id_tens_of_flat (g : Y ⟶ₒ Y') (hX : X.Flat) :
    (X.id ⊗ₕ g).ker = ⊤ ⊗ₛ g.ker := by
  simpa using comap_top_tens_of_flat g ⊥ hX

theorem ker_tens_id_of_flat (f : X ⟶ₒ X') (hY : Y.Flat) :
    (f ⊗ₕ Y.id).ker = f.ker ⊗ₛ ⊤ := by
  simpa using comap_tens_top_of_flat f ⊥ hY

theorem comap_cross_id_tens_of_flat (g : Y ⟶ₒ Y') (U : X.Cut) (V : Y'.Cut)
    (hU : U.quot.Flat) :
    (X.id ⊗ₕ g).comap (U.cross V) = U.cross (g.comap V) := by
  rw [Cut.cross_eq_comap_left, Cut.cross_eq_comap_left, ← comap_top_tens_of_flat g V hU,
    ← comp_comap, ← comp_comap]
  simp

theorem comap_cross_tens_id_of_flat (f : X ⟶ₒ X') (U : X'.Cut) (V : Y.Cut)
    (hV : V.quot.Flat) :
    (f ⊗ₕ Y.id).comap (U.cross V) = (f.comap U).cross V := by
  rw [Cut.cross_eq_comap_right, Cut.cross_eq_comap_right, ← comap_tens_top_of_flat f U hV,
    ← comp_comap, ← comp_comap]
  simp

theorem comap_cross_of_flat (f : X ⟶ₒ X') (g : Y ⟶ₒ Y')
    (U : X'.Cut) (V : Y'.Cut)
    (hU : U.quot.Flat) (hV : (g.comap V).quot.Flat) :
    (f ⊗ₕ g).comap (U.cross V) = (f.comap U).cross (g.comap V) := by
  rw [tens_fg, comp_comap, comap_cross_id_tens_of_flat _ _ _ hU,
    comap_cross_tens_id_of_flat _ _ _ hV]

theorem ker_tens_of_flat (f : X ⟶ₒ X') (g : Y ⟶ₒ Y')
    (hX : X'.Flat) (hg : g.range.sub.Flat) :
    (f ⊗ₕ g).ker = f.ker.cross g.ker := by
  rw [tens_fg, ker_comp, ker_id_tens_of_flat _ hX, ← Cut.bot_cross,
    comap_cross_tens_id_of_flat _ _ _ (hg.of_iso g.isoRange.symm), comap_bot]

end Hom

namespace Cut

variable (U U' : X.Cut) (V V' : Y.Cut)

theorem tens_eq_inf_of_flat_left (hU : U.quot.Flat) :
    U ⊗ₛ V = U ⊗ₛ ⊤ ⊓ ⊤ ⊗ₛ V := by
  have h := (X.id ⊗ₕ V.incl).map_comap (U.cross ⊥)
  rw [Hom.comap_cross_id_tens_of_flat _ _ _ hU] at h
  rw [inf_comm]
  simpa using h

theorem tens_eq_inf_of_flat_right (hV : V.quot.Flat) :
    U ⊗ₛ V = U ⊗ₛ ⊤ ⊓ ⊤ ⊗ₛ V := by
  have h := (U.incl ⊗ₕ Y.id).map_comap ((⊥ : X.Cut).cross V)
  rw [Hom.comap_cross_tens_id_of_flat _ _ _ hV] at h
  simpa using h

theorem inf_tens_of_flat (hX : X.Flat) (hV : V.sub.Flat) :
    (U ⊓ U') ⊗ₛ V = U ⊗ₛ V ⊓ U' ⊗ₛ V := by
  rw [tens_eq_map_right, inf_tens_top_of_flat _ _ hV,
    U.tens_eq_map_right V, U'.tens_eq_map_right V, ← Hom.map_inf_comap,
    Hom.comap_map_of_injective (Hom.id_tens_injective V.incl_injective hX)]

theorem tens_inf_of_flat (hU : U.sub.Flat) (hY : Y.Flat) :
    U ⊗ₛ (V ⊓ V') = U ⊗ₛ V ⊓ U ⊗ₛ V' := by
  rw [tens_eq_map_left, top_tens_inf_of_flat _ _ hU,
    U.tens_eq_map_left V, U.tens_eq_map_left V', ← Hom.map_inf_comap,
    Hom.comap_map_of_injective (Hom.tens_id_injective U.incl_injective hY)]

theorem tens_inf_cross_of_flat (hU : U'.quot.Flat)
    (hV : (V.incl.comap V').quot.Flat) :
    U ⊗ₛ V ⊓ U'.cross V' = (U ⊓ U') ⊗ₛ V ⊔ U ⊗ₛ (V ⊓ V') := by
  rw [tens, ← Hom.map_comap, Hom.comap_cross_of_flat _ _ _ _ hU hV]
  simp [cross, Hom.map_sup, Hom.map_comap]

end Cut

/-- Quotient of a flat object. -/
def FlatCover (Y : C.Obj) : Prop := ∃ (E : C.Obj) (q : E ⟶ₒ Y), E.Flat ∧ Surjective q

theorem Flat.flatCover (hY : Y.Flat) : Y.FlatCover :=
  ⟨Y, Y.id, hY, surjective_id⟩

namespace Hom

/-- If the cokernel of `f` is flat and `Y` is a quotient of
a flat object `E`, the kernel still commutes with tensoring by `Y`
(in the sense of its tensor *image*). Use independent
cylinders in `X' ⊗ E` (or equivalently snake-lemma reasoning). -/
theorem ker_tens_id_of_flatCover (f : X ⟶ₒ X')
    (hf : f.range.quot.Flat) (hY : Y.FlatCover) :
    (f ⊗ₕ Y.id).ker = f.ker ⊗ₛ ⊤ := by
  obtain ⟨E,q,hE,hq⟩ := hY
  have k : (f ⊗ₕ E.id).comap (⊤ ⊗ₛ q.ker) = f.ker.cross q.ker := by
    let z := (f ⊗ₕ E.id).comap (⊤ ⊗ₛ q.ker)
    have he : (f ⊗ₕ E.id).map z = (f ⊗ₕ E.id).map (⊤ ⊗ₛ q.ker) := by
      rw [map_comap, range_tens, range_id, ← Cut.tens_eq_inf_of_flat_left _ _ hf]
      simp
    have hk : (f ⊗ₕ E.id).ker ≤ z := comap_mono _ bot_le
    apply_fun (f ⊗ₕ E.id).comap at he
    rw [comap_map, comap_map, sup_eq_right.mpr hk, ker_tens_id_of_flat _ hE] at he
    exact he
  have e : (X.id ⊗ₕ q).comap (f ⊗ₕ Y.id).ker = (X.id ⊗ₕ q).comap (f.ker.cross ⊥) := by
    rw [← ker_comp, tens_comp_tens, comp_id, id_comp, tens_fg, ker_comp,
      ker_id_tens_of_surjective hq, k,
      comap_cross_of_surjective (show Surjective X.id from surjective_id) hq,
      id_comap, comap_bot]
  apply_fun (X.id ⊗ₕ q).map at e
  simpa [map_comap_of_surjective (id_tens_surjective hq X)] using e

theorem tens_id_injective_of_flatCover {f : X ⟶ₒ X'} (hi : Injective f)
    (hf : f.range.quot.Flat) (hY : Y.FlatCover) :
    Injective (f ⊗ₕ Y.id) := by
  rw [← ker_eq_bot, ker_tens_id_of_flatCover _ hf hY, ker_eq_bot.mpr hi, Cut.bot_tens]

theorem Short.tens_id_of_flat {i : X ⟶ₒ X'} {p : X' ⟶ₒ Z}
    (h : i.Short p) (hZ : Z.Flat) (hY : Y.FlatCover) :
    (i ⊗ₕ Y.id).Short (p ⊗ₕ Y.id) :=
  ⟨tens_id_injective_of_flatCover h.injective
    (hZ.of_iso (p.quotIso h.surjective h.exact.range.symm).symm) hY, h.rexact.tens_id Y⟩

theorem Short.id_tens_of_flat {i : X ⟶ₒ X'} {p : X' ⟶ₒ Z}
    (h : i.Short p) (hZ : Z.Flat) (hY : Y.FlatCover) :
    (Y.id ⊗ₕ i).Short (Y.id ⊗ₕ p) :=
  (braid_sq _ _).flip.short (braid_sq _ _).flip (h.tens_id_of_flat hZ hY)

theorem id_tens_injective_of_flatCover {f : X ⟶ₒ X'} (hi : Injective f)
    (hf : f.range.quot.Flat) (hY : Y.FlatCover) :
    Injective (Y.id ⊗ₕ f) :=
  (braid_sq f Y.id).flip.inj (tens_id_injective_of_flatCover hi hf hY)

end Hom

namespace Cut

/-- Box iso when the inclusions tensor injectively. -/
def tensSubIsoOf (U : X.Cut) (V : Y.Cut)
    (h : Injective (U.incl ⊗ₕ V.incl)) : U.sub ⊗ₒ V.sub ≅ₒ (U ⊗ₛ V).sub :=
  (U.incl ⊗ₕ V.incl).subIso h rfl

@[simp] theorem tensSubIsoOf_hom (U : X.Cut) (V : Y.Cut) (h) :
    (U.tensSubIsoOf V h).hom = U.tensSub V := rfl

@[simp] theorem tensSubIsoOf_apply (U : X.Cut) (V : Y.Cut) (h) (x) :
    U.tensSubIsoOf V h x = U.tensSub V x := rfl

end Cut

/-! ## Flat case -/

variable [C.TensorFlat]

@[simp] theorem Hom.ker_tens (f : X ⟶ₒ X') (g : Y ⟶ₒ Y') :
    (f ⊗ₕ g).ker = f.ker.cross g.ker :=
  ker_tens_of_flat f g X'.flat (flat _)

theorem Hom.comap_cross (f : X ⟶ₒ X') (g : Y ⟶ₒ Y') (U : X'.Cut) (V : Y'.Cut) :
    (f ⊗ₕ g).comap (U.cross V) = (f.comap U).cross (g.comap V) :=
  comap_cross_of_flat f g U V (flat _) (flat _)

namespace Cut

variable (U U' : X.Cut) (V V' : Y.Cut)

theorem tens_eq_inf :
    U ⊗ₛ V = U ⊗ₛ ⊤ ⊓ ⊤ ⊗ₛ V :=
  tens_eq_inf_of_flat_left U V U.quot.flat

theorem tens_inf_inf :
    (U ⊓ U') ⊗ₛ (V ⊓ V') = U ⊗ₛ V ⊓ U' ⊗ₛ V' := by
  rw [tens_eq_inf, inf_tens_top_of_flat _ _ Y.flat, top_tens_inf_of_flat _ _ X.flat,
    inf_inf_inf_comm, ← tens_eq_inf, ← tens_eq_inf]

theorem inf_tens : (U ⊓ U') ⊗ₛ V = U ⊗ₛ V ⊓ U' ⊗ₛ V := by rw [← tens_inf_inf, inf_idem]
theorem tens_inf : U ⊗ₛ (V ⊓ V') = U ⊗ₛ V ⊓ U ⊗ₛ V' := by rw [← tens_inf_inf, inf_idem]

theorem inf_cross :
    (U ⊓ U').cross V = U.cross V ⊓ U'.cross V :=
  inf_cross_of_flat U U' V V.quot.flat

theorem cross_inf :
    U.cross (V ⊓ V') = U.cross V ⊓ U.cross V' :=
  cross_inf_of_flat U V V' U.quot.flat

theorem tens_inf_cross :
    U ⊗ₛ V ⊓ U'.cross V' = (U ⊓ U') ⊗ₛ V ⊔ U ⊗ₛ (V ⊓ V') :=
  tens_inf_cross_of_flat U U' V V' (flat _) (flat _)

end Cut

namespace Hom

theorem comap_tens (f : X ⟶ₒ X') (g : Y ⟶ₒ Y') (U : X'.Cut) (V : Y'.Cut) :
    (f ⊗ₕ g).comap (U ⊗ₛ V) =
      f.ker.cross g.ker ⊔ f.comap U ⊗ₛ g.comap V := by
  rw [← ker_tens, ← comap_map, map_tens, map_comap, map_comap, Cut.tens_inf_inf,
    ← range_tens, ← map_comap, comap_map]
  exact (sup_eq_right.mpr (comap_mono _ bot_le)).symm

theorem map_cross (f : X ⟶ₒ X') (g : Y ⟶ₒ Y') (U : X.Cut) (V : Y.Cut) :
    (f ⊗ₕ g).map (U.cross V) =
      f.range ⊗ₛ g.range ⊓ (f.map U).cross (g.map V) := by
  rw [Cut.tens_inf_cross, inf_eq_right.mpr (f.map_le_range U),
    inf_eq_right.mpr (g.map_le_range V)]
  simp [Cut.cross, map_sup]

theorem comap_tens_of_injective {f : X ⟶ₒ X'} {g : Y ⟶ₒ Y'}
    (hf : Injective f) (hg : Injective g) (U : X'.Cut) (V : Y'.Cut) :
    (f ⊗ₕ g).comap (U ⊗ₛ V) = f.comap U ⊗ₛ g.comap V := by
  simp [comap_tens, ker_eq_bot.mpr hf, ker_eq_bot.mpr hg]

end Hom

namespace Cut

variable (U U' : X.Cut) (V V' : Y.Cut)

theorem cross_sup_tens :
    U.cross V ⊔ U' ⊗ₛ V' = (U ⊔ U').cross V ⊓ U.cross (V ⊔ V') := by
  rw [← ker_proj_tens_proj, ← Hom.comap_map, Hom.map_tens, tens_eq_inf,
    ← cross_bot, ← bot_cross, Hom.comap_inf, Hom.comap_cross, Hom.comap_cross,
    Hom.comap_map, Hom.comap_map]
  simp

theorem incl_tens_injective : Injective (U.incl ⊗ₕ V.incl) :=
  Hom.tens_injective U.incl_injective V.incl_injective

def tensSubIso : U.sub ⊗ₒ V.sub ≅ₒ (U ⊗ₛ V).sub :=
  U.tensSubIsoOf V (U.incl_tens_injective V)

@[simp] theorem tensSubIso_hom :
    (U.tensSubIso V).hom = U.tensSub V := rfl

@[simp] theorem tensSubIso_apply (x) :
    U.tensSubIso V x = U.tensSub V x := rfl

theorem tensSub_injective : Injective (U.tensSub V) :=
  (U.tensSubIso V).injective

end Cut

end Obj

namespace AddFun.Link.relCut

variable {D : Stage} [D.Tensor] {F : AddFun C D} [F.Monoidal]
variable {x y : D.Obj} {l : F.Link X x} {m : F.Link Y y}
variable {U : X.Cut} {V : Y.Cut} {u : x.Cut} {v : y.Cut}

theorem tens_of_flat [C.TensorFlat] (hu : l.relCut U u) (hv : m.relCut V v) :
    (l.tens m).relCut (U ⊗ₛ V) (u ⊗ₛ v) :=
  hu.tens_of_injective hv (U.incl_tens_injective V)

variable [F.LExact]

@[xfer] theorem tensSubIsoOf (hu : l.relCut U u) (hv : m.relCut V v)
    (hi : Function.Injective (U.incl ⊗ₕ V.incl)) :
    ((l.sub hu).tens (m.sub hv)).relIso ((l.tens m).sub (hu.tens_of_injective hv hi))
      (U.tensSubIsoOf V hi)
      (u.tensSubIsoOf v (((l.rel_incl hu).tens (m.rel_incl hv)).injective hi)) :=
  ((l.rel_incl hu).tens (m.rel_incl hv)).subIso (hu.tens_of_injective hv hi) hi rfl

@[xfer] theorem tensSubIso [C.TensorFlat] [D.TensorFlat]
    (hu : l.relCut U u) (hv : m.relCut V v) :
    ((l.sub hu).tens (m.sub hv)).relIso ((l.tens m).sub (hu.tens_of_flat hv))
      (U.tensSubIso V) (u.tensSubIso v) :=
  hu.tensSubIsoOf hv (U.incl_tens_injective V)

end AddFun.Link.relCut

end OAI.NumberTheory.ShaFiniteness.Stage
