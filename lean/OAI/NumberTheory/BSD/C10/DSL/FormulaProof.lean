module
public import OAI.NumberTheory.BSD.C10.DSL.FormulaLaws
import OAI.NumberTheory.BSD.C10.DSL.SpectatorTwo
import OAI.NumberTheory.BSD.Cat.Grid.CutFlat
import OAI.NumberTheory.BSD.Cat.IsoCut

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Transport Function Obj
open scoped External

namespace OAI.NumberTheory.BSD.C10

namespace Naturality

section

open Hom
variable {C : Stage} {A B X Y : C.Obj}

theorem cutMap_inj {f : X ⟶ₒ Y} (h : Injective f) : Injective f.map :=
  (show LeftInverse f.comap f.map from comap_map_of_injective h).injective

variable [C.Tensor] [C.TensorFlat]
variable {Z W E F : C.Obj}

variable (i : X ≅ₒ Y ⊗ₒ A)

theorem passBij (E : C.Obj) : Bijective (i.hom.passR E) :=
  passR_bijective i.bijective _

theorem pullR_bot_iso (E : C.Obj) :
    i.hom.pullR (E := E) ⊥ = ⊥ := by
  rw [pullR_bot, ker_eq_bot]
  exact (passBij _ _).1

theorem map_pull (U : (Y ⊗ₒ E).Cut) :
    (i.hom.passR _).map (i.hom.pullR U) = U.incR A :=
  map_comap_of_surjective (passBij _ _).2 _

theorem pullR_sup_iso (U V : (Y ⊗ₒ E).Cut) :
    i.hom.pullR (U ⊔ V) = i.hom.pullR U ⊔ i.hom.pullR V := by
  apply cutMap_inj (passBij i E).1
  rw [map_sup, map_pull, map_pull, map_pull, Cut.incR_sup]

theorem map_pullR_iso (j : E ⟶ₒ F) (U : (Y ⊗ₒ E).Cut) :
    (X.id ⊗ₕ j).map (i.hom.pullR U) = i.hom.pullR ((Y.id ⊗ₕ j).map U) := by
  apply cutMap_inj (passBij i F).1
  rw [(i.hom.passR_sq j).w_map, map_pull, map_pull, map_incR]

variable {i}

theorem exit_map_pullR_iso {k : W ≅ₒ Z ⊗ₒ A}
    {g : Y ⟶ₒ Z ⊗ₒ B} {h : X ⟶ₒ W ⊗ₒ B}
    (s : i.hom.ExitSq k.hom g h) (U : (Y ⊗ₒ E).Cut) :
    (h.passR E).map (i.hom.pullR U) = k.hom.pullR ((g.passR E).map U) := by
  apply cutMap_inj (passBij k (E ⊗ₒ B)).1
  rw [(s.passR_square E).w_map, map_pull, map_pull, comp_map, g.passR_map_incR]
  rw [← flipR_symm, ← Iso.hom_comap_eq, comap_map_of_injective (Iso.injective _)]

end

variable {e : Engine}
variable {E F : e.P.External}
variable {c c' c'' d d' z : Cfg}
variable {p q : Pack palette}

section

theorem map_mono (j : E ⟶ₓ F) : Monotone j.map :=
  fun _ _ h i => (j.fin i).map_mono (h i)

theorem comap_mono (j : E ⟶ₓ F) : Monotone j.comap :=
  fun _ _ h i => (j.fin i).comap_mono (h i)

theorem incR_mono (G : e.P.External) :
    Monotone (fun U : (E ⊗ₓ F).Cut => U.incR G) :=
  fun _ _ h i => Cut.incR_mono _ (h i)

variable (e) [e.Coherent]

theorem split_sq {f : Face c d p} {f' : Face c' d' p}
    {b : Block c c' z} {b' : Block d d' z}
    (s : f.BlockSquare f' b b') (x : Exit p) (i : Ind) :
    ((e.split b').fin i).hom.ExitSq ((e.split b).fin i).hom
      ((e.exit f x).fin i) ((e.exit f' x).fin i) :=
  congrArg (fun t => External.Hom.fin t i) (e.exit_blockSquare s x)

end

open Formula
variable [e.Coherent]

theorem valid_face {t : Values e c E} (h : Valid t) (g : c.Hom c')
    (k : Face c' c'' q) (y : Exit q) :
    t _ (g.trans k.toHom) ≤ e.pullCut k y (t _ g) := by
  induction h generalizing c' c'' with
  | top => exact (e.pullCut_top ..).symm.le
  | bot => exact bot_le
  | inf _ _ ih ig =>
    exact (inf_le_inf (ih g k) (ig g k)).trans_eq (e.pullCut_inf ..).symm
  | sup _ _ ih ig =>
    exact sup_le ((ih g k).trans (e.pullCut_mono _ _ le_sup_left))
      ((ig g k).trans (e.pullCut_mono _ _ le_sup_right))
  | map j _ ih =>
    exact (map_mono _ (ih g k)).trans (e.map_pullCut_le _ _ _ _)
  | comap j _ ih =>
    exact (comap_mono _ (ih g k)).trans_eq (e.pullCut_comap ..).symm
  | cyl F _ ih =>
    exact (incR_mono F (ih g k)).trans_eq (e.pullCut_incR ..).symm
  | exitMap f x spec _ ih =>
    obtain ⟨_,f',g',s⟩ := f.exists_push g
    obtain ⟨_,f'',k',u⟩ := f'.exists_square_right k
    rw [spec s, spec (s.trans u.toSq)]
    exact (map_mono _ (ih g' k')).trans (e.exitR_map_pullCut_le u.flip y x _)
  | exitComap f x spec _ ih =>
    obtain ⟨_,f',g',s⟩ := f.exists_pull g
    obtain ⟨_,f'',k',u⟩ := f'.exists_square_left k
    rw [spec s, spec (s.trans u.toSq)]
    exact (comap_mono _ (ih g' k')).trans_eq (e.exitR_comap_pullCut u.flip y x _)

-- For block case use finite pullR along split. Work fiberwise, then
-- extensionality of External cuts.
theorem valid_block {t : Values e c E} (h : Valid t) (g : c.Hom c')
    (b : Block c' c'' z) (i : Ind) :
    (t _ (g.trans b.toHom)).fin i =
      ((e.split b).fin i).hom.pullR ((t _ g).fin i) := by
  induction h generalizing c' c'' with
  | top => exact (Hom.pullR_top ..).symm
  | bot => exact (pullR_bot_iso ..).symm
  | inf _ _ ih ig =>
    exact (congrArg₂ (· ⊓ ·) (ih g b) (ig g b)).trans (Hom.pullR_inf ..).symm
  | sup _ _ ih ig =>
    exact (congrArg₂ (· ⊔ ·) (ih g b) (ig g b)).trans (pullR_sup_iso ..).symm
  | map j _ ih =>
    exact (congrArg (Hom.map _) (ih g b)).trans (map_pullR_iso ..)
  | comap j _ ih =>
    exact (congrArg (Hom.comap _) (ih g b)).trans (Hom.comap_pullR ..)
  | cyl F _ ih =>
    exact (congrArg (Cut.incR _) (ih g b)).trans (Hom.pullR_incR ..).symm
  | exitMap f x spec _ ih =>
    obtain ⟨_,f',g',s⟩ := f.exists_push g
    obtain ⟨_,f'',b',u⟩ := f'.exists_blockSquare_right b
    rw [spec s, spec (s.trans u.toSq)]
    exact (congrArg (Hom.map _) (ih g' b')).trans (exit_map_pullR_iso (split_sq e u x i) ..)
  | exitComap f x spec _ ih =>
    obtain ⟨_,f',g',s⟩ := f.exists_pull g
    obtain ⟨_,f'',b',u⟩ := f'.exists_blockSquare_left b
    rw [spec s, spec (s.trans u.toSq)]
    exact (congrArg (Hom.comap _) (ih g' b')).trans ((split_sq e u x i).comap_pullR _)

-- Recover iso naturality from block naturality, comparing empty splits.
@[implicit_reducible] def isoBlock (j : c.Iso d) :
    Block c d (.blank palette .empty) where
  toHom := j.toHom
  rest := (c.ofBlank .empty (Embedding.ofIsEmpty (α := Empty))).trans j.toHom
  ancPartition := Partition.of_surjective (β := Empty) j.anc_surj
  auxPartition := Partition.of_surjective (β := Empty) j.aux_surj
  ordPartition := Partition.of_surjective (β := Empty) j.ord_surj

theorem valid_iso {t : Values e c E} (h : Valid t) (g : c.Hom c')
    (j : c'.Iso c'') (i : Ind) :
    (t _ (g.trans j.toHom)).fin i =
      ((e.renameR j E).fin i).hom.map ((t _ g).fin i) := by
  let a := isoBlock (.refl c')
  let b := isoBlock j
  have he := e.split_rename a b (.refl _) j (.refl _) rfl rfl
  rw [e.rename_refl, e.rename_refl] at he
  have s : Sq ((e.split a).fin i).hom ((e.split b).fin i).hom
      ((e.rename j).fin i).hom (Obj.id _ ⊗ₕ Obj.id _) :=
    ⟨congrArg (fun k => (External.Iso.fin k i).hom) he⟩
  have ha : (t _ g).fin i = _ := valid_block h g a i
  have hb : (t _ (g.trans j.toHom)).fin i = _ := valid_block h g b i
  rw [ha, hb]
  have sq := s.comap_pullR (E.fin i).id ((t _ g).fin i)
  simp at sq
  rw [← sq]
  exact (Hom.map_comap_of_surjective ((e.renameR j E).fin i).surjective _).symm

theorem valid_split {t : Values e c E} (h : Valid t) (g : c.Hom c')
    (b : Block c' c'' z) :
    (e.splitR b E).hom.map (t _ (g.trans b.toHom)) = t _ g ⊗ₛₓ ⊤ := by
  ext i : 1
  rw [e.splitR_hom]
  dsimp only [extproj]
  rw [valid_block h g b i, Hom.comp_map, map_pull, Cut.incR]
  rw [← Iso.hom_comap_eq, Hom.comap_map_of_injective (Iso.injective _)]

theorem renameSq {f : Face c d p} {f' : Face c' d' p}
    (j : c.Iso c') (k : d.Iso d') (s : f.Sq f' j.toHom k.toHom)
    (x : Exit p) (E : e.P.External) (i : Ind) :
    Sq ((e.exitR f x E).fin i) ((e.exitR f' x E).fin i)
      ((e.renameR k E).fin i).hom
      ((e.renameR j (E ⊗ₓ e.out x)).fin i).hom := by
  have sq : Sq ((e.exit f x).fin i) ((e.exit f' x).fin i)
      ((e.rename k).fin i).hom (((e.rename j).fin i).hom ⊗ₕ Obj.id _) :=
    ⟨congrArg (fun t => External.Hom.fin t i) (e.exit_rename j k s x)⟩
  have w := sq.passR (E.fin i).id
  simp at w
  exact w

theorem renameRefl (c : Cfg) (E : e.P.External) (i : Ind) :
    ((e.renameR (.refl c) E).fin i).hom = Obj.id _ := by
  simp [Engine.renameR, e.rename_refl, extproj]

variable (f : Face c d p) (x : Exit p)

-- Existence of exit-image and preimage formulas: use canonical
-- contexts. Any other choice is related by renaming.
theorem map_spec (t : Formula e d E) :
    IsExitMap f x t.values (t.exitMap f x).values := by
  refine @Classical.epsilon_spec _ (fun s : Formula e _ _ => IsExitMap f x t.values s.values) ?_
  let s : Values e c (E ⊗ₓ e.out x) := fun _ g =>
    (e.exitR (f.push g) x E).map (t.values _ (f.pushHom g))
  have hs : IsExitMap f x t.values s := by
    intro c' d' f' g h sq
    obtain ⟨j,u,rfl⟩ := (f.push_sq g).iso_right sq
    refine External.Cut.ext fun i => ?_
    dsimp only [s, External.Hom.map_fin]
    rw [valid_iso t.valid, (renameSq (.refl _) j u x E i).w_map, renameRefl, Hom.id_map]
  exact ⟨⟨s, .exitMap f x hs t.valid⟩, hs⟩

theorem comap_spec (t : Formula e c (E ⊗ₓ e.out x)) :
    IsExitComap f x t.values (t.exitComap f x).values := by
  refine @Classical.epsilon_spec _
    (fun s : Formula e _ _ => IsExitComap f x t.values s.values) ?_
  let s : Values e d E := fun _ h =>
    (e.exitR (f.pullBack h) x E).comap (t.values _ (f.pullHom h))
  have hs : IsExitComap f x t.values s := by
    intro c' d' f' g h sq
    obtain ⟨j,u,rfl⟩ := (f.pull_sq h).iso_left sq
    refine External.Cut.ext fun i => ?_
    dsimp only [s, External.Hom.comap_fin]
    rw [valid_iso t.valid, ← (renameSq j (.refl _) u x E i).flip.w_map_comap,
      renameRefl, Hom.id_map]
  exact ⟨⟨s, .exitComap f x hs t.valid⟩, hs⟩

end Naturality

open Naturality in
public theorem formulaLaws : FormulaLaws where
  eval_exitMap sq x t := map_spec _ x t sq
  eval_exitComap sq x t := comap_spec _ x t sq
  eval_iso t g i := External.Cut.ext (valid_iso t.valid g i)
  eval_block t g b := valid_split t.valid g b
  eval_le_pullCut t g f x := valid_face t.valid g f x

end OAI.NumberTheory.BSD.C10
