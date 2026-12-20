module

public import OAI.NumberTheory.BSD.C09.Chart.Column
public import OAI.NumberTheory.BSD.C09.Chart.PiSheet
public import OAI.NumberTheory.BSD.C09.Chart.PiTensPi
public import OAI.NumberTheory.BSD.C09.Chart.WarpDefs

/-! Tensor products for column charts.

`ColumnChart.Warps D E F e` asks just for tensor grids on all sheets,
and yields a warp via column tensor. This in turn will imply preservation
of integral maps, grids on windows etc.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj

variable {G : Stage} [G.Tensor] {X Y Z : G.Obj}

namespace Sheet

@[implicit_reducible] def tens (s : Sheet X) (t : Sheet Y) (e : X ⊗ₒ Y ≅ₒ Z) : Sheet Z where
  idx := s.idx × t.idx
  obj := s.obj ⊗ₒ t.obj
  repr := (s.repr.tens t.repr).trans <|
    (piTensPi _ _).trans (Iso.pi fun _ => e)

@[simp] lemma coord_tens (s : Sheet X) (t : Sheet Y) (e : X ⊗ₒ Y ≅ₒ Z)
    (i : s.idx × t.idx) :
    (s.tens t e).coord i = e.hom ∘ₒ s.coord i.1 ⊗ₕ t.coord i.2 := by
  apply Hom.ext
  intro a
  change e (piTensPi _ _ ((s.repr.tens t.repr) a) i) = _
  rw [piTensPi_apply, Iso.tens_apply, Hom.tens_tens_apply]
  rfl

end Sheet

variable (e : X ⊗ₒ Y ≅ₒ Z)

@[implicit_reducible] def Palette.sheetWarp : (sheets X).Warp (sheets Y) (sheets Z) where
  obj s t := s.tens t e
  iso _ _ := Iso.refl _

namespace Palette.sheetWarp

variable (s s' : Sheet X) (t t' : Sheet Y)

@[simp] lemma rect [G.TensorFlat] [G.TensorVol] :
    (sheetWarp e).rect s t = s.obj.rect t.obj :=
  Warp.strict_rect_aux ..

@[simp] lemma map (f g) : (sheetWarp e).map s t s' t' f g = f ⊗ₕ g :=
  Hom.ext fun a => Warp.iso_map_apply (sheetWarp e) s s' t t' f g a

@[simp] lemma mapIso (f g) : (sheetWarp e).mapIso s t s' t' f g = f.tens g :=
  Iso.ext fun a => DFunLike.congr_fun (map e s s' t t' f.hom g.hom) a

omit [G.Tensor] in
private lemma pack (a b : Sheet Z) (x y) :
    (sheets Z).pack a b x y = (x, y) :=
  (sheets Z).pairIso_pack ..

@[simp] lemma distL :
    (sheetWarp e).distL s s' t = prodTens s.obj s'.obj t.obj := by
  apply Iso.ext
  intro a
  rw [Warp.distL_apply, pack, map, map]
  rfl

@[simp] lemma distR :
    (sheetWarp e).distR s t t' = tensProd s.obj t.obj t'.obj := by
  apply Iso.ext
  intro a
  rw [Warp.distR_apply, pack, map, map]
  rfl

end Palette.sheetWarp

namespace Sheet

variable (s s' : Sheet X) (t t' : Sheet Y)

omit [G.Tensor] in
lemma coord_pair_inl_hom (i) :
    (s.pair s').coord (Sum.inl i) = s.coord i ∘ₒ Obj.fst _ _ :=
  Hom.ext (s.coord_pair_inl s' i)

omit [G.Tensor] in
lemma coord_pair_inr_hom (i) :
    (s.pair s').coord (Sum.inr i) = s'.coord i ∘ₒ Obj.snd _ _ :=
  Hom.ext (s.coord_pair_inr s' i)

lemma perm_prodTens :
    ((s.pair s').tens t e).perm ((s.tens t e).pair (s'.tens t e))
        (Equiv.sumProdDistrib ..) =
    prodTens s.obj s'.obj t.obj := by
  apply perm_eq
  rintro (⟨i,j⟩|⟨i,j⟩) a
  · rw [coord_pair_inl]
    change (s.tens t e).coord (i,j) ((Obj.fst _ _ ⊗ₕ t.obj.id) a) =
      ((s.pair s').tens t e).coord (Sum.inl i,j) a
    simp only [coord_tens, coord_pair_inl_hom, Hom.comp_apply, Hom.tens_tens_apply, Hom.comp_id]
  · rw [coord_pair_inr]
    change (s'.tens t e).coord (i,j) ((Obj.snd _ _ ⊗ₕ t.obj.id) a) =
      ((s.pair s').tens t e).coord (Sum.inr i,j) a
    simp only [coord_tens, coord_pair_inr_hom, Hom.comp_apply, Hom.tens_tens_apply, Hom.comp_id]

lemma perm_tensProd :
    (s.tens (t.pair t') e).perm ((s.tens t e).pair (s.tens t' e))
        (Equiv.prodSumDistrib ..) =
    tensProd s.obj t.obj t'.obj := by
  apply perm_eq
  rintro (⟨i,j⟩|⟨i,j⟩) a
  · rw [coord_pair_inl]
    change (s.tens t e).coord (i,j) ((s.obj.id ⊗ₕ Obj.fst _ _) a) =
      (s.tens (t.pair t') e).coord (i,Sum.inl j) a
    simp only [coord_tens, coord_pair_inl_hom, Hom.comp_apply, Hom.tens_tens_apply, Hom.comp_id]
  · rw [coord_pair_inr]
    change (s.tens t' e).coord (i,j) ((s.obj.id ⊗ₕ Obj.snd _ _) a) =
      (s.tens (t.pair t') e).coord (i,Sum.inr j) a
    simp only [coord_tens, coord_pair_inr_hom, Hom.comp_apply, Hom.tens_tens_apply, Hom.comp_id]

omit [G.Tensor] in
lemma coord_one_hom (i : Unit) : (one X).coord i = X.id := Hom.ext (coord_one i)

lemma perm_tens_one :
    ((one X).tens (one Y) e).perm (one Z) (Equiv.prodUnique Unit Unit) = e := by
  apply perm_eq
  intro i a
  rw [coord_one, coord_tens, coord_one_hom, coord_one_hom]
  change e a = (e.hom ∘ₒ X.id ⊗ₕ Y.id) a
  rw [id_tens_id, Hom.comp_id]
  rfl

end Sheet

namespace ColumnChart

variable [G.TensorFlat] [G.TensorVol] [G.Full]

def Warps (D : ColumnChart X) (E : ColumnChart Y) (F : ColumnChart Z)
    (e : X ⊗ₒ Y ≅ₒ Z) : Prop :=
  ∀ (s : Sheet X) (t : Sheet Y),
    (s.obj.rect t.obj).Grid (D.d s) (E.d t) (F.d (s.tens t e))

variable {e} {D : ColumnChart X} {E : ColumnChart Y} {F : ColumnChart Z}

lemma Warps.valid (h : D.Warps E F e) :
    (Palette.sheetWarp e).Valid D.chart E.chart F.chart where
  grid s t := by rw [Palette.sheetWarp.rect]; exact h s t
  distL s s' t U := by
    rw [Palette.sheetWarp.distL, ← Sheet.perm_prodTens e]
    exact F.valid.perm ((s.pair s').tens t e) ((s.tens t e).pair (s'.tens t e)) _ U
  distR s t t' U := by
    rw [Palette.sheetWarp.distR, ← Sheet.perm_tensProd e]
    exact F.valid.perm (s.tens (t.pair t') e) ((s.tens t e).pair (s.tens t' e)) _ U

omit [G.TensorFlat] [G.TensorVol] in
lemma base_pull_tens (F : ColumnChart Z) (e : X ⊗ₒ Y ≅ₒ Z) :
    F.base.pull e = F.d ((Sheet.one X).tens (.one Y) e) := by
  apply Degree.extd_ext
  intro U
  have h := F.valid.perm ((Sheet.one X).tens (.one Y) e) (.one Z)
    (Equiv.prodUnique Unit Unit) U
  rw [Sheet.perm_tens_one] at h
  exact h

lemma Warps.base (h : D.Warps E F e) : (X.rect Y).Grid D.base E.base (F.base.pull e) := by
  rw [base_pull_tens]
  exact h (.one X) (.one Y)

end ColumnChart
end OAI.NumberTheory.BSD

namespace OAI.NumberTheory.BSD.ColumnChart
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj

variable {G : Stage} [G.Tensor] [G.Full] {X Y Z : G.Obj}

lemma isom_tens_one (F : ColumnChart Z) (e : X ⊗ₒ Y ≅ₒ Z) :
    F.chart.Isom ((Sheet.one X).tens (.one Y) e) (.one Z) e :=
  (F.isom_perm _ _ (Equiv.prodUnique Unit Unit)).congr (Sheet.perm_tens_one e)

namespace Warps

variable [G.TensorFlat] [G.TensorVol] {D : ColumnChart X} {E : ColumnChart Y}
  {F : ColumnChart Z} {e : X ⊗ₒ Y ≅ₒ Z} (h : D.Warps E F e)
include h

section

variable {s s' : Sheet X} {t t' : Sheet Y}
  {f : s.obj ⟶ₒ s'.obj} {g : t.obj ⟶ₒ t'.obj}

lemma integral_tens (hf : D.chart.Integral s s' f) (hg : E.chart.Integral t t' g) :
    F.chart.Integral (s.tens t e) (s'.tens t' e) (f ⊗ₕ g) :=
  (h.valid.integral hf hg).congr (Palette.sheetWarp.map ..)

lemma rational_tens (hf : D.chart.Rational s s' f) (hg : E.chart.Rational t t' g) :
    F.chart.Rational (s.tens t e) (s'.tens t' e) (f ⊗ₕ g) :=
  (h.valid.rational hf hg).congr (Palette.sheetWarp.map ..)

lemma satMono_tens (hf : D.chart.SatMono s s' f) (hg : E.chart.SatMono t t' g) :
    F.chart.SatMono (s.tens t e) (s'.tens t' e) (f ⊗ₕ g) :=
  (h.valid.satMono hf hg).congr (Palette.sheetWarp.map ..)

lemma strictEpi_tens (hf : D.chart.StrictEpi s s' f) (hg : E.chart.StrictEpi t t' g) :
    F.chart.StrictEpi (s.tens t e) (s'.tens t' e) (f ⊗ₕ g) :=
  (h.valid.strictEpi hf hg).congr (Palette.sheetWarp.map ..)

lemma isom_tens {i : s.obj ≅ₒ s'.obj} {j : t.obj ≅ₒ t'.obj}
    (hi : D.chart.Isom s s' i) (hj : E.chart.Isom t t' j) :
    F.chart.Isom (s.tens t e) (s'.tens t' e) (i.tens j) :=
  (h.valid.isom hi hj).congr (Palette.sheetWarp.mapIso ..)

end

lemma integral {f : X ⟶ₒ X} {g : Y ⟶ₒ Y} (hf : D.Integral f) (hg : E.Integral g) :
    F.Integral (e.hom ∘ₒ f ⊗ₕ g ∘ₒ e.symm.hom) :=
  (F.isom_tens_one e).hom.comp ((h.integral_tens hf hg).comp (F.isom_tens_one e).symm_hom)

lemma integral_of_sq {f : X ⟶ₒ X} {g : Y ⟶ₒ Y} {j : Z ⟶ₒ Z}
    (hf : D.Integral f) (hg : E.Integral g) (hs : j ∘ₒ e.hom = e.hom ∘ₒ f ⊗ₕ g) :
    F.Integral j := by
  refine (h.integral hf hg : F.chart.Integral ..).congr ?_
  ext a
  have he := DFunLike.congr_fun hs (e.symm a)
  change j (e (e.symm a)) = _ at he
  rw [Iso.apply_symm_apply] at he
  exact he.symm

end Warps

end OAI.NumberTheory.BSD.ColumnChart
