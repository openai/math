module

public import OAI.NumberTheory.BSD.C09.Chart.Warp
public import OAI.NumberTheory.BSD.Cat.Form.ChartCancel
public import OAI.NumberTheory.BSD.C09.Chart.PaletteAPI
public import OAI.NumberTheory.BSD.Cat.TensPi
public import OAI.NumberTheory.BSD.Cat.TensorBasic
public import OAI.NumberTheory.BSD.Cat.Grid.RectStage
public import OAI.NumberTheory.BSD.Cat.Grid.DegDefs

/-!
# Warp validity

A warp is external tensor structure between three palettes over
a common stage. We ask only
* tensor grids have correct degree on boxes and crosses,
* distribution across palette pairs respects degrees on cuts.

This suffices to deduce that tensoring transports integral maps etc.

`distL` distributes a pair in the left argument.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Palette.Warp
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj

variable {G : Stage} [G.Tensor] {P Q R : Palette G}
variable (W : P.Warp Q R) (x x' : P.Expr) (y y' : Q.Expr)

@[implicit_reducible] def swap : Q.Warp P R where
  obj y x := W.obj x y
  iso y x := (W.iso x y).trans (braid _ _)

def distL : R.obj (W.obj (P.pair x x') y) ≅ₒ R.obj (R.pair (W.obj x y) (W.obj x' y)) :=
  (W.iso _ _).trans <| ((P.pairIso x x').tens (.refl _)).trans <|
  (prodTens ..).trans <|
  ((W.iso x y).symm.prod (W.iso x' y).symm).trans (R.pairIso _ _).symm

def distR : R.obj (W.obj x (Q.pair y y')) ≅ₒ R.obj (R.pair (W.obj x y) (W.obj x y')) :=
  W.swap.distL y y' x

section

variable [G.TensorFlat] [G.TensorVol]

def rect : Rect (P.obj x).Cut (Q.obj y).Cut (R.obj (W.obj x y)).Cut :=
  rectOfIso (W.iso x y)

variable [G.Full]

structure Valid (D : Chart P) (E : Chart Q) (F : Chart R) : Prop where
  grid (x : P.Expr) (y : Q.Expr) : (W.rect x y).Grid (D.d x) (E.d y) (F.d (W.obj x y))
  distL (x x' : P.Expr) (y : Q.Expr) (U) :
    (F.d (R.pair (W.obj x y) (W.obj x' y))).extd ((W.distL x x' y).cut U) =
    (F.d (W.obj (P.pair x x') y)).extd U
  distR (x : P.Expr) (y y' : Q.Expr) (U) :
    (F.d (R.pair (W.obj x y) (W.obj x y'))).extd ((W.distR x y y').cut U) =
    (F.d (W.obj x (Q.pair y y'))).extd U

end

variable (f : P.obj x ⟶ₒ P.obj x') (g : Q.obj y ⟶ₒ Q.obj y')

@[simp] lemma iso_map_apply (a) :
    W.iso x' y' (W.map x y x' y' f g a) = (f ⊗ₕ g) (W.iso x y a) :=
  (W.iso x' y').apply_symm_apply _

@[simp] lemma swap_iso_apply (a) :
    W.swap.iso y x a = braid _ _ (W.iso x y a) := rfl

@[simp] lemma swap_map :
    W.swap.map y x y' x' g f = W.map x y x' y' f g := by
  ext a
  apply (W.swap.iso y' x').injective
  rw [iso_map_apply, swap_iso_apply, swap_iso_apply, iso_map_apply, braid_nat_apply]

lemma distL_apply (a) :
    W.distL x x' y a =
    R.pack _ _
      (W.map _ y x y (P.fst x x') (Q.obj y).id a)
      (W.map _ y x' y (P.snd x x') (Q.obj y).id a) := by
  let b := ((P.pairIso x x').hom ⊗ₕ (Q.obj y).id) (W.iso _ _ a)
  change R.pack _ _
    ((W.iso x y).symm ((Obj.fst _ _ ⊗ₕ (Q.obj y).id) b))
    ((W.iso x' y).symm ((Obj.snd _ _ ⊗ₕ (Q.obj y).id) b)) = _
  simp only [b, Hom.tens_tens_apply, Hom.id_comp]
  rfl

lemma distR_apply (a) :
    W.distR x y y' a =
    R.pack _ _
      (W.map x _ x y (P.obj x).id (Q.fst y y') a)
      (W.map x _ x y' (P.obj x).id (Q.snd y y') a) := by
  rw [distR, distL_apply, swap_map, swap_map]
  rfl

@[simp] lemma swap_distL : W.swap.distL y y' x = W.distR x y y' := rfl

@[simp] lemma swap_distR : W.swap.distR y x x' = W.distL x x' y := by
  apply Iso.ext
  intro a
  rw [distL_apply, distR_apply, swap_map, swap_map]
  rfl

@[simp] lemma map_id : W.map x y x y (P.obj x).id (Q.obj y).id = (R.obj (W.obj x y)).id := by
  ext a
  apply (W.iso x y).injective
  rw [iso_map_apply, id_tens_id]; rfl

lemma map_comp (x'' : P.Expr) (y'' : Q.Expr)
    (f' : P.obj x' ⟶ₒ P.obj x'') (g' : Q.obj y' ⟶ₒ Q.obj y'') :
    W.map x y x'' y'' (f' ∘ₒ f) (g' ∘ₒ g) =
    W.map x' y' x'' y'' f' g' ∘ₒ W.map x y x' y' f g := by
  ext a
  apply (W.iso _ _).injective
  simp

@[simp] lemma mapIso_hom (e e') :
    (W.mapIso x y x' y' e e').hom = W.map x y x' y' e.hom e'.hom := by
  ext; rfl

@[simp] lemma mapIso_symm (e e') :
    (W.mapIso x y x' y' e e').symm = W.mapIso x' y' x y e.symm e'.symm := by
  unfold mapIso
  rw [Iso.symm_trans, Iso.symm_trans, Iso.symm_symm, Iso.tens_symm]
  apply Iso.ext
  intro; rfl

variable [G.TensorFlat] [G.TensorVol]

lemma rect_left (U) : (W.rect x y).left U = (W.iso x y).symm.cut (U ⊗ₛ ⊤) := rfl

lemma rect_right (V) : (W.rect x y).right V = (W.iso x y).symm.cut (⊤ ⊗ₛ V) := rfl

lemma rect_box (U V) : (W.rect x y).box U V = (W.iso x y).symm.cut (U ⊗ₛ V) := rfl

lemma rect_cross (U V) : (W.rect x y).cross U V = (W.iso x y).symm.cut (U.cross V) :=
  rectOfIso_cross ..

@[simp] lemma swap_rect : W.swap.rect y x = (W.rect x y).swap := by
  have eq (U V) : (W.swap.iso y x).symm.cut (U ⊗ₛ V) = (W.iso x y).symm.cut (V ⊗ₛ U) := by
    simp only [swap, Iso.symm_trans, braid_symm, Iso.trans_cut]
    congr 1
    simp [Iso.cut_eq_map]
  exact Rect.ext (DFunLike.ext _ _ fun U => eq U ⊤) (DFunLike.ext _ _ fun V => eq ⊤ V)

lemma strict_rect_aux (X Y : G.Obj) : rectOfIso (.refl (X ⊗ₒ Y)) = X.rect Y := by
  refine Rect.ext (DFunLike.ext _ _ fun U => ?_) (DFunLike.ext _ _ fun V => ?_)
  · change (Iso.refl _).symm.cut (U ⊗ₛ ⊤) = U ⊗ₛ ⊤
    simp
  · change (Iso.refl _).symm.cut (⊤ ⊗ₛ V) = ⊤ ⊗ₛ V
    simp

variable [G.Full] {D : Chart P} {E : Chart Q} {F : Chart R} {W}

lemma Valid.swap (h : W.Valid D E F) : W.swap.Valid E D F where
  grid y x := by rw [swap_rect]; exact (h.grid x y).swap
  distL y y' x U := h.distR x y y' U
  distR y x x' U := by rw [swap_distR]; exact h.distL x x' y U

end OAI.NumberTheory.BSD.Palette.Warp


namespace OAI.NumberTheory.BSD.Palette
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj HeckeWeil.AR Function

variable {G : Stage}

lemma range_lift_id (P : Palette G) (x y : P.Expr) (f : P.obj x ⟶ₒ P.obj y) :
    (P.lift x y (P.obj x).id f).range = P.graph x y f := by
  ext a
  rw [Hom.mem_range, mem_graph]
  refine ⟨?_, fun h => ⟨_, by rw [lift_apply, h]; simp⟩⟩
  rintro ⟨_,rfl⟩
  simp

namespace Warp

variable [G.Tensor] {P Q R : Palette G}
variable (W : P.Warp Q R)
variable (x x' : P.Expr) (y y' : Q.Expr)
  (f : P.obj x ⟶ₒ P.obj x') (g : Q.obj y ⟶ₒ Q.obj y')

lemma comp_map (x'' : P.Expr) (y'' : Q.Expr)
    (f' : P.obj x' ⟶ₒ P.obj x'') (g' : Q.obj y' ⟶ₒ Q.obj y'') :
    W.map x' y' x'' y'' f' g' ∘ₒ W.map x y x' y' f g =
    W.map x y x'' y'' (f' ∘ₒ f) (g' ∘ₒ g) :=
  (W.map_comp ..).symm

lemma map_gf : W.map x y x' y' f g =
    W.map x' y x' y' (P.obj x').id g ∘ₒ W.map x y x' y f (Q.obj y).id := by
  rw [comp_map, Hom.id_comp, Hom.comp_id]

lemma map_fg : W.map x y x' y' f g =
    W.map x y' x' y' f (Q.obj y').id ∘ₒ W.map x y x y' (P.obj x).id g := by
  rw [comp_map, Hom.id_comp, Hom.comp_id]

lemma distL_map_lift (x'' : P.Expr) (f' : P.obj x ⟶ₒ P.obj x'') :
    (W.distL x' x'' y').hom ∘ₒ W.map x y _ y' (P.lift x' x'' f f') g =
    R.lift _ _ (W.map x y x' y' f g) (W.map x y x'' y' f' g) := by
  ext a
  rw [Hom.comp_apply]
  change W.distL x' x'' y' _ = _
  rw [distL_apply, lift_apply, ← Hom.comp_apply, comp_map, Hom.id_comp,
    ← Hom.comp_apply (W.map _ _ x'' _ _ _), comp_map, Hom.id_comp]
  have h₁ : P.fst x' x'' ∘ₒ P.lift x' x'' f f' = f := by ext; simp
  have h₂ : P.snd x' x'' ∘ₒ P.lift x' x'' f f' = f' := by ext; simp
  rw [h₁, h₂]

variable [G.TensorFlat] [G.TensorVol]

lemma range_map :
    (W.map x y x' y' f g).range = (W.rect x' y').box f.range g.range := by
  rw [map, Hom.range_comp, Hom.range_comp, Iso.range_hom, Hom.map_top, Hom.range_tens]
  rfl

lemma ker_map : (W.map x y x' y' f g).ker = (W.rect x y).cross f.ker g.ker := by
  rw [map, Hom.ker_comp, Iso.ker_hom, Hom.comap_bot, Hom.ker_comp,
    Hom.ker_tens, Iso.comap_eq_cut, rect_cross]

lemma distL_cut_graph :
    (W.distL x x' y).cut ((W.rect (P.pair x x') y).left (P.graph x x' f)) =
    R.graph _ _ (W.map x y x' y f (Q.obj y).id) := by
  rw [← range_lift_id, ← Rect.box_top_right, ← Hom.range_id, ← range_map,
    Iso.cut_eq_map, ← Hom.range_comp, distL_map_lift, map_id, range_lift_id]

variable [G.Full]

namespace Valid

variable {D : Chart P} {E : Chart Q} {F : Chart R} {W} (h : W.Valid D E F)
include h

lemma extd_graph_left :
    (F.paired (W.obj x y) (W.obj x' y)).extd (W.map x y x' y f (Q.obj y).id).graph =
    (F.d (W.obj (P.pair x x') y)).extd
      ((W.rect (P.pair x x') y).left (P.graph x x' f)) := by
  rw [← h.distL, distL_cut_graph, Chart.extd_palette_graph]

variable {x x' y y' f g}

lemma rational_left (t : Q.Expr) (hf : D.Rational x x' f) :
    F.Rational (W.obj x t) (W.obj x' t) (W.map x t x' t f (Q.obj t).id) := by
  rw [Chart.Rational, ← Degree.extd_ne_bot, h.extd_graph_left, Degree.extd_ne_bot]
  exact (h.grid _ _).reg_left hf

lemma poleOn_top_left (t : Q.Expr) (hf : D.Rational x x' f) :
    F.poleOn (W.obj x t) (W.obj x' t) (W.map x t x' t f (Q.obj t).id) ⊤ =
    D.poleOn x x' f ⊤ * (Q.obj t).vol := by
  have hu : (D.d (P.pair x x')).reg (P.graph x x' f) := hf
  unfold Chart.poleOn
  rw [Chart.graphOn_top, Chart.graphOn_top, Chart.d_congr (h.extd_graph_left x x' t f),
    (h.grid _ _).d_left hu, len_graph, (h.grid _ _).d_top, total_cut, total_cut,
    show (D.paired x x').d f.graph = (D.d (P.pair x x')).d (P.graph x x' f) from rfl]
  ring

lemma pole_left (t : Q.Expr) (hf : D.Rational x x' f) :
    F.pole (W.obj x t) (W.obj x' t) (W.map x t x' t f (Q.obj t).id) =
    D.pole x x' f * ENNReal.ofReal (Q.obj t).vol := by
  rw [(h.rational_left t hf).pole_eq, hf.pole_eq, h.poleOn_top_left t hf,
    ENNReal.ofReal_mul' (Q.obj t).vol_nonneg]

lemma paid_left (t : Q.Expr) {k : ℝ} (hf : D.Paid x x' f k) :
    F.Paid (W.obj x t) (W.obj x' t) (W.map x t x' t f (Q.obj t).id) (k * (Q.obj t).vol) := by
  rw [Chart.paid_iff] at hf ⊢
  rw [h.poleOn_top_left t hf.1]
  exact ⟨h.rational_left t hf.1, mul_le_mul_of_nonneg_right hf.2 (Q.obj t).vol_nonneg⟩

lemma rational_right (s : P.Expr) (hg : E.Rational y y' g) :
    F.Rational (W.obj s y) (W.obj s y') (W.map s y s y' (P.obj s).id g) := by
  rw [← W.swap_map]
  exact h.swap.rational_left s hg

lemma poleOn_top_right (s : P.Expr) (hg : E.Rational y y' g) :
    F.poleOn (W.obj s y) (W.obj s y') (W.map s y s y' (P.obj s).id g) ⊤ =
    (P.obj s).vol * E.poleOn y y' g ⊤ := by
  rw [← W.swap_map, mul_comm]
  exact h.swap.poleOn_top_left s hg

lemma pole_right (s : P.Expr) (hg : E.Rational y y' g) :
    F.pole (W.obj s y) (W.obj s y') (W.map s y s y' (P.obj s).id g) =
    ENNReal.ofReal (P.obj s).vol * E.pole y y' g := by
  rw [← W.swap_map, mul_comm]
  exact h.swap.pole_left s hg

lemma paid_right (s : P.Expr) {l : ℝ} (hg : E.Paid y y' g l) :
    F.Paid (W.obj s y) (W.obj s y') (W.map s y s y' (P.obj s).id g) ((P.obj s).vol * l) := by
  rw [← W.swap_map, mul_comm]
  exact h.swap.paid_left s hg

lemma rational (hf : D.Rational x x' f) (hg : E.Rational y y' g) :
    F.Rational (W.obj x y) (W.obj x' y') (W.map x y x' y' f g) := by
  rw [map_fg]
  exact (h.rational_left _ hf).comp (h.rational_right _ hg)

lemma paid_fg {k l : ℝ} (hf : D.Paid x x' f k) (hg : E.Paid y y' g l) :
    F.Paid (W.obj x y) (W.obj x' y') (W.map x y x' y' f g)
      (k * (Q.obj y').vol + (P.obj x).vol * l) := by
  rw [map_fg]
  exact (h.paid_left _ hf).comp (h.paid_right _ hg)

lemma paid_gf {k l : ℝ} (hf : D.Paid x x' f k) (hg : E.Paid y y' g l) :
    F.Paid (W.obj x y) (W.obj x' y') (W.map x y x' y' f g)
      (k * (Q.obj y).vol + (P.obj x').vol * l) := by
  rw [map_gf, add_comm]
  exact (h.paid_right _ hg).comp (h.paid_left _ hf)

lemma integral (hf : D.Integral x x' f) (hg : E.Integral y y' g) :
    F.Integral (W.obj x y) (W.obj x' y') (W.map x y x' y' f g) := by
  simpa using h.paid_fg hf.paid hg.paid

lemma isom {i : P.obj x ≅ₒ P.obj x'} {j : Q.obj y ≅ₒ Q.obj y'}
    (hi : D.Isom x x' i) (hj : E.Isom y y' j) :
    F.Isom (W.obj x y) (W.obj x' y') (W.mapIso x y x' y' i j) where
  hom := by rw [mapIso_hom]; exact h.integral hi.hom hj.hom
  symm_hom := by rw [mapIso_symm, mapIso_hom]; exact h.integral hi.symm_hom hj.symm_hom

lemma satMono (hf : D.SatMono x x' f) (hg : E.SatMono y y' g) :
    F.SatMono (W.obj x y) (W.obj x' y') (W.map x y x' y' f g) := by
  apply (h.integral hf.integral hg.integral).satMono_of_le
  · exact (W.iso _ _).symm.injective.comp
      ((Hom.tens_injective hf.injective hg.injective).comp (W.iso _ _).injective)
  · rw [range_map, (h.grid _ _).d_box hf.integral.reg_range hg.integral.reg_range,
      (h.grid _ _).d_top, hf.d_eq, hg.d_eq, ← Hom.map_top, ← Hom.map_top (f := g),
      Hom.len_map_of_injective hf.injective, Hom.len_map_of_injective hg.injective]
    exact le_rfl

lemma strictEpi (hf : D.StrictEpi x x' f) (hg : E.StrictEpi y y' g) :
    F.StrictEpi (W.obj x y) (W.obj x' y') (W.map x y x' y' f g) := by
  apply (h.integral hf.integral hg.integral).strictEpi_of_le
  · exact (W.iso _ _).symm.surjective.comp
      ((Hom.tens_surjective hf.surjective hg.surjective).comp (W.iso _ _).surjective)
  · have len_ker {X Y : G.Obj} {m : X ⟶ₒ Y} (h : Surjective m) :
        total X.Cut - len m.ker = total Y.Cut := by
      have l := m.len_map ⊤
      rw [Hom.map_top, Hom.range_eq_top.mpr h, gap_eq, top_inf_eq] at l
      exact l.symm
    rw [← le_sub_iff_add_le', ker_map,
      (h.grid _ _).d_codim_cross hf.integral.reg_ker hg.integral.reg_ker,
      hf.d_eq, hg.d_eq, add_sub_cancel_left, add_sub_cancel_left, (h.grid _ _).d_top,
      len_ker hf.surjective, len_ker hg.surjective]

lemma isom_distL (s s' : P.Expr) (t : Q.Expr) :
    F.Isom (W.obj (P.pair s s') t) (R.pair (W.obj s t) (W.obj s' t)) (W.distL s s' t) := by
  apply Chart.Integral.isom
  · refine ((h.integral (D.integral_fst s s') (E.integral_id t)).lift
      (h.integral (D.integral_snd s s') (E.integral_id t))).congr ?_
    exact Hom.ext fun a => (W.distL_apply s s' t a).symm
  · rw [← h.distL, map_top]

lemma isom_distR (s : P.Expr) (t t' : Q.Expr) :
    F.Isom (W.obj s (Q.pair t t')) (R.pair (W.obj s t) (W.obj s t')) (W.distR s t t') :=
  h.swap.isom_distL t t' s

end Valid
end Warp
end OAI.NumberTheory.BSD.Palette
