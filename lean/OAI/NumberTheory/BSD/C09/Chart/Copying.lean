module

public import OAI.NumberTheory.BSD.C09.Chart.WindowOps
public import OAI.NumberTheory.BSD.C09.Chart.SheetTensor

/-!
# Extracting column charts

Given a window `w` for object `X`, if we also supply windows for
copies, presenting them as product of the original, we can read
off a column chart. This notion is general enough for a common window
palette with different charts (e.g. probes, or shifts); the input
is an arbitrary chart on the window palette.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Palette.Warp.Valid
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj

variable {G : Stage} [G.Full] [G.Tensor] [G.TensorVol] [G.TensorFlat]
variable {P Q R : Palette G} {D : Chart P} {E : Chart Q} {F : Chart R} {W : P.Warp Q R}

lemma grid_tensor (h : W.Valid D E F) (x : P.Expr) (y : Q.Expr) :
    ((P.obj x).rect (Q.obj y)).Grid (D.d x) (E.d y)
      ((F.d (W.obj x y)).pull (W.iso x y).symm) where
  reg_box := (h.grid x y).reg_box
  d_box := (h.grid x y).d_box
  d_cross := by
    intro U V hu hv
    have e := (h.grid x y).d_cross hu hv
    rw [Warp.rect_cross] at e
    exact e

end OAI.NumberTheory.BSD.Palette.Warp.Valid

namespace OAI.NumberTheory.BSD.Chart
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj

variable {G : Stage} [G.Full] {X : G.Obj}
variable {P : Palette G} {A : P.Domain} {D : Chart A.palette}

def Copying (D : Chart A.palette) (w : A.Win X)
    (c : (s : Sheet X) → A.Win s.obj) : Prop :=
  ∀ s, D.IsPi (c s).expr (fun _ => w.expr) s.repr

namespace Copying

variable {w : A.Win X} {c : (s : Sheet X) → A.Win s.obj}
  (h : D.Copying w c) (s t : Sheet X)
include h

lemma coord (i : s.idx) :
    D.Integral (c s).expr w.expr (s.coord i) :=
  (h s).eval i

lemma into {x : A.palette.Expr} {f : A.palette.obj x ⟶ₒ s.obj} :
    D.Integral x (c s).expr f ↔ ∀ i, D.Integral x w.expr (s.coord i ∘ₒ f) :=
  (h s).integral_into

lemma pair :
    D.Isom (c (s.pair t)).expr (A.palette.pair (c s).expr (c t).expr) (.refl _) where
  hom := by
    apply (D.integral_into ..).mpr
    constructor
    · exact (h.into s).mpr fun i =>
        (h.coord _ (Sum.inl i)).congr (s.coord_pair_inl_hom t i)
    · exact (h.into t).mpr fun i =>
        (h.coord _ (Sum.inr i)).congr (s.coord_pair_inr_hom t i)
  symm_hom := by
    rw [Iso.symm_refl]
    apply (h.into _).mpr
    rintro (i|i)
    · exact ((h.coord s i).comp (D.integral_fst ..)).congr (s.coord_pair_inl_hom t i).symm
    · exact ((h.coord t i).comp (D.integral_snd ..)).congr (s.coord_pair_inr_hom t i).symm

lemma one : D.Isom (c (.one X)).expr w.expr (.refl _) where
  hom := (h.coord (.one X) ()).congr (Sheet.coord_one_hom ())
  symm_hom := by
    rw [Iso.symm_refl]
    exact (h.into _).mpr fun i =>
      (D.integral_id _).congr (Sheet.coord_one_hom i).symm

lemma integral_perm (e : s.idx ≃ t.idx) :
    D.Integral (c s).expr (c t).expr (s.perm t e).hom :=
  (h.into t).mpr fun i => (h.coord _ (e.symm i)).congr
    (Hom.ext fun a => (s.coord_perm t e i a).symm)

lemma perm (e : s.idx ≃ t.idx) :
    D.Isom (c s).expr (c t).expr (s.perm t e) where
  hom := h.integral_perm s t e
  symm_hom := by rw [← Sheet.perm_symm]; exact h.integral_perm ..

lemma paired :
    D.d (c (s.pair t)).expr = D.paired (c s).expr (c t).expr := by
  apply Degree.extd_ext
  intro U
  rw [Chart.paired, Degree.extd_pull]
  change _ = (D.d (A.palette.pair (c s).expr (c t).expr)).extd ((Iso.refl _).symm.cut U)
  rw [Iso.symm_refl]
  exact ((h.pair s t).extd_cut U).symm

lemma one_d : D.d (c (.one X)).expr = D.d w.expr := by
  apply Degree.extd_ext
  intro U
  simpa using (h.one.extd_cut U).symm

lemma isColumnChart : IsColumnChart (fun s => D.d (c s).expr) where
  add s t U V := by rw [h.paired, D.paired_prod]
  diag s := by rw [h.paired]; exact D.integral_id _
  perm s t e := (h.perm s t e).extd_cut

def column : ColumnChart X where
  d s := D.d (c s).expr
  valid := h.isColumnChart

lemma d : h.column.d s = D.d (c s).expr := rfl

lemma base : h.column.base = D.d w.expr := h.one_d

lemma closed (hd : D.Closed) : h.column.Closed := fun s => hd (c s).expr

lemma column_paired :
    h.column.chart.paired s t = D.paired (c s).expr (c t).expr :=
  (h.column.paired s t).trans (h.paired s t)

lemma column_integral (f : s.obj ⟶ₒ t.obj) :
    h.column.chart.Integral s t f ↔ D.Integral (c s).expr (c t).expr f := by
  rw [Integral, h.column_paired]; rfl

lemma integral_iff (f : X ⟶ₒ X) :
    h.column.Integral f ↔ D.Integral w.expr w.expr f := by
  rw [ColumnChart.Integral, h.column_integral]
  have hr : D.Integral w.expr (c (.one X)).expr X.id := by
    have u := h.one.symm_hom
    rw [Iso.symm_refl] at u
    exact u
  constructor
  · intro hf
    have hh := h.one.hom.comp (hf.comp hr)
    exact hh.congr (Hom.ext fun _ => rfl)
  · intro hf
    have hh := hr.comp (hf.comp h.one.hom)
    exact hh.congr (Hom.ext fun _ => rfl)

lemma mass :
    (D.d (c s).expr).d ⊤ = Nat.card s.idx * (D.d w.expr).d ⊤ := by
  let := Fintype.ofFinite s.idx
  apply WithBot.coe_eq_coe.mp
  rw [← Degree.extd_top, (h s).extd_top]
  simp only [Degree.extd_top, ← WithBot.coe_sum]
  simp only [Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card, nsmul_eq_mul]

omit [G.Full] h in
private lemma vol (w : A.Win X) :
    (A.palette.obj (c s).expr).vol = Nat.card s.idx * (A.palette.obj w.expr).vol := by
  let := Fintype.ofFinite s.idx
  change s.obj.vol = Nat.card s.idx * X.vol
  rw [s.repr.vol_eq]
  simp [copies, vol_pi, Nat.card_eq_fintype_card]

variable {Y : G.Obj} {v : A.Win Y} {b : (t : Sheet Y) → A.Win t.obj}
    {e : X ≅ₒ Y}

lemma isom_along (k : D.Copying v b) (he : D.Isom w.expr v.expr e) :
    D.Isom (c s).expr (b (s.along e)).expr (.refl _) where
  hom := (k.into _).mpr fun i =>
    (he.hom.comp (h.coord s i)).congr (Hom.ext fun _ => rfl)
  symm_hom := by
    rw [Iso.symm_refl]
    refine (h.into _).mpr fun i => (he.symm_hom.comp (k.coord (s.along e) i)).congr ?_
    exact Hom.ext fun a => e.symm_apply_apply (s.coord i a)

lemma follows (k : D.Copying v b) (he : D.Isom w.expr v.expr e) :
    h.column.Follows k.column e := by
  intro s
  apply Degree.extd_ext
  intro U
  simpa only [d, Iso.cut_refl, OrderIso.refl_apply] using (h.isom_along s k he).extd_cut U

end Copying

namespace Copying

variable [G.Tensor] [G.TensorFlat] [G.TensorVol]
variable {Q R : Palette G} {B : Q.Domain} {C : R.Domain}
  {E : Chart B.palette} {F : Chart C.palette}
  {W : A.palette.Warp B.palette C.palette}
variable {Y Z : G.Obj} {x : A.Win X} {y : B.Win Y} {z : C.Win Z}
  {a : (s : Sheet X) → A.Win s.obj} {b : (t : Sheet Y) → B.Win t.obj}
  {c : (u : Sheet Z) → C.Win u.obj} {e : X ⊗ₒ Y ≅ₒ Z}

variable (hd : D.Copying x a) (he : E.Copying y b) (hf : F.Copying z c)
  (hw : W.Valid D E F) (h : F.Isom (W.obj x.expr y.expr) z.expr
    ((W.iso x.expr y.expr).trans e))

include hd he hf hw h

lemma isom_tens (s : Sheet X) (t : Sheet Y) :
    F.Isom (W.obj (a s).expr (b t).expr) (c (s.tens t e)).expr
      (W.iso (a s).expr (b t).expr) := by
  apply Integral.isom_of_le
  · apply (hf.into _).mpr
    rintro ⟨i,j⟩
    refine (h.hom.comp (hw.integral (hd.coord s i) (he.coord t j))).congr ?_
    rw [Sheet.coord_tens]
    ext v
    change e (W.iso _ _ (W.map (a s).expr (b t).expr x.expr y.expr (s.coord i) (t.coord j) v)) = _
    rw [W.iso_map_apply]; rfl
  · apply le_of_eq
    rw [hf.mass, ← h.d_top, (hw.grid _ _).d_top, (hw.grid _ _).d_top, hd.mass, he.mass]
    simp only [total_cut]
    rw [vol (c := a) s x, vol (c := b) t y,
      show (s.tens t e).idx = (s.idx × t.idx) from rfl,
      Nat.card_prod, Nat.cast_mul]
    ring

lemma warps : hd.column.Warps he.column hf.column e := by
  intro s t
  have hi := hd.isom_tens he hf hw h s t
  have g := hw.grid_tensor (a s).expr (b t).expr
  rw [hi.symm.pull] at g
  exact g

end Copying
end OAI.NumberTheory.BSD.Chart
