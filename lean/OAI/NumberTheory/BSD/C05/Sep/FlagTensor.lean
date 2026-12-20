module

public import OAI.NumberTheory.BSD.C05.Sep.FlagLink
public import OAI.NumberTheory.BSD.Cat.Grid.RectStage
public import OAI.NumberTheory.BSD.Cat.TensPi
public import OAI.NumberTheory.BSD.Prob.Flags.Rect
public import OAI.NumberTheory.ShaFiniteness.Flags.Convex
public import OAI.NumberTheory.ShaFiniteness.Flags.LevelsAdd
public import OAI.NumberTheory.ShaFiniteness.Flags.SimpleDensity
public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.More

/-!
# Tensor product of stage flags

Assume fullness and tensor volume; flatness implicit.

`x ⊗𝒻 y` is the flag tensor product, defined as `(X.rect Y).tensor x y`.
Its cut at `t` lies between
`⨆ a, cut x a ⊗ₛ cut y (t-a)`
and this same expression at each `s < t`. We develop basic API,
compatibility with structural isomorphisms, surjective morphisms
and monoidal functors.
-/

@[expose] public section
noncomputable section
open OAI.NumberTheory.HeckeWeil.AR Function

namespace OAI.NumberTheory.ShaFiniteness.Stage
variable {C : Stage} [C.Full] [C.Tensor] [C.TensorVol]
variable {X Y Z X' Y' : C.Obj}

namespace Obj

/-- Tensor product of flags (cone sum of the cylinder flags). -/
def Flt.tens (x : X.Flt) (y : Y.Flt) : (X ⊗ₒ Y).Flt :=
  have := C.tensorFlat_of_vol
  (X.rect Y).tensor x y

infixr:72 " ⊗𝒻 " => Flt.tens

variable (x : X.Flt) (y : Y.Flt) (z : Z.Flt)

lemma rect_tensor [C.TensorFlat] :
    (X.rect Y).tensor x y = x ⊗𝒻 y := rfl

lemma rectOfIso_tensor [C.TensorFlat] (e : Z ≅ₒ X ⊗ₒ Y) :
    (rectOfIso e).tensor x y = e.symm.mapF (x ⊗𝒻 y) := by
  rw [← rect_tensor, BSD.Rect.tensor, BSD.Rect.tensor, Iso.mapF_cadd]
  congr 1
  · apply cut_ext; intro t
    rw [Iso.cut_mapF, pushF, pushF, (rectOfIso e).embed_left.toPush.cut_push,
      (X.rect Y).embed_left.toPush.cut_push]
    rfl
  · apply cut_ext; intro t
    rw [Iso.cut_mapF, pushF, pushF, (rectOfIso e).embed_right.toPush.cut_push,
      (X.rect Y).embed_right.toPush.cut_push]
    rfl

namespace Flt

lemma tens_eq_cadd_mapF :
    x ⊗𝒻 y = cadd (Y.tensRight.mapF x) (X.tensLeft.mapF y) := by
  have := C.tensorFlat_of_vol
  have l : Y.tensRight.cut = ⇑(X.rect Y).left := funext fun _ => tensRight_cut ..
  have r : X.tensLeft.cut = ⇑(X.rect Y).right := funext fun _ => tensLeft_cut ..
  rw [← rect_tensor, BSD.Rect.tensor, AddFun.mapF, AddFun.mapF, l, r]

lemma tens_zero : x ⊗𝒻 (0 : Y.Flt) = Y.tensRight.mapF x := by
  rw [tens_eq_cadd_mapF, AddFun.mapF_zero, cadd_zero]

lemma zero_tens : (0 : X.Flt) ⊗𝒻 y = X.tensLeft.mapF y := by
  rw [tens_eq_cadd_mapF, AddFun.mapF_zero, zero_cadd]

@[simp] lemma zero_tens_zero : (0 : X.Flt) ⊗𝒻 (0 : Y.Flt) = 0 := by
  rw [tens_zero, AddFun.mapF_zero]

lemma tens_eq_cadd :
    x ⊗𝒻 y = cadd (x ⊗𝒻 (0 : Y.Flt)) ((0 : X.Flt) ⊗𝒻 y) := by
  rw [tens_zero, zero_tens, tens_eq_cadd_mapF]

@[simp] lemma cut_tens_zero (t : ℝ) :
    cut (x ⊗𝒻 (0 : Y.Flt)) t = cut x t ⊗ₛ ⊤ := by
  rw [tens_zero, AddFun.cut_mapF, tensRight_cut]

@[simp] lemma cut_zero_tens (t : ℝ) :
    cut ((0 : X.Flt) ⊗𝒻 y) t = ⊤ ⊗ₛ cut y t := by
  rw [zero_tens, AddFun.cut_mapF, tensLeft_cut]

lemma rel_tens_zero (Y : C.Obj) :
    (Y.tensRight.root X).relFlag x (x ⊗𝒻 (0 : Y.Flt)) := by
  rw [tens_zero]; exact Y.tensRight.rel_mapF x

lemma rel_zero_tens (X : C.Obj) :
    (X.tensLeft.root Y).relFlag y ((0 : X.Flt) ⊗𝒻 y) := by
  rw [zero_tens]; exact X.tensLeft.rel_mapF y

lemma len_tens :
    len (x ⊗𝒻 y) = len x * Y.vol + X.vol * len y := by
  rw [tens_eq_cadd, len_cadd,
    (rel_tens_zero x Y).len_of_scales Y.scales_tensRight,
    (rel_zero_tens y X).len_of_scales X.scales_tensLeft,
    mul_comm Y.vol]

lemma shift_tens_shift (a b : ℝ) :
    shift x a ⊗𝒻 shift y b = shift (x ⊗𝒻 y) (a + b) := by
  rw [tens_eq_cadd_mapF, tens_eq_cadd_mapF, ← cadd_shift]
  simp only [← AddFun.root_mapF, AddFun.Link.mapF_shift]

lemma shift_tens (a : ℝ) : shift x a ⊗𝒻 y = shift (x ⊗𝒻 y) a := by
  simpa using shift_tens_shift x y a 0

lemma tens_shift (b : ℝ) : x ⊗𝒻 shift y b = shift (x ⊗𝒻 y) b := by
  simpa using shift_tens_shift x y 0 b

lemma anchor_tens (a : ℝ) :
    (anchor a : X.Flt) ⊗𝒻 y = shift (0 ⊗𝒻 y) a :=
  shift_tens 0 y a

lemma tens_anchor (b : ℝ) :
    x ⊗𝒻 (anchor b : Y.Flt) = shift (x ⊗𝒻 0) b :=
  tens_shift x 0 b

lemma anchor_tens_anchor (a b : ℝ) :
    (anchor a : X.Flt) ⊗𝒻 (anchor b : Y.Flt) = anchor (a + b) := by
  rw [anchor, anchor, shift_tens_shift, zero_tens_zero]
  rfl

lemma dil_tens_dil (t : ℝ) :
    dil t x ⊗𝒻 dil t y = dil t (x ⊗𝒻 y) := by
  rw [tens_eq_cadd_mapF, tens_eq_cadd_mapF, dil_cadd]
  simp only [← AddFun.root_mapF, AddFun.Link.mapF_dil]

@[fun_prop] lemma continuous_tens :
    Continuous (fun p : X.Flt × Y.Flt => p.1 ⊗𝒻 p.2) := by
  simp only [tens_eq_cadd_mapF]; fun_prop

section
variable {x y}

lemma tens_mono {x' : X.Flt} {y' : Y.Flt} (hx : x ≤ x') (hy : y ≤ y') :
    x ⊗𝒻 y ≤ x' ⊗𝒻 y' := by
  rw [tens_eq_cadd_mapF, tens_eq_cadd_mapF]
  exact cadd_mono (Y.tensRight.mapF_mono hx) (X.tensLeft.mapF_mono hy)

lemma inCap_tens {a b c d : ℝ} (hx : InCap a b x) (hy : InCap c d y) :
    InCap (a + c) (b + d) (x ⊗𝒻 y) :=
  ⟨(anchor_tens_anchor ..).symm.trans_le (tens_mono hx.1 hy.1),
    (tens_mono hx.2 hy.2).trans_eq (anchor_tens_anchor ..)⟩

lemma _root_.OAI.NumberTheory.ShaFiniteness.Simple.tens (hx : Simple x) (hy : Simple y) : Simple (x ⊗𝒻 y) := by
  rw [tens_eq_cadd_mapF]
  exact (Y.tensRight.simple_mapF hx).cadd (X.tensLeft.simple_mapF hy)

end

lemma tens_le_cut (a b : ℝ) :
    cut x a ⊗ₛ cut y b ≤ cut (x ⊗𝒻 y) (a + b) := by
  have := C.tensorFlat_of_vol
  rw [tens_eq_cadd, Cut.tens_eq_inf, ← cut_tens_zero, ← cut_zero_tens]
  exact inf_le_cut_cadd ..

lemma cut_tens_le {s t : ℝ} (h : s < t) :
    cut (x ⊗𝒻 y) t ≤ ⨆ a, cut x a ⊗ₛ cut y (s - a) := by
  have := C.tensorFlat_of_vol
  rw [tens_eq_cadd]
  refine (cut_cadd_le _ _ h).trans (iSup_mono fun a => ?_)
  rw [cut_tens_zero, cut_zero_tens, ← Cut.tens_eq_inf]

lemma cut_tens (t : ℝ) :
    cut (x ⊗𝒻 y) t = ⨅ s < t, ⨆ a, cut x a ⊗ₛ cut y (s - a) := by
  have := C.tensorFlat_of_vol
  rw [tens_eq_cadd, cut_cadd]
  refine iInf_congr fun s => iInf_congr fun _ => iSup_congr fun a => ?_
  rw [cut_tens_zero, cut_zero_tens, ← Cut.tens_eq_inf]

variable {x} in
lemma rec_cut_tens (hx : Simple x) (t : ℝ) (P : (X ⊗ₒ Y).Cut → Prop)
    (term : ∀ a, P (cut x a ⊗ₛ cut y (t - a)))
    (sup : ∀ U V, P U → P V → P (U ⊔ V)) :
    P (cut (x ⊗𝒻 y) t) := by
  have := C.tensorFlat_of_vol
  rw [tens_eq_cadd]
  refine ((rel_tens_zero x Y).simple hx).rec_cut_cadd _ t P (fun a => ?_) sup
  rw [cut_tens_zero, cut_zero_tens, ← Cut.tens_eq_inf]
  exact term a

lemma tens_le_iff (w : (X ⊗ₒ Y).Flt) :
    x ⊗𝒻 y ≤ w ↔ ∀ a b, cut x a ⊗ₛ cut y b ≤ cut w (a + b) := by
  rw [le_iff_cut]
  constructor
  · exact fun h a b => (tens_le_cut ..).trans (h _)
  · intro h t
    exact le_cut_of_forall_lt fun s hst => (cut_tens_le _ _ hst).trans <|
      iSup_le fun a => by simpa using h a (s - a)

lemma map_cut_tens_le_iff (f : X ⊗ₒ Y ⟶ₒ Z) :
    (∀ t, f.map (cut (x ⊗𝒻 y) t) ≤ cut z t) ↔
      ∀ a b, f.map (cut x a ⊗ₛ cut y b) ≤ cut z (a + b) := by
  constructor
  · exact fun h a b => (f.map_mono (tens_le_cut ..)).trans (h _)
  · intro h t
    apply le_cut_of_forall_lt (x := z); intro s hst
    refine (f.map_mono (cut_tens_le x y hst)).trans ?_
    rw [Hom.map_iSup]
    exact iSup_le fun a => by simpa using h a (s - a)

end Flt

lemma Hom.mapF_tens_le_iff {f : X ⊗ₒ Y ⟶ₒ Z} (hf : Surjective f) :
    f.mapF (x ⊗𝒻 y) ≤ z ↔ ∀ a b, f.map (cut x a ⊗ₛ cut y b) ≤ cut z (a + b) := by
  rw [le_iff_cut, ← Flt.map_cut_tens_le_iff]
  simp only [cut_mapF hf]

lemma Iso.mapF_tens_le_iff (e : X ⊗ₒ Y ≅ₒ Z) :
    e.mapF (x ⊗𝒻 y) ≤ z ↔ ∀ a b, e.hom.map (cut x a ⊗ₛ cut y b) ≤ cut z (a + b) :=
  Hom.mapF_tens_le_iff x y z e.surjective

variable {x y} in
lemma Hom.mapF_tens {f : X ⟶ₒ X'} {g : Y ⟶ₒ Y'} (hf : Surjective f) (hg : Surjective g)
    (x : X.Flt) (y : Y.Flt) :
    (f ⊗ₕ g).mapF (x ⊗𝒻 y) = f.mapF x ⊗𝒻 g.mapF y := by
  apply eq_of_forall_ge_iff
  intro w
  rw [mapF_tens_le_iff _ _ _ (tens_surjective hf hg), Flt.tens_le_iff]
  simp only [cut_mapF hf, cut_mapF hg, map_tens]

@[simp] lemma Iso.mapF_tens (e : X ≅ₒ X') (d : Y ≅ₒ Y') :
    (e.tens d).mapF (x ⊗𝒻 y) = e.mapF x ⊗𝒻 d.mapF y :=
  Hom.mapF_tens e.surjective d.surjective x y

@[simp] lemma mapF_unitLeft_tens :
    X.unitLeft.mapF (0 ⊗𝒻 x) = x := by
  apply cut_ext; simp

@[simp] lemma mapF_unitRight_tens :
    X.unitRight.mapF (x ⊗𝒻 0) = x := by
  apply cut_ext; simp

@[simp] lemma mapF_unitLeft_symm :
    X.unitLeft.symm.mapF x = 0 ⊗𝒻 x := by
  apply cut_ext; simp

@[simp] lemma mapF_unitRight_symm :
    X.unitRight.symm.mapF x = x ⊗𝒻 0 := by
  apply cut_ext; simp

@[simp] lemma mapF_braid_tens :
    (X.braid Y).mapF (x ⊗𝒻 y) = y ⊗𝒻 x := by
  apply eq_of_forall_ge_iff
  intro w
  rw [Iso.mapF_tens_le_iff, Flt.tens_le_iff, forall_comm]
  refine forall_congr' fun a => forall_congr' fun b => ?_
  rw [map_braid_tens, add_comm]

open Flt in
@[simp] lemma mapF_assoc_tens :
    (X.assoc Y Z).mapF ((x ⊗𝒻 y) ⊗𝒻 z) = x ⊗𝒻 y ⊗𝒻 z := by
  refine eq_of_len_eq ?_ ?_
  · revert x; refine dense_simple.induction ?_ (isClosed_le (by fun_prop) (by fun_prop))
    intro x hx
    rw [Iso.mapF_tens_le_iff]
    intro s c
    refine rec_cut_tens y hx s (fun U =>
      (X.assoc Y Z).hom.map (U ⊗ₛ cut z c) ≤ cut (x ⊗𝒻 y ⊗𝒻 z) (s + c)) ?_ ?_
    · intro a
      rw [map_assoc_tens, show s + c = a + (s - a + c) by ring]
      exact (Cut.tens_mono le_rfl (tens_le_cut ..)).trans (tens_le_cut ..)
    · intro U V hu hv
      rw [Cut.sup_tens, Hom.map_sup]
      exact sup_le hu hv
  · simp only [Iso.len_mapF, len_tens, TensorVol.vol_tens]
    ring

@[simp] lemma mapF_assoc_symm_tens :
    (X.assoc Y Z).symm.mapF (x ⊗𝒻 y ⊗𝒻 z) = (x ⊗𝒻 y) ⊗𝒻 z := by
  rw [← mapF_assoc_tens, Iso.symm_mapF_mapF]

@[simp] lemma mapF_assoc_zero_tens :
    (X.assoc Y Z).mapF (0 ⊗𝒻 z) = 0 ⊗𝒻 0 ⊗𝒻 z := by
  simpa using mapF_assoc_tens (0 : X.Flt) (0 : Y.Flt) z

@[simp] lemma mapF_assoc_symm_tens_zero :
    (X.assoc Y Z).symm.mapF (x ⊗𝒻 0) = (x ⊗𝒻 0) ⊗𝒻 0 := by
  simpa using mapF_assoc_symm_tens x (0 : Y.Flt) (0 : Z.Flt)

/-! ### Distribution over biproducts -/

variable {ι : Type} [Finite ι] {A : ι → C.Obj}
open Flt

@[simp] lemma mapF_piTens_tens (u : ∀ i, (A i).Flt) :
    (piTens A X).mapF (Flt.pi u ⊗𝒻 x) =
      Flt.pi (fun i => u i ⊗𝒻 x) := by
  refine eq_of_len_eq ?_ ?_
  · rw [Iso.mapF_tens_le_iff]
    intro a b
    rw [cut_pi, cut_pi, Cut.le_pi]
    intro i
    rw [← Hom.comp_map, eval_piTens, Hom.map_tens, Cut.eval_map_pi, Hom.id_map]
    exact tens_le_cut ..
  · cases nonempty_fintype ι
    simp only [Iso.len_mapF, len_pi, len_tens, vol_pi, Finset.sum_add_distrib,
      ← Finset.sum_mul]

@[simp] lemma mapF_piTens_zero_tens :
    (piTens A X).mapF (0 ⊗𝒻 x) =
      Flt.pi (fun i => (0 : (A i).Flt) ⊗𝒻 x) := by
  rw [← pi_zero A, mapF_piTens_tens]

@[simp] lemma mapF_tensPi_tens (u : ∀ i, (A i).Flt) :
    (tensPi X A).mapF (x ⊗𝒻 Flt.pi u) =
      Flt.pi (fun i => x ⊗𝒻 u i) := by
  refine eq_of_len_eq ?_ ?_
  · rw [Iso.mapF_tens_le_iff]
    intro a b
    rw [cut_pi, cut_pi, Cut.le_pi]
    intro i
    rw [← Hom.comp_map, eval_tensPi, Hom.map_tens, Cut.eval_map_pi, Hom.id_map]
    exact tens_le_cut ..
  · cases nonempty_fintype ι
    simp only [Iso.len_mapF, len_pi, len_tens, vol_pi, Finset.sum_add_distrib,
      ← Finset.mul_sum]

@[simp] lemma mapF_tensPi_tens_zero :
    (tensPi X A).mapF (x ⊗𝒻 0) =
      Flt.pi (fun i => x ⊗𝒻 (0 : (A i).Flt)) := by
  rw [← pi_zero A, mapF_tensPi_tens]

@[simp] lemma mapF_prodTens_tens :
    (prodTens Y Z X).mapF (y.prod z ⊗𝒻 x) = (y ⊗𝒻 x).prod (z ⊗𝒻 x) := by
  refine eq_of_len_eq ?_ ?_
  · rw [Iso.mapF_tens_le_iff]
    intro a b
    rw [cut_prod, cut_prod, Cut.le_prod]
    constructor
    · rw [← Hom.comp_map, fst_prodTens, Hom.map_tens, fst_map_prod, Hom.id_map]
      exact tens_le_cut ..
    · rw [← Hom.comp_map, snd_prodTens, Hom.map_tens, snd_map_prod, Hom.id_map]
      exact tens_le_cut ..
  · simp only [Iso.len_mapF, len_prod, len_tens, vol_prod]
    ring

@[simp] lemma mapF_prodTens_zero_tens :
    (prodTens Y Z X).mapF (0 ⊗𝒻 x) = (0 ⊗𝒻 x).prod (0 ⊗𝒻 x) := by
  simpa only [prod_zero] using mapF_prodTens_tens x (0 : Y.Flt) (0 : Z.Flt)

@[simp] lemma mapF_tensProd_tens :
    (tensProd X Y Z).mapF (x ⊗𝒻 y.prod z) = (x ⊗𝒻 y).prod (x ⊗𝒻 z) := by
  refine eq_of_len_eq ?_ ?_
  · rw [Iso.mapF_tens_le_iff]
    intro a b
    rw [cut_prod, cut_prod, Cut.le_prod]
    constructor
    · rw [← Hom.comp_map, fst_tensProd, Hom.map_tens, fst_map_prod, Hom.id_map]
      exact tens_le_cut ..
    · rw [← Hom.comp_map, snd_tensProd, Hom.map_tens, snd_map_prod, Hom.id_map]
      exact tens_le_cut ..
  · simp only [Iso.len_mapF, len_prod, len_tens, vol_prod]
    ring

@[simp] lemma mapF_tensProd_tens_zero :
    (tensProd X Y Z).mapF (x ⊗𝒻 0) = (x ⊗𝒻 0).prod (x ⊗𝒻 0) := by
  simpa only [prod_zero] using mapF_tensProd_tens x (0 : Y.Flt) (0 : Z.Flt)

end Obj

namespace AddFun
open Obj
variable {D : Stage} [D.Full] [D.Tensor] [D.TensorVol]
variable {F : AddFun C D} [F.Monoidal]
variable {A B : D.Obj} {x : X.Flt} {y : Y.Flt} {a : A.Flt} {b : B.Flt}
variable {l : F.Link X A} {m : F.Link Y B}

lemma Link.relFlag.tens_zero (hx : l.relFlag x a) (m : F.Link Y B) :
    (l.tens m).relFlag (x ⊗𝒻 0) (a ⊗𝒻 0) := by
  have := C.tensorFlat_of_vol
  intro t; rw [Flt.cut_tens_zero, Flt.cut_tens_zero]
  exact (hx t).tens_of_flat m.rel_top

lemma Link.relFlag.zero_tens (hy : m.relFlag y b) (l : F.Link X A) :
    (l.tens m).relFlag (0 ⊗𝒻 y) (0 ⊗𝒻 b) := by
  have := C.tensorFlat_of_vol
  intro t; rw [Flt.cut_zero_tens, Flt.cut_zero_tens]
  exact l.rel_top.tens_of_flat (hy t)

variable [F.RExact]

open Flt in
lemma Link.relFlag.tens_of_simple (hx : l.relFlag x a) (hy : m.relFlag y b) (hs : Simple x) :
    (l.tens m).relFlag (x ⊗𝒻 y) (a ⊗𝒻 b) := by
  intro t
  apply le_antisymm
  · refine rec_cut_tens y hs t (fun U => (l.tens m).cut U ≤ HeckeWeil.AR.cut (a ⊗𝒻 b) t) ?_ ?_
    · intro r
      rw [((hx r).tens (hy (t-r))).eq]
      simpa using tens_le_cut a b r (t - r)
    · intro U V hu hv
      rw [Link.cut_sup]
      exact sup_le hu hv
  · refine rec_cut_tens b (hx.simple hs) t (fun U => U ≤ _) ?_ (fun _ _ => sup_le)
    intro r
    rw [← ((hx r).tens (hy (t-r))).eq]
    apply (l.tens m).cut_mono
    simpa using tens_le_cut x y r (t - r)

variable [F.Scaling]

@[xfer] lemma Link.relFlag.tens (hx : l.relFlag x a) (hy : m.relFlag y b) :
    (l.tens m).relFlag (x ⊗𝒻 y) (a ⊗𝒻 b) := by
  rw [Flt.tens_eq_cadd, Flt.tens_eq_cadd a]
  exact (hx.tens_zero m).cadd (hy.zero_tens l)

variable (x y)

lemma Link.mapF_tens (l : F.Link X A) (m : F.Link Y B) :
    (l.tens m).mapF (x ⊗𝒻 y) = l.mapF x ⊗𝒻 m.mapF y :=
  ((l.rel_mapF x).tens (m.rel_mapF y)).eq

variable (F)

lemma mapF_tensIso_tens :
    (F.tensIso X Y).mapF (F.mapF (x ⊗𝒻 y)) = F.mapF x ⊗𝒻 F.mapF y := by
  have he : ((F.root X).tens (F.root Y)).iso = F.tensIso X Y := by
    apply Iso.ext; simp [Link.tens]
  simpa only [Link.mapF_eq, he] using ((F.rel_mapF x).tens (F.rel_mapF y)).eq

lemma mapF_tens :
    F.mapF (x ⊗𝒻 y) = (F.tensIso X Y).symm.mapF (F.mapF x ⊗𝒻 F.mapF y) := by
  rw [← mapF_tensIso_tens, Iso.symm_mapF_mapF]

end AddFun
end OAI.NumberTheory.ShaFiniteness.Stage
