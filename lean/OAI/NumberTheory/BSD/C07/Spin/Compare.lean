module

public import OAI.NumberTheory.BSD.C07.Spin.Column
public import OAI.NumberTheory.BSD.C07.Pair.Plus.Voice
public import OAI.NumberTheory.BSD.Cat.TensorBasic
public import OAI.NumberTheory.BSD.Cat.TensPi
public import OAI.NumberTheory.BSD.Cat.Mat.Biproduct

/-!
# Anchors; finite comparison maps

Anchors are a small-data way of working with the external product of
a probe and a voice: just the LexMod and the split identification on
a grid.
-/

@[expose] public section
noncomputable section

open Function (Injective Bijective)
open OAI.NumberTheory.ShaFiniteness Stage Obj
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.Spin
open C07

variable {E : Geo} {C : Stage}

namespace Window

/-- Source spectator summands. -/
abbrev bits (w : Window) (N : LexMod (widthChart E ab) C)
    (k : w.I × Fin w.m) : C.Obj := N.eval (w.feed k.1)

/-- Source spectator (unscaled). -/
abbrev bank (w : Window) (N : LexMod (widthChart E ab) C) : C.Obj :=
  C.pi (w.bits N)

/-- Target (unscaled). -/
abbrev hall (w : Window) (L : LexMod (widthChart E abx) C) (d : ℚ) : C.Obj :=
  C.pi (fun j : w.J => L.eval (w.tip d j))

def play (w : Window) (L : LexMod (widthChart E abx) C) (d d' : ℚ) (k : MarkVal) :
    w.hall L d ⟶ₒ w.hall L d' :=
  Hom.piMap (fun _ => L.act _ _ k)

end Window

variable [C.Tensor]

structure Anchor (N : LexMod (widthChart E ab) C) (X : ℚ → C.Obj) where
  L : LexMod (widthChart E abx) C
  sp (W : Width) (d : ℚ) : N.eval W ⊗ₒ X d ⟶ₒ L.eval (W + d • x.sq)

namespace Anchor

variable {N : LexMod (widthChart E ab) C} {X Y : ℚ → C.Obj}
  (A : Anchor N X)

structure Fits (p : Set ℚ) (v : Voice X) : Prop where
  bij {W d} (hw : GoodWidthIn ab W) (hd : d ∈ p) : Bijective (A.sp W d)
  sq {W W' d d' k l}
    (hw : GoodWidthIn ab W) (hw' : GoodWidthIn ab W')
    (hd : d ∈ p) (hd' : d' ∈ p)
    (hk : k ∈ marks E (W'-W)) (hl : l ∈ marks E ((d'-d) • x.sq)) :
    Sq (A.sp W d) (A.sp W' d')
      (N.act W W' k ⊗ₕ v.op d d' l) (A.L.act _ _ (k*l))

def row (w : Window) (d : ℚ) (j : ℚ) (t : w.I) :
    w.bank N ⊗ₒ X d ⟶ₒ A.L.eval (w.tip d j) :=
  ∑ i : Fin w.m, A.L.act _ _ (w.col E t i) ∘ₒ A.sp (w.feed t) d ∘ₒ
    (eval (w.bits N) (t,i) ⊗ₕ (X d).id)

def raw (w : Window) (d : ℚ) : w.bank N ⊗ₒ X d ⟶ₒ w.hall A.L d :=
  Hom.pi fun j => if h : d+j ∈ w.I then A.row w d j ⟨_, h⟩ else 0

variable {w : Window} {d : ℚ}

theorem out (j : w.J) (t : w.I) (e : d+j = (t:ℚ)) :
    eval _ j ∘ₒ A.raw w d = A.row w d j t := by
  cases t with
  | mk t ht =>
    change _ = t at e
    subst t
    rw [raw, Hom.eval_pi, dite_eq_left ht]

theorem out_zero (j : w.J) (h : d+j ∉ w.I) :
    eval _ j ∘ₒ A.raw w d = 0 := by
  rw [raw, Hom.eval_pi, dite_eq_right h]

theorem inj [MarkAPI] [AG.EncodeAPI] [AG.stage.GradeAPI] [C.Strict]
    (hw : w.Ready d)
    (hi : ∀ {W}, GoodWidthIn ab W → Injective (A.sp W d))
    (hs : Sound A.L d (X d).vol) : Injective (A.raw w d) := by
  refine (injective_iff_map_eq_zero _).mpr (fun z hz => ?_)
  apply (piTens (w.bits N) (X d)).injective
  rw [map_zero]
  funext ⟨t,i⟩
  let j : w.J := ⟨_, hw.send t.property⟩
  apply hi (W:=w.feed t) (gw_probe ..)
  rw [Pi.zero_apply, map_zero]
  refine hs.col_inj (hw.source t.property)
    (fun i => (A.sp (w.feed t) d ∘ₒ (eval (w.bits N) (t,i) ⊗ₕ (X d).id)) z)
    (j:=j) rfl ?_ i
  have k := DFunLike.congr_fun (A.out j t (add_sub_cancel ..)) z
  rw [Hom.comp_apply, hz, map_zero, row, Hom.sum_apply] at k
  exact k.symm

/-- A shifted map of underlying LexMods on all widths. -/
structure Flow (B : Anchor N Y) (s : ℚ) where
  f (U V : Width) (h : V = U + s • x.sq) : A.L.eval U ⟶ₒ B.L.eval V
  act {U V U' V'} (h : V = U + s • x.sq) (h' : V' = U' + s • x.sq) (k) :
    Sq (A.L.act U U' k) (B.L.act V V' k) (f _ _ h) (f _ _ h')

namespace Flow

variable {A} {B : Anchor N Y} {s e : ℚ}
  (F : A.Flow B s)

theorem feed (he : e = d+s) (W : Width) :
    W + e • x.sq = W + d • x.sq + s • x.sq := by
  rw [he, add_smul, add_assoc]

theorem tip (w : Window) (he : e = d+s) {j j' : ℚ} (hj : j = j'+s) :
    w.tip e j' = w.tip d j + s • x.sq := by
  rw [w.tip_eq, w.tip_eq, show e+j' = d+j by rw [he,hj]; abel]
  exact feed he _

def Carries (he : e = d+s) (g : X d ⟶ₒ Y e) : Prop :=
  ∀ {W}, GoodWidthIn ab W → Sq (A.sp W d) (B.sp W e)
    ((N.eval W).id ⊗ₕ g) (F.f _ _ (feed he W))

theorem row {he : e = d+s} {g} (carry : F.Carries he g) {j j'} (hj : j = j'+s)
    (t : w.I) :
    Sq (A.row w d j t) (B.row w e j' t)
      ((w.bank N).id ⊗ₕ g) (F.f _ _ (tip w he hj)) := by
  constructor
  rw [Anchor.row, Anchor.row, Hom.sum_comp, Hom.comp_sum]
  apply Finset.sum_congr rfl
  intro i _
  have gw : GoodWidthIn ab (w.feed t) := gw_probe ..
  exact ((((Sq.hid (eval (w.bits N) (t,i))).tens (.vid g)).vert (carry gw)).vert
    (F.act (feed he _) (tip w he hj) _)).w

/-- Target transfer, dropping unavailable offsets. -/
def carry (w : Window) (he : e = d+s) : w.hall A.L d ⟶ₒ w.hall B.L e :=
  Hom.pi fun j' => if h : j'+s ∈ w.J then
    F.f _ _ (tip w he (j':=j') rfl) ∘ₒ eval _ (⟨_,h⟩ : w.J)
  else 0

theorem raw (hw : w.Ready d) {he : e = d+s} {g} (h : F.Carries he g) :
    Sq (A.raw w d) (B.raw w e)
      ((w.bank N).id ⊗ₕ g) (F.carry w he) := by
  constructor
  apply Hom.pi_ext
  intro j'
  rw [← Hom.assoc, carry, ← Hom.assoc (eval ..) (Hom.pi _), Hom.eval_pi]
  have ee : d+(j'+s) = e+j' := by rw [he]; abel
  by_cases ht : e+j' ∈ w.I
  · have hj : j'+s ∈ w.J := by simpa only [← ee, add_sub_cancel_left] using hw.send ht
    rw [B.out j' ⟨_,ht⟩ rfl, dite_eq_left hj, Hom.assoc, A.out ⟨_,hj⟩ ⟨_,ht⟩ ee]
    exact (F.row (he:=he) h rfl _).w
  · rw [B.out_zero j' ht, Hom.zero_comp]
    split
    next hj =>
      rw [Hom.assoc, A.out_zero ⟨_,hj⟩ (ee.symm ▸ ht), Hom.comp_zero]
    · rw [Hom.zero_comp]

theorem play (w : Window) {d' e'} (he : e = d+s) (he' : e' = d'+s) (k) :
    Sq (w.play A.L d d' k) (w.play B.L e e' k)
      (F.carry w he) (F.carry w he') := by
  constructor
  unfold Window.play carry
  apply Hom.pi_ext
  intro j'
  rw [← Hom.assoc, Hom.eval_piMap, Hom.assoc, Hom.eval_pi,
    ← Hom.assoc (eval ..), Hom.eval_pi]
  split
  next hj =>
    rw [Hom.assoc, Hom.eval_piMap]
    exact (F.act _ _ _).w_assoc _
  · rw [Hom.comp_zero, Hom.zero_comp]

end Flow

/-- Actual comparison: include also the fixed scaling factor. -/
def cmp (S : C.Obj) (w : Window) (d : ℚ) :
    (S ⊗ₒ w.bank N) ⊗ₒ X d ⟶ₒ S ⊗ₒ w.hall A.L d :=
  S.id ⊗ₕ A.raw w d ∘ₒ (assoc ..).hom

theorem Flow.cmp {A : Anchor N X} {B : Anchor N Y} {s e} (F : Anchor.Flow A B s)
    (S : C.Obj) (hw : w.Ready d) {he : e = d+s} {g} (h : F.Carries he g) :
    Sq (A.cmp S w d) (B.cmp S w e)
      ((S ⊗ₒ w.bank N).id ⊗ₕ g) (S.id ⊗ₕ F.carry w he) := by
  have r := (assoc_sq S.id (w.bank N).id g).vert
    ((Sq.hid S.id).tens (F.raw hw (he:=he) h))
  rw [id_tens_id] at r
  exact r

variable [C.TensorFlat]

/-- Anchor tensored on the right. -/
@[implicit_reducible]
def right (R : C.Obj) : Anchor N (fun d => X d ⊗ₒ R) where
  L := A.L.push R.tensRight
  sp W d := (A.sp W d ⊗ₕ R.id) ∘ₒ (assoc ..).symm.hom

theorem Fits.right {A : Anchor N X} {p v} (h : A.Fits p v) (R : C.Obj) :
    (A.right R).Fits p (v.push R.tensRight) where
  bij {W d} hw hd :=
    (R.tensRight.mapIso ⟨_,h.bij hw hd⟩).bijective.comp
      (assoc (N.eval W) (X d) R).symm.bijective
  sq hw hw' hd hd' hk hl :=
    (assoc_sq _ _ _).vinv.vert ((h.sq hw hw' hd hd' hk hl).map R.tensRight)

variable (R : C.Obj)

theorem row_right (w : Window) (d j) (t : w.I) :
    (A.right R).row w d j t ∘ₒ (assoc ..).hom =
      A.row w d j t ⊗ₕ R.id := by
  rw [row, row, Hom.sum_comp, Hom.sum_tens]
  apply Finset.sum_congr rfl
  intro i _
  have e := assoc_sq (eval (w.bits N) (t,i)) (X d).id R.id
  rw [id_tens_id] at e
  rw [Hom.assoc, Hom.assoc, ← e.w]
  change (A.L.act _ _ _ ⊗ₕ R.id) ∘ₒ
    ((A.sp _ _ ⊗ₕ R.id) ∘ₒ (assoc ..).symm.hom) ∘ₒ _ = _
  rw [Hom.assoc, ← Hom.assoc (Iso.hom (Iso.symm _)), Iso.symm_hom_comp, Hom.id_comp,
    Hom.tens_comp_tens, Hom.id_comp, Hom.tens_comp_tens, Hom.id_comp]

abbrev hallRight (w : Window) (d) :
    w.hall A.L d ⊗ₒ R ≅ₒ w.hall (A.right R).L d :=
  piTens _ _

theorem raw_right (w : Window) (d) :
    Sq (A.raw w d ⊗ₕ R.id) ((A.right R).raw w d)
      (assoc ..).hom (A.hallRight R w d).hom := by
  constructor
  apply Hom.pi_ext
  intro j
  have e : eval _ j ∘ₒ (A.hallRight R w d).hom = eval _ j ⊗ₕ R.id := eval_piTens ..
  rw [← Hom.assoc, ← Hom.assoc (eval ..) (A.hallRight R w d).hom, e, Hom.tens_comp_tens,
    Hom.id_comp, raw, raw, Hom.eval_pi, Hom.eval_pi]
  split
  · exact A.row_right R w d _ _
  · rw [Hom.zero_comp, Hom.zero_tens]

theorem play_right (w : Window) (d d') (k) :
    Sq (w.play A.L d d' k ⊗ₕ R.id) (w.play (A.right R).L d d' k)
      (A.hallRight R w d).hom (A.hallRight R w d').hom := by
  constructor
  apply Hom.pi_ext
  intro j
  have e d : eval _ j ∘ₒ (A.hallRight R w d).hom = eval _ j ⊗ₕ R.id := eval_piTens ..
  unfold Window.play
  rw [← Hom.assoc, Hom.eval_piMap, Hom.assoc, e,
    ← Hom.assoc (eval ..), e, Hom.tens_comp_tens, Hom.eval_piMap]
  change (A.L.act _ _ _ ⊗ₕ R.id) ∘ₒ _ = _
  rw [Hom.tens_comp_tens]

omit [C.TensorFlat] in
/-- Square for right tensor passengers, after scaling. -/
theorem scale_sq {X Y X' Y' : C.Obj} {f : X ⟶ₒ Y} {g : X' ⟶ₒ Y'}
    {p q} (h : Sq (f ⊗ₕ R.id) g p q) (S : C.Obj) :
    Sq ((S.id ⊗ₕ f) ⊗ₕ R.id) (S.id ⊗ₕ g)
      (S.id ⊗ₕ p ∘ₒ (assoc ..).hom) (S.id ⊗ₕ q ∘ₒ (assoc ..).hom) :=
  (assoc_sq S.id f R.id).flip.horiz ((Sq.vid S.id).tens h)

theorem cmp_right (S : C.Obj) (w : Window) (d) :
    Sq (A.cmp S w d ⊗ₕ R.id) ((A.right R).cmp S w d)
      (assoc ..).hom
      (S.id ⊗ₕ (A.hallRight R w d).hom ∘ₒ (assoc ..).hom) := by
  let G := w.bank N
  have e : Sq ((assoc S G (X d)).hom ⊗ₕ R.id) (assoc S G (X d ⊗ₒ R)).hom
      (assoc ..).hom (S.id ⊗ₕ (assoc ..).hom ∘ₒ (assoc ..).hom) := by
    constructor
    rw [Hom.assoc, pentagon]
  have r := e.vert (scale_sq R (A.raw_right R w d) S)
  rw [Hom.tens_comp_tens, Hom.id_comp] at r
  exact r

end Anchor
end OAI.NumberTheory.BSD.Spin
