module

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time.Post
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.QuotConc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Box.Table
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time.Exposure
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.RectRep

/-!
# Punching a rectangular table on a marked slot
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time

open _root_.CategoryTheory CategoryTheory Limits P2 Log SharedCat
open scoped Classical

variable {C : Context} {W : WX C}

namespace Die

abbrev board (d : W.I → W.P) : W.α → C.R.Rect := C.R.frectBox W.b W.scalarAxes d

abbrev coord (i : W.α) (x : W.I) := (W.scalarAxes i).k x


variable {X : Scene W W.vp} {d : W.I → W.P} {x y : W.I}

lemma hit (i x) : board d i (coord i x) = d x i := Box.window_hit ..

structure Stamp (X : Scene W W.vp) (d : W.I → W.P) (x : W.I) where
  a : Marker W.b.u
  kill : QSlot.Killed X (a.atCut x)
  fit : mass (d x) = mass a.pole

namespace Stamp

variable (s : Stamp X d x) (i : W.α) (t : Tile)

def bar (j : t.Mark) : Cut Pole := ⟨(t.zone j).cut (s.a i), (t.zone j).cut_nonneg (s.a.nonneg i)⟩

lemma step (j) (z) : (s.bar i t j).val (.inr z) =
    if t.code z.t = j then s.a i (.inr z) else 0 :=
  (Zone.cut_inr ..).trans (if_congr Iff.rfl rfl rfl)

lemma sum : ∑ j, (s.bar i t j).val = s.a i := by
  ext (p|z)
  · simp [bar,s.a.anchor i p]
  simp [step]

def mesh : Box.Mesh (mass (s.a i)) where
  α := t.Mark
  cell := s.bar i t
  separate := by
    rintro j k h (p|z)
    · exact Or.inl (Zone.cut_inl ..)
    · by_cases n : t.code z.t = j <;> simp [step,n,h]
  widths := by simp only [← Pole.mass_eq_width, ← map_sum, s.sum]

lemma wide : (board d i (coord i x)).width = mass (s.a i) := by
  rw [hit]
  exact congrArg (fun z : Ctrl W.b.u ℝ => z i) s.fit

abbrev minus (j) := s.a.cut fun _ => (t.zone j)ᶜ

lemma rest (j) : ((s.mesh i t).rest j).val = s.minus t j i := by
  have e := congrArg Subtype.val ((s.mesh i t).cell_rest j)
  rw [Nonneg.coe_add, Box.Mesh.part, Box.val_sum] at e
  exact add_left_cancel (e.trans ((s.sum i t).trans ((t.zone j).cut_compl (s.a.anchor i)).symm))

def less (j) := d - (fun z => @ite _ (z = x) (Classical.propDecidable _) (s.minus t j).pole 0)

lemma pay (j) :
    LegTwist.rectangle (s.less t j) + ((s.minus t j).atCut x).val =
      LegTwist.rectangle d := by
  rw [less,map_sub]
  exact sub_add_cancel (LegTwist.rectangle d : W.T) ((s.minus t j).atCut x).val

lemma less_le (j) : s.less t j ≤ d := by
  apply sub_le_self
  intro z
  dsimp only
  split
  · exact (s.minus t j).pole_nonneg
  · exact le_rfl

lemma less_wide (h : W.wideRect d) (j) : W.wideRect (s.less t j) := by
  intro z
  obtain rfl|n := eq_or_ne z x
  · simp only [less,Pi.sub_apply,↓reduceIte,map_sub,s.fit]
    exact sub_nonneg.mpr (mass.monotone' (Marker.cut_le _ _))
  · simpa [less,n] using h z

abbrev row (j) := (s.mesh i t).area (board d i) (coord i x) j

lemma cut_down (j) : s.row i t j ≤ board (s.less t j) i := by
  let h := (s.mesh i t).rise (board d i) (coord i x) j
  intro z
  obtain rfl|n := eq_or_ne z (coord i x)
  · rw [h.less,s.rest,hit,hit,less,Pi.sub_apply,ite_eq_left rfl]
    exact le_rfl
  rw [h.off' _ n]
  by_cases m : z ∈ Set.range (W.scalarAxes i).k
  · obtain ⟨y,rfl⟩ := m
    rw [hit,hit,less,Pi.sub_apply,ite_eq_right (ne_of_apply_ne (coord i) n),sub_zero]
  · unfold board Realization.frectBox Box.see
    rw [Box.window_miss _ _ m,Box.window_miss _ _ m]

end Stamp

lemma mono {e : W.I → W.P} (l : e ≤ d) (i) : board e i ≤ board d i :=
  Box.window_mono _ (fun x => l x i)


local notation:max "□" => LegTwist.rectangle
local notation "U" => W.unitTray.slot

variable {e : W.I → W.P}

abbrev card (h : W.wideRect d) : Snap U (□ d) (W.rectVP d) :=
  W.rectRep h

abbrev rise (l : e ≤ d) : (□ e : W.T) ⟶ □ d := homOfLE ((LegTwist.rectangle_le_rectangle ..).mpr l)

attribute [local instance 2000] Preorder.smallCategory

private lemma relay {P : Type*} [Category* P] {A B D E L S : P} {i : A ⟶ B}
    (a : D ≅ A) (b : E ≅ B) {s : D ≅ L} {t : E ≅ S}
    (j : D ⟶ E) {k : L ⟶ S}
    (h : j ≫ b.hom = a.hom ≫ i) (g : j ≫ t.hom = s.hom ≫ k) :
    i ≫ (b.symm ≪≫ t).hom = (a.symm ≪≫ s).hom ≫ k := by
  simp only [Iso.trans_hom,Iso.symm_hom]
  rw [Category.assoc,← cancel_epi a.hom,Iso.hom_inv_id_assoc,
    ← Category.assoc,← h,Category.assoc,Iso.hom_inv_id_assoc,g]

lemma up_vp (l : e ≤ d) (w : W.wideRect e) (h : W.wideRect d) :
    (card w).send (card h) ((Γ U).map (rise l)) =
      W.rectDeck.map (homOfLE l) := by
  rw [RepBy.send_eq]
  exact relay (W.scalar.app _) (W.scalar.app _) _
    (W.scalar.naturality ((Twist.rectangle_le_rectangle ..).mpr l))
    (C.R.frectIso_naturality W.b W.scalarAxes w h l)

lemma up (l : e ≤ d) (w : W.wideRect e) (h : W.wideRect d) (i) :
    ((card w).send (card h) ((Γ U).map (rise l))).raw i =
      Box.inc C.R.rectW (mono l i) := by rw [up_vp]; rfl

abbrev dye (X : Scene W W.vp) (x : W.I) (t : Tile) (j) :=
  paint X x (fun _ => t.zone j)

variable (c : MarkCRT X)
include c

lemma Stamp.lamp (s : Stamp X d x) (t : Tile) (j k) :
    (Γ X).map (rise (s.less_le t j)) ≫ (Γmap (dye X x t k)).app (□ d) =
      if j = k then (Γ X).map (rise (s.less_le t j)) else 0 := by
  rw [NatTrans.naturality]
  have f := (c.shade s.kill (fun _ => t.zone k)).sections
  by_cases n : j = k
  · subst k
    have g := (f.right _).eq_of_le (rise (s.less_le t j)) (s.pay t j).le
    rw [Preadditive.sub_comp,Category.id_comp] at g
    exact (sub_eq_zero.mp g).symm.trans (ite_eq_left rfl).symm
  rw [ite_eq_right n]
  refine (f.left _).eq_of_le _ (le_trans (add_le_add le_rfl ?_) (s.pay t j).le)
  exact s.a.atCut_cut x _ _ (fun _ _ e g => n (g.symm.trans e))

variable (h : W.wideRect d) {R : W.vp}
    (r : Snap X (LegTwist.rectangle d) R) (π : W.unitTray.slot ⟶ X) (i : W.α)

abbrev backdrop := (card h).photo r π

/-- Painting read from one row (or column) of the table. -/
lemma Stamp.read (s : Stamp X d x) (t : Tile) (j k : t.Mark)
    {F : C.R.Rect} (l : F ≤ board d i) (sm : F ≤ s.row i t j) :
    Box.inc C.R.rectW l ≫ (backdrop h r π).raw i ≫ (r.photo r (dye X x t k)).raw i =
      if j = k then Box.inc C.R.rectW l ≫ (backdrop h r π).raw i else 0 := by
  have v := s.less_le t j
  have w := s.less_wide t h j
  let p := (card w).send (card h) ((Γ U).map (rise v))
  have aux : p ≫ backdrop h r π ≫ r.photo r (dye X x t k) =
      if j = k then p ≫ backdrop h r π else 0 := by
    unfold p backdrop Snap.photo
    rw [← RepBy.send_comp, ← RepBy.send_comp,NatTrans.naturality_assoc, s.lamp c]
    split
    · rw [← RepBy.send_comp,NatTrans.naturality]
    · rw [comp_zero,RepBy.send_zero]
  rw [← Box.inc_trans _ (sm.trans (s.cut_down i t j)) (mono v i), ← up v w h]
  split at aux <;> rename_i n
  · rw [ite_eq_left n, Category.assoc, ← VP.Hom.raw_comp, ← VP.Hom.raw_comp, aux,
      VP.Hom.raw_comp,Category.assoc]
  · rw [ite_eq_right n, Category.assoc, ← VP.Hom.raw_comp, ← VP.Hom.raw_comp, aux,
      VP.Hom.raw_zero,comp_zero]

variable (a : Stamp X d x) (b : Stamp X d y) (n : x ≠ y)

include n in
def die (t : Tile) (u : Set t.Cell) : Box.Table (board d i) where
  x := coord i x
  y := coord i y
  distinct := (W.scalarAxes i).k.injective.ne n.symm
  width := _
  height := _
  hx := a.wide i
  hy := b.wide i
  a := a.mesh i t
  b := b.mesh i t
  onCell j k := (j,k) ∈ u


lemma commute (t : Tile) (u : Set t.Cell) :
    (backdrop h r π).raw i ≫ (r.photo r (flame X x y t u)).raw i =
      (die i a b n t u).op C.R.rectW ≫ (backdrop h r π).raw i := by
  let D := die i a b n t u
  apply D.detect C.R.rectW
  intro j k
  rw [← Category.assoc _ (D.op _),D.wire,
    flame,r.photo_sum,VP.Hom.raw_sum, Preadditive.comp_sum, Preadditive.comp_sum]
  let I := Box.inc C.R.rectW (D.le j k)
  let B := (backdrop h r π).raw i
  let f (p : t.Cell) := dye X y t p.2 ≫ dye X x t p.1
  have e (p : t.Cell) : I ≫ B ≫ (r.photo r (f p)).raw i =
      if ((j,k) : t.Cell) = p then I ≫ B else 0 := by
    dsimp only [f]
    rw [r.photo_comp r,VP.Hom.raw_comp,← Category.assoc B,← Category.assoc,
      b.read c h r π i t k p.2 _ (D.west j k)]
    split <;> rename_i q
    · rw [Category.assoc, a.read c h r π i t j p.1 _ (D.south j k)]
      simp [Prod.ext_iff,q]; rfl
    · simp [Prod.ext_iff,q]
  change (∑ p ∈ _, I ≫ B ≫ (r.photo r (f p)).raw i) = _
  simp_rw [e]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  split_ifs <;> first | rfl | contradiction | simp

def quality (W : WX C) : Quality W.vp W.α where
  good {A B} f := VP.Good A B (fun i => (f i).raw i)
  zero := by intro A B; exact VP.Good.zero
  add h k := h.add k
  pre a h := a.good.comp h
  post a h := h.comp a.good

include a b h n in
lemma wide [Epi ((Γmap π).app (□ d))]
    (t : W.α → Tile) (u : ∀ i, Set (t i).Cell) :
    (quality W).good (fun i => r.photo r (flame X x y (t i) (u i))) := by
  have : IsSplitEpi (backdrop h r π) := by unfold backdrop Snap.photo; infer_instance
  apply (quality W).cancel (backdrop h r π)
  dsimp only [quality]
  simp_rw [VP.Hom.raw_comp, fun i => commute c h r π i a b n (t i) (u i)]
  apply VP.Good.comp _ (backdrop h r π).good
  have v := W.rect_concrete d
  rw [VP.good_iff_concrete v v]
  exact Box.Table.good (C.R.frectFits W.b W.scalarAxes d).fast
    (fun i => die i a b n (t i) (u i))


open Filter

omit c

private lemma pad (width : Ctrl W.b.u ℝ) (h : 0 ≤ width) :
    ∃ a : Marker W.b.u, mass a.pole = width := by
  refine ⟨(Marker.band (.const _ 0) (.const _ 1)).scale width.expLin h, ?_⟩
  ext i
  change (width i • Pole.band 0 1).width = _
  simp

private lemma extend {a : Marker W.b.u} (k : QSlot.Killed X (a.atCut x))
    (w : mass a.pole ≤ mass (d x)) : Nonempty (Stamp X d x) := by
  obtain ⟨b,e⟩ := pad _ (sub_nonneg.mpr w)
  refine ⟨⟨a+b,k.mono (Marker.atCut_mono _ _ x (a.left b)),?_⟩⟩
  rw [Marker.pole_add,map_add,e,add_sub_cancel]

include c in
lemma assembledAux (onto : Quality.Onto π) (pm : IsPMat W.rays X)
    (mx : Marked X x) (my : Marked X y) (n : x ≠ y)
    (t : W.α → Tile) (u : ∀ i, Set (t i).Cell) :
    (quality W).good (fun i => r.photo r (flame X x y (t i) (u i))) := by
  obtain ⟨a,ka⟩ := mx
  obtain ⟨b,kb⟩ := my
  refine Quality.atSnap pm.toIsWeak r (fun j => ?_)
  have sizes v h := eventually_ge_atTop (h - mass (d v))
  filter_upwards [W.rays.eventually_high.mp onto (□ d) j,
    W.rays.eventually_high.mp pm.repr_high (□ d) j, eventually_ge_atTop 0,
    eventually_all.mpr (fun v => sizes v 0),sizes x (mass a.pole),sizes y (mass b.pole)] with
    z epi k hz w hx hy
  obtain ⟨p,e,hp⟩ := Crossing.bump_fat j z hz
  rw [e,← map_add] at epi k ⊢
  have bound v {m} (hm : m - mass (d v) ≤ z) : m ≤ mass ((d + p) v) := by
    rw [Pi.add_apply,map_add]
    exact sub_le_iff_le_add'.mp (hm.trans (hp v))
  obtain ⟨s⟩ := extend ka (bound x hx)
  obtain ⟨s'⟩ := extend kb (bound y hy)
  obtain ⟨S,⟨r'⟩⟩ := RepBy.exists_repBy k
  exact ⟨S,r',wide c (fun v => bound v (w v)) r' π s s' n t u⟩

lemma assembled_impl (t : W.Tray) (blank : t.Blank) (one : t.w = fun _ => 1)
    (c : MarkCRT t.slot) {x y} (mx : Marked t.slot x) (my : Marked t.slot y) (n : x ≠ y)
    {d : W.I → W.P} {R : W.vp} (r : Snap t.slot (LegTwist.rectangle d) R)
    (a : W.α → Tile) (u : ∀ i, Set (a i).Cell) :
    VP.Good R R (fun i => (r.photo r (flame t.slot x y (a i) (u i))).raw i) := by
  have h : ∃ π : W.unitTray.slot ⟶ t.slot, Quality.Onto π := by
    obtain ⟨w,ps⟩ := t
    change w = _ at one
    subst w
    exact ⟨WX.Tray.π (W := W) ⟨_,ps⟩,blank.regular.epi_high blank.ambient.conc_high⟩
  obtain ⟨π,k⟩ := h
  exact assembledAux c r π k blank.pm mx my n a u

end Die
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time
