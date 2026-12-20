module
public import OAI.NumberTheory.BSD.C10.Reactor.Reactor
public import OAI.NumberTheory.BSD.C10.Reactor.CubeAPI
import OAI.NumberTheory.BSD.C10.Reactor.Unary
import OAI.NumberTheory.BSD.C10.Reactor.Coat
import OAI.NumberTheory.BSD.C10.Reactor.FormTransport
import OAI.NumberTheory.BSD.C08.Slot.Action
import OAI.NumberTheory.BSD.C11.H.Spect.Script
import OAI.NumberTheory.BSD.C03.Slope.TiltFull
import OAI.NumberTheory.BSD.C03.Form.TensorMaps
import OAI.NumberTheory.BSD.C03.Slope.Law
import OAI.NumberTheory.ShaFiniteness.Flags.Push
import OAI.NumberTheory.BSD.Prob.Degree.Law

/-!
## Abstract two-level rectangles

A bookkeeping device for cubes.

* `Echo`: vertical degree together with spectrum data, read off
  in a specified horizontal realization.
* `Broadcast`: grid + slope laws on a rectangle.
* `Relay`: morphism from vertical to horizontal rectangle consisting
  of echoes, with broadcast law on the latter.

If vertical boxes are regular, one gets vertical grid, convolution of
the specified spectra on vertical regular intervals, and a pressure formula on joint
cells (corner to box).
-/

noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness MeasureTheory

namespace OAI.NumberTheory.BSD.C10
variable {L M N L' M' N' : Type*} [RankLat L] [RankLat M] [RankLat N]
  [RankLat L'] [RankLat M'] [RankLat N']

structure Echo (D : Degree L) (D' : Degree L') (i : L → L') (d : L → L → Law) : Prop where
  embed : Embed 1 i
  reg {a} : D.reg a → D'.reg (i a)
  deg {a} : D.reg a → D'.d (i a) = D.d a
  spec {a b} : a ≤ b → D.reg a → D.reg b → D'.lawBetween (i a) (i b) = d a b

theorem Echo.len_eq {D : Degree L} {D' : Degree L'} {i d}
    (h : Echo D D' i d) (a) : len (i a) = len a := by
  simpa using h.embed.len_eq a

theorem Horizontal.echo {ι : Type} [Fintype ι] {D : QDegree ι L}
    {W x i} {D' : Degree L'} (h : Horizontal D W x i D') :
    Echo (D.probe x) D' i (spectrum W x) where
  embed := h.embed
  reg ha := (h.agree _ ha).1
  deg ha := (h.agree _ ha).2
  spec hab ha hb := h.lawBetween ha hab hb

theorem neutral_cell_law {D : Degree L} (h : D.Neutral) {a b}
    (hab : a ≤ b) (ha : D.reg a) (hb : D.reg b) (ha0 : D.d a = 0) (hb0 : D.d b = 0) :
    D.lawBetween a b = (1 : Law).amp (len b - len a) :=
  Degree.lawBetween_eq_of_call <| funext fun _ => by
    rw [Law.call_amp _ (sub_nonneg.mpr (len_mono hab)), Law.call_one,
      h.callBetween hab ha hb ha0 hb0, mul_comm]

theorem Echo.neutral {D' : Degree L'} {i : L → L'}
    (h : D'.Neutral) (k : Embed 1 i)
    (r : ∀ a, D'.reg (i a)) (z : ∀ a, D'.d (i a) = 0) :
    Echo 0 D' i (fun a b => (1 : Law).amp (len b - len a)) where
  embed := k
  reg _ := r _
  deg _ := z _
  spec hab _ _ := by
    rw [neutral_cell_law h (k.mono hab) (r _) (r _) (z _) (z _), k.len_eq, k.len_eq]
    simp

structure Broadcast (R : Rect L M N) (D : Degree L) (E : Degree M) (F : Degree N) : Prop where
  dcl : D.Closed
  ecl : E.Closed
  fcl : F.Closed
  tilted : R.Tilted D E F

namespace Broadcast
variable {R : Rect L M N} {D : Degree L} {E : Degree M} {F : Degree N}
  (h : Broadcast R D E F)
include h

theorem grid : R.Grid D E F := h.tilted.grid h.dcl h.ecl h.fcl
theorem cell : R.CellConv D E F := h.tilted.cellConv h.dcl h.ecl h.fcl

variable {a b : L} {c d : M} (hab : a ≤ b) (hcd : c ≤ d)
  (ha : D.reg a) (hb : D.reg b) (hc : E.reg c) (hd : E.reg d)

include hab hcd ha hb hc hd

theorem pressure_left (t) (p : Penalty L) :
    F.pressureBetween (R.corner a b c d) (R.box b d) t (p.push R.left) =
      ∫ s, D.pressureBetween a b (t + s) p ∂(E.lawBetween c d).μ := by
  have cv := (h.tilted.penalize p 0).cellConv (h.dcl.penalize _) (h.ecl.penalize _)
    (h.fcl.penalize _) hab hcd ha hb hc hd
  rw [Rect.penalty_zero_right, Degree.penalize_zero] at cv
  unfold Degree.pressureBetween
  rw [← (h.fcl.penalize _).call_lawBetween (h.grid.reg_corner ha hb hc hd)
      (R.corner_le_box hab hcd) (h.grid.reg_box hb hd),
    cv, mul_comm, Law.call_mul,
    (h.dcl.penalize p).call_lawBetween ha hab hb]
  simp only [sub_eq_add_neg, neg_add]

theorem pressure_corner (t) (p : Penalty L) :
    F.pressureBetween (R.corner a b c d) (R.box b d) t
        (p.push (fun u => R.corner u b c d)) =
      ∫ s, D.pressureBetween a b (t + s) p ∂(E.lawBetween c d).μ := by
  rw [← h.pressure_left hab hcd ha hb hc hd]
  have := Fact.mk (R.corner_le_box hab hcd)
  simp only [F.pressureBetween_window (h.grid.reg_corner ha hb hc hd) (h.grid.reg_box hb hd),
    Penalty.window, Penalty.push_push]
  congr 1
  refine p.push_congr fun u _ => Subtype.ext ?_
  dsimp
  have lo : R.box b c ≤ R.corner a b c d := le_sup_right
  rw [Rect.corner, sup_assoc, sup_eq_right.mpr lo, sup_comm, sup_comm (R.left u),
    sup_inf_assoc_of_le _ Fact.out, sup_inf_assoc_of_le _ Fact.out,
    R.left_inf_box, ← R.box_inf, inf_idem]

end Broadcast

structure Relay (R : Rect L M N) (D : Degree L) (E : Degree M) (F : Degree N)
    (s : L → L → Law) (t : M → M → Law) (u : N → N → Law)
    (R' : Rect L' M' N') (D' : Degree L') (E' : Degree M') (F' : Degree N')
    (i : L → L') (j : M → M') (k : N → N') : Prop where
  left : Echo D D' i s
  right : Echo E E' j t
  total : Echo F F' k u
  box (a c) : k (R.box a c) = R'.box (i a) (j c)
  broadcast : Broadcast R' D' E' F'

namespace Relay

variable {R : Rect L M N} {D : Degree L} {E : Degree M} {F : Degree N}
  {s : L → L → Law} {t : M → M → Law} {u : N → N → Law}
  {R' : Rect L' M' N'} {D' : Degree L'} {E' : Degree M'} {F' : Degree N'}
  {i : L → L'} {j : M → M'} {k : N → N'}
  (h : Relay R D E F s t u R' D' E' F' i j k)
include h

theorem cyl_left (a) : k (R.left a) = R'.left (i a) := by
  rw [← Rect.box_top_right, h.box, h.right.embed.top, Rect.box_top_right]

theorem cyl_right (c) : k (R.right c) = R'.right (j c) := by
  rw [← Rect.box_top_left, h.box, h.left.embed.top, Rect.box_top_left]

theorem cross (a c) : k (R.cross a c) = R'.cross (i a) (j c) := by
  simp only [Rect.cross, h.total.embed.sup, h.cyl_left, h.cyl_right]

theorem corner (a b c d) :
    k (R.corner a b c d) = R'.corner (i a) (i b) (j c) (j d) := by
  simp only [Rect.corner, h.total.embed.sup, h.box]

theorem reg_box {a c} (ha : D.reg a) (hc : E.reg c) :
    F'.reg (k (R.box a c)) := by
  rw [h.box]
  exact h.broadcast.grid.reg_box (h.left.reg ha) (h.right.reg hc)

theorem grid (r : ∀ a c, D.reg a → E.reg c → F.reg (R.box a c)) :
    R.Grid D E F where
  reg_box ha hc := r _ _ ha hc
  d_box ha hc := by
    rw [← h.total.deg (r _ _ ha hc), h.box,
      h.broadcast.grid.d_box (h.left.reg ha) (h.right.reg hc),
      h.left.deg ha, h.right.deg hc, h.left.len_eq, h.right.len_eq]
  d_cross {a c} ha hc := by
    have l : F.reg (R.left a) := (R.box_top_right a) ▸ r _ _ ha E.reg_top
    have m : F.reg (R.right c) := (R.box_top_left c) ▸ r _ _ D.reg_top hc
    have n : F.reg (R.cross a c) := F.reg_sup l m
    rw [← h.total.deg (r _ _ ha hc), ← h.total.deg l, ← h.total.deg m, ← h.total.deg n,
      h.box, h.cross, h.cyl_left, h.cyl_right]
    exact h.broadcast.grid.d_cross (h.left.reg ha) (h.right.reg hc)

variable {a b : L} {c d : M}
  (hab : a ≤ b) (hcd : c ≤ d) (ha : D.reg a) (hb : D.reg b) (hc : E.reg c) (hd : E.reg d)
include hab hcd ha hb hc hd

theorem spectrum (g : R.Grid D E F) :
    u (R.corner a b c d) (R.box b d) = s a b * t c d := by
  rw [← h.total.spec (R.corner_le_box hab hcd) (g.reg_corner ha hb hc hd) (g.reg_box hb hd),
    h.corner, h.box, ← h.left.spec hab ha hb, ← h.right.spec hcd hc hd]
  exact h.broadcast.cell (h.left.embed.mono hab) (h.right.embed.mono hcd)
    (h.left.reg ha) (h.left.reg hb) (h.right.reg hc) (h.right.reg hd)

theorem pressure_corner (w) (p : Penalty L) :
    F'.pressureBetween (k (R.corner a b c d)) (k (R.box b d)) w
        ((p.push (fun x => R.corner x b c d)).push k) =
      ∫ r, D'.pressureBetween (i a) (i b) (w + r) (p.push i) ∂(t c d).μ := by
  rw [h.corner, h.box, ← h.right.spec hcd hc hd]
  simpa only [Penalty.push_push, h.corner] using
    h.broadcast.pressure_corner (h.left.embed.mono hab) (h.right.embed.mono hcd)
      (h.left.reg ha) (h.left.reg hb) (h.right.reg hc) (h.right.reg hd) w (p.push i)

end Relay
end OAI.NumberTheory.BSD.C10

end

/-! ## Relay from coats and the grid laws -/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.BSD OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.ShaFiniteness.Stage.AddFun

variable {C B : Stage} [C.Tensor] [B.Tensor] [B.TensorFlat] [B.TensorVol]
    (f : AddFun C B) [f.Monoidal]
    {X Y Z : C.Obj} (e : X ⊗ₒ Y ≅ₒ Z)

def rectImage : Rect (f.obj X).Cut (f.obj Y).Cut (f.obj Z).Cut :=
  rectOfIso (((f.tensIso X Y).symm.trans (f.mapIso e)).symm)

theorem rectImage_box [f.Exact] [C.TensorFlat] [C.TensorVol] (a b) :
    f.cut ((rectOfIso e.symm).box a b) = (f.rectImage e).box (f.cut a) (f.cut b) := by
  simp only [rectImage, rectOfIso_box, Iso.symm_symm, cut_map, f.cut_tens]
  rw [← Hom.comp_map]
  rfl

end OAI.NumberTheory.ShaFiniteness.Stage.AddFun

namespace OAI.NumberTheory.BSD

open C10

namespace AC.Form
variable {A : AC} [A.Tensor] [A.Tilted]

theorem tilted_tens {X Y : A.G.Obj} (L : A.Form X) (M : A.Form Y) :
    (X.rect Y).Tilted L.D M.D (L.tens M).D := by
  have eq := Bundle.form_D (L.bundle ⊗ᵦ M.bundle)
  simp only [Bundle.tens_form, bundle_form] at eq
  rw [eq]
  exact AC.Tilted.convolution L.bundle M.bundle

theorem tilted_tens_transport {X Y Z : A.G.Obj} (L : A.Form X) (M : A.Form Y)
    (e : X ⊗ₒ Y ≅ₒ Z) :
    (rectOfIso e.symm).Tilted L.D M.D ((L.tens M).transport e).D := by
  have crop := crops_transport ((L.tens M).transport e) e.symm
  rw [transport_transport_symm] at crop
  refine (tilted_tens L M).copy ?_ ?_ crop (i := id) (j := id) rfl rfl rfl rfl ?_
  · exact Degree.Crops.refl _
  · exact Degree.Crops.refl _
  · intro a b
    rw [rectOfIso_box, Iso.symm_symm]
    exact e.symm_hom_map _

theorem broadcast_tensAlong {C : Stage} [C.Tensor]
    (f : AddFun C A.G) [f.Monoidal] {X Y Z : C.Obj} (e : X ⊗ₒ Y ≅ₒ Z)
    {L : A.Form (f.obj X)} {M : A.Form (f.obj Y)} {N : A.Form (f.obj Z)}
    (h : (tensAlong f L M).transport (f.mapIso e) = N) :
    Broadcast (f.rectImage e) L.D M.D N.D := by
  have t : (f.rectImage e).Tilted L.D M.D N.D := by
    rw [← h, tensAlong, ← transport_trans]
    exact tilted_tens_transport L M _
  exact ⟨L.closed_D, M.closed_D, N.closed_D, t⟩

end AC.Form

namespace C10.Carrier.Reactor.Works

variable {L M : Stage} [L.Tensor] [M.Tensor] [M.Full]
  {A : AC} [A.Tensor] [A.Tilted]
  {P : Carrier L M} {f : AddFun M A.G} [f.Monoidal] [f.Exact]
  {R : P.Reactor f} {π : P.Profile}
  (h : R.Works π)
  [M.TensorFlat] [M.TensorVol]
  (o : P.Ops)
  (I J : Idx) [Nonempty I] [Nonempty J]
  (E T : L.Obj)
include h

section block

private theorem relay (x : QCol I) (y : QCol J) :
    Relay (P.blk I J E T)
      ((π.D I E).probe x)
      ((π.D J T).probe y)
      ((π.D (I.sum J) (E ⊗ₒ T)).probe (Matrix.fromRows x y))
      (π.spectrum I E x) (π.spectrum J T y)
      (π.spectrum (I.sum J) (E ⊗ₒ T) (Matrix.fromRows x y))
      (f.rectImage (P.block I J E T))
      (R.coat I E x).D
      (R.coat J T y).D
      (R.coat (I.sum J) (E ⊗ₒ T) (Matrix.fromRows x y)).D
      f.cut f.cut f.cut where
  left := (h.horizontal ..).echo
  right := (h.horizontal ..).echo
  total := (h.horizontal ..).echo
  box := f.rectImage_box _
  broadcast := AC.Form.broadcast_tensAlong f _ (h.toValid.coat_block ..)

private theorem reg_box {a c} (ha : (π.D I E).reg a) (hc : (π.D J T).reg c)
    (vis : π.Visible _ _ ((P.blk I J E T).box a c)) :
    (π.D _ _).reg ((P.blk I J E T).box a c) := by
  refine h.regular _ _ vis fun z => ?_
  have split : ∃ x : QCol I, ∃ y : QCol J, z = Matrix.fromRows x y :=
    ⟨z.submatrix Sum.inl id, z.submatrix Sum.inr id, by ext (i|j) k <;> rfl⟩
  obtain ⟨x,y,rfl⟩ := split
  exact (h.relay I J E T x y).reg_box ha hc

include o

theorem grid (x : QCol I) (y : QCol J) :
    (P.blk I J E T).Grid ((π.D I E).probe x) ((π.D J T).probe y)
      ((π.D (I.sum J) (E ⊗ₒ T)).probe (Matrix.fromRows x y)) := by
  refine (h.relay I J E T x y).grid fun a c ha hc => ?_
  rw [Rect.box_eq_inf, ← Rect.box_top_right, ← Rect.box_top_left]
  refine Degree.reg_inf _
    (h.reg_box I J E T ha (QDegree.reg_top _) ?_)
    (h.reg_box I J E T (QDegree.reg_top _) hc ?_)
  · have v := h.visible_slot I (I.sum J) .inl (Slot.left E T) (π.visible ha)
    rw [o.slot_block_left, Slot.comp_cut, Slot.iso_cut, Slot.left_cut] at v
    rw [blk, rectOfIso_box, Iso.symm_symm]
    exact v
  · have v := h.visible_slot J (I.sum J) .inr (Slot.right E T) (π.visible hc)
    rw [o.slot_block_right, Slot.comp_cut, Slot.iso_cut, Slot.right_cut] at v
    rw [blk, rectOfIso_box, Iso.symm_symm]
    exact v

variable (x : QCol I) (y : QCol J) {a b c d}
  (hab : a ≤ b) (hcd : c ≤ d)
  (ha : (π.D I E).reg a) (hb : (π.D I E).reg b)
  (hc : (π.D J T).reg c) (hd : (π.D J T).reg d)
include hab hcd ha hb hc hd

theorem spectrum_block :
    π.spectrum (I.sum J) (E ⊗ₒ T) (Matrix.fromRows x y)
        ((P.blk I J E T).corner a b c d) ((P.blk I J E T).box b d) =
      π.spectrum I E x a b * π.spectrum J T y c d :=
  (h.relay I J E T x y).spectrum hab hcd ha hb hc hd (h.grid o ..)

open MeasureTheory in
theorem WOn_block (t : ℝ) (p : Penalty (P.cube I E).Cut)
    (hp : ∀ u ∈ p, (π.D I E).reg u) :
    π.WOn (I.sum J) (E ⊗ₒ T) (Matrix.fromRows x y)
        ((P.blk I J E T).corner a b c d) ((P.blk I J E T).box b d) t
        (p.push (fun u => (P.blk I J E T).corner u b c d)) =
      ∫ s, π.WOn I E x a b (t + s) p ∂(π.spectrum J T y c d).μ := by
  have g := h.grid o I J E T x y
  rw [h.WOn_eq _ (g.reg_corner ha hb hc hd) ((P.blk I J E T).corner_le_box hab hcd)
      (g.reg_box hb hd),
    (h.relay I J E T x y).pressure_corner hab hcd ha hb hc hd]
  · exact integral_congr_ae (Filter.Eventually.of_forall fun _ => (h.WOn_eq x ha hab hb _ p hp).symm)
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := (p.mem_push ..).mp hv
    exact g.reg_corner (hp u hu) hb hc hd

end block

section boost
variable [L.Full] [P.Good] [f.Vol]

omit [A.Tilted] [M.TensorFlat] [M.TensorVol] in
private theorem coeff_echo :
    Echo (0 : Degree T.Cut) (R.coeff T).D (fun c => f.cut (P.F.cut c))
      (fun c d => (1 : Law).amp (len d - len c)) := by
  have z (c) : (R.coeff T).D.extd (f.cut (P.F.cut c)) = 0 := h.coeff_deg T c
  have r (c) : (R.coeff T).D.reg (f.cut (P.F.cut c)) := by
    rw [← Degree.extd_ne_bot, z]
    exact WithBot.coe_ne_bot
  refine Echo.neutral ((R.coeff T).neutral_D.mpr (h.coeff_neutral T)) ?_ r ?_
  · exact {
      nonneg := zero_le_one
      top := by simp
      mono := f.cut_mono.comp P.F.cut_mono
      len_eq := by simp
      inf := by simp }
  · intro c
    rw [← WithBot.coe_eq_coe, ← Degree.extd_eq _ (r c), z]
    rfl

private theorem relay_boost (x : QCol I) :
    Relay (P.bst I E T)
      ((π.D I E).probe x) 0 ((π.D I (E ⊗ₒ T)).probe x)
      (π.spectrum I E x) (fun c d => (1 : Law).amp (len d - len c))
      (π.spectrum I (E ⊗ₒ T) x)
      (f.rectImage (P.boost I E T))
      (R.coat I E x).D (R.coeff T).D (R.coat I (E ⊗ₒ T) x).D
      f.cut (fun c => f.cut (P.F.cut c)) f.cut where
  left := (h.horizontal ..).echo
  right := h.coeff_echo T
  total := (h.horizontal ..).echo
  box a c := f.rectImage_box _ a (P.F.cut c)
  broadcast := AC.Form.broadcast_tensAlong f _ (h.toValid.coat_boost ..)

omit h [L.Full] [M.Full] [Nonempty I] in
private theorem bst_box (a c) :
    (P.bst I E T).box a c =
      (P.boost I E T).hom.map (a ⊗ₛ P.F.cut c) := by
  simp [bst]

include o

private theorem boost_top_reg {a} (ha : (π.D I E).reg a) :
    (π.D I (E ⊗ₒ T)).reg ((P.bst I E T).box a ⊤) := by
  refine h.regular _ _ ?_ fun x => (h.relay_boost I E T x).reg_box ha trivial
  have v := h.visible_slot I I (.refl _) (Slot.left E T) (π.visible ha)
  rw [o.slot_boost, Slot.comp_cut, Slot.iso_cut, Slot.left_cut] at v
  rw [bst_box, AddFun.cut_top]
  exact v

theorem grid_boost (x : QCol I) :
    (P.bst I E T).Grid ((π.D I E).probe x) 0 ((π.D I (E ⊗ₒ T)).probe x) := by
  refine (h.relay_boost I E T x).grid fun a c ha _ => ?_
  have r := h.reg_map I (E.id ⊗ₕ c.incl) (h.boost_top_reg o I E _ ha)
  rw [bst_box, AddFun.cut_top, ← Hom.comp_map, o.boost_natural,
    Hom.comp_map, Hom.map_tens, P.map_id, Hom.id_map,
    Hom.map_top, ← AddFun.cut_range, Cut.range_incl] at r
  rw [bst_box]
  exact r

theorem spectrum_boost (x : QCol I) {a b c d} (hab : a ≤ b) (hcd : c ≤ d)
    (ha : (π.D I E).reg a) (hb : (π.D I E).reg b) :
    π.spectrum I (E ⊗ₒ T) x ((P.bst I E T).corner a b c d) ((P.bst I E T).box b d) =
      (π.spectrum I E x a b).amp (len d - len c) := by
  rw [(h.relay_boost I E T x).spectrum hab hcd ha hb trivial trivial (h.grid_boost o ..),
    Law.amp, Law.amp, mul_smul_comm, mul_one]

end boost

end C10.Carrier.Reactor.Works
end OAI.NumberTheory.BSD

end

/-! ## Putting it together -/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD
open HeckeWeil.AR ShaFiniteness Stage Obj

section

open scoped RealInnerProductSpace Matrix.Norms.Frobenius

variable {ι κ : Type} [Fintype ι] [Fintype κ]

private theorem inner_block (A B : QHerm ι) (C D : QHerm κ) :
    ⟪A.block 0 C, B.block 0 D⟫ = ⟪A,B⟫ + ⟪C,D⟫ := by
  rw [← QHerm.inner_m, ← QHerm.inner_m A, ← QHerm.inner_m C]
  simp [Matrix.frobenius_inner, Fintype.sum_sum_type]

private theorem grid_scalar {L M N : Type*} [RankLat L] [RankLat M] [RankLat N]
    {D : QDegree ι L} {E : QDegree κ M} {F : QDegree (ι ⊕ κ) N}
    {R : Rect L M N} (h : R.QGrid D E F)
    (X : QHerm ι) (Y : QHerm κ) (hX hY hZ) :
    R.Grid (D.scalar X hX) (E.scalar Y hY) (F.scalar (X.block 0 Y) hZ) where
  reg_box ha hb := h.reg_box ha hb
  d_box ha hb := by
    rw [QDegree.d_scalar, h.d_box ha hb, inner_block,
      real_inner_smul_left, real_inner_smul_left, mul_comm]
    rfl
  d_cross {a b} ha hb := by
    have hh : F.d (R.cross a b) =
        F.d (R.left a) + F.d (R.right b) - F.d (R.box a b) := by
      apply QHerm.ext_eval
      intro z
      rw [← Matrix.fromRows_toRows z, QHerm.eval_sub, QHerm.eval_add]
      simpa only [QDegree.d_probe] using
        (h (Matrix.toRows₁ z) (Matrix.toRows₂ z)).d_cross ha hb
    simp only [QDegree.d_scalar, hh, inner_sub_left, inner_add_left]

end

namespace C10.Carrier.Reactor.Works

variable {L M : Stage} [L.Tensor] [M.Tensor] [M.Full]
  {A : AC} [A.Tensor] [A.Tilted]
  {P : Carrier L M} {f : AddFun M A.G} [f.Monoidal] [f.Exact] [f.Vol]
  {R : P.Reactor f} {π : P.Profile} (h : R.Works π)
  [M.TensorVol] [P.Good]
include h

omit [f.Exact] in
private theorem spectrum_whole (I : Idx) [Nonempty I] (E : L.Obj) (x : QCol I) :
    π.spectrum I E x ⊥ ⊤ = (1 : Law).amp E.vol := by
  have hn := (R.coat I E x).neutral_D.mpr (h.toValid.coat_neutral I E x)
  rw [h.spectrum_eq x (QDegree.reg_bot _) bot_le (QDegree.reg_top _),
    f.cut_bot, f.cut_top,
    neutral_cell_law hn bot_le (Degree.reg_bot _) (Degree.reg_top _) (Degree.d_bot _) hn.top]
  rw [len_bot, sub_zero]
  exact congrArg (1 : Law).amp ((f.vol_obj _).trans (P.vol_cube I E))

variable [M.TensorFlat] [L.Full]

private theorem result (o : P.Ops) : π.Good where
  toRegular := h.toRegular
  chart_exists I := h.chart_exists I
  reg_map I := h.reg_map I
  reg_comap I := h.reg_comap I
  reg_mapIso I _ _ _ g U := by
    rw [← o.braid_refl]
    exact h.reg_braid o ..
  d_mapIso I _ _ _ g U := by
    rw [← o.braid_refl]
    exact QHerm.ext_eval fun x => h.d_braid o I I (.refl _) g x U
  reg_braid I J _ _ e := h.reg_braid o I J e
  d_braid I J _ _ e := h.d_braid o I J e
  reg_pi I := h.reg_pi I
  d_pi I := h.d_pi I
  grid := h.grid o
  grid_left I J _ _ E T X hX hZ := grid_scalar (h.grid o I J E T) X 0 hX le_rfl hZ
  grid_boost I _ E T := h.grid_boost o I E T
  W_braid I J _ _ e := h.W_braid o I J e
  WOn_braid I J _ _ e := h.WOn_braid o I J e
  spectrum_braid I J _ _ e := h.spectrum_braid o I J e
  WOn_mapIso I _ _ _ g x _ _ hab ha hb t p hp := by
    rw [← o.braid_refl]
    exact h.WOn_braid o I I (.refl _) g x hab ha hb t p hp
  spectrum_mapIso I _ _ _ g x _ _ hab ha hb := by
    rw [← o.braid_refl]
    exact h.spectrum_braid o I I (.refl _) g x hab ha hb
  spectrum_pi I := h.spectrum_pi I
  spectrum_whole := h.spectrum_whole
  spectrum_block := h.spectrum_block o
  spectrum_boost I _ E T := h.spectrum_boost o I E T
  WOn_block I J _ _ E T x y _ _ _ _ hab hcd ha hb hc hd t p hp _ :=
    h.WOn_block o I J E T x y hab hcd ha hb hc hd t p hp

end C10.Carrier.Reactor.Works

namespace C10

public theorem reactorAPI [CubeAPI] : ReactorAPI where
  good h := h.result (Carrier.ops _)

end C10
end OAI.NumberTheory.BSD
