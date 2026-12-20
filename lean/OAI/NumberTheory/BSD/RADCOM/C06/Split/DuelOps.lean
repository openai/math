module
public import OAI.NumberTheory.BSD.RADCOM.C06.Split.Duel
public import OAI.NumberTheory.BSD.RADCOM.C06.Split.Integral
public import OAI.NumberTheory.BSD.RADCOM.C03.Slice.Tensor

/-!
# Padding and slicing duels
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Split
open Sheet Ob Arr Cut Coh Label MeasureTheory

variable {W : Coh} {G : Type} [MeasurableSpace G] {o : Root W G} [Group G]
  {s : Shore o} {d : Duel o} {P Q : W.C.Ob} {x y : W.G.Cut}

lemma Root.Valid.bundle (h : o.Valid) : W.Bundle o.A := h.neutral.bundle

lemma Duel.Valid.root (h : d.Valid) : o.Valid := h.left.root

@[simp, wt] lemma Shore.pad_B (s : Shore o) (P : W.C.Ob) : (s.pad P).B = P * s.B := rfl

namespace Duel
variable (d : Duel o)

@[simp] lemma padLeft_l : (d.padLeft P).l = d.l.pad P := rfl
@[simp] lemma padLeft_r : (d.padLeft P).r = d.r := rfl
@[simp] lemma padRight_l : (d.padRight P).l = d.l := rfl
@[simp] lemma padRight_r : (d.padRight P).r = d.r.pad P := rfl
@[simp] lemma pad_l : (d.pad P Q).l = d.l.pad P := rfl
@[simp] lemma pad_r : (d.pad P Q).r = d.r.pad Q := rfl

@[wt] lemma padLeft_l_B : (d.padLeft P).l.B = P * d.l.B := rfl
@[wt] lemma padLeft_r_B : (d.padLeft P).r.B = d.r.B := rfl
@[wt] lemma padRight_l_B : (d.padRight P).l.B = d.l.B := rfl
@[wt] lemma padRight_r_B : (d.padRight P).r.B = P * d.r.B := rfl
@[wt] lemma pad_l_B : (d.pad P Q).l.B = P * d.l.B := rfl
@[wt] lemma pad_r_B : (d.pad P Q).r.B = Q * d.r.B := rfl

end Duel

section
variable [W.Strict]

lemma Shore.pad_U (s : Shore o) (P : W.C.Ob) :
    (s.pad P).U.Same (s.U.insertFactor (gen P)) :=
  rehost_same _ (by wt)

lemma Duel.padLeft_V (d : Duel o) (P : W.C.Ob) :
    (d.padLeft P).V.Same (d.V.tensorLeft (gen P)) :=
  rehost_same _ (by wt)

lemma Duel.padRight_V (d : Duel o) (P : W.C.Ob) :
    (d.padRight P).V.Same (d.V.insertFactor (gen P)) :=
  rehost_same _ (by wt)

lemma Duel.law_padLeft (d : Duel o) (P : W.C.Ob) :
    o.game.law (d.padLeft P) = (W.r P).toNNReal • o.game.law d := by
  apply Subtype.ext
  exact (d.padLeft_V P).law_eq.trans (law_tensorLeft ..)

lemma Duel.law_padRight (d : Duel o) (P : W.C.Ob) :
    o.game.law (d.padRight P) = (W.r P).toNNReal • o.game.law d := by
  apply Subtype.ext
  exact (d.padRight_V P).law_eq.trans (law_insertFactor ..)

lemma Duel.law_pad (d : Duel o) (P Q : W.C.Ob) :
    o.game.law (d.pad P Q) = (W.r P * W.r Q).toNNReal • o.game.law d := by
  rw [pad, law_padLeft, law_padRight, Real.toNNReal_mul (W.r_nonneg _), mul_smul]

variable [MeasurableMul₂ G]

lemma Shore.Valid.pad (h : s.Valid) (p : W.Bundle P) : (s.pad P).Valid where
  root := h.root
  bundle := p.mul h.bundle
  integral := by
    have k := h.integral.insertFactor h.root.bundle p h.bundle
    rw [mul_assoc (G := W.C.Ob)] at k
    exact k.of_same (s.pad_U P)
  triangle := h.triangle.add₃ (gen P) (by wt) (s.pad_U P) (s.pad_U P)

lemma Duel.Valid.padLeft (h : d.Valid) (p : W.Bundle P) : (d.padLeft P).Valid where
  left := h.left.pad p
  right := h.right
  integral := by
    have k := h.integral.tensorLeft p
    rw [← mul_assoc (G := W.C.Ob)] at k
    exact k.of_same (d.padLeft_V P)
  triangle := h.triangle.add₂ (gen P) (by wt) (d.l.pad_U P) (d.padLeft_V P)

lemma Duel.Valid.padRight (h : d.Valid) (p : W.Bundle P) : (d.padRight P).Valid where
  left := h.left
  right := h.right.pad p
  integral := by
    have k := h.integral.insertFactor h.left.bundle p h.right.bundle
    rw [mul_assoc (G := W.C.Ob)] at k
    exact k.of_same (d.padRight_V P)
  triangle := h.triangle.add₃ (gen P) (by wt) (d.padRight_V P) (d.r.pad_U P)

lemma Duel.Valid.pad (h : d.Valid) (p : W.Bundle P) (q : W.Bundle Q) :
    (d.pad P Q).Valid :=
  (h.padRight q).padLeft p

omit [W.Strict] in
lemma Duel.Valid.stable [MeasurableInv G] (h : d.Valid) (hx : d.l.Inv x) (hy : d.r.Inv y) :
    d.V.Stable (x * y) :=
  h.triangle.stable_rect h.root.pos.ne' hx.reg.le hy.reg.le hx.stable hy.stable

end

namespace Shore

attribute [wt_fwd] Inv.reg

omit [Group G] in
lemma Inv.inf (h : s.Inv x) (k : s.Inv y) : s.Inv (x ⊓ y) := by
  refine ⟨h.reg.inf k.reg, ?_⟩
  rw [mul_inf_cut le_rfl h.reg.le k.reg.le]
  exact h.stable.inf k.stable

omit [Group G] in
lemma Inv.sup (h : s.Inv x) (k : s.Inv y) : s.Inv (x ⊔ y) := by
  refine ⟨h.reg.sup k.reg, ?_⟩
  rw [mul_sup_cut]
  exact h.stable.sup k.stable

lemma Valid.inv_bot (h : s.Valid) : s.Inv ⊥ :=
  ⟨h.bundle.reg_bot, by simpa using s.U.stable_bot⟩

lemma Valid.inv_full (h : s.Valid) : s.Inv (gen s.B).full :=
  ⟨h.bundle.reg_full, by rw [← full_mul]; exact s.U.stable_full⟩

omit [Group G] in
lemma eq_of_same {t : Shore o} (e : s.B = t.B) (h : s.U.Same t.U) : s = t := by
  obtain ⟨_, _⟩ := s; obtain ⟨_, _⟩ := t; cases e
  exact congrArg _ h.eq

variable [W.Strict]

lemma pad_pad (s : Shore o) (P Q : W.C.Ob) : (s.pad Q).pad P = s.pad (P * Q) := by
  apply eq_of_same (by wt)
  refine ((s.pad Q).pad_U P).trans (Same.trans ?_ (s.pad_U _).symm)
  rw [show gen (P*Q) = gen P * gen Q by wt]
  exact insert_assoc _ _ (by wt) (s.pad_U Q)

lemma Inv.pad (h : s.Inv x) (k : W.Reg P y) : (s.pad P).Inv (y*x) := by
  refine ⟨k.mul h.reg, Stable.of_same ?_ (s.pad_U P)⟩
  have e := (s.U.into_insert_left (gen P)).map_stable (h.stable.tensorLeft k.le)
  rwₒ [← mul_assoc y, map_mul_id, map_swap_mul, mul_assoc _ y] at e
  exact e

lemma Valid.inv_cut (h : s.Valid) (E : Set G) : (s.pad o.A).Inv (s.U.cut E) := by
  refine ⟨h.integral.reg _, Stable.of_same ?_ (s.pad_U o.A)⟩
  have g := h.triangle.isProd.commutes_right.symm.stable_cut E
  rw [(rehost_same _ (by wt)).cut_eq, cut_tensorLeft] at g
  exact g

lemma Valid.inv_map (h : s.Valid) {f : W.G.Arr} (hf : W.Integral P Q f)
    (hx : (s.pad P).Inv x) : (s.pad Q).Inv ((f * (gen s.B).id).map x) := by
  refine ⟨(hf.mul (W.integral_id h.bundle)).reg_map hx.reg, ?_⟩
  have ee : s.U.Intertwines s.U ((gen o.A).id * (gen s.B).id) := by
    rw [← id_mul]; exact s.U.intertwines_id
  have hi := (ee.insertFactor (by wt) hf.on (by wt)).of_same (s.pad_U P) (s.pad_U Q)
  rwₒ [← map_id_mul (X := gen o.A), ← mul_assoc]
  exact hi.map_stable hx.stable

end Shore

variable {x' y' : W.G.Cut}

omit [Group G] in
/-- Invariant interval. -/
structure Shore.Window (s : Shore o) (x x' : W.G.Cut) : Prop where
  lo : s.Inv x
  hi : s.Inv x'
  le : x ≤ x'

omit [Group G] in
lemma Shore.Window.sat (i : s.Window x x') : W.Sat (W.slice s.B x x') :=
  i.lo.reg.slice i.hi.reg i.le

omit [Group G] in
lemma Shore.Window.low (i : s.Window x x') : (W.η.slice (W.slice s.B x x')).lo = x :=
  i.lo.reg.eta_lo_slice i.hi.reg i.le

omit [Group G] in
lemma Shore.Window.high (i : s.Window x x') : (W.η.slice (W.slice s.B x x')).hi = x' :=
  i.lo.reg.eta_hi_slice i.hi.reg i.le

lemma Shore.Valid.window (h : s.Valid) : s.Window ⊥ (gen s.B).full :=
  ⟨h.inv_bot, h.inv_full, bot_le⟩

variable [W.Strict] [MeasurableMul₂ G]

private lemma shoreSlice (h : s.Valid) (i : s.Window x x') :
    ∃ L : Label (gen o.A * gen (W.cell s.B x x')).End G,
      OnSlice ((gen o.A).whole * W.η.slice (W.slice s.B x x')) s.U L ∧
      Shore.Valid (o := o) ⟨W.cell s.B x x', L⟩ := by
  have v := valid_whole (gen o.A)
  have w := i.sat.eta
  obtain ⟨L, hL⟩ := exists_onSlice (L := s.U) (v.mul w) rfl rfl
    (by rw [w.lo_whole_mul, i.low]; exact i.lo.stable)
    (by rw [Slice.hi_mul, hi_whole, i.high]; exact i.hi.stable)
  refine ⟨L, hL, h.root, i.sat.obj, ?_, ?_⟩
  · have a := h.root.bundle.whole
    apply h.integral.slice (a.mul i.sat)
    rw [a.eta_mul i.sat, eta_whole]
    exact hL
  · refine h.triangle.slice v v w ?_ hL hL
    rw [← Slice.whole_mul]
    exact onSlice_whole _

omit [Group G] [MeasurableMul₂ G] in
lemma windows_low (i : d.l.Window x x') (j : d.r.Window y y') :
    (W.η.slice (W.slice d.l.B x x' * W.slice d.r.B y y')).lo = x*y' ⊔ x'*y := by
  rw [i.sat.eta_mul j.sat, i.sat.eta.lo_mul j.sat.eta, i.low, i.high, j.low, j.high]

omit [Group G] [MeasurableMul₂ G] in
lemma windows_high (i : d.l.Window x x') (j : d.r.Window y y') :
    (W.η.slice (W.slice d.l.B x x' * W.slice d.r.B y y')).hi = x'*y' := by
  rw [i.sat.eta_mul j.sat, Slice.hi_mul, i.high, j.high]

lemma Duel.Valid.slice [MeasurableInv G] (h : d.Valid)
    (i : d.l.Window x x') (j : d.r.Window y y') :
    ∃ e : Duel o, e.Valid ∧ e.l.B = W.cell d.l.B x x' ∧ e.r.B = W.cell d.r.B y y' ∧
      OnSlice (W.η.slice (W.slice d.l.B x x' * W.slice d.r.B y y')) d.V e.V := by
  obtain ⟨L, a, hL⟩ := shoreSlice h.left i
  obtain ⟨N, b, hN⟩ := shoreSlice h.right j
  have v := i.sat.mul j.sat
  have k := i.sat.eta_mul j.sat
  obtain ⟨M, c⟩ := exists_onSlice (L := d.V)
    (Y := gen (W.cell d.l.B x x') * gen (W.cell d.r.B y y'))
    v.eta (by rw [k]; rfl) (by rw [k]; rfl)
    (by rw [windows_low i j]; exact (h.stable i.lo j.hi).sup (h.stable i.hi j.lo))
    (by rw [windows_high i j]; exact h.stable i.hi j.hi)
  refine ⟨⟨⟨_, L⟩, ⟨_, N⟩, M⟩, ⟨hL, hN, h.integral.slice v c, ?_⟩, rfl, rfl, c⟩
  rw [k] at c
  exact h.triangle.slice (valid_whole (gen o.A)) i.sat.eta j.sat.eta a c b

end OAI.NumberTheory.BSD.RADCOM.Split
