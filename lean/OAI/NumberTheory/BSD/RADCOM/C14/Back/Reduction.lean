module
public import OAI.NumberTheory.BSD.RADCOM.C14.Back.Generic
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Saturation

/-! Basic operations on dual local intervals. See also Local for the
service exposing the heavier laws. -/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Place
open Sheet Ob Arr Cut OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} (v : W.Place) (h : ℝ)
variable {A B : W.C.Ob} {f g : W.C.Back.Arr}

/-! ### Reduction on arrows -/

@[simp] theorem front_bred (A) : (v.bred h A).front = v.red h A :=
  Ob.front_back _

@[simp] theorem front_bredArr (f) : (v.bredArr h f).front = v.redArr h f.front :=
  Arr.front_back _

@[simp] theorem bredArr_back (f) : v.bredArr h f.back = (v.redArr h f).back := by
  rw [bredArr, Arr.front_back]

theorem bar_le [BackAPI] (A X) : v.bar h A X ≤ (v.bred h A).full :=
  perp_le ..

attribute [wt] bar_le

variable [BackAPI]

theorem bred_eq (A) : v.bred h A = (v.tape h).back * A.back :=
  Ob.back_mul ..

theorem bred_mul_right (A B) : v.bred h (A*B) = v.bred h A * B.back := by
  rw [bred_eq, Ob.back_mul, ← mul_assoc, ← bred_eq]

theorem bredArr_eq (f) : v.bredArr h f = (v.tape h).back.id * f := by
  rw [bredArr, redArr, Arr.back_mul, back_id, Arr.back_front]

@[simp, wt] theorem src_bredArr (f) : (v.bredArr h f).src = v.bred h f.src.front := by
  rw [bredArr_eq, bred_eq, src_mul, src_id, Ob.back_front]

@[simp, wt] theorem tgt_bredArr (f) : (v.bredArr h f).tgt = v.bred h f.tgt.front := by
  rw [bredArr_eq, bred_eq, tgt_mul, tgt_id, Ob.back_front]

theorem bredArr_on (hf : f :ₒ A.back ⟶ B.back) :
    v.bredArr h f :ₒ v.bred h A ⟶ v.bred h B := by wt

theorem bredArr_id (A) : v.bredArr h A.back.id = (v.bred h A).id := by
  rw [bredArr_eq, bred_eq, id_mul]

theorem bredArr_comp (mid : f.tgt = g.src) :
    v.bredArr h (g ⊚ f) = v.bredArr h g ⊚ v.bredArr h f := by
  rw [bredArr_eq, bredArr_eq, bredArr_eq, id_mul_comp _ mid]

theorem bredArr_mul_right (f g) :
    v.bredArr h (f * g) = v.bredArr h f * g := by
  rw [bredArr_eq, bredArr_eq, mul_assoc]

@[wt] theorem mono_bredArr (m : f.Mono) : (v.bredArr h f).Mono := by
  rw [bredArr_eq]
  exact (mono_id _).rmul m

@[wt] theorem iso_bredArr (i : f.Iso) : (v.bredArr h f).Iso := by
  rw [bredArr_eq]; wt

theorem exact_bredArr (p : Exact f g) (m : f.Mono) :
    Exact (v.bredArr h f) (v.bredArr h g) := by
  rw [bredArr_eq, bredArr_eq]
  exact p.id_mul_of_back_mono m _

theorem bredArr_zero (A B) :
    v.bredArr h (A.back.zero B.back) = (v.bred h A).zero (v.bred h B) := by
  simp [bred_eq, bredArr_eq]

theorem bredArr_add (p : f.Par g) :
    v.bredArr h (f + g) = v.bredArr h f + v.bredArr h g := by
  rw [bredArr_eq, bredArr_eq, bredArr_eq, mul_add_arr _ p]

/-! ### Line -/

variable {U V : W.C.Back.Cut}

omit [BackAPI] in
@[simp] theorem front_bline (s) : (v.bline s).front = v.line (-s) := Ob.front_back _

@[simp, wt] theorem bline_zero : v.bline 0 = 1 := by
  rw [bline, neg_zero, v.zero, Ob.back_one]

theorem bline_add (s t) : v.bline (s+t) = v.bline s * v.bline t := by
  rw [bline, neg_add, v.add, Ob.back_mul, bline, bline]

@[wt] theorem flat_bline (s) : (v.bline s).Flat :=
  (v.isLine (-s)).bundle.flat.back

@[simp, wt] theorem bline_mul_neg (s) : v.bline s * v.bline (-s) = 1 := by
  rw [← bline_add, add_neg_cancel, bline_zero]

@[simp, wt] theorem bline_neg_mul (s) : v.bline (-s) * v.bline s = 1 := by
  rw [← bline_add, neg_add_cancel, bline_zero]

variable {D : W.C.Back.Ob}

@[simp, wt] theorem bline_mul_neg_mul (s D) :
    v.bline s * (v.bline (-s) * D) = D := by
  rw [← mul_assoc, bline_mul_neg, one_mul]

@[simp, wt] theorem bline_neg_mul_mul (s D) :
    v.bline (-s) * (v.bline s * D) = D := by
  rw [← mul_assoc, bline_neg_mul, one_mul]

theorem bline_rmul_neg_rmul (s) (hu : U ≤ D.full) :
    (v.bline s).full ⊛ ((v.bline (-s)).full ⊛ U) = U := by
  rw [← rmul_assoc le_rfl le_rfl hu, full_rmul_full, bline_mul_neg, one_rmul hu]

theorem bline_neg_rmul_rmul (s) (hu : U ≤ D.full) :
    (v.bline (-s)).full ⊛ ((v.bline s).full ⊛ U) = U := by
  rw [← rmul_assoc le_rfl le_rfl hu, full_rmul_full, bline_neg_mul, one_rmul hu]

theorem bmass_bline_rmul (s) (a : W.Tor A) (hu : U ≤ A.back.full) :
    W.bmass ((v.bline s).full ⊛ U) = W.bmass U := by
  rw [bline, a.bmass_full_rmul (v.isLine _).bundle hu, r, (v.isLine _).eta, rk_one, one_mul]

/-! ### Extended specialization -/

namespace Extended

variable {v h} {X Y : W.G.Back.Cut}

theorem orth_bar (e : v.Extended) (hh : 0 ≤ h) (x : W.BHost A X) :
    (v.red h A).orth (v.bar h A X) = v.spec h A ((W.η.ob A).orth X) :=
  orth_perp (e.spec_le hh x.host)

theorem map_bar (e : v.Extended) (hh : 0 ≤ h)
    (x : W.BHost A X) (y : W.BHost B Y) (hf : f :ₒ A.back ⟶ B.back)
    (l : (W.Harr f).map X ≤ Y) :
    (v.bredArr h f).map (v.bar h A X) ≤ v.bar h B Y := by
  have t : v.redArr h f.front :ₒ v.red h B ⟶ v.red h A := by
    unfold redArr red; wt
  have u : W.η.arr f.front :ₒ W.η.ob B ⟶ W.η.ob A := by wt
  rw [bredArr, bar, bar, t.back_map_le_iff]
  exact e.map_spec hh y.host x.host hf.front_eq ((u.map_le_orth_iff ..).mpr l)

theorem bar_mono (e : v.Extended) (hh : 0 ≤ h)
    (y : W.BHost A Y) (l : X ≤ Y) : v.bar h A X ≤ v.bar h A Y := by
  have x : W.BHost A X := ⟨y.bundle, l.trans y.le⟩
  have p : (W.Harr A.back.id).map X ≤ Y := by
    rw [Harr_id, map_id, inf_of_le_left x.le]
    exact l
  have q := e.map_bar hh x y (by wt) p
  rwa [bredArr_id, map_id, inf_of_le_left (bar_le ..)] at q

end Extended

/-! ### Regular specialization -/

variable {h} {X : W.G.Back.Cut}

theorem bar_bot (hh : 0 ≤ h) (a : W.Bundle A) : v.bar h A ⊥ = ⊥ := by
  rw [bar, orth_bot, v.spec_reg hh a.reg_full, W.sat_full, ← full_mul]
  exact perp_full _

theorem bar_full (hh : 0 ≤ h) (a : W.Bundle A) :
    v.bar h A (W.H A).full = (v.bred h A).full := by
  rw [bar, orth_full_H, v.spec_reg hh a.reg_bot, a.sat_bot, mul_bot_cut, perp_bot, bred]

theorem ker_bredArr_bproj (hh : 0 ≤ h) (x : W.Regular A X) :
    (v.bredArr h (W.bproj A X)).ker = v.bar h A X := by
  rw [bproj, bredArr_back, ← perp_im, bar, v.spec_reg hh x.reg,
    redArr, im_mul, im_id, inc, im_incl x.reg.sat_le, tgt_mul, tgt_id, tgt_incl]
  rfl

theorem im_bredArr_binc (hh : 0 ≤ h) (x : W.Regular A X) :
    (v.bredArr h (W.binc A X)).im = v.bar h A X := by
  rw [(v.exact_bredArr h (W.shortExact_binc A X).toExact (by wt)).eq,
    v.ker_bredArr_bproj hh x]

end OAI.NumberTheory.BSD.RADCOM.Coh.Place
