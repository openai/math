module

public import OAI.NumberTheory.BSD.RADCOM.C14.NFlag.Action
public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.RectAPI
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Wt
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Reg

/-!
# Tensor products of normalized flags
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

variable {C : Sheet} [C.Tensor] [C.Rectangle] {X Y Z R : C.Ob}

namespace NC

def rect (h : X * Y = R) (a : NC X) (b : NC Y) : NC R :=
  ⟨a.val * b.val, by rw [← h, Ob.full_mul]; exact mul_le_mul' a.le b.le⟩

theorem val_rect (h : X * Y = R) (a : NC X) (b : NC Y) :
    (rect h a b).val = a.val * b.val := rfl

variable [C.Length] [C.Complete] [C.PureRects] [C.ProductLength]

theorem isRect (h : X * Y = R) : IsRect (rect h) where
  top := NC.ext (by simp [val_rect, ← h, Ob.full_mul])
  inf a a' b b' := NC.ext (Cut.mul_inf_mul_cut a.le a'.le b.le b'.le).symm
  len a b := by
    subst R
    rw [len_eq, len_eq, len_eq, val_rect, ProductLength.len_mul a.le b.le,
      Ob.rk_mul, div_mul_div_comm]

end NC

namespace NFlag

variable [C.Length] [C.Complete] [C.PureRects] [C.ProductLength]
  {U : C.Cut} {x y z w : C.NFlag}

open scoped unitInterval

theorem push_rr (X Y : C.Ob) :
    Push (total (NC Y)) (NC.rect (Eq.refl (X * Y)) · ⊤) (fun x => x.rr Y) :=
  .of_flag (NC.isRect rfl).embed_left (by
    intro x hx
    unfold rr
    subst X
    apply congrArg
    funext t
    rw [cut_at _ rfl]
    rfl)

theorem push_ll (X Y : C.Ob) :
    Push (total (NC X)) (NC.rect (Eq.refl (X * Y)) ⊤) (fun y => y.ll X) :=
  .of_flag (NC.isRect rfl).embed_right (by
    intro y hy
    unfold ll
    subst Y
    apply congrArg
    funext t
    rw [cut_at _ rfl]
    rfl)

theorem push_rr_one (X : C.Ob) (h : 0 < Y.rk) :
    Push 1 (NC.rect (Eq.refl (X * Y)) · ⊤) (fun x => x.rr Y) :=
  (NC.total_one h) ▸ push_rr X Y

theorem push_ll_one (h : 0 < X.rk) (Y : C.Ob) :
    Push 1 (NC.rect (Eq.refl (X * Y)) ⊤) (fun y => y.ll X) :=
  (NC.total_one h) ▸ push_ll X Y

theorem cut_rr (x : C.NFlag) (Y : C.Ob) (t : ℝ) :
    (x.rr Y).cut t = x.cut t * Y.full := by
  rw [(push_rr _ _).cut rfl, NC.val_rect, val_nc (cut_le ..), NC.val_top]

theorem cut_ll (y : C.NFlag) (X : C.Ob) (t : ℝ) :
    (y.ll X).cut t = X.full * y.cut t := by
  rw [(push_ll _ _).cut rfl, NC.val_rect, val_nc (cut_le ..), NC.val_top]

omit [C.PureRects] [C.ProductLength] in
theorem mul_def (x y : C.NFlag) : x * y = x.rr y.host + y.ll x.host := rfl

theorem valAt_mul (h : X * Y = R) (hx : x.host = X) (hy : y.host = Y) :
    (x * y).valAt R = rectF (NC.rect h) (x.valAt X) (y.valAt Y) := by
  subst X Y R
  rw [mul_def, valAt_add (host_rr ..), (push_rr _ _).valAt rfl, (push_ll _ _).valAt rfl]
  rfl

theorem anchor_mul (X : C.Ob) (a : ℝ) (y : C.NFlag) :
    X.anchor a * y = (y.ll X).shift a := by
  rw [mul_def, (push_rr _ _).anchor rfl]
  rwₒ [anchor_add, host_anchor]

theorem mul_anchor (x : C.NFlag) (Y : C.Ob) (a : ℝ) :
    x * Y.anchor a = (x.rr Y).shift a := by
  rw [mul_def, (push_ll _ _).anchor rfl]
  exact add_anchor rfl _

theorem ll_eq (X : C.Ob) (y : C.NFlag) : y.ll X = X.anchor 0 * y := by
  rw [anchor_mul, NFlag.shift_zero]

theorem rr_eq (x : C.NFlag) (Y : C.Ob) : x.rr Y = x * Y.anchor 0 := by
  rw [mul_anchor, NFlag.shift_zero]

@[simp] theorem ll_one (y : C.NFlag) : y.ll 1 = y :=
  ext (by wt) (fun _ => by rw [cut_ll, Ob.full_one, one_mul])

@[simp] theorem rr_one (x : C.NFlag) : x.rr 1 = x :=
  ext (by wt) (fun _ => by rw [cut_rr, Ob.full_one, mul_one])

theorem mul_assoc_flag (x y z : C.NFlag) : (x*y)*z = x*(y*z) := by
  let X := x.host; let Y := y.host; let Z := z.host
  have hx : x.host = X := rfl
  have hy : y.host = Y := rfl
  have hz : z.host = Z := rfl
  have ha := mul_assoc X Y Z
  flag_at (X*(Y*Z))
  rwₒ [valAt_mul ha, valAt_mul (Eq.refl (X*Y)), valAt_mul (Eq.refl (X*(Y*Z))),
    valAt_mul (Eq.refl (Y*Z))]
  apply (NC.isRect _).rectF_assoc (NC.isRect _) (NC.isRect _) (NC.isRect _)
  exact fun a b c => NC.ext (mul_assoc a.val b.val c.val)

instance : Monoid C.NFlag where
  mul_assoc := mul_assoc_flag
  one_mul y := (ll_eq 1 y).symm.trans (ll_one y)
  mul_one x := (rr_eq x 1).symm.trans (rr_one x)

def hostHom : C.NFlag →* C.Ob where
  toFun := host
  map_one' := rfl
  map_mul' _ _ := rfl

theorem anchor_mul_anchor (X Y : C.Ob) (a b : ℝ) :
    X.anchor a * Y.anchor b = (X*Y).anchor (a+b) := by
  rw [mul_anchor, (push_rr _ _).anchor rfl, NFlag.shift_anchor]

def zeroHom : C.Ob →* C.NFlag where
  toFun X := X.anchor 0
  map_one' := rfl
  map_mul' X Y := by rw [anchor_mul_anchor, add_zero]

theorem mul_add_mul (hx : x.host = z.host) (hy : y.host = w.host) :
    x*y + z*w = (x+z)*(y+w) := by
  flag_at (x.host*y.host)
  have h := Eq.refl (x.host*y.host)
  rwₒ [valAt_mul h, valAt_mul h, valAt_mul h, valAt_add, valAt_add]
  exact ((NC.isRect h).rectF_cadd ..).symm

theorem shift_mul_shift (x y : C.NFlag) (a b : ℝ) :
    x.shift a * y.shift b = (x*y).shift (a+b) := by
  rw [← add_anchor rfl a, ← add_anchor rfl b,
    ← mul_add_mul (by wt) (by wt), anchor_mul_anchor, add_anchor (host_mul ..)]

protected theorem smul_mul (a : ℝ) (x y : C.NFlag) :
    a • (x*y) = (a • x) * (a • y) := by
  flag_at (x.host*y.host)
  have h := Eq.refl (x.host*y.host)
  rwₒ [valAt_mul h, valAt_mul h, valAt_smul, valAt_smul]
  exact (NC.isRect h).dil_rectF ..

theorem mix_mul (hx : x.host = z.host) (hy : y.host = w.host) (t : I) :
    (x*y).mix (z*w) t = x.mix z t * y.mix w t := by
  rwₒ [mix_eq, NFlag.smul_mul, NFlag.smul_mul, mul_add_mul, mix_eq, mix_eq]

theorem tensor_mono (hx : x ≤ z) (hy : y ≤ w) : x*y ≤ z*w := by
  rw [mul_def, mul_def, ← host_eq hx, ← host_eq hy]
  exact NFlag.add_le_add ((push_rr _ _).mono rfl hx) ((push_ll _ _).mono rfl hy) rfl

instance : MulLeftMono C.NFlag := ⟨fun _ _ _ => tensor_mono le_rfl⟩
instance : MulRightMono C.NFlag := ⟨fun _ _ _ h => tensor_mono h le_rfl⟩

theorem Simple.mul (hx : x.Simple) (hy : y.Simple) : (x*y).Simple :=
  ((push_rr _ _).simple rfl hx).add ((push_ll _ _).simple rfl hy) rfl

theorem InCap.mul {a b c d : ℝ} (hx : x.InCap a b) (hy : y.InCap c d) :
    (x*y).InCap (a+c) (b+d) :=
  ((push_rr _ _).inCap rfl hx).add ((push_ll _ _).inCap rfl hy) rfl

theorem rr_add_mul (h : x.host = y.host) (z : C.NFlag) :
    x.rr z.host + y*z = (x+y)*z := by
  rwₒ [rr_eq, mul_add_mul, anchor_add, NFlag.shift_zero]

theorem ll_add_mul (x : C.NFlag) (h : y.host = z.host) :
    y.ll x.host + x*z = x*(y+z) := by
  rwₒ [ll_eq, mul_add_mul, anchor_add, NFlag.shift_zero]

section Cuts
variable {a b c : ℝ}

theorem cut_cross (x y : C.NFlag) (a b : ℝ) :
    (x.rr y.host).cut a ⊓ (y.ll x.host).cut b = x.cut a * y.cut b := by
  rw [cut_rr, cut_ll, PureRects.exchange (cut_le ..) (cut_le ..)]

theorem le_cut_mul (x y : C.NFlag) (hc : c ≤ a+b) :
    x.cut a * y.cut b ≤ (x*y).cut c := by
  rw [← cut_cross, mul_def]
  exact le_cut_add rfl hc

theorem cut_mul_le (bc : b < c) (hu : ∀ a, x.cut a * y.cut (b-a) ≤ U) :
    (x*y).cut c ≤ U := by
  rw [mul_def]
  exact cut_add_le rfl bc fun a => by rw [cut_cross]; exact hu a

theorem tensor_le_iff (h : x.host*y.host = z.host) :
    x*y ≤ z ↔ ∀ a b, x.cut a * y.cut b ≤ z.cut (a+b) := by
  rwₒ [mul_def, add_le_iff]
  simp_rw [cut_cross]

theorem Simple.rec_cut_mul (hx : x.Simple) (y : C.NFlag) (t : ℝ)
    (P : C.Cut → Prop)
    (term : ∀ a, P (x.cut a * y.cut (t-a)))
    (sup : ∀ U V, P U → P V → P (U ⊔ V)) :
    P ((x*y).cut t) := by
  rw [mul_def]
  refine ((push_rr _ y.host).simple rfl hx).rec_cut_add (y := y.ll x.host) rfl t P ?_ sup
  intro a; rw [cut_cross]; exact term a

theorem Simple.cut_mul_le (hx : x.Simple) (hu : ∀ a, x.cut a * y.cut (b-a) ≤ U) :
    (x*y).cut b ≤ U :=
  hx.rec_cut_mul y b (· ≤ U) hu (fun _ _ => sup_le)

end Cuts

theorem act_swap (hx : x.host = X) (hy : y.host = Y) :
    (X.swap Y).act (x*y) = y*x := by
  subst X Y
  rwₒ [mul_def, (Ob.iso_swap ..).push.add, mul_def, NFlag.add_comm (x := y.rr _)]
  congr 1
  · exact ext (by wt) fun t => by
      rwₒ [Arr.Iso.cut_act, cut_rr, Rectangle.map_swap, cut_ll]
  · exact ext (by wt) fun t => by
      rwₒ [Arr.Iso.cut_act, cut_ll, Rectangle.map_swap, cut_rr]

theorem commute (h : x.host.Apart y.host) : Commute x y := by
  show x*y = y*x
  exact (by simpa only [h.swap, Arr.act_id (host_mul ..)] using
    (act_swap (x := x) (y := y) rfl rfl))

theorem act_mul {f g : C.Arr} (i : f.Iso) (j : g.Iso)
    (hx : x.host = f.src) (hy : y.host = g.src) :
    (f*g).act (x*y) = f.act x * g.act y := by
  rwₒ [mul_def, (i.mul j).push.add, mul_def]
  congr 1
  · exact ext (by wt) fun t => by
      rwₒ [Arr.Iso.cut_act, cut_rr, Rectangle.map_mul, cut_rr,
        Arr.Iso.cut_act, Arr.map_full hy.symm, host_act, (show g.im = _ from j.2)]
  · exact ext (by wt) fun t => by
      rwₒ [Arr.Iso.cut_act, cut_ll, Rectangle.map_mul, cut_ll,
        Arr.Iso.cut_act, Arr.map_full hx.symm, host_act, (show f.im = _ from i.2)]

end NFlag
end OAI.NumberTheory.BSD.RADCOM.Sheet

namespace OAI.NumberTheory.BSD.RADCOM.Sheet.NFlag
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness MeasureTheory

variable {C : Sheet} [C.Length] [C.Complete]
  {x y z w : C.NFlag}

instance (x y : C.NFlag) : IsFiniteMeasure (x.displ y) := by
  flag_at x.host; infer_instance

instance (x : C.NFlag) : IsFiniteMeasure x.law := by
  flag_at x.host; infer_instance

protected theorem displ_abs (x y : C.NFlag) :
    (∫ t, |t| ∂x.displ y) = x.d₁ y := by
  flag_at x.host; exact displ_abs ..

protected theorem displ_self (h : 0 < x.host.rk) :
    x.displ x = Measure.dirac 0 := by
  flag_at x.host
  rw [displ_self, NC.rate_one h, ENNReal.ofReal_one, one_smul]

protected theorem displ_second (x y : C.NFlag) :
    (∫ t, t ^ 2 ∂x.displ y) = x.d₂ y ^ 2 := by
  flag_at x.host
  apply displ_second <;> exact BT.tight _

variable [C.Tensor] [C.Rectangle] [C.PureRects] [C.ProductLength]

theorem displ_mul (hx : x.host = z.host) (hy : y.host = w.host) :
    (x*y).displ (z*w) = (x.displ z).conv (y.displ w) := by
  have h := Eq.refl (x.host*y.host)
  rwₒ [displ_at (x.host*y.host), valAt_mul h, valAt_mul h,
    displ_at x.host, displ_at y.host, (NC.isRect h).displ_rectF]

theorem law_mul (x y : C.NFlag) :
    (x*y).law = x.law.conv y.law := by
  have h := Eq.refl (x.host*y.host)
  rwₒ [law_at (x.host*y.host), valAt_mul h, law_at x.host, law_at y.host,
    (NC.isRect h).marginal_rectF]

theorem displ_mul_right (hx : x.host = z.host) (hy : 0 < y.host.rk) :
    (x*y).displ (z*y) = x.displ z := by
  rw [displ_mul hx rfl, NFlag.displ_self hy, Measure.conv_dirac_zero]

theorem displ_mul_left (hx : 0 < x.host.rk) (hy : y.host = w.host) :
    (x*y).displ (x*w) = y.displ w := by
  rw [displ_mul rfl hy, NFlag.displ_self hx, Measure.dirac_zero_conv]

theorem d₁_mul_right (hx : x.host = z.host) (hy : 0 < y.host.rk) :
    (x*y).d₁ (z*y) = x.d₁ z := by
  rw [← NFlag.displ_abs, displ_mul_right hx hy, NFlag.displ_abs]

theorem d₁_mul_left (hx : 0 < x.host.rk) (hy : y.host = w.host) :
    (x*y).d₁ (x*w) = y.d₁ w := by
  rw [← NFlag.displ_abs, displ_mul_left hx hy, NFlag.displ_abs]

theorem d₂_mul_right (hx : x.host = z.host) (hy : 0 < y.host.rk) :
    (x*y).d₂ (z*y) = x.d₂ z := by
  apply (sq_eq_sq₀ (d₂_nonneg ..) (d₂_nonneg ..)).mp
  rw [← NFlag.displ_second, displ_mul_right hx hy, NFlag.displ_second]

theorem d₂_mul_left (hx : 0 < x.host.rk) (hy : y.host = w.host) :
    (x*y).d₂ (x*w) = y.d₂ w := by
  apply (sq_eq_sq₀ (d₂_nonneg ..) (d₂_nonneg ..)).mp
  rw [← NFlag.displ_second, displ_mul_left hx hy, NFlag.displ_second]

section
variable (rx : 0 < x.host.rk) (ry : 0 < y.host.rk)
include rx ry

theorem mean_mul : (x*y).mean = x.mean + y.mean := by
  have h := Eq.refl (x.host*y.host)
  rwₒ [mean_at (x.host*y.host), valAt_mul h, mean_at x.host, mean_at y.host,
    (NC.isRect h).len_rectF, NC.total_one rx, NC.total_one ry, one_mul, one_mul]

theorem size_mul_sq :
    (x*y).size ^ 2 = x.size ^ 2 + y.size ^ 2 + 2 * (x.mean * y.mean) := by
  have h := Eq.refl (x.host*y.host)
  rwₒ [size_at (x.host*y.host), valAt_mul h, size_at x.host, size_at y.host,
    mean_at x.host, mean_at y.host, (NC.isRect h).size_rectF_sq,
    NC.total_one rx, NC.total_one ry, one_mul, one_mul]

theorem pair_mul (hx : x.host = z.host) (hy : y.host = w.host) :
    (x*y).pair (z*w) = x.pair z + y.pair w + x.mean * w.mean + z.mean * y.mean := by
  have h := Eq.refl (x.host*y.host)
  rwₒ [pair_at (x.host*y.host), valAt_mul h, valAt_mul h, (NC.isRect h).pair_rectF,
    NC.total_one rx, NC.total_one ry, one_mul, one_mul,
    pair_at x.host, pair_at y.host,
    mean_at x.host, mean_at y.host, mean_at x.host, mean_at y.host]

theorem d₂_mul_sq (hx : x.host = z.host) (hy : y.host = w.host) :
    (x*y).d₂ (z*w) ^ 2 = x.d₂ z ^ 2 + y.d₂ w ^ 2 +
      2 * ((x.mean-z.mean)*(y.mean-w.mean)) := by
  have h := Eq.refl (x.host*y.host)
  rwₒ [d₂_at (x.host*y.host), valAt_mul h, valAt_mul h, (NC.isRect h).dist_rectF_sq,
    NC.total_one rx, NC.total_one ry, one_mul, one_mul,
    d₂_at x.host, d₂_at y.host,
    mean_at x.host, mean_at x.host, mean_at y.host, mean_at y.host]

end

end OAI.NumberTheory.BSD.RADCOM.Sheet.NFlag
