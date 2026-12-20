module
public import OAI.NumberTheory.BSD.RADCOM.C14.Detect.Readout
public import OAI.NumberTheory.BSD.RADCOM.C14.Back.Local
import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.ChargeGap
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Reg
import OAI.NumberTheory.BSD.RADCOM.C14.Back.Register
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Functorial
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawConv
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Transform

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Detect
namespace Echo
open Coh Sheet OAI.NumberTheory.HeckeWeil.AR

variable [BackAPI] [BackLocal]
variable {W : Coh} {v : W.Place}
variable {A B : W.C.Ob} {U V X Y : W.G.Back.Cut} {r s h : ℝ}

omit [BackAPI] [BackLocal] in
theorem target (x : W.Regular A U)
    (pos : 0 < len U) (cost : W.cost A U < r * len U) :
    Echo v h A U r :=
  ⟨U, x, pos, by simpa [bill, Charge.gap_self]⟩

variable [W.Strict]

theorem cost_le (hh : 0 ≤ h) :
    W.cost A X ≤ bill v h A U X :=
  le_add_of_nonneg_right ((v.strict_bred hh A).gap_nonneg (v.bar_le ..) _)

theorem gap_bound (e : v.Extended) (hh : 0 ≤ h)
    (u : W.BHost A U) (w : W.BHost B V)
    (x : W.BHost A X) (y : W.BHost B Y) :
    W.bmass.gap (v.bar h (A*B) (X*Y)) (v.bar h (A*B) (U*V)) ≤
      W.bmass.gap (v.bar h A X) (v.bar h A U) * len Y +
        len X * W.bmass.gap (v.bar h B Y) (v.bar h B V) := by
  have xx := v.bar_le h A X
  have yy := v.bar_le h B Y
  have uu := v.bar_le h A U
  have vv := v.bar_le h B V
  have zz := (v.bar_le h (A*B) (X*Y))
  rw [e.bar_mul hh x y] at zz
  have k := (v.strict_bred hh (A*B)).gap_inf_le zz zz
    (v.bar h A U ⊛ (v.bred h B).full)
    ((v.bred h A).full ⊛ v.bar h B V)
  rw [inf_idem, Cut.exchange_rmul uu vv] at k
  rw [e.bar_mul hh x y, e.bar_mul hh u w]
  refine k.trans_eq (congrArg₂ (· + ·) ?_ ?_)
  · rw [Charge.gap, Charge.gap, Cut.rmul_inf_rmul xx yy uu le_rfl, inf_of_le_left yy,
      e.bmass_rmul_bar hh x.bundle xx y, e.bmass_rmul_bar hh x.bundle (inf_le_left.trans xx) y,
      sub_mul]
  · rw [Charge.gap, Charge.gap, Cut.rmul_inf_rmul xx yy le_rfl vv, inf_of_le_left xx,
      e.bmass_bar_rmul hh x y.bundle yy, e.bmass_bar_rmul hh x y.bundle (inf_le_left.trans yy),
      mul_sub]

theorem mul (e : v.Extended) (hh : 0 ≤ h)
    (u : W.BHost A U) (w : W.BHost B V)
    (l : Echo v h A U r) (l' : Echo v h B V s) :
    Echo v h (A*B) (U*V) (r+s) := by
  obtain ⟨X,x,xpos,hx⟩ := l
  obtain ⟨Y,y,ypos,hy⟩ := l'
  refine ⟨X*Y,x.mul y, ?_⟩
  rw [Cut.len_mul x.le y.le]
  refine ⟨mul_pos xpos ypos, ?_⟩
  calc
    _ ≤ bill v h A U X * len Y + len X * bill v h B V Y := by
      rw [bill, x.cost_mul y]
      refine (add_le_add le_rfl (gap_bound e hh u w x.toBHost y.toBHost)).trans_eq ?_
      unfold bill
      ring
    _ < r * len X * len Y + len X * (s * len Y) := add_lt_add
      (mul_lt_mul_of_pos_right hx ypos) (mul_lt_mul_of_pos_left hy xpos)
    _ = _ := by ring

/-! Modification toward a generic target -/

abbrev modif (v : W.Place) (h) (A) (U) :=
  v.toward h A (v.bar h A U)

theorem bundle_modif (hh : 0 ≤ h) (a : W.Bundle A) (U) :
    W.Bundle (modif v h A U) :=
  v.bundle_toward hh a (v.bar_le ..)

theorem H_modif (hh : 0 ≤ h) (a : W.Bundle A) (U) :
    W.H (modif v h A U) = W.H A :=
  v.H_toward hh a (v.bar_le ..)

theorem reg_modif (hh : 0 ≤ h) (a : W.Bundle A) :
    W.Regular (modif v h A U) X ↔ W.Regular A X :=
  v.regular_toward hh a (v.bar_le ..) X

theorem cost_modif (hh : 0 ≤ h) (x : W.Regular A X) (U) :
    W.cost (modif v h A U) X = bill v h A U X :=
  v.cost_toward hh x (v.bar_le ..)

theorem map_modif (e : v.Extended) (hh : 0 ≤ h)
    (u : W.BHost A U) (w : W.BHost B V)
    {f} (hf : f :ₒ A.back ⟶ B.back) (k : (W.Harr f).map U ≤ V) :
    ∃ g, (g :ₒ (modif v h A U).back ⟶ (modif v h B V).back) ∧ W.Harr g = W.Harr f :=
  v.exists_toward_arr hh u.bundle (v.bar_le ..) w.bundle (v.bar_le ..) hf
    (e.map_bar hh u w hf k)

theorem cylinder (e : v.Extended) (hh : 0 ≤ h) (a : W.Bundle A)
    (y : W.BHost B V) :
    modif v h (A*B) ((W.H A).full*V) = A * modif v h B V := by
  rw [modif, e.bar_mul hh ⟨a,le_rfl⟩ y, v.bar_full hh a]
  exact v.toward_mul_left hh a y.bundle (v.bar_le ..)

variable [W.Metric]

omit [BackLocal] [W.Strict] in
theorem lower (a : W.Bundle A) :
    (W.slope A).Lower r ↔ ∀ ⦃X⦄, W.Regular A X → r * len X ≤ W.cost A X := by
  rw [a.lower_iff]
  constructor
  · intro k X x
    have := k x.reg
    rw [x.len_orth, sub_sub_cancel] at this
    exact this
  · intro k P p
    have := k p.regular_perp
    rw [p.cost_perp, Ob.len_perp p.le] at this
    exact this

theorem iff (hh : 0 ≤ h) (a : W.Bundle A) :
    Echo v h A U r ↔ ¬ (W.slope (modif v h A U)).Lower r := by
  rw [lower (bundle_modif hh a _)]
  push Not
  constructor
  · rintro ⟨X,x,_,b⟩
    exact ⟨X,(reg_modif hh a).mpr x, by rw [cost_modif hh x]; exact b⟩
  · rintro ⟨X,x,b⟩
    have y := (reg_modif hh a).mp x
    refine ⟨X, y, ?_, by rw [← cost_modif hh y]; exact b⟩
    have ne : X ≠ ⊥ := by rintro rfl; simp at b
    exact lt_of_le_of_ne (Cut.len_nonneg X) (Ne.symm (mt Cut.len_eq_zero.mp ne))

omit [BackLocal] [W.Strict] in
theorem lower_joint (a : W.Bundle A) (b : W.Bundle B) (lo : (W.slope B).Lower r)
    (joint : ∀ X ≤ (W.H A).full, X ≠ ⊥ →
      ∃ f, (f :ₒ A.back ⟶ B.back) ∧ (W.Harr f).map X ≠ ⊥) :
    (W.slope A).Lower r := by
  rw [a.lower_iff_hi]
  let X := (W.η.ob A).perp (W.hi A r)
  suffices X = ⊥ by
    unfold X at this
    rw [← Ob.orth_perp (a.hi_le_full r), this, Ob.orth_bot]
  by_contra ne
  have x : X ≤ (W.H A).full := Ob.perp_le ..
  obtain ⟨f,hf,k⟩ := joint X x ne
  have i : W.Integral B A (W.Harr f).front :=
    W.integral b a (i := f.front) (by wt) (W.front_Harr f).symm
  have z := i.map_hi r
  rw [b.lower_iff_hi.mp lo, Arr.map_full i.on.src] at z
  have p := (W.η.ob A).perp_anti z
  rw [i.on.perp_im, Arr.back_front] at p
  exact k ((Arr.map_eq_bot_iff (by rw [(W.Harr_on hf).src]; exact x)).mpr p)

theorem map (e : v.Extended) (hh : 0 ≤ h)
    (u : W.BHost A U) (w : W.BHost B V)
    (sends : Sends A U B V) :
    Echo v h A U r → Echo v h B V r := by
  rw [iff hh u.bundle, iff hh w.bundle]
  intro notlo lo
  refine notlo (lower_joint (bundle_modif hh u.bundle _) (bundle_modif hh w.bundle _) lo ?_)
  rw [H_modif hh u.bundle]
  intro X x ne
  obtain ⟨f,hf,k,z⟩ := sends X x ne
  obtain ⟨g,hg,eq⟩ := map_modif e hh u w hf k
  exact ⟨g,hg,by rw [eq]; exact z⟩

theorem cancel [W.TensorCompat] (e : v.Extended) (hh : 0 ≤ h)
    (a : W.Neutral A) (y : W.BHost B V) :
    Echo v h (A*B) ((W.H A).full*V) r → Echo v h B V r := by
  rw [iff hh (a.bundle.mul y.bundle), iff hh y.bundle,
    cylinder e hh a.bundle y, W.slope_mul a.bundle (bundle_modif hh y.bundle _)]
  intro k lo
  exact k (by simpa only [zero_add] using a.lower.mul lo)

/-! Projection principle -/

omit [BackLocal] [W.Strict] in
theorem le_put (x : W.Regular A X) (r) :
    r * len X - W.cost A X ≤ (W.slope A).put r := by
  have h := x.bundle.good.score_le_H r x.reg
  rw [Deg.score, x.len_orth, W.D_deg] at h
  rw [x.bundle.slope_put, cost]
  linarith

omit [BackLocal] [W.Strict] in
theorem put_post (x : W.Regular A X) (a : W.Neutral A) :
    (W.slope (W.bpost A X)).put 0 = W.cost A X := by
  let i := W.bproj A X
  have p : W.Integral (W.bpost A X) A (W.Harr i).front :=
    W.integral x.bpost a.bundle (i := i.front) (by unfold i; wt) (W.front_Harr i).symm
  have m := W.epi_Harr (W.epi_bproj A X)
  have u := p.upper m.front a.upper
  rw [SLaw.put_eq, u.call, x.bpost.slope_moment, x.d_bpost, a.eq, mul_zero, sub_zero,
    sub_sub_cancel]

variable {τ δ β : ℝ}

omit [W.Metric] in
theorem cheap (n : v.Normal) (hh : 0 < h)
    (a : W.Register A) (u : W.BHost A U)
    (price : v.liftPrice h A (v.bar h A U) < τ) :
    ∃ X, W.Regular (modif v h A U) X ∧
      W.cost (modif v h A U) X < τ * (h * W.r A) ∧
      len U - τ * W.r A ≤ len X := by
  unfold Place.liftPrice at price
  obtain ⟨_,⟨X,x,rfl⟩,cheap⟩ :=
    exists_lt_of_csInf_lt (Set.Nonempty.image _ ⟨⊥,a.bundle.regular_bot⟩) price
  change W.Regular A X at x
  have cheap' := x.cost_nonneg a.neutral
  rw [Place.liftBill, fee, ← add_div, div_lt_iff₀ (mul_pos hh a.pos)] at cheap
  have s := v.strict_bred hh.le A
  refine ⟨X, (reg_modif hh.le a.bundle).mpr x, ?_, ?_⟩
  · rw [cost_modif hh.le x, bill]
    linarith only [cheap, cheap', s.gap_le_d1 (v.bar h A X) (v.bar_le h A U)]
  · have t := s.abs_sub_le_d1 (v.bar_le h A X) (v.bar_le h A U)
    rw [n.bmass_bar hh.le x.toBHost, n.bmass_bar hh.le u, abs_le] at t
    refine le_of_mul_le_mul_left ?_ hh
    linarith only [t.1, cheap, cheap']

theorem score_map (e : v.Extended) (hh : 0 ≤ h)
    (a : W.Neutral A) (u : W.BHost A U) (w : W.BHost B V)
    (x : W.Regular (modif v h A U) X)
    {f} (hf : f :ₒ A.back ⟶ B.back) (k : (W.Harr f).map U ≤ V)
    (hr : 0 ≤ r) :
    r * (len X - len (W.Harr f).ker) - W.cost (modif v h A U) X ≤
      (W.slope (modif v h B V)).put r := by
  obtain ⟨g,hg,eq⟩ := map_modif e hh u w hf k
  rw [← eq]
  have b := bundle_modif (v := v) hh w.bundle V
  refine le_trans (sub_le_sub ?_ ?_) (le_put (x.map b hg) r)
  · apply mul_le_mul_of_nonneg_left _ hr
    rw [Arr.len_map (by rw [(W.Harr_on hg).src]; exact x.le), gap]
    exact sub_le_sub_left (len_mono inf_le_right) _
  · refine le_trans (le_add_of_nonneg_left ?_) (x.cost_map_le b hg)
    have z := (reg_modif hh a.bundle).mp (x.inf (x.bundle.regular_ker hg.src))
    rw [cost_modif hh z]
    exact (z.cost_nonneg a).trans (cost_le hh)

variable [W.TensorCompat]

theorem score_proj (e : v.Extended) (hh : 0 ≤ h)
    {L} (a : W.Neutral A) (b : W.Neutral B)
    (l : W.Regular A L)
    (u : W.BHost (A*B) U) (w : W.BHost B V)
    (x : W.Regular (modif v h (A*B) U) X)
    (supp : ((W.H A).proj L * (W.H B).id).map U ≤
      ((W.H A).quot L).full * V)
    (hr : 0 ≤ r)
    (lo : (W.slope (modif v h B V)).Lower r) :
    r * (len X - len L * W.r B) - W.cost (modif v h (A*B) U) X ≤
      W.cost A L * W.r B := by
  have c : W.BHost (W.bpost A L * B) ((W.H (W.bpost A L)).full * V) :=
    ⟨l.bpost.mul b.bundle, by rw [W.H_mul, Ob.full_mul]; exact mul_le_mul' le_rfl w.le⟩
  have hf : W.bproj A L * B.back.id :ₒ (A*B).back ⟶ (W.bpost A L * B).back := by wt
  have s := score_map e hh (a.mul b) u c x hf
    (by rw [W.Harr_mul, l.Harr_bproj, W.Harr_id, l.H_bpost]; exact supp) hr
  rw [W.Harr_mul, W.Harr_id, Arr.ker_mul_id, l.ker_Harr_bproj,
    Cut.len_mul l.le le_rfl, Ob.len_full, W.rk_H,
    cylinder e hh l.bpost w] at s
  have y := bundle_modif (v := v) hh b.bundle V
  apply s.trans
  rw [W.slope_mul l.bpost y]
  have k := (W.slope (W.bpost A L)).put_mul_le (W.slope (modif v h B V)) 0 r
  rw [zero_add, lo.put, put_post l a, y.slope_mass, mul_zero, add_zero,
    show W.r (modif v h B V) = _ from v.r_toward hh b.bundle (v.bar_le ..)] at k
  exact k

theorem project (n : v.Normal) (hh : 0 < h)
    {L C J} (a : W.Register A) (b : W.Register B)
    (x : W.Regular A L) (c : W.BHost (A*B) C) (j : W.BHost B J)
    (supp : ((W.H A).proj L * (W.H B).id).map C ≤
      ((W.H A).quot L).full * J)
    {β δ τ : ℝ} (_hb : 0 < β) (hd : 0 < δ) (_ht : 0 < τ)
    (tiny : τ < β/2) (tiny' : τ < δ*β/4)
    (gain : len L * W.r B + β * W.r (A*B) ≤ len C)
    (fee : W.fee h A L ≤ τ)
    (price : v.liftPrice h (A*B) (v.bar h (A*B) C) < τ) :
    Echo v h B J (δ*h) := by
  obtain ⟨X,y,ycost,yrank⟩ := cheap n hh (a.mul b) c price
  rw [iff hh.le b.bundle]
  intro lo
  have dr := mul_pos hd hh
  have rpos := (a.mul b).pos
  have score := score_proj n.toExtended hh.le a.neutral b.neutral x c j y supp dr.le lo
  have margin : β/2 * W.r (A*B) ≤ len X - len L * W.r B := by
    linarith only [yrank, gain, mul_le_mul_of_nonneg_right tiny.le rpos.le]
  have small : W.cost A L * W.r B ≤ τ * (h * W.r (A*B)) := by
    rw [Coh.fee, div_le_iff₀ (mul_pos hh a.pos)] at fee
    have := x.cost_nonneg a.neutral
    rw [W.r_mul]
    have c' : W.cost A L ≤ τ * (h * W.r A) := by linarith only [fee,this]
    linarith only [mul_le_mul_of_nonneg_right c' b.pos.le]
  linarith only [score, ycost, small, mul_le_mul_of_nonneg_left margin dr.le,
    mul_lt_mul_of_pos_right tiny' (mul_pos hh rpos)]

end Echo

public theorem echoTheory [Sheet.BackAPI] [Coh.BackLocal] : EchoTheory where
  rules n hh :=
    { target := Echo.target
      map := Echo.map n.toExtended hh.le
      mul := Echo.mul n.toExtended hh.le
      cancel := Echo.cancel n.toExtended hh.le
      project := Echo.project n hh }

end OAI.NumberTheory.BSD.RADCOM.C14.Detect
