module
public import OAI.NumberTheory.BSD.RADCOM.C08.Core.Theory
public import OAI.NumberTheory.BSD.RADCOM.Pressure.TensorTask
import OAI.NumberTheory.BSD.RADCOM.Cat.Quotient.Basic
import OAI.NumberTheory.BSD.RADCOM.Pressure.Slice
import OAI.NumberTheory.BSD.RADCOM.Pressure.Cap
import OAI.NumberTheory.BSD.RADCOM.C03.Slice.Tensor
import OAI.NumberTheory.BSD.RADCOM.C03.Cyl.Saturation

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet OAI.NumberTheory.HeckeWeil.AR Set

variable {W : Coh} [W.Core]
  {A B : W.C.Ob} {X Y H K M : W.G.Cut}

local notation "e[" A "]" => Ob.full (W.η.ob A)

namespace Coh

private lemma tensor_cell (hK : W.Reg B K) (hM : W.Reg B M) (l : K ≤ M)
    (hA : W.Bundle A) (hx : X ≤ e[A]) (N v : ℝ) :
    (W.D (W.cell B K M * A)).P (.single N (e[W.cell B K M] * X)) v =
      ((W.D (B * A)).restrict (· ∈ Icc (K * e[A]) (M * e[A]))).P
        (.single N (W.cyl B A K X)) v -
      (W.D (B * A)).pObj (.single N (W.cyl B A K X)) v (K * e[A]) := by
  have s := hK.slice hM l
  have t := s.mul hA.whole
  have b : (W.η.slice (W.slice B K M) * (W.η.ob A).whole).Valid := by
    rw [← eta_whole, ← s.eta_mul hA.whole]
    exact t.eta
  have lo : (W.η.slice (W.slice B K M) * (W.η.ob A).whole).lo = K * e[A] := by
    rw [s.eta.lo_mul_whole, hK.eta_lo_slice hM l]
  have push : (W.η.slice (W.slice B K M) * (W.η.ob A).whole).push (W.cyl B A K X) =
      e[W.cell B K M] * X := by
    rw [cyl, Ob.cross, ← lo, sup_comm, b.push_sup_lo,
      show e[B] = (W.η.slice (W.slice B K M)).host.full from rfl,
      s.eta.push_mul_any (W.η.ob A).valid_whole le_rfl hx,
      s.eta.push_full, Ob.push_whole, inf_eq_left.mpr hx]
    rfl
  have := t.P (.single N (W.cyl B A K X)) v
  rw [Pens.map_single, s.eta_mul hA.whole, eta_whole, push, lo,
    Slice.hi_mul, Ob.hi_whole, hK.eta_hi_slice hM l] at this
  exact this

private lemma bound_interval (hY : W.Reg A Y)
    (hK : W.Reg A K) (l : K ≤ M) (ly : Y ≤ M)
    {ι : Type*} [Fintype ι] {p : Pens ι W.G.Cut}
    (hp : p.Nonneg) {b : ℝ} (hc : W.cap A K b ≤ 0) (t : ℝ) :
    (W.D A).pObj p b Y + t * gap Y K ≤
      ((W.D A).restrict (· ∈ Icc K M)).P p (b + t) -
      (W.D A).pObj p (b + t) K := by
  have f : ((W.D A).restrict (· ∈ Icc K M)).Feasible :=
    hY.bundle.good.feasible.restrict ⟨_,hK,le_rfl,l⟩
  have u := f.pObj_le_P p (b+t) (x := Y ⊔ K) ⟨hY.sup hK, le_sup_right, sup_le ly l⟩
  rw [Deg.pObj_restrict, Deg.pObj_add_width] at u
  have v : (W.D A).pObj p b (Y ⊓ K) ≤ 0 :=
    le_trans (sub_le_self _ (hp.loss_nonneg _)) (((hY.inf hK).le_cap inf_le_right b).trans hc)
  rw [gap_eq_sup, Deg.pObj_add_width]
  linear_combination hY.bundle.law.supermod_pObj hp b hY hK + v + u

private lemma bound_tensor [TensorPressureTheory]
    (hK : W.Reg B K) (hM : W.Reg B M) (l : K ≤ M)
    (hA : W.Neutral A) (hx : X ≤ e[A]) (hY : W.Reg (B * A) Y) (ly : Y ≤ M * e[A])
    {m E d b : ℝ} (rk : len K = len M - m)
    (hd : (W.slope (W.cell B K M)).dev d ≤ E * m)
    (hb : 0 ≤ b) (hb' : b ≤ E)
    (hc : W.cap B K b ≤ 0) {N : ℝ} (hN : 0 ≤ N) (t : ℝ) :
    (W.D (B * A)).pObj (.single N (W.cyl B A K X)) b Y + t * gap Y (K * e[A]) ≤
      m * ((W.D A).P (.single N X) (d + t) + 2 * E * W.r A) := by
  have hr := W.r_nonneg A
  have cap : W.cap (B * A) (K * e[A]) b ≤ 0 := by
    rw [(hK.bundle.facts_mul_full hA.bundle hK.le).cap_neutral hA]
    exact mul_nonpos_of_nonneg_of_nonpos hr hc
  have hp (U : W.G.Cut) : (Pens.single N U).Nonneg := fun _ => hN
  apply (bound_interval hY (hK.mul hA.bundle.reg_full)
    (mul_le_mul_left l _) ly (hp _) cap t).trans
  rw [← tensor_cell hK hM l hA.bundle hx]
  have hm : W.r (W.cell B K M) = m := by
    rw [hK.r_cell hM l, rk, sub_sub_cancel]
  have m0 : 0 ≤ m := hm ▸ W.r_nonneg _
  have formula := (hK.cell hM l).P_full_mul hA.bundle (hp X) fun _ => hx
  have f := (abs_le.mp (formula.dev (b+t) d)).2
  rw [Pens.map_single, hm] at f
  have g : (W.D A).P (.single N X) (b+t+d) - (W.D A).P (.single N X) (d+t) ≤ E * W.r A := by
    refine hA.bundle.good.feasible.sub_P_le_of_pObj fun Z hZ => ?_
    have lZ : len Z ≤ W.r A := len_mono (show W.Reg A Z from hZ).le
    rw [Deg.pObj_sub_pObj, show b + t + d - (d + t) = b by ring]
    linear_combination b * lZ + W.r A * hb'
  linear_combination f + W.r A * hd + m * g

end Coh

namespace Kernel.GoodFocus

variable {G : QGroup} {R : Rotor W G} {T : Kernel W G}
  {F : Profile G} {z : Z G} {ε : ℝ}

local notation "L" => W.D (T.obj * A)
local notation "Kf" => T.ker F
local notation "test" => W.cyl T.obj A Kf

section Upper
variable [TensorPressureTheory] [R.GainRules]

lemma upper (h : T.GoodFocus F z M ε) (hT : T.Normal R)
    (hA : W.Neutral A) (hx : X ≤ e[A]) {N : ℝ} (hN : 0 ≤ N) (t : ℝ)
    (hY : W.Reg (T.obj * A) Y) (ly : Y ≤ M * e[A]) :
    (L).pObj (.single N (test X)) F.comass Y + t * gap Y ((M ⊓ Kf) * e[A]) ≤
      F.mass * ((W.D A).P (.single N X) (z.R * len M + t) + 2 * (ε * z.R) * W.r A) := by
  have k := h.mask.inf h.reg
  have hc : W.cap T.obj (M ⊓ Kf) F.comass ≤ 0 :=
    k.bundle.cap_le_iff.mpr fun _ hg l => hT.nonpos h.lsc hg (l.trans inf_le_right)
  have := Coh.bound_tensor k h.mask inf_le_left hA hx hY ly h.rank h.dev
    h.comass_pos.le h.comass_le hc hN t
  rw [Deg.pObj_single, gap_eq, Coh.cyl_inf_left h.mask.le h.reg.le hx, ← inf_assoc,
    inf_eq_left.mpr (show Y ≤ W.cyl T.obj A M X from ly.trans le_sup_left), ← gap_eq, ← Deg.pObj_single] at this
  exact this

lemma upper_full (h : T.GoodFocus F z e[T.obj] ε) (hT : T.Normal R)
    (hA : W.Neutral A) (hx : X ≤ e[A]) {N : ℝ} (hN : 0 ≤ N) (t : ℝ)
    (hY : W.Reg (T.obj * A) Y) :
    (L).pObj (.single N (test X)) F.comass Y + t * gap Y (Kf * e[A]) ≤
      F.mass * ((W.D A).P (.single N X) (z.R * T.width + t) + 2 * (ε * z.R) * W.r A) := by
  have ly := hY.le
  rw [W.η.ob_mulT, Ob.full_mul] at ly
  have := h.upper hT hA hx hN t hY ly
  rwa [inf_eq_right.mpr h.reg.le, show len e[T.obj] = T.width from hT.rank_eq] at this

lemma upper_zero (h : T.GoodFocus F z M ε) (hT : T.Normal R)
    (hA : W.Neutral A) (hx : X ≤ e[A]) {N : ℝ} (hN : 0 ≤ N)
    (hY : W.Reg (T.obj * A) Y) (ly : Y ≤ M * e[A]) :
    W.deg (T.obj * A) Y + F.comass * len Y - N * gap Y (test X) ≤
      F.mass * ((W.D A).P (.single N X) (z.R * len M) + 2 * (ε * z.R) * W.r A) := by
  simpa only [Deg.pObj_single, zero_mul, add_zero] using! h.upper hT hA hx hN 0 hY ly

end Upper

section Lower

omit [W.Core] in
lemma len_kernel (h : T.GoodFocus F z e[T.obj] ε) (hT : T.Normal R) :
    len Kf = T.width - F.mass := by
  rw [← hT.rank_eq]
  exact (inf_eq_right.mpr h.reg.le) ▸ h.rank

/-- Evaluate on a cylinder sum with an arbitrary regular second term. -/
lemma lower (h : T.GoodFocus F z e[T.obj] ε) (hT : T.Normal R)
    (hA : W.Neutral A) (hH : W.Reg A H) :
    F.mass * (W.deg A H + z.R * T.width * len H - ε * z.R * ((1 + T.width) * W.r A)) ≤
      W.deg (T.obj * A) (test H) + F.comass * len (test H) := by
  have len_test : len (test H) =
      len Kf * W.r A + W.r T.obj * len H - len Kf * len H :=
    Ob.len_cross h.reg.le hH.le
  rw [h.reg.deg_cyl hH, len_test, hT.rank_eq, hT.neutral.eq, hA.eq]
  have v := h.objective
  rw [inf_eq_right.mpr h.reg.le] at v
  have lm := Cut.len_nonneg H
  have lr : 0 ≤ W.r A - len H := sub_nonneg.mpr (len_mono hH.le)
  have w0 := hT.width_nonneg
  have q := z.R_pos
  have m := h.mass_pos
  have e := m.trans_le h.mass_le
  linear_combination
    (W.r A - len H) * v + W.deg A H * h.len_kernel hT +
    T.width * len H * (abs_le.mp h.comass_close).1 +
    (ε * z.R * F.mass) * (lm + T.width * lr)

end Lower

section Compare

omit [W.Core] in
private lemma dist_sort {Z : W.G.Cut} (l : K ≤ Z) :
    dist Z (Y ⊔ K) = gap (Z ⊔ Y) K - gap (Z ⊓ Y) K := by
  change d1 _ _ = _
  rw [d1_eq_sub, gap_eq_sup, gap_eq_sup, sub_sub_sub_cancel_right,
    ← sup_assoc, ← inf_sup_assoc_of_le Y l]

/-- For optimizer transport. Both `N` and `t` are raw quantities. -/
lemma compare [TensorPressureTheory] [R.GainRules]
    (h : T.GoodFocus F z e[T.obj] ε) (hT : T.Normal R)
    (hA : W.Neutral A) (hx : X ≤ e[A])
    (hH : W.Reg A H) (l : H ≤ X)
    (hY : W.Clear (T.obj * A) Y)
    {C η N : ℝ} (lenY : len Y = C)
    (hC : W.deg A H + z.R * T.width * len H = z.R * C)
    (leak : gap Y (test X) ≤ F.mass * η)
    (hN : 0 ≤ N) (t : ℝ) :
    t * dist (test H) (Y ⊔ Kf * e[A]) ≤
      F.mass * ((W.D A).P (.single N X) (z.R * T.width + t) +
          (W.D A).P (.single N X) (z.R * T.width - t) -
          2 * z.R * C +
        ε * z.R * (C + (5 + T.width) * W.r A) + N * η) := by
  let p := Pens.single N (test X)
  have hp : p.Nonneg := fun _ => hN
  have lY : F.mass * (z.R * C - ε * z.R * C - N * η) ≤
      (L).pObj p F.comass Y := by
    have c0 : 0 ≤ C := lenY ▸ Cut.len_nonneg _
    dsimp only [p]
    rw [Deg.pObj_single, Coh.D_deg, hY.eq, lenY]
    linear_combination N * leak + C * (abs_le.mp h.comass_close).1
  have lH : F.mass * (z.R * C - ε * z.R * ((1 + T.width) * W.r A)) ≤
      (L).pObj p F.comass (test H) := by
    dsimp only [p]
    rw [Deg.pObj_single, gap_eq_zero.mpr (Coh.cyl_mono _ _ le_rfl l),
      mul_zero, sub_zero, ← hC]
    exact h.lower hT hA hH
  have a := h.reg.cyl hH
  have sort := a.bundle.law.supermod_pObj hp F.comass a hY.reg
  have u := h.upper_full hT hA hx hN t (a.sup hY.reg)
  have v := h.upper_full hT hA hx hN (-t) (a.inf hY.reg)
  rw [dist_sort (show Kf * e[A] ≤ test H from le_sup_left), sub_eq_add_neg _ t]
  dsimp only [p] at lH lY sort
  linear_combination sort + u + v + lH + lY

end Compare
end Kernel.GoodFocus
end OAI.NumberTheory.BSD.RADCOM
