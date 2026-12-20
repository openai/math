module
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Walls
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Det
public import OAI.NumberTheory.BSD.RADCOM.LitMult.API
import OAI.NumberTheory.BSD.RADCOM.Pencil.Positive.Basic

/-!
# Horizontal wall domain

`WallDom.horizontal_closed`, `horizontal_on`: enabling wall theory.
Utilities for steps, action and images of horizontal walls.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

open LitMult

variable {E : Curve} {a : Color} {s t : Finset ℕ} {v : QRow ℕ} {A : HMat ℕ} {r : ℚ} {J : Type}

namespace QMat.HorizontalRay

lemma mono (hv : v.HorizontalRay a s) (h : s ⊆ t) : v.HorizontalRay a t :=
  ⟨hv.integral, hv.cols.mono h, hv.ne⟩

lemma neg (hv : v.HorizontalRay a s) : (-v).HorizontalRay a s :=
  ⟨hv.integral.neg, cols_neg.mpr hv.cols, neg_ne_zero.mpr hv.ne⟩

lemma unitRow {i : ℕ} (hi : i ∈ s) (he : color i = a) :
    (unitRow i).HorizontalRay a s := by
  subst a
  refine ⟨.unitRow i, cols_unitRow hi, fun h => ?_⟩
  simpa [unitRow_apply] using congrArg (fun v : QRow ℕ => v () i) h

lemma width (hv : v.HorizontalRay a s) : v.sq.Width s :=
  hv.integral.coeff.width hv.cols

lemma add_pd (hv : v.HorizontalRay a s) (h : A.PD s) (hr : 0 ≤ r) :
    (A + r • v.sq).PD s :=
  h.add_nonneg (hv.width.rat_smul r) (smul_nonneg hr v.sq_nonneg)

lemma adm [Arithmetic] (hv : v.HorizontalRay a s) {P : (a.curve E).Point KB}
    (hP : IsOfFinAddOrder P) (hr : 0 ≤ r) :
    Adm (r • v.sq) (wall E a v P r) :=
  adm_wall E hv.integral hP hr

end QMat.HorizontalRay

lemma Wall.wt_rat (v : QRow ℕ) (j : J) (r : ℚ) :
    (Wall.mk v j r).wt = r • v.sq := by
  rw [Wall.wt_mk, Rat.cast_smul_eq_qsmul]

namespace WallDom

lemma horizontal_closed (a : Color) (s : Finset ℕ) : (horizontal a s).Closed where
  rat h := h
  add := RatReal.add
  neg := RatReal.neg
  step' := by
    rintro A v b (hA : A.Width s) (hv : v.HorizontalRay a s) ⟨r, rfl⟩
    rw [Rat.cast_smul_eq_qsmul]
    exact hA.add (hv.width.rat_smul r)

lemma horizontal_on (a : Color) (s : Finset ℕ) : (horizontal a s).On s where
  toClosed := horizontal_closed a s
  valid h := HMat.Width.on h
  cols h := QMat.HorizontalRay.cols h
  ne h := QMat.HorizontalRay.ne h

lemma step_mk (j : J) (hv : v.HorizontalRay a s) (hr : 0 ≤ r) :
    (horizontal a s).Step ⟨v, j, r⟩ :=
  ⟨hv, RatReal.cast r, Rat.cast_nonneg.mpr hr⟩

namespace Step

lemma horizontalRay {p : Wall J} (hp : (horizontal a s).Step p) :
    p.v.HorizontalRay a s := hp.ray

lemma horizontal_cases {p : Wall J} (hp : (horizontal a s).Step p) :
    ∃ (v : QRow ℕ) (j : J) (r : ℚ), v.HorizontalRay a s ∧ 0 ≤ r ∧ p = ⟨v, j, r⟩ := by
  obtain ⟨r, hr⟩ := hp.scalar
  exact ⟨_, _, r, hp.horizontalRay, Rat.cast_nonneg.mp (hr.symm ▸ hp.nonneg),
    Wall.ext rfl rfl hr.symm⟩

lemma add_pd {p : Wall J} (hp : (horizontal a s).Step p) (h : A.PD s) :
    (A + p.wt).PD s := by
  obtain ⟨v,j,r,hv,hr,rfl⟩ := hp.horizontal_cases
  rw [Wall.wt_rat]
  exact hv.add_pd h hr

open Filter

variable [Arithmetic] {p q : Wall (a.curve E).dyadic}

lemma adm (hp : (horizontal a s).Step p) :
    Adm p.wt (p.multiplier E a) := by
  obtain ⟨v,j,r,hv,hr,rfl⟩ := hp.horizontal_cases
  rw [Wall.multiplier_mk, Wall.wt_rat]
  exact hv.adm ((a.curve E).dyadic_le_tors j.property) hr

lemma multiplier_zero (hp : (horizontal a s).Step p) (he : p.t = 0) :
    p.multiplier E a =ᶠ[divFilter] 1 := by
  obtain ⟨v,j,r,hv,hr,rfl⟩ := hp.horizontal_cases
  have : r = 0 := Rat.cast_eq_zero.mp he
  subst r
  rw [Wall.multiplier_mk]
  exact wall_zero E hv.integral ((a.curve E).dyadic_le_tors j.property)

lemma multiplier_add (hp : (horizontal a s).Step p) (hq : (horizontal a s).Step q)
    (he : p.Same q) :
    (p + q).multiplier E a =ᶠ[divFilter] p.multiplier E a * q.multiplier E a := by
  obtain ⟨v,j,r,hv,hr,rfl⟩ := hp.horizontal_cases
  obtain ⟨v',j',b,_,hb,rfl⟩ := hq.horizontal_cases
  change v = v' ∧ j = j' at he
  obtain ⟨rfl,rfl⟩ := he
  rw [show Wall.mk v j r + Wall.mk v j b = Wall.mk v j ((r+b : ℚ) : ℝ) by
        rw [Rat.cast_add]; rfl,
    Wall.multiplier_mk, Wall.multiplier_mk, Wall.multiplier_mk]
  exact wall_add E hv.integral ((a.curve E).dyadic_le_tors j.property) hr hb

end Step
end WallDom

namespace Coh

variable (W : Coh) [W.Coords] (E : Curve) (a : Color) (s : Finset ℕ)
    (q : Nat.Primes) (b : ℝ) (j : (a.curve E).dyadic)

lemma hwalls_d_mk (v : QRow ℕ) (r : ℚ) (h : A.PD s) :
    (W.hwalls E a s).d ⟨v, j, r⟩ A = W.act E A (A + r • v.sq) (wall E a v j r) := by
  rw [W.hwalls_d E a s _ h, Wall.multiplier_mk, Wall.wt_rat]

lemma hwalls_im_mk (h : (A - r • v.sq).PD s) :
    (W.hwalls E a s).im ⟨v, j, r⟩ A = (W.act E (A - r • v.sq) A (wall E a v j r)).im := by
  rw [WallRep.im, WallRep.into, Wall.wt_rat, W.hwalls_d_mk E a s j v r h, sub_add_cancel]

lemma hwallsAt_d_mk (v : QRow ℕ) (r : ℚ) (h : A.PD s) :
    (W.hwallsAt E a s q b).d ⟨v, j, r⟩ A = W.actAt E q b A (A + r • v.sq) (wall E a v j r) := by
  rw [W.hwallsAt_d E a s q b _ h, Wall.multiplier_mk, Wall.wt_rat]

lemma hwallsAt_im_mk (h : (A - r • v.sq).PD s) :
    (W.hwallsAt E a s q b).im ⟨v, j, r⟩ A = (W.actAt E q b (A - r • v.sq) A (wall E a v j r)).im := by
  rw [WallRep.im, WallRep.into, Wall.wt_rat, W.hwallsAt_d_mk E a s q b j v r h, sub_add_cancel]

end Coh
end OAI.NumberTheory.BSD.RADCOM
