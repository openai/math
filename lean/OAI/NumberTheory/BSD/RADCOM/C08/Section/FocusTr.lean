module
public import OAI.NumberTheory.BSD.RADCOM.C08.Section.Scaling
public import OAI.NumberTheory.BSD.RADCOM.C08.Core.Theory
import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Mass
import OAI.NumberTheory.BSD.RADCOM.C08.Core.ActionBundle
import OAI.NumberTheory.BSD.RADCOM.Pressure.Slice
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.BundleLaw
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawConv

/-!
# Transport good focus via slope scaling
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} [W.Metric] {G : QGroup}

namespace CoreAction.Code
variable {Φ : CoreAction W G} [Φ.PScaling] {A : W.C.Ob} {a b : W.G.Cut}


private lemma scale {S T : W.C.Ob} (hS : W.Bundle S) (hT : W.Bundle T)
    (z : Z G) (e : ∀ t, (W.D T).H (z.R * t) = z.R * (W.D S).H t) :
    W.slope T = (W.slope S).dilate z.R := by
  refine SLaw.call_ext fun t => ?_
  rw [← mul_inv_cancel_left₀ z.R_pos.ne' t, SLaw.call_dilate _ z.R_pos.le,
    hS.slope_call, hT.slope_call, e]

lemma slope_tr_cell (ha : Φ.Code A a) (hb : Φ.Code A b) (hab : a ≤ b) (z : Z G) :
    W.slope (W.cell A (Φ.tr A a z) (Φ.tr A b z)) =
      (W.slope (W.cell A a b)).dilate z.R := by
  have l := (ha.core.tr_le_tr hb.core z).mpr hab
  refine scale (ha.reg.cell hb.reg hab) ((ha.tr z).reg.cell (hb.tr z).reg l) z fun t => ?_
  rw [(ha.tr z).reg.H_cell (hb.tr z).reg l, ha.reg.H_cell hb.reg hab,
    ha.H_tr_Icc hb hab, ha.score_tr, mul_sub]

lemma slope_tr_pre (ha : Φ.Code A a) (z : Z G) :
    W.slope (W.pre A (Φ.tr A a z)) =
      (W.slope (W.pre A a)).dilate z.R := by
  refine scale ha.reg.bundle_pre (ha.tr z).reg.bundle_pre z fun t => ?_
  rw [(ha.tr z).reg.H_pre, ha.reg.H_pre, ha.H_tr_le]


lemma slope_tr_post (ha : Φ.Code A a) (z : Z G) :
    W.slope (W.post A (Φ.tr A a z)) =
      (W.slope (W.post A a)).dilate z.R := by
  refine scale ha.reg.bundle_post (ha.tr z).reg.bundle_post z fun t => ?_
  rw [(ha.tr z).reg.H_post, ha.reg.H_post, ha.H_tr_ge, ha.score_tr, mul_sub]

end CoreAction.Code

namespace Kernel.GoodFocus

variable [W.Strict] {R : Rotor W G} [R.KernelRules] [R.action.PScaling]
  {T : Kernel W G} {F : Profile G} {z : Z G} {M : W.G.Cut} {ε : ℝ}

lemma tr (h : T.GoodFocus F z M ε) (hT : T.Input R)
    (hM : R.action.Core T.obj M) (u : Z G) :
    T.GoodFocus (F.rt u) (z * u) (R.action.tr T.obj M u) ε := by
  have a : R.action.Code T.obj M := ⟨hM,h.mask⟩
  have b : R.action.Code T.obj (T.ker F) := ⟨hT.core F,h.reg⟩
  have c := a.inf b
  have hu := u.R_pos
  refine {
    lsc := h.lsc.rt u
    thin := h.thin.rt u
    mass_pos := by rw [Profile.mass_rt]; exact h.mass_pos
    mass_le := by rw [Profile.mass_rt]; exact h.mass_le
    comass_pos := by rw [Profile.comass_rt]; exact mul_pos hu h.comass_pos
    comass_le := ?_
    comass_close := ?_
    reg := by rw [← hT.tr_ker]; exact (b.tr u).reg
    mask := (a.tr u).reg
    rank := ?_
    cost := ?_
    objective := ?_
    dev := ?_ }

  · rw [Profile.comass_rt,Z.R_mul]
    linear_combination u.R * h.comass_le
  · rw [Profile.comass_rt,Z.R_mul,Profile.mass_rt,mul_comm z.R u.R,
      mul_assoc u.R, ← mul_sub, abs_mul, abs_of_pos hu]
    linear_combination u.R * h.comass_close
  · rw [← hT.tr_ker, ← hM.tr_inf b.core, c.core.len_tr, hM.len_tr, Profile.mass_rt]
    exact h.rank
  · rw [a.deg_tr, Z.R_mul, Profile.mass_rt]
    linear_combination u.R * h.cost
  · rw [← hT.tr_ker, ← hM.tr_inf b.core, c.core.len_tr, c.deg_tr, Z.R_mul,
      Profile.mass_rt, Profile.comass_rt]
    linear_combination u.R * h.objective
  · rw [← hT.tr_ker, ← hM.tr_inf b.core, c.slope_tr_cell a inf_le_left, hM.len_tr,
      Z.R_mul,mul_comm z.R u.R,mul_assoc u.R,SLaw.dev_dilate,abs_of_pos hu,Profile.mass_rt]
    linear_combination u.R * h.dev

lemma tr_full (h : T.GoodFocus F z (W.η.ob T.obj).full ε)
    (hT : T.Input R) (u : Z G) :
    T.GoodFocus (F.rt u) (z * u) (W.η.ob T.obj).full ε := by
  have := h.tr hT (hT.neutral.core_full _) u
  rwa [hT.neutral.tr_full R.action] at this

lemma tr_one (h : T.GoodFocus F 1 (W.η.ob T.obj).full ε)
    (hT : T.Input R) (u : Z G) :
    T.GoodFocus (F.rt u) u (W.η.ob T.obj).full ε := by
  simpa using h.tr_full hT u

end Kernel.GoodFocus
end OAI.NumberTheory.BSD.RADCOM
