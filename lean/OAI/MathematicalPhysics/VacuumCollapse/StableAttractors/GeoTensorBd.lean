module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBase
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Est.CalcEstPower
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Mat.GeoTensorNorm
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts

/-! # Asymptotic matrix estimates -/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

variable {d e f : ℕ} {A : ℋ (Mat d e)} {B : ℋ (Mat e f)}
  {P Q : ℋ (Mat d)} {x : ℋ (X e)} {y : ℋ (X d)}

namespace Gauge.Dom
open scoped Est

variable {G : Gauge} {a b c : ℋ ℝ}

private lemma by_bound {E : Type*} [Norm E] {x : ℋ E} (h : G.Dom a b) {k : ℝ}
    (hk : Ev (‖x‖ ≤ k * a)) : G.Dom x b :=
  (h.const_mul k).mono_left (hk.mono fun h => h.trans (le_abs_self _))

@[est] lemma tp (ha : G.Dom A a) : G.Dom A.tp a :=
  ha.mono_left (Ev.all (Mat.norm_tp_le _))

@[est] lemma mv (ha : G.Dom A a) (hx : G.Dom x b) : G.Dom (A.mv x) (a * b) :=
  by_bound (ha.norm.mul hx.norm) (Ev.all (Mat.norm_mv_le ..))

@[est] lemma mm (ha : G.Dom A a) (hb : G.Dom B b) : G.Dom (A.mm B) (a * b) :=
  by_bound (ha.norm.mul hb.norm) (Ev.all (Mat.norm_mm_le ..))

@[est] lemma tr (hp : G.Dom P a) : G.Dom P.tr a :=
  by_bound hp.norm (Ev.all (Mat.norm_tr_le ..))

@[est] lemma bil (ha : G.Dom A a) (hy : G.Dom y b) (hx : G.Dom x c) :
    G.Dom (A.bil y x) (a * b * c) :=
  by_bound ((ha.norm.mul hy.norm).mul hx.norm) (Ev.all (Mat.norm_bil_le ..))

@[est] lemma pull (hp : G.Dom P a) (ha : G.Dom A b) : G.Dom (P.pull A) (b * (a * b)) :=
  ha.tp.mm (hp.mm ha)

@[est] lemma det (hp : G.Dom P a) : G.Dom P.det (a ^ d) :=
  by_bound (hp.norm.pow d) (Ev.all (Mat.norm_det_le ..))

@[est] lemma mat_inv (hp : G.Dom P a) (hd : G.Dom P.det⁻¹ b) :
    G.Dom P.inv (a ^ (d - 1) * b) := by
  have h := (hp.norm.pow (d - 1)).mul (hd.norm.congr (Ev.all (norm_inv _)))
  exact by_bound h (Ev.all (Mat.norm_inv_le ..))

lemma det_sub (hp : G.Dom P a) (hq : G.Dom Q a) (h : G.Dom (P - Q) b) :
    G.Dom (P.det - Q.det) (a ^ (d - 1) * b) := by
  apply by_bound (((hp.norm.max hq.norm).pow (d - 1)).mul h.norm) (k := d.factorial * d)
  apply Ev.all
  intro
  rw [← mul_assoc]
  exact Mat.norm_det_sub_le ..

lemma mat_inv_sub (hp : G.Dom P.inv a) (hq : G.Dom Q.inv b)
    (p : Ev (P.det ≠ 0)) (q : Ev (Q.det ≠ 0)) (h : G.Dom (P - Q) c) :
    G.Dom (P.inv - Q.inv) (a * c * b) := by
  apply ((hp.mm h).mm hq).neg.congr
  evt [p, q]
  rw [Mat.mm_sub, Mat.inv_mm_self p, Mat.sub_mm, Mat.one_mm, Mat.mm_assoc, Mat.mm_inv q, Mat.mm_one,
    neg_sub]

end Gauge.Dom

namespace Scale.Bd

open Est
variable {K : Scale} {a b c : ℝ}

@[est] lemma tp (ha : K.Bd a A) : K.Bd a A.tp :=
  of_dom ha.dom.tp

@[est] lemma mv (ha : K.Bd a A) (hx : K.Bd b x) : K.Bd (a + b) (A.mv x) :=
  of_dom_bd (ha.dom.mv hx.dom) (bd_pow_K.mul bd_pow_K)

@[est] lemma mm (ha : K.Bd a A) (hb : K.Bd b B) : K.Bd (a + b) (A.mm B) :=
  of_dom_bd (ha.dom.mm hb.dom) (bd_pow_K.mul bd_pow_K)

@[est] lemma tr (hp : K.Bd a P) : K.Bd a P.tr :=
  of_dom hp.dom.tr

@[est] lemma bil (ha : K.Bd a A) (hy : K.Bd b y) (hx : K.Bd c x) :
    K.Bd (a + b + c) (A.bil y x) :=
  of_dom_bd (ha.dom.bil hy.dom hx.dom) ((bd_pow_K.mul bd_pow_K).mul bd_pow_K)

@[est] lemma pull (hp : K.Bd a P) (ha : K.Bd b A) : K.Bd (a + 2 * b) (P.pull A) :=
  (ha.tp.mm (hp.mm ha)).mono (by linarith)

@[est] lemma det (hp : K.Bd a P) : K.Bd (a * d) P.det :=
  of_dom_bd hp.dom.det (bd_pow_K.pow _)

@[est] lemma mat_inv (hp : K.Bd a P) (hd : K.Lo b P.det) :
    K.Bd (a * ↑(d - 1) - b) P.inv := by
  rw [sub_eq_add_neg]
  exact of_dom_bd (hp.dom.mat_inv hd.inv.dom) ((bd_pow_K.pow _).mul bd_pow_K)

lemma det_sub (hp : K.Bd a P) (hq : K.Bd a Q) (h : K.Bd b (P - Q)) :
    K.Bd (a * ↑(d - 1) + b) (P.det - Q.det) :=
  of_dom_bd (hp.dom.det_sub hq.dom h.dom) ((bd_pow_K.pow _).mul bd_pow_K)

lemma mat_inv_sub (hp : K.Bd a P.inv) (hq : K.Bd b Q.inv)
    (p : Ev (P.det ≠ 0)) (q : Ev (Q.det ≠ 0)) (h : K.Bd c (P - Q)) :
    K.Bd (a + c + b) (P.inv - Q.inv) :=
  of_dom_bd (hp.dom.mat_inv_sub hq.dom p q h.dom) ((bd_pow_K.mul bd_pow_K).mul bd_pow_K)

lemma det_lo (hp : K.Bd 0 P.inv) (p : Ev (P.det ≠ 0)) :
    K.Lo 0 P.det := by
  have h : K.Bd 0 P.det⁻¹ :=
    (hp.det.congr (Ev.all (Mat.det_inv _))).mono (by simp)
  simpa using h.inv (p.mono fun h => inv_ne_zero h)

lemma mv₀ (ha : K.Bd 0 A) (hx : K.Bd b x) : K.Bd b (A.mv x) :=
  (ha.mv hx).mono (zero_add _).le

lemma mm₀ (ha : K.Bd 0 A) (hb : K.Bd b B) : K.Bd b (A.mm B) :=
  (ha.mm hb).mono (zero_add _).le

lemma det₀ (hp : K.Bd 0 P) : K.Bd 0 P.det :=
  hp.det.mono (zero_mul _).le

lemma mat_inv₀ (hp : K.Bd 0 P) (hd : K.Lo 0 P.det) : K.Bd 0 P.inv :=
  (hp.mat_inv hd).mono (by simp)

lemma dom_mv (ha : K.Bd 0 A) (x : ℋ (X e)) : K.g.Dom (A.mv x) ‖x‖ :=
  ((zero_iff.mp ha).mv .self_norm).congr_right (Ev.all (one_mul _))

lemma dom_of_mv (hp : K.Bd 0 P.inv) (hd : Ev (P.det ≠ 0))
    (y : ℋ (X d)) : K.g.Dom y ‖P.mv y‖ :=
  (hp.dom_mv (P.mv y)).congr (hd.mono fun h => Mat.inv_mv_mv h _)

lemma lo_mv (hp : K.Bd 0 P.inv) (hd : Ev (P.det ≠ 0))
    (hy : K.Lo a y) : K.Lo a (P.mv y) :=
  Lo.of_dom (hy.dom.trans (hp.dom_of_mv hd _).norm)

lemma mag_mv (hp : K.Bd 0 P) (hd : K.Lo 0 P.det)
    (hy : K.Mag a y) : K.Mag a (P.mv y) :=
  ⟨hp.mv₀ hy.bd, (hp.mat_inv₀ hd).lo_mv hd.ne_zero hy.lo⟩

end Scale.Bd

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
