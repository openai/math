module

public import OAI.Analysis.AsymptoticField.VectorIdentities
public import OAI.Analysis.AsymptoticField.Param
public import OAI.Analysis.AsymptoticField.Step
public import OAI.Analysis.AsymptoticField.DirectionalDerivative
import Mathlib.Analysis.Calculus.Deriv.Pi

/-!
# Rectangular primitive with compact support

Given compactly supported divergence-free `w`, produce a compact
`momentum` with curl `w`. Preserve sharp norm and isotropic jet bounds.
If `w` is horizontal there is no cut-off correction to the most
straightforward impulse: `momentum` is axial.

For the seam in II §RT. See Input.regMom, Input.curl, Input.support_mom,
Input.horizontal and Input.jet below for the guarantees.
-/

open OAI.Combinatorics.Fin
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.BufferedCylinder.Seam.Rectangle

open Analysis.AsymptoticField Set Function Filter Metric Matrix
open scoped Topology FastCol

variable [Scale]

/-- Primitive in one variable. -/
def prim (i : Fin 3) (a : 𝓡) (f : AsymptoticVector3 → 𝓡) (x : AsymptoticVector3) :=
  intervalIntegral a (x i) (fun t => f (update x i t))

local notation "∂[" i "]" => dirDerivWithin univ (asymptoticUnitVec i)

/-! ### One-variable primitive lemmas -/

section Calculus

variable {i j : Fin 3} {a : 𝓡} {f : AsymptoticVector3 → 𝓡} {x : AsymptoticVector3}

def setCoord (i : Fin 3) : 𝓡 × AsymptoticVector3 →L[𝓡] AsymptoticVector3 where
  toFun p := update p.2 i p.1
  map_add' _ _ := update_add ..
  map_smul' _ _ := update_smul ..
  cont := continuous_snd.update _ continuous_fst

theorem regUpdate (i) {S : Set (AsymptoticVector3 × 𝓡)} :
    RegularOn (fun p => update p.1 i p.2) S :=
  (RegularOn.id.snd.prod RegularOn.id.fst).clm (setCoord i)

theorem line (i) (x : AsymptoticVector3) : Regular (update x i) :=
  (RegularOn.id.prod (.const x)).clm (setCoord i)

theorem regPrim (i a) (hf : Regular f) : Regular (prim i a f) :=
  (hf.after (regUpdate i)).ci (.const _)
    (RegularOn.id.apply _) (.of_isOpen isOpen_univ) uniqueDiffOn_univ

private theorem cdPrim (hf : Regular f) (v : AsymptoticVector3) :
    dirDerivWithin univ v (prim i a f) x = prim i a
      (dirDerivWithin univ (update v i 0) f) x + v i • f x := by
  unfold prim
  rw [(hf.after (regUpdate i)).dirDerivWithin_intervalIntegral (.const _) (RegularOn.id.apply _)
    (.of_isOpen isOpen_univ) uniqueDiffOn_univ ordConnected_univ
    (mapsTo_univ ..) (mapsTo_univ ..) (mem_univ x),
      dirDerivWithin_const, (HasRegularDerivAlongAt.id.apply i).eqn,
    update_eq_self, zero_smul, sub_zero]
  congr 1
  apply intervalIntegral_congr
  intro t _
  exact (HasRegularDerivAlongAt.after f
    (((HasRegularDerivAlongAt.const t).prod .id).clm (setCoord i)) hf.atPoint).eqn

theorem prim_vanish (h : ∀ t ∈ uIcc a (x i), f (update x i t) = 0) : prim i a f x = 0 :=
  intervalIntegral_eq_zero_of_uIcc h

theorem prim_self (hf : Regular f) : ∂[i] (prim i a f) x = f x := by
  have h : update (asymptoticUnitVec i) i (0 : 𝓡) = 0 :=
    update_eq_iff.mpr ⟨rfl, fun _ h => Pi.single_eq_of_ne h _⟩
  rw [cdPrim hf, h, prim_vanish (f := dirDerivWithin univ 0 f)
    (fun _ _ => dirDerivWithin_zero_dir _ _)]
  simp [asymptoticUnitVec]

theorem commute (hf : Regular f) (h : i ≠ j) :
    ∂[i] (prim j a f) x = prim j a (∂[i] f) x := by
  have he : asymptoticUnitVec i j = 0 := Pi.single_eq_of_ne h.symm _
  rw [cdPrim hf, update_eq_self_iff.mpr he.symm, he, zero_smul, add_zero]

theorem niPrim (i a) (x : AsymptoticVector3) (hf : Regular f) :
    NearlyInternalOn (fun t => f (update x i t)) (uIcc a (x i)) :=
  (hf.after (line i x)).ni.onSet

theorem prim_dirDerivWithin (hf : Regular f) :
    prim i a (∂[i] f) x = f x - f (update x i a) := by
  unfold prim
  rw [intervalIntegral_eq_sub (niPrim i a x hf), update_eq_self]
  exact fun _ _ => (hasDerivAt_dirDerivWithin_comp hf.atPoint.diff
    (hasDerivAt_update ..)).hasDerivWithinAt

theorem subPrim {g : AsymptoticVector3 → 𝓡} (hf : Regular f) (hg : Regular g) :
    prim i a f x - prim i a g x = prim i a (fun y => f y - g y) x :=
  (intervalIntegral_sub (niPrim i a x hf) (niPrim i a x hg)).symm

/-- Jet bound on the unit ball. -/
def Here (r A : ℝ) (f : AsymptoticVector3 → 𝓡) :=
  ∀ x, ‖x‖ ≤ 1 → JetBound {v | ‖v‖ ≤ r} f x A

variable {r A : ℝ}

private theorem norm_setCoord {t : 𝓡} (ht : ‖t‖ ≤ r) (hx : ‖x‖ ≤ r) :
    ‖setCoord i (t, x)‖ ≤ r := by
  apply (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans ht)).mpr
  intro j
  change ‖update x i t j‖ ≤ _
  by_cases e : j = i
  · rw [e, update_self]
    exact ht
  · rw [update_of_ne e]
    exact (norm_le_pi_norm x j).trans hx

open ContinuousLinearMap in
/-- Integration preserves jet bounds: reduce to a primitive in an
extra parameter, evaluated at an input coordinate. -/
theorem Here.prim (hf : Here r A f) (hreg : Regular f) (hl : r ≤ 1)
    (ha : ‖a‖ ≤ 1) : Here r A (prim i a f) := by
  intro x hx
  have hi : ‖x i - a‖ ≤ 1 := um_sub ((norm_le_pi_norm x i).trans hx) ha
  have h : JetBound (closedBall 0 r ×ˢ {v : AsymptoticVector3 | ‖v‖ ≤ r})
      (fun p => intervalIntegral a p.1 (fun t => f (setCoord i (t, p.2)))) (x i, x) (1 * A) := by
    refine (hreg.after (RegularOn.id.clm (setCoord i))).cjet_intervalIntegral_first
      isOpen_univ isOpen_univ
      ordConnected_univ trivial ⟨trivial, trivial⟩ ?_ hl hi
    intro t ht
    have ht1 := um_pass ((col_step ht).trans hi) ha
    exact (hf _ (norm_setCoord ht1 hx)).comp_linear (setCoord i)
      (fun _ hv => norm_setCoord (mem_closedBall_zero_iff.mp hv.1) hv.2)
  rw [one_mul] at h
  exact JetBound.comp_linear (x := x) ((proj i).prod (ContinuousLinearMap.id ..)) h
    (fun _ hv => ⟨mem_closedBall_zero_iff.mpr ((norm_le_pi_norm _ i).trans hv), hv⟩)

end Calculus

/-! ### Momentum
Use the rectangular primitive from the left: its cost is clear, but
it needn't vanish to the right. To the right it's closed, so we take
its rectangular primitive, this time in the next variable. Subtract
the gradient of a cutoff version of the latter potential. This
potential vanishes at the cusp (both first and second variables
large) since constant there along the third variable.
-/

def box (e : 𝓡) : Set AsymptoticVector3 :=
  {x | |x 0| ≤ e ∧ |x 1| ≤ e ∧ |x 2| ≤ 1}

theorem gap (e : 𝓡) : e - 0.1 < e :=
  sub_lt_self _ (by norm_num)

variable (e : 𝓡) (w : AsymptoticVector3 → AsymptoticVector3)

structure Input : Prop where
  wide : 1 ≤ e
  bound : ‖e‖ ≤ 1
  support : support w ⊆ box (e - 0.1)
  reg : Regular w
  div (x) : cdiv univ w x = 0

def m1 := prim 0 (-e) (fun x => w x 2)
def m2 := prim 0 (-e) (fun x => -w x 1)
def m (x : AsymptoticVector3) : AsymptoticVector3 := ![0, m1 e w x, m2 e w x]

/-- Gauge equals a potential for `m` on the right. -/
def gauge := prim 1 (-e) (m1 e w)

def cut (x : AsymptoticVector3) := cramp (e - 0.05) 0.05 (x 0)

def momentum (x) := m e w x - cgrad univ (fun y => cut e y * gauge e w y) x

theorem regCut : Regular (cut e) :=
  (cramp.reg _ _).after (RegularOn.id.apply 0)

private theorem jetCut (x : AsymptoticVector3) :
    JetBound {v | ‖v‖ ≤ 1} (cut e) x 1 :=
  JetBound.comp_linear (x := x) (g := cramp (e - 0.05) 0.05) (ContinuousLinearMap.proj 0)
    (cramp.jetNorm (r := 1) (by norm_num))
    (fun _ hv => (norm_le_pi_norm _ 0).trans hv)

variable {e w} {x : AsymptoticVector3}

private theorem left (hx : x 0 ≤ e - 0.1) :
    cut e x = 0 ∧ cgrad univ (cut e) x = 0 := by
  have h : cut e =ᶠ[𝓝 x] fun _ => 0 := by
    have hx' : x 0 < e - 0.05 := hx.trans_lt (sub_lt_sub_left (by norm_num) _)
    filter_upwards [(continuous_apply 0).continuousAt.eventually (eventually_lt_nhds hx')]
      with y hy using cramp.left (by norm_num) hy.le
  exact ⟨h.self_of_nhds, (cgrad_congr h).trans (cgrad_const ..)⟩

private theorem right (hx : e < x 0) :
    cut e x = 1 ∧ cgrad univ (cut e) x = 0 := by
  have h : cut e =ᶠ[𝓝 x] fun _ => 1 := by
    filter_upwards [(continuous_apply 0).continuousAt.eventually
      (eventually_gt_nhds hx)] with y hy
    exact cramp.right (by norm_num) ((sub_add_cancel ..).trans_le hy.le)
  exact ⟨h.self_of_nhds, (cgrad_congr h).trans (cgrad_const ..)⟩

namespace Input

variable (h : Input e w)
include h

theorem reg1 : Regular (m1 e w) := regPrim _ _ (h.reg.apply _)
theorem reg2 : Regular (m2 e w) := regPrim _ _ (h.reg.apply _).neg

theorem regM : Regular (m e w) := by
  apply RegularOn.pi
  exact cases_fin_three (RegularOn.const 0) h.reg1 h.reg2

theorem regGauge : Regular (gauge e w) := regPrim _ _ h.reg1

theorem regMom : Regular (momentum e w) :=
  h.regM.sub (((regCut e).mul h.regGauge).cgrad uniqueDiffOn_univ)

theorem d1 (x) : ∂[0] (m1 e w) x = w x 2 := prim_self (h.reg.apply _)
theorem d2 (x) : ∂[0] (m2 e w) x = -w x 1 := prim_self (h.reg.apply _).neg

theorem cross (x) : ∂[1] (m2 e w) x - ∂[2] (m1 e w) x = w x 0 := by
  have H1 := (h.reg.apply 1).neg
  have H2 := h.reg.apply 2
  have he : (fun y =>
      ∂[1] (fun x => -w x 1) y - ∂[2] (fun x => w x 2) y)
      = ∂[0] (fun x => w x 0) := by
    funext y
    have dh := h.div y
    rw [cdiv, Fin.sum_univ_three] at dh
    rw [(h.reg.apply 1).atPoint.cdr.dirDerivWithin_neg]
    simp only [(h.reg.atPoint (x := y)).cdr.dirDerivWithin_apply]
    rw [add_assoc] at dh
    exact (neg_add' ..).symm.trans (neg_eq_of_add_eq_zero_left dh)
  have hz : w (update x 0 (-e)) = 0 := by
    by_contra ht
    have hb := (abs_le.mp (h.support ht).1).1
    rw [update_self] at hb
    exact (neg_lt_neg (gap e)).not_ge hb
  rw [m2, m1, commute H1 (by decide), commute H2 (by decide),
    subPrim (H1.cd uniqueDiffOn_univ _) (H2.cd uniqueDiffOn_univ _),
    he, prim_dirDerivWithin (h.reg.apply 0), hz]
  simp

theorem curlM (x) : ccurl univ (m e w) x = w x := by
  unfold ccurl
  simp only [← (h.regM.atPoint (x := x)).cdr.dirDerivWithin_apply]
  simp [m, h.cross, dirDerivWithin_const, h.d1, h.d2]
  exact ext3 rfl rfl rfl

theorem curl : ccurl univ (momentum e w) = w := by
  ext x : 1
  have hg := ((regCut e).mul h.regGauge).atPoint (x := x)
  unfold momentum
  rw [h.regM.atPoint.ccurl_sub hg.cgrad, h.curlM, hg.ccurl_cgrad, sub_zero]

/-! ### Compactness -/

theorem m_support (hx : m e w x ≠ 0) :
    -e ≤ x 0 ∧ |x 1| ≤ e - 0.1 ∧ |x 2| ≤ 1 := by
  have hw : ∃ t ∈ uIcc (-e) (x 0), w (update x 0 t) ≠ 0 := by
    by_contra! hn
    apply hx
    have h1 : m1 e w x = 0 := prim_vanish (fun t ht => by rw [hn t ht]; rfl)
    have h2 : m2 e w x = 0 := prim_vanish (fun t ht => by rw [hn t ht]; simp)
    rw [m, h1, h2]
    exact ext3 rfl rfl rfl
  obtain ⟨t, ht, hn⟩ := hw
  obtain ⟨h0, h1, h2⟩ := h.support hn
  rw [update_self, abs_le] at h0
  refine ⟨?_, by simpa using h1, by simpa using h2⟩
  by_contra! hl
  rw [uIcc_of_ge hl.le] at ht
  exact (neg_lt_neg (gap e)).not_ge (h0.1.trans ht.2)

theorem gradGauge (hx : e - 0.1 < x 0) :
    cgrad univ (gauge e w) x = m e w x := by
  have hw (t) : w (update x 1 t) = 0 := by
    by_contra hn
    have h0 := (abs_le.mp (h.support hn).1).2
    exact hx.not_ge (by simpa using h0)
  apply ext3
  · change ∂[0] (prim _ _ _) x = 0
    rw [commute h.reg1 (by decide)]
    apply prim_vanish
    intro t _
    rw [h.d1, hw]
    rfl
  · exact prim_self h.reg1
  · change ∂[2] (prim _ _ _) x = m2 e w x
    rw [commute h.reg1 (by decide)]
    have hn : m e w (update x 1 (-e)) = 0 := by
      by_contra hn
      have hb := (abs_le.mp (h.m_support hn).2.1).1
      rw [update_self] at hb
      exact (neg_lt_neg (gap e)).not_ge hb
    calc
      _ = prim 1 (-e) (∂[1] (m2 e w)) x := by
        apply intervalIntegral_congr
        intro t _
        have hc := h.cross (update x 1 t)
        rw [hw] at hc
        exact (sub_eq_zero.mp hc).symm
      _ = _ := by
        rw [prim_dirDerivWithin h.reg2, show m2 e w _ = 0 from congrFun hn 2, sub_zero]

theorem formula (x) :
    momentum e w x = (1 - cut e x) • m e w x - gauge e w x • cgrad univ (cut e) x := by
  have d : cgrad univ (fun y => cut e y * gauge e w y) x =
      gauge e w x • cgrad univ (cut e) x + cut e x • cgrad univ (gauge e w) x := by
    ext i
    simp only [cgrad, (regCut e).atPoint.cdr.dirDerivWithin_mul h.regGauge.atPoint.cdr,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_comm _ (gauge e w x)]
  rw [momentum, d]
  rcases le_or_gt (x 0) (e - 0.1) with hl | hr
  · simp [(left hl).1]
  · rw [h.gradGauge hr, sub_smul, one_smul]
    abel

private theorem high (hx : 1 < |x 2|) : gauge e w x = 0 := by
  apply prim_vanish
  intro t _
  have hm : m e w (update x 1 t) = 0 := by
    by_contra hn
    exact hx.not_ge (by simpa using (h.m_support hn).2.2)
  exact congrFun hm 1

private theorem corner (hr : e - 0.1 < x 0) (hx : e < |x 1|) :
    gauge e w x = 0 := by
  have he : prim 2 2 (∂[2] (gauge e w)) x = 0 := by
    apply prim_vanish
    intro t _
    have hm : m e w (update x 2 t) = 0 := by
      by_contra hn
      have hb : |x 1| ≤ e - 0.1 := by simpa using (h.m_support hn).2.1
      exact hx.not_ge (hb.trans (gap e).le)
    exact congrFun ((h.gradGauge (by simpa)).trans hm) 2
  rw [prim_dirDerivWithin h.regGauge, h.high (x := update x 2 2) (by rw [update_self]; norm_num),
    sub_zero] at he
  exact he

theorem support_mom : Function.support (momentum e w) ⊆ box e := by
  intro x hx
  change momentum e w x ≠ 0 at hx
  rw [h.formula] at hx
  have hu : x 0 ≤ e := by
    by_contra! he
    exact hx (by simp [(right he).1, (right he).2])
  by_cases hm : m e w x = 0
  · rw [hm, smul_zero] at hx
    have hg : gauge e w x ≠ 0 := fun hg => hx (by simp [hg])
    have hr : e - 0.1 < x 0 := lt_of_not_ge (fun he => hx (by simp [(left he).2]))
    have he : -e ≤ e - 0.1 :=
      (neg_nonpos.mpr (zero_le_one.trans h.wide)).trans
        (sub_nonneg.mpr (le_trans (by norm_num) h.wide))
    exact ⟨abs_le.mpr ⟨he.trans hr.le, hu⟩,
      le_of_not_gt fun hn => hg (h.corner hr hn), le_of_not_gt fun hn => hg (h.high hn)⟩
  · obtain ⟨ha, hb, hc⟩ := h.m_support hm
    exact ⟨abs_le.mpr ⟨ha, hu⟩, hb.trans (gap e).le, hc⟩

omit h in
theorem horizontal (hw : ∀ x, w x 2 = 0) (x) :
    momentum e w x = ![0, 0, m2 e w x] := by
  have h1 (y) : m1 e w y = 0 := prim_vanish (fun _ _ => hw _)
  have hg : (fun y => cut e y * gauge e w y) = fun _ => 0 := by
    funext y
    rw [show gauge e w y = 0 from prim_vanish (fun _ _ => h1 _), mul_zero]
  rw [momentum, hg, cgrad_const, sub_zero, m, h1]

private theorem small (hx : momentum e w x ≠ 0) : ‖x‖ ≤ 1 := by
  obtain ⟨h0, h1, h2⟩ := h.support_mom hx
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  have hi : |x i| ≤ e := cases_fin_three h0 h1 (h2.trans h.wide) i
  exact (norm_le_norm_of_abs_le_abs (hi.trans (le_abs_self _))).trans h.bound

/-! ### Jet bounds -/

/-- Preserves the full jet bound, at any small radius. The cutoff gradient
has unit jets *at unit scale*, so this doesn't incur even a single
differentiation cost at input scale; see `formula`. -/
theorem jet {r A : ℝ} (hl : r ≤ 1)
    (hw : ∀ x, JetBound {v | ‖v‖ ≤ r} w x A) (x) :
    JetBound {v | ‖v‖ ≤ r} (momentum e w) x A := by
  have hA := (hw x).nonneg
  rcases lt_or_ge 1 ‖x‖ with hx | hx
  · apply (JetBound.zero hA).congr
    filter_upwards [continuous_norm.continuousAt.eventually (eventually_gt_nhds hx)] with y hy
    exact of_not_not (fun hn => hy.not_ge (h.small hn))
  have he : ‖-e‖ ≤ 1 := by simpa using h.bound
  have h1 : Here r A (m1 e w) :=
    Here.prim (fun y _ => (hw y).apply _) (h.reg.apply 2) hl he
  have h2 : Here r A (m2 e w) :=
    Here.prim (fun y _ => ((hw y).apply _).neg) (h.reg.apply 1).neg hl he
  have hg : Here r A (gauge e w) := h1.prim h.reg1 hl he
  have hm : JetBound {v | ‖v‖ ≤ r} (m e w) x A := by
    apply JetBound.pi hA
    exact cases_fin_three (JetBound.zero hA) (h1 x hx) (h2 x hx)
  have hd : JetBound {v | ‖v‖ ≤ 1} (cgrad univ (cut e)) x 1 := by
    apply JetBound.pi zero_le_one
    intro i
    exact (jetCut e x).cd (norm_asymptoticUnitVec i).le
  have hs : {v : AsymptoticVector3 | ‖v‖ ≤ r} ⊆ {v | ‖v‖ ≤ 1} := fun _ hh => le_trans hh hl
  rw [funext h.formula]
  exact ((((JetBound.const 1).sub ((jetCut e x).mono_set hs)).smul hm).sub
    ((hg x hx).smul (hd.mono_set hs))).mono (by simp)

end Input

end HarmonicTransfer.BufferedCylinder.Seam.Rectangle

end

end OAI.MathematicalPhysics.NavierStokes
