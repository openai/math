module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectExteriorTNewtonTuning
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Open tests: regular inclinations

Return to the Newton solutions, in one of the two regimes of
`Example`, at the scale of the leading tilt. Here:

* Inclinations of the states and widths.
* Regular parts of the field, and the critical-point test for D.
* These expansions use the full field without satellites, or away
  from the spikes. They also apply at a spike when evaluating with
  the local satellite omitted.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace ADS.Ext.T.Newton
open Ultra.Extensions
open scoped RealArith

open Filter Set Topology
open scoped ContDiff ComplexConjugate FastInstances FastInstances.Normed
open Complex (I)
open scoped Real

open Ultra

open J.Model (SameAngle)
open Function (Periodic)

/-! ## More ultrapower and circle tools -/

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Near.zxCast {x : Hy ℝ} {a : ℝ}
    (h : x ⇝₀ a) : Complex.ofReal x ⇝₀ (a : ℂ) :=
  h.map_nhds Complex.ofRealCLM.continuous.continuousAt

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Near.zxRe {x : Hy ℂ} {a : ℂ}
    (h : x ⇝₀ a) : x.re ⇝₀ a.re :=
  h.map_nhds Complex.reCLM.continuous.continuousAt

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Near.zxIm {x : Hy ℂ} {a : ℂ}
    (h : x ⇝₀ a) : x.im ⇝₀ a.im :=
  h.map_nhds Complex.imCLM.continuous.continuousAt

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Near.zxStar {x : Hy ℂ} {a : ℂ}
    (h : x ⇝₀ a) : conj x ⇝₀ conj a :=
  h.map_nhds Complex.conjCLE.continuous.continuousAt

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Near.zxSqrt {x : Hy ℝ} {a : ℝ}
    (h : x ⇝₀ a) : √x ⇝₀ √a :=
  h.map_nhds Real.continuous_sqrt.continuousAt

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Near.zxCos {x : Hy ℝ} {a : ℝ}
    (h : x ⇝₀ a) : Real.cos x ⇝₀ Real.cos a :=
  h.map_nhds Real.continuous_cos.continuousAt

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Near.zxSin {x : Hy ℝ} {a : ℝ}
    (h : x ⇝₀ a) : Real.sin x ⇝₀ Real.sin a :=
  h.map_nhds Real.continuous_sin.continuousAt

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Near.zxCis {x : Hy ℝ} {a : ℝ}
    (h : x ⇝₀ a) : cis x ⇝₀ cis a :=
  h.map_nhds cis_cont.continuousAt

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Near.zxAt {x : Hy E} {a : E}
    (h : x ⇝₀ a) (L : E →L[ℝ] F) : L x ⇝₀ L a :=
  h.map_nhds L.continuous.continuousAt

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Near.zxEq {α : Type} [TopologicalSpace α]
    {x y : Hy α} {a b : α} (h : x ⇝₀ a) (e : a = b)
    (he : ∀ [UIdx], x = y) : y ⇝₀ b :=
  (h.qto e).congr (.of_forall he)

def Turn := SameAngle

lemma Turn.keep {α : Type} {s t : ℝ} {f : ℝ → α}
    (h : Turn s t) (hp : Periodic f (2*π)) : f s = f t := by
  obtain ⟨n,rfl⟩ := h
  exact hp.int_mul n t

lemma Turn.cisEq {s t : ℝ} (h : Turn s t) : cis s = cis t :=
  h.keep cis_periodic

lemma turn_of_eq {s t : ℝ} (h : cis s = cis t) : Turn s t := by
  have hc : Real.cos s = Real.cos t := (congrArg Complex.re h : (cis s).re = (cis t).re)
  have hs : Real.sin s = Real.sin t := (congrArg Complex.im h : (cis s).im = (cis t).im)
  have e : Real.cos (s-t) = 1 := by
    rw [Real.cos_sub, hc, hs]
    rarith [Real.sin_sq_add_cos_sq t]
  obtain ⟨n,hn⟩ := (Real.cos_eq_one_iff _).mp e
  exact ⟨n, by rarith [hn]⟩

lemma Turn.symm {s t : ℝ} (h : Turn s t) : Turn t s :=
  turn_of_eq h.cisEq.symm

lemma Turn.trans {s t u : ℝ} (h : Turn s t) (g : Turn t u) : Turn s u :=
  turn_of_eq (h.cisEq.trans g.cisEq)

lemma Turn.neg {s t : ℝ} (h : Turn s t) : Turn (-s) (-t) :=
  turn_of_eq (by rw [cis_neg,cis_neg,h.cisEq])

lemma turn_back (s : ℝ) : ∃ u ∈ Icc (-π) π, Turn s u := by
  obtain ⟨n,hn⟩ :=
    (existsUnique_sub_zsmul_mem_Ico (by positivity : 0 < 2*π) s (-π)).exists
  rw [show -π+2*π=π by rarith, zsmul_eq_mul] at hn
  exact ⟨_, Ico_subset_Icc_self hn, n, by rarith⟩

lemma sector (s : Hy ℝ) :
    ∃ (u : Hy ℝ) (θ : ℝ), u ⇝₀ θ ∧ Ev (Turn s u) := by
  have h : Ev (∃ v ∈ Icc (-π) π, Turn s v) := .of_forall (turn_back _)
  obtain ⟨u,hu⟩ := ev_exists.mp h
  obtain ⟨θ,_,hn⟩ := isCompact_Icc.exists_near hu.left
  exact ⟨_,_,hn,hu.right⟩

lemma direction (s : Hy ℝ) : ∃ θ, cis s ⇝₀ cis θ := by
  obtain ⟨_,θ,h,he⟩ := sector s
  exact ⟨θ, h.zxCis.congr (he.mono fun e => e.cisEq.symm)⟩

lemma translate {s : Hy ℝ} {θ : ℝ} (h : cis s ⇝₀ cis θ) :
    ∃ u : Hy ℝ, u ⇝₀ θ ∧ Ev (Turn s u) := by
  obtain ⟨v,φ,hv,he⟩ := sector s
  obtain ⟨n,rfl⟩ := turn_of_eq (h.eq_of_eq hv.zxCis (he.mono fun e => e.cisEq))
  exact ⟨_, hv.add (.const _), he.mono fun e => e.trans (.symm ⟨n,rfl⟩)⟩

/-! ## First-order expansions -/

def incr (t : ℝ) (x y : E) := t⁻¹ • (x-y)

lemma incr_real (t x y : ℝ) : incr t x y = (x-y)/t :=
  (div_eq_inv_mul ..).symm

lemma incr_near {x y : Hy E} {t : Hy ℝ} {a d : E}
    (hy : y ⇝₀ a) (ht : Tiny t) (h : incr t x y ⇝₀ d) :
    x ⇝₀ a :=
  ((((ht.tends.smul h).add hy).qto (by rw [zero_smul, zero_add])).congr
    (ht.ne.mono fun e => by rw [incr, smul_smul, mul_inv_cancel₀ e, one_smul, sub_add_cancel]))

lemma incr_map {x y : Hy E} {t : Hy ℝ} {d : E}
    (h : incr t x y ⇝₀ d) (L : E →L[ℝ] F) :
    incr t (L x) (L y) ⇝₀ L d :=
  (h.zxAt L).zxEq rfl (by intro; rw [incr,incr,map_smul,map_sub])

lemma incr_zero {x y : Hy E} {t : Hy ℝ}
    (h : ‖x-y‖ ≺ t) : incr t x y ⇝₀ 0 := by
  apply near_nhds_iff.mpr
  refine (h.qratio.norm.qto (norm_zero)).qsmall.qtoL (.of_forall ?_)
  intro
  rw [dist_zero_right, incr, norm_smul, div_eq_inv_mul, norm_mul, norm_norm]

lemma incr_trans {x y z : Hy E} {t : Hy ℝ} {d : E}
    (h : ‖x-y‖ ≺ t) (g : incr t y z ⇝₀ d) : incr t x z ⇝₀ d :=
  ((incr_zero h).add g).zxEq (zero_add _) (by
    intro
    rw [incr,incr,incr,← smul_add,sub_add_sub_cancel])

/-- Scalar expansions. -/
structure Step (t x : Hy ℝ) (a d : ℝ) : Prop where
  tends : x ⇝₀ a
  coeff : (x-a)/t ⇝₀ d

namespace Step

variable {t x y : Hy ℝ} {a b d e : ℝ}

lemma via_incr (ht : Tiny t) (h : incr t x a ⇝₀ d) : Step t x a d :=
  ⟨incr_near (.const _) ht h, h.zxEq rfl (incr_real ..)⟩

lemma const (a : ℝ) : Step t a a 0 :=
  ⟨.const _, (Near.const 0).zxEq rfl (by intro; rw [sub_self, zero_div])⟩

lemma low (ht : Tiny t) (h : x-a ≺ t) : Step t x a 0 :=
  via_incr ht (h.qratio.zxEq rfl (incr_real ..).symm)

lemma as_eq (h : Step t x a d) (ha : a = b) (hd : d = e) : Step t x b e :=
  ha ▸ hd ▸ h

lemma zero (h : Step t x 0 d) : x/t ⇝₀ d :=
  h.coeff.zxEq rfl (by intro; rw [sub_zero])

lemma add (hx : Step t x a d) (hy : Step t y b e) :
    Step t (x+y) (a+b) (d+e) :=
  ⟨hx.tends.add hy.tends, (hx.coeff.add hy.coeff).zxEq rfl (by intro; rarith)⟩

lemma sub (hx : Step t x a d) (hy : Step t y b e) :
    Step t (x-y) (a-b) (d-e) :=
  ⟨hx.tends.sub hy.tends, (hx.coeff.sub hy.coeff).zxEq rfl (by intro; rarith)⟩

lemma mul (hx : Step t x a d) (hy : Step t y b e) :
    Step t (x*y) (a*b) (d*b+a*e) :=
  ⟨hx.tends.mul hy.tends,
    ((hx.coeff.mul hy.tends).add ((Near.const a).mul hy.coeff)).zxEq rfl (by intro; rarith)⟩

lemma div (hx : Step t x a d) (hy : Step t y b e) (hb : b ≠ 0) :
    Step t (x/y) (a/b) ((d-a/b*e)/b) :=
  ⟨hx.tends.div hy.tends hb,
    ((hx.coeff.sub ((Near.const _).mul hy.coeff)).div hy.tends hb).congr
      ((hy.tends.ev_ne (.const _) hb).mono fun hn => by
        simp only [div_eq_mul_inv]
        rarith [mul_inv_cancel₀ hn * (a * b⁻¹ * t⁻¹),
          mul_inv_cancel₀ hb * (a * t⁻¹ * y⁻¹)])⟩

lemma congr (h : Step t x a d) (e : Ev (x = y)) :
    Step t y a d :=
  ⟨h.tends.congr e, h.coeff.congr (e.mono fun he => by rw [he])⟩

lemma pow_one (h : Step t x 1 d) (n : ℕ) : Step t (x^n) 1 (n*d) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,zero_mul]
    exact (const 1).congr (.of_forall (pow_zero _).symm)
  | succ n ih =>
    rw [Nat.cast_succ]
    exact ((ih.mul h).as_eq (one_mul _) (by rarith)).congr (.of_forall (pow_succ ..).symm)

end Step

/-! ## Variation of the state -/

lemma fold_turn (s : ℝ) :
    (∃ v : Arc, Turn s v) ∨ (∃ v : Arc, Turn (-s) v) := by
  obtain ⟨u,hu,h⟩ := turn_back s
  rcases le_total 0 u with hp|hp
  · exact .inl ⟨⟨_,hp,hu.2⟩, h⟩
  · exact .inr ⟨⟨_,neg_nonneg.mpr hp,neg_le.mpr hu.1⟩, h.neg⟩

lemma Turn.state {s t : ℝ} (h : Turn s t) :
    roundState s = roundState t := by
  rw [roundState,roundState,h.cisEq]

lemma Turn.tip_eq {s t : ℝ} (h : Turn s t) :
    tip s = tip t := by
  have hc : Real.cos s = Real.cos t :=
    (congrArg Complex.re h.cisEq : (cis s).re = (cis t).re)
  have hs : Real.sin s = Real.sin t :=
    (congrArg Complex.im h.cisEq : (cis s).im = (cis t).im)
  rw [tip,tip,h.cisEq,hc,hs]

lemma round_neg (s : ℝ) : (roundState (-s)).rev = roundState s := by
  have e : conj (cis (-s)) = cis s := by simp [cis_neg]
  exact Phase.ext e e rfl (neg_zero) rfl (neg_zero)

lemma tip_neg (s : ℝ) : (tip (-s)).rev = tip s := by
  unfold tip
  rw [Real.cos_neg,Real.sin_neg,cis_neg]
  have e {a b c : ℝ} (h : -b = c) :
      conj (conj (cis s) * Complex.mk a b) = cis s * Complex.mk a c := by
    rw [map_mul, starRingEnd_self_apply, ← h]
    rfl
  apply Phase.ext
  · apply e; rarith
  · apply e; rarith
  · rfl
  · change -(8/7 * -Real.sin s) = 8/7 * Real.sin s
    rarith
  · rfl
  · change -(-4 * -Real.sin s) = -4 * Real.sin s
    rarith

variable {o : Hy Request} {t s : Hy ℝ} {θ : ℝ}

namespace Profile

variable (hp : Profile o t)
include hp

lemma track_slope :
    incr t o.trace circle ⇝₀ deriv tilted 0 := by
  refine incr_trans hp.trace ?_
  have ht : Near (𝓝[≠] (0:ℝ)) t := hp.tiny.tends.within hp.tiny.ne
  apply (ht.map (hasDerivAt_iff_tendsto_slope.mp tilted_tangent.deriv)).zxEq rfl
  intro
  rw [slope_def_module, sub_zero, tilted_tangent.value, incr]

lemma track : o.trace ⇝₀ circle :=
  incr_near (.const _) hp.tiny hp.track_slope

lemma rise (hs : cis s ⇝₀ cis θ) :
    incr t (o.X s) (roundState s) ⇝₀ tip θ := by
  have half_case {s : Hy ℝ} {θ : ℝ} (hs : cis s ⇝₀ cis θ)
      (hv : Ev (∃ v : Arc, Turn s v)) :
      incr t (o.X s) (roundState s) ⇝₀ tip θ := by
    obtain ⟨v,hv⟩ := ev_exists.mp hv
    obtain ⟨φ,hn⟩ := exists_near_of_compactSpace v
    have ha : (Subtype.val v) ⇝₀ (φ : ℝ) := hn.map_nhds continuous_subtype_val.continuousAt
    have he : Turn φ θ := turn_of_eq (ha.zxCis.eq_of_eq hs (hv.mono fun e => e.cisEq.symm))
    refine ((hp.track_slope.trail_at hn).qto ((tilted_tip _).trans he.tip_eq)).congr ?_
    exact (hp.active.and hv).mono fun e => by
      rw [e.2.state, e.2.keep e.1.per, e.1.half_eq]
      rfl
  have hf : Ev ((∃ v : Arc, Turn s v) ∨ (∃ v : Arc, Turn (-s) v)) :=
    .of_forall (fold_turn _)
  rcases ev_or.mp hf with hf|hf
  · exact half_case hs hf
  have hu : cis (-s) ⇝₀ cis (-θ) :=
    hs.zxStar.zxEq (cis_neg _).symm (cis_neg _).symm
  refine ((incr_map (half_case hu hf) Phase.revL).qto (tip_neg θ)).congr ?_
  exact hp.active.mono fun a => by
    change incr t (o.X (-s)).rev (roundState (-s)).rev = _
    rw [a.reflected, Phase.rev_rev, round_neg]

lemma pos_slope (hs : cis s ⇝₀ cis θ) :
    incr t (o.X s).z (cis s) ⇝₀ (tip θ).z :=
  incr_map (hp.rise hs) Phase.zL

lemma z (hs : cis s ⇝₀ cis θ) : (o.X s).z ⇝₀ cis θ :=
  incr_near hs hp.tiny (hp.pos_slope hs)

lemma normal_slope (hs : cis s ⇝₀ cis θ) :
    incr t (o.X s).n (cis s) ⇝₀ (tip θ).n :=
  incr_map (hp.rise hs) Phase.nL

lemma n (hs : cis s ⇝₀ cis θ) : (o.X s).n ⇝₀ cis θ :=
  incr_near hs hp.tiny (hp.normal_slope hs)

lemma ell : Step t o.ell 1 0 :=
  .low hp.tiny hp.period

lemma u (hs : cis s ⇝₀ cis θ) : Step t (o.X s).u 1 (-8/7 * Real.cos θ) :=
  .via_incr hp.tiny (incr_map (hp.rise hs) Phase.uL)

lemma pu (hs : cis s ⇝₀ cis θ) : Step t (o.X s).pu 0 (8/7 * Real.sin θ) :=
  .via_incr hp.tiny (incr_map (hp.rise hs) Phase.puL)

lemma v (hs : cis s ⇝₀ cis θ) : Step t (o.X s).v 1 (4 * Real.cos θ) :=
  .via_incr hp.tiny (incr_map (hp.rise hs) Phase.vL)

lemma pv (hs : cis s ⇝₀ cis θ) : Step t (o.X s).pv 0 (-4 * Real.sin θ) :=
  .via_incr hp.tiny (incr_map (hp.rise hs) Phase.pvL)

end Profile

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Near.zxDot {x y : Hy ℂ} {a b : ℂ}
    (hx : x ⇝₀ a) (hy : y ⇝₀ b) : dot x y ⇝₀ dot a b :=
  (hx.zxRe.mul hy.zxRe).add (hx.zxIm.mul hy.zxIm)

namespace Profile

variable (hp : Profile o t)
include hp

lemma m (hs : cis s ⇝₀ cis θ) : Step t (o.X s).m 1 (-4 * Real.cos θ) := by
  have hd := hp.normal_slope hs
  refine Step.via_incr hp.tiny (((hd.zxDot (hp.n hs)).add (hs.zxDot hd)).zxEq ?_ ?_)
  · rw [dot_comm, ← two_mul]
    change 2 * dot (cis θ) (cis θ * ⟨-2 * Real.cos θ, _⟩) = _
    conv_lhs => enter [2,1]; rw [← mul_one (cis θ)]
    rw [dot_rot]
    change 2 * (1*(-2*Real.cos θ)+0*(-(2*Real.sin θ))) = _
    rarith
  · intro
    rw [← dot_cis s]
    unfold incr Phase.m dot
    simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.sub_re, Complex.sub_im, smul_eq_mul]
    rarith

lemma M (hs : cis s ⇝₀ cis θ) : o.M s ⇝₀ 1 :=
  (hp.m hs).tends.zxSqrt.qto Real.sqrt_one

lemma A (hs : cis s ⇝₀ cis θ) : o.A s ⇝₀ 1 :=
  ((hp.M hs).div hp.ell.tends one_ne_zero).qto (div_one _)

lemma width (hs : cis s ⇝₀ cis θ) : o.ρ s ⇝₀ r₀ :=
  (((Near.const r₀).mul (hp.u hs).tends).div (hp.M hs) one_ne_zero).qto (by simp)

lemma center (hs : cis s ⇝₀ cis θ) : o.ξ s ⇝₀ 1 :=
  ((hp.v hs).tends.div (hp.M hs) one_ne_zero).qto (div_one _)

lemma ratio (hs : cis s ⇝₀ cis θ) :
    (o.X s).n / (o.X s).z ⇝₀ 1 :=
  ((hp.n hs).div (hp.z hs) (cis_ne _)).qto (div_self (cis_ne _))

def lagRatio (θ : ℝ) : ℂ := ⟨-5 * Real.cos θ, 3 * Real.sin θ⟩

lemma ratio_slope (hs : cis s ⇝₀ cis θ) :
    incr t ((o.X s).n / (o.X s).z) 1 ⇝₀ lagRatio θ := by
  refine ((((hp.normal_slope hs).sub (hp.pos_slope hs)).div
    (hp.z hs) (cis_ne _)).qto ?_).congr (hp.active.mono fun a => ?_)
  · change (cis θ * _ - cis θ * _) / _ = _
    rw [← mul_sub, mul_div_cancel_left₀ _ (cis_ne θ)]
    apply Complex.ext <;> simp only [Complex.sub_re, Complex.sub_im, lagRatio] <;> rarith
  · unfold incr
    rw [← smul_sub, sub_sub_sub_cancel_right, Complex.real_smul, mul_div_assoc, sub_div,
      div_self (a.ok s).clear.1.1, Complex.real_smul]

end Profile

/-! ## Regular field -/

namespace World

lemma field_joint_cd {w : World} {z : ℂ} (hc : w.Clear z) :
    ContDiffAt ℝ 1 (fun y : World × ℂ => y.1.field y.2) (w,z) :=
  ((Traces.base contDiffAt_fst).field (.base contDiffAt_snd) (fun _ => hc)).at_time start

lemma slope_cd {w : World} {z : ℂ} (hc : w.Clear z) :
    ContDiffAt ℝ 1 (fun y : World × ℂ => y.1.slope y.2) (w,z) := by
  have hw : Traces 1 (fun y : World × ℂ => fun _ => y.1) (w,z) :=
    .base contDiffAt_fst
  have hz : Traces 1 (fun y : World × ℂ => fun _ => y.2) (w,z) :=
    .base contDiffAt_snd
  have h0 : conj z ≠ 0 := (map_ne_zero _).mpr hc.1.1
  have hf := (Traces.const (-1)).div (hz.conjg.pow 2) (fun _ => pow_ne_zero _ h0)
  have hb := hf.sub (Traces.sum (fun i => (hw.fst.snd.snd.get i).ofReal.div
    ((hw.fst.bank_den hz i).pow 2) (fun _ => pow_ne_zero _ (hc.1.2 i))) Finset.univ)
  exact (hb.sub (Traces.sum (fun j => (hw.snd.snd.get j).ofReal.div
    ((hw.world_den hz j).pow 2) (fun _ => pow_ne_zero _ (hc.2 j))) Finset.univ)).at_time start

lemma slope_conj (w : World) (z : ℂ) : w.slope (conj z) = conj (w.slope z) := by
  simp [slope,Bank.slope,Bank.den_conj,den_conj]

def reset (w : World) (t : ℝ) : World := ((t,w.bank.d,0),w.loc,0)
def quiet (l : Two) : World := (0,l,0)

lemma field_reset (w : World) (z : ℂ) (t : ℝ) :
    (w.reset t).field z = (conj z)⁻¹ - t :=
  (World.field_blank ..).trans (Bank.field_plain ..)

lemma slope_reset (w : World) (z : ℂ) (t : ℝ) :
    (w.reset t).slope z = -1/(conj z)^2 := by
  simp [reset,slope,Bank.slope,power,bank,Bank.a]

lemma quiet_field (l : Two) (θ : ℝ) :
    (quiet l).field (cis θ) = cis θ :=
  ((World.field_blank ..).trans (World.field_blank _ 0 _).symm).trans (round_g _)

end World

/-- Conditions on a sector with regular field (possibly after removing a
satellite). -/
structure Outlook (o : Hy Request) (t : Hy ℝ) (w : Hy World) (θ : ℝ)
    : Prop extends Profile o t where
  bank : Ev (w.bank = o.world.bank)
  weak : ‖w.power‖ ≺ t
  seats : ∃ l, w.loc ⇝₀ l ∧ ∀ j, conj (cis θ) ≠ ↑(l j)

section
omit [NormedSpace ℝ E] [NormedSpace ℝ F]

def Finer (t : Hy ℝ) (x y : Hy E) : Prop := ‖x-y‖ ≺ t

lemma Finer.small {x y : Hy E} (h : Finer t x y) : ‖x-y‖ ≺ t := h

lemma little_pair {x x' : Hy E} {y y' : Hy F} (hx : Finer t x x') (hy : Finer t y y') :
    Finer t (x,y) (x',y') :=
  (Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall
    (max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))))).trans_strict
      (hx.small.add hy)

lemma little_refl (ht : Tiny t) (x : Hy E) : Finer t x x :=
  (strict_zero_iff.mpr ht.ne).qtoL (.of_forall (by intro; rw [sub_self,norm_zero]))

lemma little_val {x : Hy E} (h : ‖x‖ ≺ t) : Finer t x 0 :=
  h.qtoL (.of_forall (congrArg norm (sub_zero _).symm))

end

lemma little_incr {x y : Hy E} {a : E} (hx : x ⇝₀ a) (hy : y ⇝₀ a) {f : E → F}
    (hf : ContDiffAt ℝ 1 f a) (h : Finer t x y) : incr t (f x) (f y) ⇝₀ 0 :=
  incr_zero ((Close.push (.rfl : Close ‖x-y‖ x y) hx hy hf).bound.trans_strict h)

namespace Outlook

variable {w : Hy World}
variable (hr : Outlook o t w θ)
include hr

lemma reset : Finer t w (w.reset t) := by
  have ht : Finer t o.world.bank.tilt t := (abs_same _).1.trans_strict hr.tilt
  have hb : Finer t w.bank (t,w.bank.d,0) :=
    (little_pair ht (little_pair (little_refl hr.tiny o.world.bank.d) (little_val hr.a))).small.qtoL
      (hr.bank.mono fun e => by rw [← e]; rfl)
  exact little_pair hb (little_pair (little_refl hr.tiny _) (little_val hr.weak))

lemma limits : ∃ l, (World.quiet l).Clear (cis θ) ∧
    w.reset t ⇝₀ World.quiet l ∧ w ⇝₀ World.quiet l := by
  obtain ⟨l,hl,h⟩ := hr.seats
  have hd : w.bank.d ⇝₀ 0 := hr.d.congr (hr.bank.mono fun e => congrArg Bank.d e.symm)
  have hn : w.reset t ⇝₀ World.quiet l :=
    (hr.tiny.tends.prodMk (hd.prodMk (.const _))).prodMk (hl.prodMk (.const _))
  refine ⟨l, ⟨⟨cis_ne _,fun i => ?_⟩,fun j => sub_ne_zero.mpr (h j)⟩, hn,
    Close.near .rfl hn (hr.reset.small.trans hr.tiny.tends.qsmall)⟩
  change 1 + (↑(0:ℝ):ℂ) * _ ≠ 0
  simp

lemma field (hs : cis s ⇝₀ cis θ) : w.field (o.X s).z ⇝₀ cis θ := by
  obtain ⟨l,hc,_,hw⟩ := hr.limits
  exact ((hw.prodMk (hr.toProfile.z hs)).map_nhds
    (World.field_joint_cd hc).continuousAt).qto (World.quiet_field ..)

lemma field_error (hs : cis s ⇝₀ cis θ) :
    incr t (w.field (o.X s).z) ((w.reset t).field (o.X s).z) ⇝₀ 0 := by
  obtain ⟨l,hc,h₁,h₂⟩ := hr.limits
  have hz := hr.toProfile.z hs
  have he := little_incr (h₂.prodMk hz) (h₁.prodMk hz) (World.field_joint_cd hc)
    (little_pair hr.reset (little_refl hr.tiny _))
  exact he

lemma slope_error (hs : cis s ⇝₀ cis θ) :
    incr t (w.slope (o.X s).z) ((w.reset t).slope (o.X s).z) ⇝₀ 0 := by
  obtain ⟨l,hc,h₁,h₂⟩ := hr.limits
  have hz := hr.toProfile.z hs
  have he := little_incr (h₂.prodMk hz) (h₁.prodMk hz) (World.slope_cd hc)
    (little_pair hr.reset (little_refl hr.tiny _))
  exact he

end Outlook

/-! ## A critical-point test

Along the orbit use
```
  F = n conj g,   R = m³ v / (ℓ² u⁴),   H = re F - R.
```
Thus b is a multiple of re F and r a multiple of im F. We will use
that D' is a positive multiple of H. Define the same quantities for
evaluations with alternative fields.
-/

namespace Request

def stress (o : Request) (w : World) (s : ℝ) : ℂ :=
  (o.X s).n * conj (w.field (o.X s).z)

def R (o : Request) (s : ℝ) : ℝ :=
  (o.X s).m^3 * (o.X s).v / (o.ell^2 * (o.X s).u^4)

def H (o : Request) (w : World) (s : ℝ) : ℝ :=
  (o.stress w s).re - o.R s

def δ (o : Request) (s : ℝ) : ℂ := o.ell * (I * (o.X s).n)
def ν (o : Request) (s : ℝ) : ℂ := o.ell * (I * o.g s)

def thrust (o : Request) (w : World) (s : ℝ) : ℂ :=
  (o.X s).n * conj (w.slope (o.X s).z * conj (o.δ s))

lemma stress_re (o : Request) (w : World) (s : ℝ) :
    (o.stress w s).re = dot (o.X s).n (w.field (o.X s).z) := by
  rw [stress, Complex.mul_re,Complex.conj_re,Complex.conj_im,dot]
  rarith

lemma stress_im (o : Request) (w : World) (s : ℝ) :
    (o.stress w s).im = -dot (I * (o.X s).n) (w.field (o.X s).z) := by
  rw [stress,dot]
  simp only [Complex.mul_im,Complex.mul_re,Complex.conj_re,Complex.conj_im,
    Complex.I_re,Complex.I_im]
  rarith

lemma r_expr (o : Request) (s : ℝ) :
    o.r s = o.ell * (o.stress o.world s).im / (o.X s).m := by
  rw [stress_im,mul_neg]
  rfl

lemma b_expr (o : Request) (s : ℝ) :
    o.b s = 2 * o.ell * (o.stress o.world s).re / (o.X s).m := by
  rw [stress_re]
  rfl

lemma stress_reset (o : Request) (w : World) (s t : ℝ) :
    o.stress (w.reset t) s = (o.X s).n / (o.X s).z - t * (o.X s).n := by
  rw [stress, World.field_reset, map_sub,map_inv₀,starRingEnd_self_apply,Complex.conj_ofReal]
  ring

lemma thrust_reset (o : Request) (w : World) (s t : ℝ) :
    o.thrust (w.reset t) s = -I * o.ell * ((o.X s).n / (o.X s).z)^2 := by
  rw [thrust, World.slope_reset, map_mul,map_div₀,map_pow,starRingEnd_self_apply,
    starRingEnd_self_apply,map_neg,map_one,δ]
  ring

def Rdot (o : Request) (s : ℝ) : ℝ :=
  (o.X s).m^3 / (o.ell^2 * (o.X s).u^4) *
    ((o.X s).v * (6*o.r s - 4*(o.X s).pu/(o.X s).u) + (o.X s).pv)

namespace Active

variable {o : Request} (a : o.Active)
include a

lemma tan_z (s : ℝ) :
    Tan s (fun v => (o.X v).z) (o.X s).z (o.δ s) :=
  (a.motion s).z

lemma tan_n (s : ℝ) :
    Tan s (fun v => (o.X v).n) (o.X s).n (o.ν s) :=
  (a.motion s).n

lemma tan_m (s : ℝ) :
    Tan s (fun v => (o.X v).m) (o.X s).m (2*o.r s*(o.X s).m) :=
  (((a.tan_M s).sq.eq a.M_sq).as_eq (a.M_sq _) (by rw [← a.M_sq]; rarith))

lemma tan_u (s : ℝ) :
    Tan s (fun v => (o.X v).u) (o.X s).u (o.X s).pu :=
  (a.motion s).u

lemma tan_v (s : ℝ) :
    Tan s (fun v => (o.X v).v) (o.X s).v (o.X s).pv :=
  (a.motion s).v

lemma tan_R (s : ℝ) : Tan s o.R (o.R s) (o.Rdot s) := by
  have hl := a.ell.ne'
  have hu := (a.ok s).u.ne'
  have hd : Tan s (fun v => (o.X v).u^4) ((o.X s).u^4)
      (4*(o.X s).u^3*(o.X s).pu) := by
    exact ⟨rfl,(a.tan_u s).deriv.fun_pow _⟩
  refine ((((a.tan_m s).cube.mul (a.tan_v s)).div
    (hd.lmul (o.ell^2)) (mul_ne_zero (pow_ne_zero _ hl) (pow_ne_zero _ hu)))).change ?_
  rw [Rdot]
  field_simp
  rarith

lemma tan_H (s : ℝ) (w : World) (hw : w.Clear (o.X s).z) :
    Tan s (o.H w) (o.H w s)
      (dot (o.ν s) (w.field (o.X s).z) + (o.thrust w s).re - o.Rdot s) := by
  refine (((a.tan_n s).mul ((a.tan_z s).field w hw).conjg).re.sub (a.tan_R s)).change ?_
  rw [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im, dot, mul_neg, sub_neg_eq_add]
  rfl

lemma tan_actual (s : ℝ) :
    Tan s (o.H o.world) (o.H o.world s) ((o.thrust o.world s).re - o.Rdot s) := by
  apply (a.tan_H s o.world (a.ok s).clear).change
  suffices dot (o.ν s) (o.g s) = 0 from congrArg (fun z => z - _) (by
    change dot (o.ν s) (o.g s) + _ = _
    rw [this, zero_add])
  rw [dot, ν]
  simp only [Complex.mul_im,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im]
  rarith

end Active
end Request

private lemma incr_stress (o : Request) (w : World) (s t : ℝ) (ht : t ≠ 0) :
    incr t (o.stress w s) 1 =
      (o.X s).n * conj (incr t (w.field (o.X s).z) ((w.reset t).field (o.X s).z)) +
      (incr t ((o.X s).n/(o.X s).z) 1 - (o.X s).n) := by
  let z := o.stress (w.reset t) s
  have h : incr t (o.stress w s) z =
      (o.X s).n * conj (incr t (w.field (o.X s).z) ((w.reset t).field (o.X s).z)) := by
    unfold z Request.stress incr
    rw [Complex.real_smul, Complex.real_smul, map_mul, map_sub, Complex.conj_ofReal]
    ring
  rw [← h]
  unfold z incr
  rw [Request.stress_reset]
  have e : t⁻¹ • ((t:ℂ)*(o.X s).n) = (o.X s).n := inv_smul_smul₀ ht _
  rw [show ∀ a b c : ℂ, a-(b-c) = a-b+c by intros; ring, smul_add,e]
  simp only [smul_sub]
  abel

private lemma incr_thrust (o : Request) (w : World) (s t : ℝ) :
    (o.thrust w s).re / t =
      ((o.X s).n * conj (incr t (w.slope (o.X s).z) ((w.reset t).slope (o.X s).z) *
        conj (o.δ s))).re +
      o.ell * 2 * ((o.X s).n/(o.X s).z).re * (incr t ((o.X s).n/(o.X s).z) 1).im := by
  have h : incr t (o.thrust w s) (o.thrust (w.reset t) s) =
      (o.X s).n * conj (incr t (w.slope (o.X s).z) ((w.reset t).slope (o.X s).z) *
        conj (o.δ s)) := by
    unfold Request.thrust incr
    simp only [Complex.real_smul, map_mul, map_sub, Complex.conj_ofReal]
    ring
  rw [← h, Request.thrust_reset, sq]
  unfold incr
  simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
    Complex.I_re, Complex.I_im, Complex.one_im]
  rarith

namespace Profile
variable (hp : Profile o t)
include hp

lemma deltaZ (hs : cis s ⇝₀ cis θ) : o.δ s ⇝₀ I * cis θ :=
  (hp.ell.tends.zxCast.mul ((Near.const I).mul (hp.n hs))).qto (by simp)

lemma R (hs : cis s ⇝₀ cis θ) : Step t (o.R s) 1 (-24/7 * Real.cos θ) := by
  have h := (((hp.m hs).pow_one 3).mul (hp.v hs)).div
    ((hp.ell.pow_one 2).mul ((hp.u hs).pow_one 4)) (by simp)
  refine h.as_eq (by simp) ?_
  norm_num
  rarith

end Profile

namespace Outlook
variable {w : Hy World}
variable (hr : Outlook o t w θ)
include hr

lemma stress (hs : cis s ⇝₀ cis θ) :
    incr t (o.stress w s) 1 ⇝₀ Complex.mk (-6 * Real.cos θ) (2 * Real.sin θ) := by
  have hn := hr.toProfile.n hs
  refine (((hn.mul (hr.field_error hs).zxStar).add
    ((hr.toProfile.ratio_slope hs).sub hn)).qto ?_).congr
      (hr.tiny.ne.mono fun h => (incr_stress o w s t h).symm)
  rw [map_zero, mul_zero, zero_add]
  apply Complex.ext <;>
    simp only [cis,Profile.lagRatio,Complex.sub_re,Complex.sub_im] <;> rarith

lemma stress_re (hs : cis s ⇝₀ cis θ) :
    Step t (o.stress w s).re 1 (-6 * Real.cos θ) :=
  .via_incr hr.tiny (incr_map (hr.stress hs) Complex.reCLM)

lemma stress_im (hs : cis s ⇝₀ cis θ) :
    Step t (o.stress w s).im 0 (2 * Real.sin θ) :=
  .via_incr hr.tiny (incr_map (hr.stress hs) Complex.imCLM)

lemma H (hs : cis s ⇝₀ cis θ) :
    Step t (o.H w s) 0 (-18/7 * Real.cos θ) :=
  ((hr.stress_re hs).sub (hr.toProfile.R hs)).as_eq (sub_self _) (by rarith)

lemma thrust (hs : cis s ⇝₀ cis θ) :
    (o.thrust w s).re / t ⇝₀ 6 * Real.sin θ := by
  have hp := hr.toProfile
  have hc := (((hp.n hs).mul
    ((hr.slope_error hs).mul (hp.deltaZ hs).zxStar).zxStar).zxRe.add
    (((hp.ell.tends.mul (.const 2)).mul (hp.ratio hs).zxRe).mul
      (hp.ratio_slope hs).zxIm))
  refine hc.zxEq ?_ (incr_thrust o w s t).symm
  rw [zero_mul, map_zero, mul_zero, Complex.zero_re, zero_add, Complex.one_re]
  change _ * (3 * Real.sin θ) = _
  rarith

end Outlook

namespace Outlook
variable (hr : Outlook o t o.world θ)
include hr

lemma r (hs : cis s ⇝₀ cis θ) : Step t (o.r s) 0 (2 * Real.sin θ) :=
  let h := (hr.toProfile.ell.mul (hr.stress_im hs)).div (hr.toProfile.m hs) one_ne_zero
  (h.as_eq (by simp) (by simp)).congr (.of_forall (o.r_expr s).symm)

lemma b (hs : cis s ⇝₀ cis θ) : o.b s ⇝₀ 2 :=
  ((((Near.const 2).mul hr.toProfile.ell.tends).mul (hr.stress_re hs).tends).div
    (hr.toProfile.m hs).tends one_ne_zero).zxEq (by simp) (o.b_expr s).symm

lemma Rdot (hs : cis s ⇝₀ cis θ) :
    Step t (o.Rdot s) 0 (24/7 * Real.sin θ) := by
  have hp := hr.toProfile
  have h₁ := ((hp.m hs).pow_one 3).div
    ((hp.ell.pow_one 2).mul ((hp.u hs).pow_one 4)) (by simp)
  have h₂ := ((hp.v hs).mul
    (((Step.const 6).mul (hr.r hs)).sub
      (((Step.const 4).mul (hp.pu hs)).div (hp.u hs) one_ne_zero))).add (hp.pv hs)
  refine (h₁.mul h₂).as_eq (by simp) ?_
  simp
  rarith

lemma crossing (hs : cis s ⇝₀ cis θ) :
    deriv (o.H o.world) s / t ⇝₀ 18/7 * Real.sin θ :=
  (((hr.thrust hs).sub (hr.Rdot hs).zero).qto (by rarith)).congr
    (hr.active.mono fun a => by rw [(a.tan_actual s).deriv.deriv, sub_div])

end Outlook

/-! ## Locating regular sectors -/

lemma Bare.regular (h : Bare o) (hp : Profile o t) (θ : ℝ) :
    Outlook o t o.world θ where
  toProfile := hp
  bank := .of_forall rfl
  weak := (strict_zero_iff.mpr hp.tiny.ne).qtoL (h.mono fun he => by rw [he.2,norm_zero])
  seats := ⟨0, (Near.const _).congr (h.mono fun he => he.1.symm),
    fun _ => by simp [cis_ne]⟩

lemma side_rev (j : Fin 2) : side j.rev = -side j := by
  fin_cases j
  · rfl
  · exact (neg_neg _).symm

lemma edge_class {θ : ℝ} (h : Real.sin θ = 0) : ∃ j, Turn θ (edge j) := by
  have hc : Real.cos θ ^ 2 = 1 := by
    have he := Real.sin_sq_add_cos_sq θ
    rw [h] at he
    rarith [he]
  rcases sq_eq_one_iff.mp hc with h₁|h₁
  · exact ⟨0, turn_of_eq (by rw [edge_cis]; exact Complex.ext h₁ h)⟩
  · exact ⟨1, turn_of_eq (by rw [edge_cis]; exact Complex.ext h₁ h)⟩

def cutPair (j : Fin 2) (v : Two) : Two :=
  fun i => if i = j then 0 else v i

namespace World

def cut (w : World) (j : Fin 2) : World :=
  (w.bank, cutPair j w.loc, cutPair j w.power)

lemma cut_clear {w : World} {z : ℂ} (h : w.Clear z) (j : Fin 2) :
    (w.cut j).Clear z := by
  refine ⟨h.1, fun i => ?_⟩
  change conj z - (cutPair j w.loc i : ℂ) ≠ 0
  rw [cutPair]
  split
  · simpa using h.1.1
  · exact h.2 _

lemma cut_field (w : World) (z : ℂ) (j : Fin 2) :
    w.field z = (w.cut j).field z + w.power j * (w.den j z)⁻¹ := by
  have hne : j.rev ≠ j := by fin_cases j <;> decide
  rw [field, field, Rig.Sound.sum_split j, Rig.Sound.sum_split j]
  simp [cut,cutPair,bank,power,den,loc,hne,add_assoc]

end World

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Near.zxCut {x : Hy Two} {v : Two} (h : x ⇝₀ v) (j : Fin 2) :
    cutPair j x ⇝₀ cutPair j v := by
  apply near_pi.mpr
  intro i
  by_cases he : i = j
  · exact (Near.const (0:ℝ)).zxEq (by simp [cutPair,he]) (by intro; simp [cutPair,he])
  · exact (near_pi.mp h i).zxEq (by simp [cutPair,he]) (by intro; simp [cutPair,he])

lemma norm_cutPair (v : Two) (j : Fin 2) : ‖cutPair j v‖ ≤ ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  rw [cutPair]
  split
  · simp
  · exact norm_le_pi_norm _ _

lemma Tiny.less {h : Hy ℝ} (hh : Tiny h) {n : ℕ} (hn : 1 < n) : h^n ≺ h :=
  (hh.lower hn).trans_bound (.of_ev_eq (.of_forall (pow_one _)))

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Near.zxRate {x y : Hy ℝ} {a : ℝ}
    (h : x/y ⇝₀ a) (hy : Ev (y ≠ 0)) : x ≲ y :=
  (h.qfin.qml (.refl y)).qto (hy.mono (div_mul_cancel₀ _))

structure Spiked (o : Hy Request) (t h : Hy ℝ) : Prop
    extends Profile o t, Loaded o t h

namespace Spiked

variable {h : Hy ℝ} (p : Spiked o t h)
include p

lemma seed : Tiny h :=
  (p.small.trans p.tiny.tends.qsmall).qzero.within (p.step.mono fun e => e.ne')

lemma positive_gap : Ev (0 < gap h) :=
  p.step.mono fun e => pow_pos e _

lemma gap_ne : Ev (gap h ≠ 0) := p.positive_gap.mono fun e => e.ne'

lemma gap_small : gap h ≺ t :=
  (p.seed.less (by decide : 1 < 16)).trans p.small

lemma gap_zero : gap h ⇝₀ 0 :=
  (p.gap_small.trans p.tiny.tends.qsmall).qzero

lemma power (j : Fin 2) : o.world.power j ≲ gap h :=
  (p.masses j).zxRate p.gap_ne

lemma weak : ‖o.world.power‖ ≺ t := by
  have hc : Close (gap h) o.world.power 0 :=
    Close.pi fun j => .real ((p.power j).qto (.of_forall (sub_zero _).symm))
  exact (hc.bound.trans_strict p.gap_small).qtoL (.of_forall (congrArg norm (sub_zero _)))

lemma locations : o.world.loc ⇝₀ side := by
  have ht : crossings o.trace ⇝₀ side :=
    (p.toProfile.track.zxAt crossings).qto (funext edge_cos)
  have hc : sats (crossings o.trace) h ⇝₀ side :=
    near_pi.mpr fun j =>
      ((near_pi.mp ht j).add ((Near.const (side j)).mul p.gap_zero)).qto (by simp)
  exact hc.congr (p.poles.mono Eq.symm)

lemma regular (hθ : Real.sin θ ≠ 0) : Outlook o t o.world θ where
  toProfile := p.toProfile
  bank := .of_forall rfl
  weak := p.weak
  seats := by
    refine ⟨_, p.locations, fun j he => ?_⟩
    have h : -Real.sin θ = 0 := (congrArg Complex.im he :
      (conj (cis θ)).im = (side j : ℂ).im)
    exact hθ (neg_eq_zero.mp h)

lemma edge_regular (j : Fin 2) : Outlook o t (o.world.cut j) (edge j) where
  toProfile := p.toProfile
  bank := .of_forall rfl
  weak := (Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_cutPair _ j))).trans_strict p.weak
  seats := by
    refine ⟨_, p.locations.zxCut j, fun i => ?_⟩
    rw [edge_cis, Complex.conj_ofReal]
    exact_mod_cast (show side j ≠ cutPair j side i from by
      fin_cases j <;> fin_cases i <;> norm_num [cutPair, side])

end Spiked

lemma Example.regular (h : Example o t) (hθ : Real.sin θ ≠ 0) :
    Outlook o t o.world θ := by
  rcases h.cases with hb|⟨_,hs⟩
  · exact hb.regular h.toProfile θ
  · exact Spiked.regular ⟨h.toProfile,hs⟩ hθ

end ADS.Ext.T.Newton

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
