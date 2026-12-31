module

public import OAI.MathematicalPhysics.NewtonianGravity.Junctions
import OAI.MathematicalPhysics.NewtonianGravity.Two.OddZero.Odd
import OAI.MathematicalPhysics.NewtonianGravity.Slice
import OAI.MathematicalPhysics.NewtonianGravity.Convergence
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Basic

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.J
open Euler Filter Real
open scoped Topology ContDiff FastNormed FastBox

variable {L E : PFrame} {t u : ℝ} {S : Station}

namespace Spray

/-! ## Two lemmas on odd zeros -/

lemma persist {a : ℝ} {f : ℝ → ℝ} {g : ℕ → ℝ → ℝ}
    (hf : OddZero f a) (hg : CConv ∞ atTop a g f) :
    ∃ x, Tendsto x atTop (𝓝 a) ∧ ∀ᶠ n in atTop, OddZero (g n) (x n) := by
  obtain ⟨r, -, hr, h0⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  let Z (n) := {x | OddZero (g n) x}
  have h (n) : (Z n).Nonempty →
      ∃ x ∈ Z n, dist a x < Metric.infDist a (Z n) + r n :=
    fun hn => (Metric.infDist_lt_iff hn).mp (lt_add_of_pos_right _ (hr n))
  choose! x hx using h
  refine ⟨x, Metric.tendsto_nhds.mpr fun ε hε => ?_, ?_⟩
  · filter_upwards [hf.persist hg (Metric.ball_mem_nhds a (half_pos hε)),
      h0.eventually (gt_mem_nhds (half_pos hε))] with n hn hr
    obtain ⟨y, hy, hg⟩ := hn
    have hi : Metric.infDist a (Z n) < ε / 2 :=
      (Metric.infDist_le_dist_of_mem (show y ∈ Z n from hg)).trans_lt
        ((dist_comm ..).trans_lt hy)
    rw [dist_comm]
    exact (hx n ⟨y, hg⟩).2.trans ((add_lt_add hi hr).trans_eq (add_halves _))
  · exact (hf.persist hg univ_mem).mono fun n ⟨y, _, hy⟩ => (hx n ⟨y, hy⟩).1

/-- Solve an implicit matching condition, transferring odd order
to the variable being solved for. -/
lemma odd_graph {X : Type} [FastBox X] {F : X × ℝ → ℝ} {a : ℝ} {p : ℝ → X}
    (hp : CAt ∞ p a) (hF : CAt ∞ F (p a, 0))
    (hd : deriv (fun b => F (p a, b)) 0 ≠ 0)
    (ho : OddZero (fun t => F (p t, 0)) a) :
    ∃ b : X → ℝ, b (p a) = 0 ∧ CAt ∞ b (p a) ∧
      (∀ᶠ x in 𝓝 (p a), F (x, b x) = 0) ∧ OddZero (fun t => b (p t)) a := by
  obtain ⟨b, b0, hb, hs, -⟩ :=
    hF.exists_implicit (by simp) ho.eq_zero (fderiv_isInvertible_real hd)
  refine ⟨b, b0, hb, hs, ?_⟩
  let g (t) := (p t, b (p t))
  have hg : CAt ∞ g a := hp.prodMk (hp.jThen hb)
  have g0 : g a = (p a, 0) := Prod.ext rfl b0
  have hi : CAt ∞ (fun t => divLast F (g t)) a :=
    hg.jThen (g0.symm ▸ hF.divLast (by simp))
  have hi0 : divLast F (g a) ≠ 0 := by
    rw [g0, divLast_zero]
    have hv : HasDerivAt (fun b => F (p a, b)) (fderiv ℝ F (p a, 0) (0, 1)) 0 :=
      (hF.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt _
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) (p a) (0 : ℝ)).hasDerivAt
    exact hv.deriv ▸ hd
  apply (ho.neg.mul (hi.inv hi0) (inv_ne_zero hi0)).congr
  have ht := hg.continuousAt.tendsto
  rw [g0] at ht
  filter_upwards [ht.eventually (ContDiffAt.eventually_smul_divLast hF.contDiffAt (by simp)),
    hp.continuousAt.eventually hs, hi.continuousAt.eventually_ne hi0] with t h ht hi
  change b (p t) * divLast F (g t) = F (p t, b (p t)) - F (p t, 0) at h
  rw [ht, zero_sub] at h
  rw [← h, mul_inv_cancel_right₀ hi]

/-! ## Stitching at a finite odd crossing -/

/-- Lagrange ejection up to an Euler cut at radius r. -/
def Feed (S : Station) (d : LDwell L t) (E : PFrame) (r : ℝ) (w : Pair → W) (x : Pair) : Prop :=
  ∃ R > 0, ‖(S.h * R ^ 2, x)‖ < d.r ∧
    FlowsAlong (𝓝 x) (fun _ => S.m) (fun _ => S.h)
      (fun y => L.slice .future R S.h (0, d.unstable (S.h * R ^ 2, y)))
      (fun y => E.slice .future r S.h (0, w y))

/-- Gate at that cut; (y,b) variables for a feed and desired binding. -/
structure Gate (S : Station) (E : PFrame) (r : ℝ)
    (w : Pair → W) (A P : Pair × ℝ → W) (x : Pair) : Prop where
  smooth : CAt ∞ w x
  cut : CAt ∞ A (x, 0)
  out : CAt ∞ P (x, 0)
  pins : ∀ᶠ v in 𝓝 (x, 0), decay E (A v) = decay E (w v.1) ∧ (P v).2.1 = v.2
  trip : Trip S E (𝓝 (x, 0)) (fun _ => r) (fun _ => 0) A P

/-- Finite analogue of the scalar Euler gap. -/
def residual (E : PFrame) (w : Pair → W) (A : Pair × ℝ → W) (v : Pair × ℝ) : ℝ :=
  grow E (w v.1) - grow E (A v)

variable {d : LDwell L t} {e : EDwell E u}

section
variable {r : ℝ} {w : Pair → W} {A P : Pair × ℝ → W} {x : Pair}

lemma vertical (h : Gate S E r w A P x) (he : E.Good) (hm : E.m = S.m) :
    deriv (fun b => residual E w A (x, b)) 0 ≠ 0 := by
  have hv : HasDerivAt (fun b => (x, b)) (0, 1) (0 : ℝ) :=
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) x (0 : ℝ)).hasDerivAt
  have hpin := hv.continuousAt.eventually h.pins
  have hd := h.cut.differentiableAt (by simp)
  let v := fderiv ℝ A (x, 0) (0, 1)
  have ha : HasDerivAt (fun b => A (x, b)) v 0 := hd.hasFDerivAt.comp_hasDerivAt _ hv
  have hh : HasDerivAt (fun b => residual E w A (x, b)) (- grow E v) 0 :=
    ((grow E).hasFDerivAt.comp_hasDerivAt _ ha).const_sub (grow E (w x))
  rw [hh.deriv, neg_ne_zero]
  intro h0
  have h1 : HasDerivAt (fun _ => decay E (w x)) (decay E v) (0 : ℝ) :=
    ((decay E).hasFDerivAt.comp_hasDerivAt _ ha).congr_of_eventuallyEq
      (hpin.mono fun _ h => h.1.symm)
  have hz : v = 0 := modes_ext
    ((h1.unique (hasDerivAt_const ..)).trans (decay E).map_zero.symm)
    (h0.trans (grow E).map_zero.symm)
  have hk := (h.trip.kernel he hm hd h.out.continuousAt _).mpr hz
  have hp : HasDerivAt (fun b => P (x, b)) 0 0 :=
    hk ▸ (h.out.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt _ hv
  let B : W →L[ℝ] ℝ := (ContinuousLinearMap.fst ..).comp (ContinuousLinearMap.snd ..)
  have hb : HasDerivAt (fun b => b) (B 0) (0 : ℝ) :=
    (B.hasFDerivAt.comp_hasDerivAt _ hp).congr_of_eventuallyEq (hpin.mono fun _ h => h.2.symm)
  rw [map_zero] at hb
  exact zero_ne_one (hb.unique (hasDerivAt_id _))

lemma stitch {a : ℝ} {p : ℝ → Pair} (he : E.Good) (hm : E.m = S.m)
    (hp : CAt ∞ p a) (hw : Feed S d E r w (p a))
    (h : Gate S E r w A P (p a)) (ho : OddZero (fun z => residual E w A (p z, 0)) a) :
    OddJet S d (P (p a, 0)).1 := by
  have hf : CAt ∞ (residual E w A) (p a, 0) :=
    ((cAt_fst.jThen h.smooth).jThen (ContDiff.cAt (grow E).contDiff)).sub
      (h.cut.jThen (ContDiff.cAt (grow E).contDiff))
  obtain ⟨b, h0, hb, hz, ho⟩ := odd_graph hp hf (vertical h he hm) ho
  have hj := CAt.id.prodMk hb
  have ht := hj.ctJ
  rw [h0] at ht
  let g (x) := P (x, b x)
  have hg : CAt ∞ g (p a) := hj.jThen (by rw [h0]; exact h.out)
  have hpin := ht.tends.eventually h.pins
  have hr : Trip S E (𝓝 (p a)) (fun _ => r) (fun _ => 0) w g := by
    refine (h.trip.comp ht).congr ?_
    filter_upwards [hpin, hz] with x hx hz
    exact ⟨rfl, rfl, modes_ext hx.1 (sub_eq_zero.mp hz).symm, rfl⟩
  obtain ⟨R, hR, hs, hf⟩ := hw
  have hjet : Jet S d (p a) g := by
    refine ⟨hg, R, hR, id, CAt.id, ?_, hs, hr.prepend (hm ▸ he.central.pos) ?_ hf⟩
    · rw [fderiv_id]
      exact Function.injective_id
    · filter_upwards [near_lt (right_lt hs)] with x hx
      exact d.unstable_on (pair_lt (left_lt hs) hx) hR rfl
  refine ⟨p a, g, hjet, ?_, a, p, rfl, hp, ho.congr ?_⟩
  · rw [← h0]
  · exact (hp.continuousAt.eventually hpin).mono fun _ h => h.2.symm

end

/-! ## Scaling the connecting passage to realize feeds -/

lemma feeds {R R' : ℝ} (hR : 0 < R) (hR' : 0 < R')
    {x : Pair} (hx : ‖x‖ < d.r) {K}
    (k : Bridge L E .future R R' 0 (d.unstable (0, x)) K)
    (hm : L.m = S.m) {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (ht : Tendsto r atTop (𝓝 0)) :
    ∃ w, CConv ∞ atTop x w (fun y => K (0, d.unstable (0, y))) ∧
      ∀ᶠ v in patch x, Feed S d E (r v.1) (w v.1) v.2 := by
  let a (n) := r n / R'
  have ha (n) : 0 < a n := div_pos (hr _) hR'
  have ha0 : Tendsto a atTop (𝓝 0) := by
    simpa only [zero_div] using ht.div_const R'
  have hsq {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0)) :
      Tendsto (fun n => S.h * f n ^ 2) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero] using (hf.pow 2).const_mul S.h
  have hb := pair_lt (d.zero_lt (E := ℝ)) hx
  have hd : CConv ∞ atTop x
      (fun n y => (S.h * (a n * R) ^ 2, y)) (fun y => (0, y)) :=
    (cConv_const (hsq (by simpa only [zero_mul] using ha0.mul_const R))).prodMk cConv_id
  have hz := hd.comp_left (AnalyticAt.cAt (d.analytic_unstable hb)).ev
  have hh := (cConv_const (hsq ha0)).prodMk hz
  refine ⟨_, hh.comp_left (AnalyticAt.cAt k.analytic).ev, ?_⟩
  have h := k.scale S.h (a := fun v : ℕ × Pair => a v.1) hh.tendsto
    ((hz.ctJ.cont.and (CTend.index ha0).cont).mono fun v ⟨h₁, h₂⟩ => ⟨h₁, h₂, ha _⟩)
  have he (n) : a n * R' = r n := div_mul_cancel₀ _ hR'.ne'
  simp only [he, mul_zero, hm] at h
  obtain ⟨f, h⟩ := h
  filter_upwards [hd.tendsto.eventually (near_lt hb), at_patch h] with v hs h
  refine ⟨_, mul_pos (ha _) hR, hs, fun y => f (v.1, y), h.mono fun _ h => ⟨?_, h.2⟩⟩
  exact h.1.comp (continuousAt_const.prodMk_nhds continuousAt_id)

/-! ## Putting finite and limiting crossings together -/

def args (E : PFrame) (w : Pair → W) (v : Pair × ℝ) : Pin :=
  ((0, decay E (w v.1)), v.2)

section

variable {x : Pair} {w : ℕ → Pair → W} {v : Pair → W}
    {R : ℝ} {A P : ℕ → Pin → W}

lemma args_conv (hw : CConv ∞ atTop x w v) :
    CConv ∞ atTop (x, 0) (fun n => args E (w n)) (args E v) :=
  (cConv_zero.prodMk ((cConv_id.fst.post hw).clm (decay E))).prodMk cConv_id.snd

lemma gates (hw : CConv ∞ atTop x w v)
    (h : Fits S e R A P (args E v (x, 0))) :
    ∀ᶠ y in patch x, Gate S E (geo u R y.1) (w y.1)
      (A y.1 ∘ args E (w y.1)) (P y.1 ∘ args E (w y.1)) y.2 := by
  have hg := args_conv (E := E) hw
  have ht : Trip S E (patch (x, 0)) (fun b => geo u R b.1) (fun _ => 0)
      (fun b => A b.1 (args E (w b.1) b.2)) (fun b => P b.1 (args E (w b.1) b.2)) :=
    (h.trip.comp (CTend.num.pair hg.ctJ)).congr (.of_forall fun _ => ⟨rfl, zero_mul _, rfl, rfl⟩)
  have hp := at_patch ((hg.tendsto_nhds.eventually h.pins).and hg.eventually_contDiffAt)
  have ha := at_patch (hg.post h.conv).eventually_contDiffAt
  have hf : Tendsto (fun y => (y.1, y.2, 0)) (patch x) (patch (x, (0 : ℝ))) :=
    tendsto_fst.prodMk (tendsto_snd.prodMk_nhds tendsto_const_nhds)
  filter_upwards [at_patch hw.eventually_contDiffAt, hf.eventually hp, hf.eventually ha,
    hf.eventually ht.localization] with y hw hp ha ht
  exact ⟨hw, ha, hp.mono fun _ h => h.1.2.2.comp _ h.2,
    hp.mono fun _ h => ⟨h.1.1, h.1.2.1⟩, ht⟩

def res (E : PFrame) (w : Pair → W) (A : Pin → W) (x : Pair) :=
  residual E w (A ∘ args E w) (x, 0)

lemma res_conv (hw : CConv ∞ atTop x w v)
    (h : Fits S e R A P (args E v (x, 0))) :
    CConv ∞ atTop x (fun n => res E (w n) (A n)) (gap e ∘ v) := by
  have hg := (args_conv hw).post h.conv
  exact (hw.clm (grow E)).sub
    (((cConv_id.prodMk cConv_zero).post hg).clm (grow E))

structure Target (S : Station) (e : EDwell E u) (R : ℝ) (A P : ℕ → Pin → W)
    (s : ES) : Prop where
  small : ‖s‖ < e.r
  fits : Fits S e R A P ((0, s), 0)
  spread : (e.stable (0, s)).1 ≠ 0 →
    ∀ ⦃f : ℕ → ES⦄, Tendsto f atTop (𝓝 s) → Spreads (fun n => (P n ((0, f n), 0)).1)

lemma center_limit {s : ES} (h : Target S e R A P s)
    {f : ℕ → ES} (hf : Tendsto f atTop (𝓝 s)) :
    Tendsto (fun n => (P n ((0, f n), 0)).1) atTop (𝓝 0) := by
  obtain ⟨q, hq, C, hC⟩ := h.fits.rate
  exact squeeze_zero_norm'
    ((tendsto_id.prodMk
      ((tendsto_const_nhds.prodMk_nhds hf).prodMk_nhds tendsto_const_nhds)).eventually hC)
    (pow_decay hq C)

lemma cone (hm : E.m = S.m) {a : ℝ} {p : ℝ → Pair} (hp : CAt ∞ p a)
    (hw : CConv ∞ atTop (p a) w v)
    (hf : ∀ᶠ y in patch (p a), Feed S d E (geo u R y.1) (w y.1) y.2)
    (h : Target S e R A P (decay E (v (p a))))
    (hv : (v (p a)).1 ≠ 0) (ho : OddZero (fun z => gap e (v (p z))) a) :
    ConeJets S d := by
  obtain ⟨z, hz, hod⟩ := persist ho ((cConv_fixed hp.ev).post (res_conv hw h.fits))
  have ht := hp.continuousAt.tendsto.comp hz
  have hg := (hw.clm (decay E)).tendsto_apply ht
  have hn : (e.stable (0, decay E (v (p a)))).1 ≠ 0 := by
    rw [gap_zero e h.small ho.eq_zero]; exact hv
  refine ⟨_, center_limit h hg, h.spread hn hg, ?_⟩
  have hc := (tendsto_id.prodMk ht).eventually (hf.and (gates hw h.fits))
  filter_upwards [hz.eventually hp.eventually, hc, hod] with n hp hc ho
  exact stitch e.good hm hp hc.1 hc.2 ho

end
end Spray

/-- Combine attachment and connection to get odd jets spreading over seam directions. -/
public theorem coneJets {d : LDwell L t} {e : EDwell E u}
    (hl : L.m = S.m) (he : E.m = S.m)
    (hc : Connection d e) (ha : Attachment S e) (hi : Irr E u) :
    ConeJets S d := by
  obtain ⟨R, hR, A, P, hf, hs⟩ := ha
  have ht : ∀ᶠ s in 𝓝 0, Spray.Target S e R A P s := by
    have hh : Tendsto (fun s => ((0, s), 0)) (𝓝 0) (𝓝 (0 : Pin)) :=
      (tendsto_const_nhds.prodMk_nhds tendsto_id).prodMk_nhds tendsto_const_nhds
    filter_upwards [near_lt e.zero_lt, hh.eventually hf.eventually, hs hi]
      with s h h' h'' using ⟨h, h', h''⟩
  have hd := (decay E).continuous.tendsto 0
  rw [map_zero] at hd
  obtain ⟨r, hr, r', hr', a, p, hx, hp, K, k, ht, hv, ho⟩ := hc _ (hd.eventually ht)
  obtain ⟨w, hw, hf⟩ := Spray.feeds hr hr' hx k hl (geo_pos u hR) (geo_tendsto e.t_pos _)
  exact Spray.cone he hp hw hf ht hv ho

namespace Springs

open Symp

/-! ## Lagrangian property via joining -/

def Lag (x : Pair) (f : Pair → W) : Prop :=
  ∀ u v, portForm 2 (fderiv ℝ f x u) (fderiv ℝ f x v) = 0

-- Elementary product-limit argument.
section
variable {X Y : Type} [FastBox X] [FastBox Y]
  {f g : X → Y} {A B : ℕ → X → Y} {x : X}

lemma form_limit (Ω : Bil Y)
    (ha : CConv ∞ atTop x A f) (u v : X) :
    Tendsto (fun n => Ω (fderiv ℝ (A n) x u) (fderiv ℝ (A n) x v)) atTop
      (𝓝 (Ω (fderiv ℝ f x u) (fderiv ℝ f x v))) := by
  have h : Continuous (fun M : X →L[ℝ] Y => Ω (M u) (M v)) :=
    (Ω.continuous.comp (continuous_id.clm_apply continuous_const)).clm_apply
      (continuous_id.clm_apply continuous_const)
  exact (h.tendsto _).comp (ha.fderiv (k' := ∞) (by simp)).tendsto_center

lemma form_eq (Ω : Bil Y)
    (ha : CConv ∞ atTop x A f) (hb : CConv ∞ atTop x B g)
    (h : ∀ᶠ n in atTop, pull Ω (fderiv ℝ (A n) x) = pull Ω (fderiv ℝ (B n) x))
    (u v : X) :
    Ω (fderiv ℝ f x u) (fderiv ℝ f x v) = Ω (fderiv ℝ g x u) (fderiv ℝ g x v) := by
  refine tendsto_nhds_unique (form_limit Ω ha u v) ((form_limit Ω hb u v).congr' ?_)
  filter_upwards [h] with n h
  rw [← pull_apply, ← pull_apply, h]

end

variable {x y : Pair} {f g : Pair → W} {σ : ℕ → ℝ}

lemma lag_both {X Y}
    (h : Join S σ x f y g X Y) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g y) :
    Lag x f ∧ Lag y g := by
  have hform : ∀ᶠ n in atTop,
      pull (portForm 2) (fderiv ℝ (X n) (x, y)) = pull (portForm 2) (fderiv ℝ (Y n) (x, y)) := by
    obtain ⟨δ, hδ⟩ := h.path.flow
    have ht : Tendsto (fun n => (n, x, y)) atTop (patch (x, y)) :=
      tendsto_id.prodMk tendsto_const_nhds
    filter_upwards [ht.eventually h.left.eventually_contDiffAt,
      ht.eventually h.right.eventually_contDiffAt, ht.eventually h.path.safe,
      hδ.curry] with n hl hr hs hd
    exact ((S.main.slice hs.1 .past).tangent (hl.differentiableAt (by simp)) hr.continuousAt
      (hd.self_of_nhds.1.comp (continuousAt_const.prodMk_nhds continuousAt_id))
      (S.main.slice hs.2 .future) (hd.mono fun _ h => h.2.1)).2.1.symm
  have he (u v : Pair × Pair) :
      portForm 2 (fderiv ℝ f x u.1) (fderiv ℝ f x v.1) =
      portForm 2 (fderiv ℝ g y u.2) (fderiv ℝ g y v.2) := by
    have hz := form_eq (X := Pair × Pair) (Y := W)
      (f := f ∘ Prod.fst) (g := g ∘ Prod.snd) (portForm 2) h.left h.right hform u v
    rw [(hf.hasFDerivAt.comp (f := Prod.fst) (x, y) hasFDerivAt_fst).fderiv,
        (hg.hasFDerivAt.comp (f := Prod.snd) (x, y) hasFDerivAt_snd).fderiv] at hz
    exact hz
  constructor <;> intro u v
  · exact (he (u, 0) (v, 0)).trans ((isSymp_portForm 2).self _)
  · exact (he (0, u) (0, v)).symm.trans ((isSymp_portForm 2).self _)

/-! ## Emit germs -/

variable {s : Side} {d : LDwell L t}

lemma safe_zero (s : Side) {w} (h : Safe S (0, w)) : Safe S (0, orient s w) := by
  apply orient_safe s
  cases s
  · exact h
  · rwa [Side.time_past, neg_zero]

lemma injJet (hm : L.m = S.m) (h : Jet S d x f) :
    Function.Injective (fderiv ℝ f x) := by
  obtain ⟨hf, R, _, p, hp, hi, hs, ht⟩ := h
  let w (z) := d.unstable (S.h * R ^ 2, p z)
  let C := (ContinuousLinearMap.snd ..).comp (lchart L).toContinuousLinearMap
  have hd : DifferentiableAt ℝ w x :=
    ((CAt.const.prodMk hp).jThen (AnalyticAt.cAt (d.analytic_unstable hs))).differentiableAt (by simp)
  have hc : p =ᶠ[𝓝 x] C ∘ w :=
    ((continuousAt_const.prodMk_nhds hp.continuousAt).eventually (near_lt hs)).mono
      fun _ h => (d.code_unstable h).symm
  have ha : fderiv ℝ p x = C.comp (fderiv ℝ w x) :=
    hc.fderiv_eq.trans (C.hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  rw [injective_iff_map_eq_zero] at hi ⊢
  intro v hv
  have hz : fderiv ℝ w x v = 0 :=
    (ht.kernel d.good hm hd hf.continuousAt _).mp hv
  apply hi v
  rw [ha, ContinuousLinearMap.comp_apply, hz, map_zero]

def Emit (S : Station) (d : LDwell L t) (s : Side) (x : Pair) (f : Pair → W) : Prop :=
  Jet S d x (orient s ∘ f)

namespace Emit

lemma rep (h : Emit S d s x f) : ∃ g, Jet S d x g ∧ f = orient s ∘ g :=
  ⟨_, h, funext fun _ => (orient_twice ..).symm⟩

lemma make (s) (h : Jet S d x f) : Emit S d s x (orient s ∘ f) := by
  rw [Emit, show _ ∘ (_ ∘ f) = f from funext fun _ => orient_twice s _]
  exact h

lemma smooth (h : Emit S d s x f) : CAt ∞ f x := by
  obtain ⟨_, ⟨hg, _⟩, rfl⟩ := h.rep
  exact hg.jThen (ContDiff.cAt (orient s).contDiff)

lemma safe (h : Emit S d s x f) : Safe S (0, f x) := by
  obtain ⟨_, ⟨_, _, _, _, _, _, _, ht⟩, rfl⟩ := h.rep
  exact safe_zero s ht.safe.self_of_nhds

lemma inj (h : Emit S d s x f) (hm : L.m = S.m) :
    Function.Injective (fderiv ℝ f x) := by
  have hi := injJet hm h
  have hd := (h.smooth.differentiableAt (by simp)).hasFDerivAt
  rw [((orient s).hasFDerivAt.comp x hd).fderiv] at hi
  exact fun _ _ he => hi (congrArg (orient s) he)

lemma lag (h : Emit S d s x f) (hj : JoinJets S d σ) : Lag x f := by
  obtain ⟨g, hg, rfl⟩ := h.rep
  obtain ⟨_, _, hjoin⟩ := hj hg hg
  have hd := hg.1.differentiableAt (by simp)
  have hpair := lag_both hjoin ((orient .past).differentiableAt.comp _ hd) hd
  cases s
  · exact hpair.2
  · exact hpair.1

lemma eventually (h : Emit S d s x f) : ∀ᶠ y in 𝓝 x, Emit S d s y f := by
  obtain ⟨hf, R, hR, p, hp, hi, hs, ht⟩ := h
  have hdi := (hp.contDiffAt.continuousAt_fderiv (by simp)).eventually
    (ContinuousLinearMap.isOpen_injective.mem_nhds hi)
  filter_upwards [hf.eventually, hp.eventually, hdi, ht.eventually,
    hp.continuousAt.eventually (near_lt (right_lt hs))]
    with y hf hp hi ht hy
  exact ⟨hf, R, hR, p, hp, hi, pair_lt (left_lt hs) hy, ht⟩

lemma congr (h : Emit S d s x f) (he : g =ᶠ[𝓝 x] f) : Emit S d s x g := by
  obtain ⟨hf, R, hR, p, hp, hi, hs, ht⟩ := h
  have hh : orient s ∘ g =ᶠ[𝓝 x] orient s ∘ f :=
    he.mono fun _ h => congrArg _ h
  exact ⟨hf.congr_of_eventuallyEq hh, R, hR, p, hp, hi, hs,
    ht.congr (hh.mono fun _ h => ⟨rfl, rfl, rfl, h.symm⟩)⟩

lemma comp {q : Pair → Pair} (h : Emit S d s (q x) f) (hq : CAt ∞ q x)
    (hqi : Function.Injective (fderiv ℝ q x)) :
    Emit S d s x (f ∘ q) := by
  obtain ⟨hf, R, hR, p, hp, hi, hs, ht⟩ := h
  refine ⟨hq.jThen hf, R, hR, p ∘ q, hp.comp x hq, ?_, hs, ht.comp hq.ctJ⟩
  rw [fderiv_comp _ (hp.differentiableAt (by simp)) (hq.differentiableAt (by simp))]
  exact hi.comp hqi

lemma rev_quay {z} (hz : Safe S (0, z)) :
    Triple.revR 2 (quay S .past (0, z)) = seam S (0, orient .past z) := by
  have h := S.main.shore_rev hz .past
  rw [show (-(0 : ℝ)) = 0 from neg_zero] at h
  exact h.symm

lemma push (hm : S.m.Pos) (h : Emit S d s x f)
    (hg : CAt ∞ g x) (hs : Safe S (0, g x))
    (ho : Outward S s (𝓝 x) (fun y => quay S s (0, f y)) (fun y => quay S s (0, g y))) :
    Emit S d s x g := by
  have hs := tendsto_safe (tendsto_const_nhds.prodMk_nhds hg.continuousAt) hs
  have hf := h.eventually.mono fun _ h => h.safe
  have hr : FlowsAlong (𝓝 x) (fun _ => S.m) (fun _ => S.h)
      (fun y => seam S (0, orient s (f y))) (fun y => seam S (0, orient s (g y))) := by
    cases s
    · exact ho
    · exact (FlowsAlong.rev ho (.of_forall fun _ => hm) (.inl rfl)).congr
        (hf.mono fun _ => rev_quay) (hs.mono fun _ => rev_quay)
  obtain ⟨_, R, hR, p, hp, hi, hx, ht⟩ := h
  exact ⟨hg.jThen (ContDiff.cAt (orient s).contDiff), R, hR, p, hp, hi, hx,
    ht.on_cut, hs.mono (fun _ => safe_zero s),
    ht.flows.trans hr (.of_forall fun _ => hm) (.inl rfl)⟩

lemma join (hj : JoinJets S d σ)
    (hf : Emit S d .past x f) (hg : Emit S d .future y g) :
    ∃ X Y, Join S σ x f y g X Y := by
  obtain ⟨_, hh, rfl⟩ := hf.rep
  exact hj hh hg

end Emit

end Springs
open Springs

/-- Cone crossings and joining give all jet data for relay. -/
public theorem fountain {d : LDwell L t} {σ : ℕ → ℝ} (hm : L.m = S.m)
    (hc : ConeJets S d) (hj : JoinJets S d σ) :
    Nonempty (Fountain S σ) := by
  refine ⟨⟨Emit S d, Emit.safe, (fun h => h.smooth.contDiffAt),
    (fun h => h.inj hm), (fun h => h.lag hj), Emit.eventually, Emit.congr, Emit.comp,
    Emit.push (hm ▸ d.good.central.pos), Emit.join hj, ?_⟩⟩
  intro s w P ε hw hP hε
  obtain ⟨z, ht, hz, ho⟩ := hc
  have hsp : Spreads (fun n => orientPair s (z n)) := by
    refine hz.transfer (.of_forall fun _ => rfl)
      (show Tendsto (fun _ => orientPair s) atTop (𝓝 (orientPair s)) from tendsto_const_nhds) ?_
    exact fun w => ⟨orientPair s w, orientPair_twice s w⟩
  obtain ⟨n, ⟨hne, hP⟩, hs, x, f, hf, hx, a, p, ha, hp, hod⟩ :=
    ((hsp.frequently hw P hP).and_eventually
      ((ht.eventually (near_lt (r := ε) (by rwa [norm_zero]))).and ho)).exists
  refine ⟨x, orient s ∘ f, Emit.make s hf, ?_⟩
  simp only [Function.comp_apply, orient_binding, orient_fst, hx]
  exact ⟨hne, (orientPair_norm s _).trans_lt hs, hP, ha ▸ hod.eq_zero, a, p, ha, hp.ev, hod⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.J
