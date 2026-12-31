module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Travel.Mission.Sextant
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabPortControlNode
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus.Drum.Flat.Flat
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus.LowPass

/-!
# Sailing the cabin

PRS III.G4. We solve the traveling problem outside the diffraction
core. Assumptions for the geometry,
the wave and the field are recorded here for convenience as `Kit`.

First, we extract axis estimates to initiate diffraction. Then
we construct and estimate the outer field. Finally we stitch the
(inner, outer) fields and combine both legs to solve `Diffraction`
assuming the inner field estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Travel

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix FilterAll Ultra.Grow Ultra.JGrow

/-!
# Across the focus: axial datum

PRS III.G.4. We use the transport profile as axial data for a flat
wave in radar coordinates. This field automatically inherits angular
L² estimates, by constancy on a short cylinder where the ray is
crossing zero radius, and by working on sky caps.
-/

section

open WJ Ultra Stab.Laser Stab.Laser.Focus
open Filter Gauge MeasureTheory
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

namespace Axis

/-! ### A spherical slice and the two caps -/

private def cap : Set (V 3) := {x | 1/2 ≤ x 2}

private lemma mcap : MeasurableSet cap :=
  measurableSet_le measurable_const (measurable_pi_apply 2)

private lemma mdrop : Measurable skyDrop :=
  (cd_skyDrop (n := ∞)).continuous.measurable

private lemma cap_le :
    ((roundArea 3).restrict cap).map skyDrop ≤ volume + volume := by
  have incl : cap ⊆ {x | 0 < x 2} := fun _ h => lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) h
  have m := mcap.preimage Round.graph.measurable
  have g := Round.graph.restrict_preimage mcap
  rw [Measure.restrict_restrict mcap, Set.inter_eq_left.mpr incl, restrict_withDensity m] at g
  rw [← g.map_eq, Measure.map_map mdrop g.measurable, show skyDrop ∘ skyDir = id from
    funext skyDrop_skyDir, Measure.map_id]
  refine (withDensity_mono (g := fun _ => 2) ?_).trans ?_
  · filter_upwards [ae_restrict_mem m] with x hx
    have h : (1:ℝ)/2 ≤ √(1 - rad x ^ 2) := hx
    have h' : (√(1 - rad x ^ 2))⁻¹ ≤ 2 :=
      (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by linarith)
    exact (ENNReal.ofReal_le_ofReal h').trans (by norm_num)
  · rw [withDensity_const, two_smul]
    exact add_le_add Measure.restrict_le_self Measure.restrict_le_self

section

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} {P : Hy β → Hy ℝ → Prop}

private lemma major_two {f : α → β} (h : Major ν P)
    (m : Measurable f) (l : μ.map f ≤ ν + ν) :
    Major μ fun x M => P (f x) M := by
  obtain ⟨s, w, a, b, u⟩ := h
  have e : μ.map f ≤ ENNReal.ofReal (2 : ℝ) • ν := by simpa [two_smul]
  have z := (GBound.of_ball (b := Budget.base) b).lmap_scale
    (.of_forall (by norm_num)) (.of_forall m.aemeasurable) (.of_forall e)
  have conull : Ev (∀ᵐ x ∂μ, s (f x)) := by
    filter_upwards [a] with _ d
    exact ae_of_ae_map m.aemeasurable (ae_mono l (ae_add_measure_iff.mpr ⟨d,d⟩))
  majorize [Major.ae conull, Major.nonneg, z.major1] with x M a p t
  exact u _ _ a p (by ugrow [t])

private lemma major_point [Nonempty β] [IsProbabilityMeasure ν] (h : Major ν P) :
    ∃ x : Hy β, P x 1 := by
  obtain ⟨s, w, a, b, u⟩ := h
  have e : Ev (∃ x, s x ∧ |w x| ≤ 2) := by
    filter_upwards [a,b] with _ a b
    by_contra! bad
    have l := b.ldom_ae (g := fun _ => (2:ℝ)) (a.mono fun x hx => by
      rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)]
      exact (bad x hx).le)
    have := l.lintegral
    simp at this
  obtain ⟨x,hx⟩ := ev_exists.mp e
  exact ⟨x,u _ _ hx.left (.of_forall zero_le_one) (by ugrow [hx.right])⟩

end

private abbrev side := (volume (α := ℝ)).prod (roundArea 3)

section

variable {P : Hy (ℝ × V 2) → Hy ℝ → Prop}

private lemma north (h : Major volume P) :
    Major side fun x M => Ev (x.2 ∈ cap) → P (x.1,skyDrop x.2) M := by
  change Major side fun x M => Ev (x ∈ Prod.snd ⁻¹' cap) → _
  rw [← Major.restrict_iff (.of_forall (mcap.preimage measurable_snd)),
    ← Set.univ_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  apply major_two (f := Prod.map id skyDrop) h (measurable_id.prodMap mdrop)
  rw [← Measure.map_prod_map _ _ measurable_id mdrop, Measure.map_id]
  exact (Measure.prod_mono le_rfl cap_le).trans_eq (Measure.prod_add _)

private lemma caps (h : Major volume P) :
    Major side fun x M => Ev (1/2 ≤ |x.2 2|) → P (x.1,skyDrop (-x.2)) M := by
  have sphere : MeasurePreserving Neg.neg (roundArea 3) (roundArea 3) :=
    Round.orthogonal (-LinearMap.id) rad_neg
  have a := north (major_mp h (.of_forall ((MeasurePreserving.id volume).prod
    (Round.orthogonal_volume (-LinearMap.id) rad_neg))))
  have b := major_mp (north h) (.of_forall ((MeasurePreserving.id volume).prod sphere))
  majorize [a,b] with x M u l e
  rcases ev_or.mp (e.mono fun t => le_abs.mp t) with c|c
  · exact u c
  · exact l c

end

private lemma slice {P : Hy X → Hy ℝ → Prop} (h : Major volume P) :
    ∃ τ : Hy ℝ, Ev (τ ∈ Set.Icc 0 1) ∧
      Major side fun x M => Ev (1/2 ≤ |x.2 2|) → P (tx τ (tx x.1 (skyDrop (-x.2)))) M := by
  have w := major_slice (major_mp h (.of_forall (volume_tx 3)))
    (.of_forall inferInstance) (.of_forall inferInstance)
  let s := Set.Icc (0:ℝ) 1
  have : IsProbabilityMeasure (volume.restrict s) := ⟨by simp [s]⟩
  obtain ⟨τ,e,m⟩ := major_point ((Major.restrict_mem (u := s) (.of_forall measurableSet_Icc)).and
    w.restrict)
  simp only [one_mul] at m
  exact ⟨τ,e,caps (major_mp m (.of_forall (volume_tx 2)))⟩

/-! ### Rates at the zero slice -/

/-- Lift from cylinder to profile: (arc, time of axial phase, angular label).
The angular argument is the *incoming* radial direction. -/
def lift (z : ℝ × ℝ × V 3) : X :=
  tx z.1 (tx z.2.1 (skyDrop (-z.2.2)))

def Calm (Y : X → ℝ) :=
  ∀ z : X, |z 0| ≤ 2 → Y z = Y (tx 0 (sp z))

private lemma calm_jet {Y : X → ℝ} (h : Calm Y) (n : V 3) {τ : ℝ} (t : τ ∈ Set.Icc 0 1) :
    j2 Y (tx 0 n) = j2 Y (tx τ n) := by
  have e : Y =ᶠ[𝓝 (tx 0 n)] fun x => Y (x + tx τ 0) := by
    filter_upwards [(continuous_apply 0).abs.continuousAt.eventually
      (gt_mem_nhds (show |tx 0 n 0| < 1 by simp))] with x l
    have p : |(x + tx τ 0 : X) 0| ≤ 2 := by
      rw [Pi.add_apply, tx_zero]
      exact (abs_add_le ..).trans (by rw [abs_of_nonneg t.1]; linarith [t.2])
    rw [h x (by linarith), h _ p]
    rw [show sp (x + tx τ 0 : X) = sp x from funext fun i => by simp [sp]]
  rw [j2_congr e]
  have eq : tx τ n = tx 0 n + tx τ 0 := by ext i; cases i using Fin.cases <;> simp
  have s (i) (f : X → ℝ) : pd i (fun x => f (x + tx τ 0)) = fun x => pd i f (x + tx τ 0) :=
    funext fun x => by rw [pd,fderiv_comp_add_right]; rfl
  rw [eq]
  unfold j2 j1 grad hess
  simp only [s]

open Damp

structure Conditions (W : Scale) (s L : Hy ℝ) (Y : Hy (X → ℝ)) : Prop where
  price : ProfileBudget W s L
  cs : Ev (CS Y)
  rates : Major volume (Rate W s L Y)
  calm : Ev (Calm Y)
  width : Ev (∀ z ∈ tsupport Y, |z 1| ≤ 1 ∧ rad (sp (sp z)) ≤ 0.5)
  crude : ∃ A : Hy ℝ, A ≲[W.poly] 1 ∧ Slow W.sub (h W) A Y

private lemma cap_abs {x : V 3} (p : rad x = 1) (g : rad (skyDrop (-x)) ≤ 0.5) :
    1/2 ≤ |x 2| := by
  have e := rad_skyDrop_sq (-x)
  rw [rad_neg,p,Pi.neg_apply,neg_sq, ← sq_abs (x 2)] at e
  nlinarith [rad_nonneg (skyDrop (-x)), abs_nonneg (x 2)]

variable {W : Scale} {s L A M : Hy ℝ} {Y : Hy (X → ℝ)}

private lemma carry {x y : Hy X} (e : Ev (j2 Y x = j2 Y y)) (r : Rate W s L Y y M) :
    Rate W s L Y x M := by
  have d (i) : Ev (pd i Y x = pd i Y y) := e.mono (congrArg (fun k : Jet2 ℝ => k.1.2 i))
  have t (i j) : Ev (d2 i j Y x = d2 i j Y y) := e.mono (congrArg (fun k : Jet2 ℝ => k.2 i j))
  exact ⟨via (e.mono (congrArg (fun k : Jet2 ℝ => k.1.1))) r.val,fun _ g => via (d _) (r.d _ g),
    via (d _) r.ph,fun _ _ a b => via (t _ _) (r.h2 _ _ a b),
    fun _ a => via (t _ _) (r.mixed _ a),via (t _ _) r.ph2,via (t _ _) r.anchor⟩

private lemma slice_rate (h : Conditions W s L Y) :
    Major side fun x M => Ev (rad x.2 = 1 ∧ lift (0,x) ∈ tsupport Y) →
      Rate W s L Y (lift (0,x)) M := by
  obtain ⟨τ,t,r⟩ := slice h.rates
  majorize [r] with x M r p
  refine carry (filter_all _ => calm_jet ¡h.calm _ ¡t) (r ?_)
  filter_upwards [h.width,p] with _ g k
  exact cap_abs k.1 (g _ k.2).2

end Axis

/-! ### Through the gap -/

namespace Leg

/-- The joining radius of this leg. -/
def join (j : Leg) (W : Scale) (s : Hy ℝ) : Hy ℝ :=
  match j with
  | .near => h W * s^4
  | .far => W.a^2 / s

def fee (j : Leg) (W : Scale) (s : Hy ℝ) : Hy ℝ :=
  match j with
  | .near => W.a^2 * s^2
  | .far => W.a^2 * s

end Leg

section

variable {W : Scale} {s : Hy ℝ}

lemma Fine.join (p : Fine W s) (j : Leg) :
    Ev (0 < j.join W s) ∧ (h W * s^4) ≲[W.sub] j.join W s ∧
    j.join W s ≲[W.sub] W.a^2 / s := by
  cases j <;> simp only [Leg.join] <;> ugrow [p.info]

lemma Fine.fee (p : Fine W s) (j : Leg) :
    W.a^2*s^2 ≲[W.sub] j.fee W s ∧ j.fee W s ≲[W.sub] W.a^2*s ∧
    j.mass W s / (W.K * j.join W s) ≲[W.sub] j.fee W s := by
  cases j <;> simp only [Leg.join,Leg.fee,Leg.mass] <;> ugrow [p.info]

lemma Fine.match_fee (p : Fine W s) {j : Leg} {r : Hy ℝ} (l : j.join W s ≲[W.sub] r) :
    MatchFee W s (j.mass W s) (j.fee W s) r := by
  unfold MatchFee; ugrow [l,p.fee j,p.join j]

namespace Cargo

variable {I : Type} [Fintype I]

structure Sound (W : Scale) (s : Hy ℝ) (c : Hy (Cargo I)) : Prop extends Loaded W s c where
  scale : Ev (∀ x ∈ tsupport c.w, h W * s ≤ c.R x)
  crude : ∃ A : Hy ℝ, A ≲[W.poly] 1 ∧ ∀ x : Hy X, Magnify W.sub (h W) (h W) x A c.w

namespace Sound

variable {c : Hy (Cargo I)} (r : Sound W s c) {j : Leg} {z : Hy X}

include r

lemma csY (j : Leg) : Ev (Damp.CS (c.Y j)) := (r.cs j).mono fun h => h.ran ..

lemma crudeY (j : Leg) : ∃ A : Hy ℝ, A ≲[W.poly] 1 ∧ Damp.Slow W.sub (h W) A (c.Y j) := by
  obtain ⟨A,p,m⟩ := r.crude
  exact ⟨A,p,r.slow j m⟩

lemma gap (m : Ev (c.d.Cabin 6 z))
    (e : Ev (c.n.go z ∈ tsupport c.w))
    (n : Ev (j.cut c.D (c.d.weight z) ≠ 0)) :
    j.join W s ≺[W.sub] c.d.weight z := by
  have f := r.price.info
  cases j with
  | near =>
    have p : Ev (h W * s ≤ c.R (c.n.go z)) := filter_all _ => (¡r.scale) _ ¡e
    simp only [Leg.join]
    ugrow [f,p,r.weight z m]
  | far =>
    have p : Ev (W.a^2 / s^2 < c.d.weight z) :=
      filter_all _ => lt_of_eq_of_lt (¡r.split).symm (Leg.far_large ¡r.D_pos ¡n)
    simp only [Leg.join]
    ugrow [f,p]

lemma quiet (l : c.d.weight z ≲[W.sub] j.join W s) :
    Ev (c.f j z = 0) := by
  by_contra n
  have g := (ev_not.mpr n).mono origin
  have m : Ev (c.d.Cabin 6 z) := g.mono fun a => a.1.mono (by norm_num)
  have e : Ev (c.n.go z ∈ tsupport c.w) := g.mono fun a => subset_tsupport _ a.2.2
  exact r.gap m e g.right.left l

variable (p : Ev (0 ≤ c.d.top))
include p

lemma calm (l : c.d.weight z ≲[W.sub] j.join W s) :
    Ev (c.Y j z = c.Y j (tx 0 (sp z))) := by
  have g : Ev (∀ y, c.d.weight y ≤ c.d.weight z → y 0 ≤ c.d.right ∧ c.f j y = 0) := by
    refine ev_forall.mpr fun y => ev_imp.mpr fun e => ?_
    have w : c.d.weight y ≲[W.sub] j.join W s := by ugrow [e,l,r.ready.weight y]
    have t : Ev (c.d.T y ≤ c.d.top + 0.4) := by
      ugrow [p,w,r.ready.weight y,r.price.join j,r.price.info]
    filter_upwards [t, r.ready.pos, r.quiet w] with _ a k n
    exact ⟨(Arc.mono k).le_iff_le.mp (by rw [Deck.right,Arc.exact_time k]; exact a),n⟩
  exact filter_all _ => Cargo.calm ¡(r.cs j) ¡r.ready.valid ¡g

lemma conditions (j : Leg) (q : Ev (c.d.tw ≤ 0.1 ∧ c.d.w ≤ 0.1)) :
    Axis.Conditions W s (j.mass W s) (c.Y j) := by
  refine ⟨r.price.budget j,r.csY j,r.rate j,?_,?_,r.crudeY j⟩
  · refine ev_forall.mpr fun z => ev_imp.mpr fun e => r.calm p ?_
    have a : Ev (c.d.weight z ≤ Real.cosh 2 / W.K) := by
      filter_upwards [e,W.K_pos,r.ready.freq] with _ u v w
      rw [Deck.weight,w,Arc.pace,div_le_div_iff_of_pos_right v,Real.cosh_le_cosh]
      exact u.trans (le_abs_self _)
    ugrow [a,r.price.join j,r.price.info,r.ready.weight z]
  · filter_upwards [q,r.ready.valid] with _ o v z m
    have g := v.aperture ((Y_width m).trans (by norm_num))
    exact ⟨by linarith [g.1,o.1], by linarith [g.2,o.2]⟩

end Sound

end Cargo

end

/-! ### Reading the axial datum -/

namespace Axis

open Damp Stab.Laser.Focus.Drum

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def axial (u : X → ℝ) (g : Drum.Y → E) (z : Z) := u (lift z) • g z.2

private def up : Z →L[ℝ] X :=
  LinearMap.toContinuousLinearMap
  { toFun := lift
    map_add' := by
      intro x y
      ext i
      cases i using Fin.cases
      · simp [lift]
      case succ j =>
        cases j using Fin.cases
        · rfl
        · simp [lift,skyDrop,add_comm]
    map_smul' := by
      intro a x
      ext i
      cases i using Fin.cases
      · simp [lift]
      case succ j =>
        cases j using Fin.cases
        · rfl
        · simp [lift,skyDrop] }

private lemma up_cd : ContDiff ℝ ∞ lift := up.contDiff

private def push (j : Idx) (i : Fin 4) (z : Z) := lift (vo j z) i

private lemma push_sm (j : Idx) (i : Fin 4) (z : Z) : sm (push j i) z :=
  contDiffAt_pi.mp (up_cd.contDiffAt.comp z (so j)) i

private lemma skip (j : Idx) : push j 1 = fun _ => 0 := rfl

section
open SmoothBranching.Extensions

variable {u : X → ℝ} (c : ContDiff ℝ ∞ u) (z : Z)

include c

private lemma diff (v : Z → Z) : dz v (u ∘ lift) z =
    fderiv ℝ u (lift z) (lift (v z)) := by
  show dz v (u ∘ up) z = _
  unfold dz
  rw [fderiv_comp _ (c.differentiable (by decide) _) up.differentiableAt,up.fderiv]
  rfl

private lemma speed : Dt (u ∘ lift) z = pd 1 u (lift z) := by
  rw [Dt,diff c,pd]
  congr 1
  ext i
  fin_cases i <;> simp [lift,vt,tx] <;> rfl

private lemma twist (j : Idx) : O j (u ∘ lift) z =
    ∑ i, push j i z * pd i u (lift z) := by
  rw [O,diff c,fderiv_apply_eq_sum_pd]
  rfl

private lemma twist2 (j : Idx) : O j (O j (u ∘ lift)) z =
    ∑ i, (O j (push j i) z * pd i u (lift z) +
      push j i z * ∑ t, push j t z * d2 t i u (lift z)) := by
  have p i : ContDiff ℝ ∞ (pd i u) := c.pd i le_rfl
  have l i : sm (pd i u ∘ lift) z := ((p i).comp up_cd).contDiffAt
  rw [show O j (u ∘ lift) = fun z => ∑ i, push j i z * (pd i u ∘ lift) z from
    funext fun z => twist c z j]
  rw [O,dz_sum (fun i => (push_sm _ i z).mul (l i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dz_mul (push_sm j i z) (l i), ← O, twist (p i)]
  rfl

end

private lemma od {z : Z} {a : Z → ℝ} {f : Z → E} (c : sm a z) (d : sm f z) (i : Idx) :
    O i (O i (fun z => a z • f z)) z =
      (O i (O i a) z • f z + O i a z • O i f z) +
        (O i a z • O i f z + a z • O i (O i f) z) := by
  have e : O i (fun z => a z • f z) =ᶠ[𝓝 z] fun z => O i a z • f z + a z • O i f z := by
    filter_upwards [(c.of_le (by decide : 1 ≤ (∞:ℕ∞ω))).eventually (by decide),
      (d.of_le (by decide : 1 ≤ (∞:ℕ∞ω))).eventually (by decide)] with w c d
    unfold O dz
    rw [fderiv_fun_smul (c.differentiableAt (by decide)) (d.differentiableAt (by decide))]
    simp [add_comm]
  rw [O,dz_congr e,
    dz_add (f := fun z => O i a z • f z) (g := fun z => a z • O i f z) ((c.o i).smul d) (c.smul (d.o i)),
    dz_smul (c.o i) d,dz_smul c (d.o i)]

variable {W : Scale} {s L A M : Hy ℝ} {u : Hy (X → ℝ)} {z : Hy Z}

private structure Soft (W : Scale) (s L : Hy ℝ) (z : Hy Z)
    (f : Hy (Z → E)) (M : Hy ℝ) : Prop where
  cd : Ev (sm f z)
  val : ‖f z‖ ≲[W.sub] L*s^8*M
  fast : ‖Dt f z‖ ≲[W.sub] 1*M
  first (i : Idx) : ‖O i f z‖ ≲[W.sub] L*s^4*M
  second (i : Idx) : ‖O i (O i f) z‖ ≲[W.sub] L*M

private lemma mute {f : Hy (Z → E)} (e : Ev (f =ᶠ[𝓝 z] 0)) : Soft W s L z f M := by
  have step {f : Hy (Z → E)} (p : Ev (f =ᶠ[𝓝 z] 0)) (v : Z → Z) : Ev (dz v f =ᶠ[𝓝 z] 0) :=
    filter_all _ => (¡p).eventuallyEq_nhds.mono fun _ t => (dz_congr t).trans (dz_const _)
  have fee {f : Hy (Z → E)} (p : Ev (f =ᶠ[𝓝 z] 0)) {B : Hy ℝ} : ‖f z‖ ≲[W.sub] B := by
    apply viaNorm (p.mono EventuallyEq.eq_of_nhds)
    simp; ugrow []
  exact ⟨filter_all _ => contDiffAt_const.congr_of_eventuallyEq ¡e,fee e,fee (step e _),
    fun _ => fee (step e _),fun _ => fee (step (step e _) _)⟩

section

variable (p : ProfileBudget W s L) (b : ‖z‖ ≲[W.sub] 1)

include b

private lemma vo_cost (i : Idx) : SmoothJetAt W.sub 1 (vo i) z := by
  unfold vo; jgrow [b]

private lemma o_cost {f : Hy (Z → E)} (d : SmoothJetAt W.sub 1 f z)
    (i : Idx) : SmoothJetAt W.sub 1 (O i f) z := by
  unfold O dz; jgrow [d.fderiv,vo_cost b i]

private lemma push_cost (j : Idx) (i : Fin 4) : SmoothJetAt W.sub 1 (push j i) z := by
  change SmoothJetAt W.sub 1 (fun z => up (vo j z) i) z
  jgrow [vo_cost b j]

include p

private lemma Soft.smul {a : Hy (Z → ℝ)} (h : Soft W s L z a M)
    {f : Hy (Z → E)} (d : SmoothJetAt W.sub 1 f z) :
    Soft W s L z (fun z => a z • f z) M := by
  have e := p.1.info
  refine ⟨filter_all _ => (¡h.cd).smul ¡d.sm, ?_, ?_, fun i => ?_, fun i => ?_⟩
  · vgrow [h.val,d.val]
  · have t : SmoothJetAt W.sub 1 (Dt f) z := by unfold Dt dz vt; jgrow [d.fderiv]
    apply viaNorm (filter_all _ => dz_smul (v := vt) ¡h.cd ¡d.sm)
    change ‖Dt a z • f z + a z • Dt f z‖ ≲[W.sub] _
    vgrow [h.fast,h.val,d.val,t.val,p.2,e]
  · apply viaNorm (filter_all _ => dz_smul (v := vo i) ¡h.cd ¡d.sm)
    change ‖O i a z • f z + a z • O i f z‖ ≲[W.sub] _
    vgrow [h.first i,h.val,d.val,(o_cost b d i).val,e]
  · apply viaNorm (filter_all _ => od ¡h.cd ¡d.sm i)
    have t := o_cost b d i
    vgrow [h.first i,h.second i,h.val,d.val,t.val,(o_cost b t i).val,e]

private lemma quiet (r : Rate W s L u (lift z) M) (c : Ev (CS u)) :
    Soft W s L z (u ∘ lift) M := by
  refine ⟨filter_all _ => ((¡c).smooth.comp up_cd).contDiffAt, ?_, ?_, fun j => ?_, fun j => ?_⟩
  · simp only [Function.comp_apply]; ugrow [r.val]
  · apply viaNorm (filter_all _ => speed (¡c).smooth _)
    ugrow [r.ph]
  · apply viaNorm (filter_all _ => twist (¡c).smooth _ j)
    refine sumNorm (I := Fin 4) fun i => ?_
    by_cases h : i = 1
    · simp [h,skip]; ugrow []
    ugrow [(push_cost b j i).val,r.d i h]
  · apply viaNorm (filter_all _ => twist2 (¡c).smooth _ j)
    refine sumNorm (I := Fin 4) fun i => ?_
    by_cases h : i = 1
    · simp [h,skip,O,dz_const]; ugrow []
    have l : ‖∑ t, push j t z * d2 t i u (lift z)‖ ≲[W.sub] L*M := by
      refine sumNorm (I := Fin 4) fun t => ?_
      by_cases g : t = 1
      · simp [g,skip]; ugrow []
      ugrow [(push_cost b j t).val,r.h2 t i g h]
    have a := push_cost b j i
    ugrow [l,a.val,(o_cost b a j).val,r.d i h,p.1.info]

end

private lemma step_zoom {h k : ℝ} (z w : Z) :
    lift (zoomZ (h*k) h h z w) = lift z + h • lift (stretch k 1 1 w) := by
  change up _ = up z + h • up _
  rw [← map_smul, ← map_add]
  simp [zoomZ,stretch_eq,mul_assoc]
  rfl

private lemma grain (d : Slow W.sub (h W) A u) : Grain W z A (u ∘ lift) := by
  have l : SmoothJetAt W.sub 1 (fun w => up (stretch W.K⁻¹ 1 1 w)) 0 := by
    simp only [stretch_eq]; jgrow [axes W]
  unfold Grain Drum.Lens
  simp only [Function.comp_apply,step_zoom]
  exact l.comp_left ((d (lift z)).congr_point (.of_forall (by simp)))

private lemma grainless {f : Hy (Z → E)} (e : Ev (f =ᶠ[𝓝 z] 0)) : Grain W z A f := by
  apply JAt.zero.congr
  filter_upwards [e] with _ h
  refine h.comp_tendsto ?_
  exact (show ContinuousAt (zoomZ _ _ _ _) 0 by unfold zoomZ; fun_prop).tendsto.trans_eq (by simp)

private lemma compose {f : Hy (Z → E)} (d : SmoothJetAt W.sub 1 f z)
    (l : ‖z‖ ≲[W.sub] 1) : Grain W z 1 f := by
  have s : SmoothJetAt W.sub 1 (zoomZ (h W * W.K⁻¹) (h W) (h W) z) 0 := by
    unfold zoomZ; simp only [stretch_eq]; jgrow [l,axes W]
  exact s.comp_left (d.congr_point (.of_forall (by simp)))

variable {g : Hy (Drum.Y → E)}

private lemma vanish {u : X → ℝ} {z : Z} (e : lift z ∉ tsupport u) :
    u ∘ lift =ᶠ[𝓝 z] 0 :=
  (notMem_tsupport_iff_eventuallyEq.mp e).comp_tendsto up_cd.continuous.continuousAt

private lemma dim {u : X → ℝ} {z : Z} (e : lift z ∉ tsupport u) (g : Drum.Y → E) :
    axial u g =ᶠ[𝓝 z] 0 := by
  filter_upwards [vanish e] with w h
  simpa [axial] using (congrArg (· • g w.2) h)

def TraceFit (W : Scale) (u : Hy (X → ℝ)) (g : Hy (Drum.Y → E)) : Prop :=
  ∀ z : Hy Z, Ev (Drum.round z) → Ev (lift z ∈ tsupport u) → SmoothJetAt W.sub 1 g z.2

namespace Conditions

variable (c : Conditions W s L u) (t : TraceFit W u g)

include c

private lemma little (r : Ev (Drum.round z)) (e : Ev (lift z ∈ tsupport u))
    (n : Ev (z.1 = 0)) : ‖z‖ ≲[W.sub] 1 := by
  have l : Ev (|z.2.1| ≤ 1) := filter_all _ => ((¡c.width) _ ¡e).1
  change ‖(z.1,z.2.1,z.2.2)‖ ≲[W.sub] 1
  vgrow [l,n,direction_cost r]

private lemma soft_u : Slice fun y => Soft W s L (0,y) (u ∘ lift) := by
  majorize [slice_round,slice_rate c] with y M r m
  by_cases e : Ev (lift (0,y) ∈ tsupport u)
  · exact quiet c.price (c.little r e (.of_forall rfl)) (m (r.and e)) c.cs
  exact mute ((ev_not.mpr e).mono vanish)

lemma entry (j : Bool) : RingMajor W fun x M => Flat.Band x → Flat.Opened W x →
    ‖Flat.entry (u ∘ lift) j x‖ ≲[W.sub] L*s^8*M := by
  refine Flat.entry_ring (filter_all _ => fun _ _ => ((¡c.cs).smooth.comp up_cd).contDiffAt) ?_ j
  majorize [c.soft_u] with y M h
  exact h.val

private lemma tail : Ev (∀ z : Z, 1 < |z.2.1| → axial u g =ᶠ[𝓝 z] 0) := by
  filter_upwards [c.width] with _ w z l
  exact dim (fun m => not_le.mpr l (w _ m).1) _

include t

private lemma soft : Slice fun y => Soft W s L (0,y) (axial u g) := by
  majorize [slice_round,c.soft_u] with y M r m
  by_cases e : Ev (lift (0,y) ∈ tsupport u)
  · have b := c.little r e (.of_forall rfl)
    exact m.smul c.price b ((JAt.id b).snd.comp_left (t _ r e))
  exact mute ((ev_not.mpr e).mono fun h => dim h _)

private lemma sm : Ev (Sm (axial u g)) := by
  refine ev_forall.mpr fun z => ev_imp.mpr fun r => ?_
  by_cases e : Ev (lift z ∈ tsupport u)
  · filter_upwards [c.cs,(t z r e).sm] with _ h d
    exact (h.smooth.comp up_cd).contDiffAt.smul (d.comp z contDiffAt_snd)
  exact (ev_not.mpr e).mono fun h => contDiffAt_const.congr_of_eventuallyEq (dim h _)

lemma book : Flat.Book W (axial u g) := by
  constructor
  · filter_upwards [c.sm t,c.tail (g := g)] with _ h e
    refine ⟨h,fun r => ⟨1,.of_forall fun s y b a => e (s,y) (lt_of_not_ge ?_)⟩⟩
    exact fun l => a ⟨abs_le.mp l,b⟩
  · exact (c.tail (g := g)).mono fun e y _ => e (0,y)
  obtain ⟨A,b,k⟩ := c.crude
  refine ⟨A,b,fun y r => ?_⟩
  by_cases e : Ev (lift (0,y) ∈ tsupport u)
  · have d := c.little r e (.of_forall rfl)
    exact ((grain k).smul (compose ((JAt.id d).snd.comp_left (t _ r e)) d)).mono (by ugrow [])
  exact grainless ((ev_not.mpr e).mono fun h => dim h _)

lemma flat : Flat.Input W s L (axial u g) where
  gain := c.price.1
  width := by ugrow [c.price.2,c.price.1.info]
  toBook := c.book t
  value := by majorize [c.soft t] with _ _ h; exact h.val
  speed := by majorize [c.soft t] with _ _ h; exact h.fast
  first i := by majorize [c.soft t] with _ _ h; exact h.first i
  second i := by majorize [c.soft t] with _ _ h; exact h.second i

end Conditions

end Axis
end

/-! ## Sailing -/

section
namespace Mission

open WJ Ultra Stab.Laser Stab.Laser.Focus
open Filter Gauge MeasureTheory
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open Stab.Port Stab.Laser.Ray

open EAlg

variable (m : Mission)

structure Kit : Prop extends m.Charts, m.Atlas where
  input : m.Input
  lowSea {x : Hy X} : Ev (m.OpenWater x) → ‖(m.Q x).b‖ ≲[m.β] 1
  lowBay {y : Hy X} : Ev (m.Box y) → ‖(m.Q (m.χ y)).b‖ ≲[m.β] 1+m.k.a^2/m.rr y

lemma Atlas.toCharts {m : Mission} (s : m.Atlas) (i : m.Input) : m.Charts :=
  ⟨s.toSextant, fun a d u => s.surface a.left d u (by
    rcases u with ⟨g,rfl⟩ | ⟨y,r,rfl⟩
    · exact (i.sea _ g).coeff
    · exact (s.radar_iff r).mpr ((i.bay _ r.left).glow ((s.bright r d).1.left.and
        (filter_all _ => by rw [¡r.right]; exact ¡a.left))).coeff)⟩

/-! ### Cargo -/

variable (j : Leg)

abbrev mass : Hy ℝ := j.mass m.k m.s
abbrev fee : Hy ℝ := j.fee m.k m.s
abbrev B : Hy ℝ := j.join m.k m.s

section
variable [UIdx]

def hold : Cargo SymIx := ⟨m.deck,m.net,m.D,m.coeff,m.w,m.R⟩

abbrev Y := m.hold.Y j
abbrev Foot := m.hold.Foot

/-- Source split. -/
def F (x : X) := j.cut m.D (m.deck.weight (m.back x)) • m.forcing x

def sail (x : X) : Bundle :=
  m.k.a • m.Y j (m.back x) • turn (m.A x) (m.k.K * m.Φ x + Real.pi/2)

open scoped Classical in
def outer (x : X) : Bundle :=
  if m.Foot x then m.sail j x else 0

def Dynamic (x : X) := m.Busy x ∧ m.Rim x

end

/-- Condition for use of the outer field: we stay outside
the inner matching radius while active. -/
def Safe (x : Hy X) := Ev (m.Dynamic x) → m.B j ≲[m.β] m.R x

def RateHere (x : Hy X) (M : Hy ℝ) :=
  ∀ z : Hy X, Ev (m.Aboard x z) → Rate m.k m.s (m.mass j) (m.Y j) z M

lemma RateHere.at_point {m : Mission} {j : Leg} {x y : Hy X} {M : Hy ℝ} (h : m.RateHere j x M)
    (e : Ev (y = x)) : m.RateHere j y M :=
  fun z b => h z (filter_all _ => by change m.Aboard x z; rw [← ¡e]; exact ¡b)

namespace Kit

variable {m} (s : m.Kit)
include s

lemma sound : Cargo.Sound m.k m.s m.hold where
  price := s.price
  ready := s.ready
  split := .of_forall rfl
  grid z h := by
    have t := s.track (h.mono m.board)
    obtain ⟨_,u⟩ := s.seat t.lane
    exact ⟨_,t.grid u⟩
  weight z h := ⟨(m.size _).1,(s.track (h.mono m.board)).weight⟩
  coeff z h := by
    have t := s.track (h.mono m.board)
    obtain ⟨_,u⟩ := s.seat t.lane
    exact (t.grid u).fits.sj (s.toCharts.surface t.afloat t.deep u).coeff
  smooth := s.input.smooth
  level := s.input.level
  scale := s.input.supp.mono fun g x p => (g x p).2.2
  crude := s.input.crude

lemma rateHere : m.Ring (m.RateHere j) :=
  Major.mono (s.sound.landed j) fun _ _ h z b => h z b.left b.right

lemma small :
    Ev (0 < m.B j) ∧ m.k.K⁻¹ ≺[m.β] m.deck.gap ∧ m.deck.gap ≺[m.β] m.B j ∧
    m.B j ≲[m.β] m.seam ∧ m.seam ≺[m.β] m.D := by
  unfold seam D stem B; simp only [gap]
  ugrow [s.price.join j,s.price.info]

lemma high (h : Ev m.Home) : Ev (0 ≤ m.deck.top) :=
  filter_all _ => (¡s.weather).high ¡h

lemma axis (h : Ev m.Home) :
    Axis.Conditions m.k m.s (m.mass j) (m.Y j) :=
  s.sound.conditions (s.high h) j (s.weather.mono fun w =>
    ⟨by norm_num [hold,deck,Way.tw,Way.L],
    (w.good.w_small w.has).le.trans (by norm_num [Way.tw,Way.L])⟩)

/-! ### Support -/

variable {j} {x y z : Hy X}

lemma outer_compact (j) : Ev (HasCompactSupport (m.outer j)) := by
  filter_upwards [s.sound.compact] with _ c
  apply c.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ c.isClosed
  exact fun x h => by_contra fun n => h (ite_eq_right n)

lemma aboard (h : Ev (m.Foot x)) : Ev (m.Aboard x (m.back x)) := by
  obtain ⟨z,b⟩ := ev_exists.mp h
  change Ev (m.Aboard x z) at b
  exact filter_all _ => by rw [¡(s.track b).rev]; exact ¡b

private lemma source (n : Ev (m.Y j z ≠ 0)) :
    ∃ x' z' : Hy X, Ev (m.Aboard x' z') ∧ Ev (z' 0 ≤ z 0) ∧ Ev (sp z' = sp z) ∧
      Ev (m.Rim x') ∧ Ev (m.t0 ≤ x' 0) := by
  obtain ⟨t,e⟩ := ev_exists.mp (n.mono Cargo.footprint)
  let u : Hy X := tx t (sp z)
  have g := e.right.mono Cargo.origin
  have l : Ev (m.go u ∈ tsupport m.w) :=
    g.right.right.mono fun n => subset_tsupport _ n
  have r : Ev (m.Rim (m.go u) ∧ m.t0 ≤ m.go u 0) := by
    filter_upwards [l,s.input.supp] with _ a b; exact ⟨(b _ a).1,(b _ a).2.1⟩
  exact ⟨_,u,g.left.mono (fun c => m.board (c.mono (by norm_num))), e.left,.of_forall rfl,r.left,r.right⟩

lemma stamp (b : Ev (m.Aboard x z)) :
    Ev (|x 0 - (m.deck.T z + m.base 0)| ≤ 0.001) := by
  have a := s.track b
  filter_upwards [a.elapsed,a.lane,s.weather] with _ e p w
  rw [e]
  exact (w.lane_offset p).le.trans (by linarith only [w.span.2])

lemma axis_stamp (n : Ev (m.Y j z ≠ 0)) (e : Ev (z 0 = 0)) :
    Ev (m.t0 ≤ m.base 0 + 0.001) := by
  obtain ⟨x',z',b,l,_,_,t⟩ := s.source n
  filter_upwards [s.stamp b,t,l,e,s.ready.pos] with _ d t l e k
  have a : m.deck.T z' ≤ 0 := by
    simpa [Arc.elapsed,e,Deck.T] using (Arc.mono k).monotone l
  linarith only [a,t,(abs_le.mp d).2]

private lemma arrive (n : Ev (m.outer j x ≠ 0)) :
    Ev (m.Foot x ∧ m.Rim x ∧ m.t0 - 0.1 ≤ x 0) := by
  have v : Ev (m.Foot x ∧ m.Y j (m.back x) ≠ 0) := by
    filter_upwards [n] with _ n
    unfold outer sail at n
    split at n
    · exact ⟨by assumption,fun e => n (by rw [e,zero_smul,smul_zero])⟩
    · exact False.elim (n rfl)
  obtain ⟨x',z',b',l,g,r,t⟩ := s.source v.right
  have b := s.aboard v.left
  refine v.left.and ((s.rim b b' r l g).and ?_)
  filter_upwards [s.stamp b,s.stamp b',t,l,s.ready.pos] with _ a a' t l k
  have h : m.deck.T z' ≤ m.deck.T (m.back x) := (Arc.mono k).monotone l
  linarith only [h,t,(abs_le.mp a).1,(abs_le.mp a').2]

lemma dock (n : Ev (x ∈ tsupport (m.outer j))) :
    Ev (m.Dynamic x ∧ m.t0 - 0.1 ≤ x 0) := by
  have v : Ev (m.Foot x ∧ m.Rim x ∧ m.t0 - 0.1 ≤ x 0) := by
    have k : Ev (∀ x, m.outer j x ≠ 0 → m.Foot x ∧ m.Rim x ∧ m.t0 - 0.1 ≤ x 0) :=
      ev_forall.mpr fun _ => ev_imp.mpr s.arrive
    filter_upwards [k,n,s.sound.compact] with _ a b c
    exact closure_minimal (t := {x | m.Foot x ∧ m.Rim x ∧ m.t0 - 0.1 ≤ x 0}) a
      (c.isClosed.inter ((isClosed_le continuous_radius continuous_const).inter
        (isClosed_le continuous_const (continuous_apply _)))) b
  refine (?_ : Ev (m.Dynamic x)).and v.right.right
  refine (?_ : Ev (m.Busy x)).and v.right.left
  by_contra h
  have a := s.track (s.aboard v.left)
  apply h
  filter_upwards [n,s.quiet a.afloat a.deep (ev_not.mpr h)] with _ n q
  exfalso; apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) n
  filter_upwards [q] with y e
  change m.A y = 0 at e
  unfold outer sail
  split <;> simp [e,turn,wavelet_zero]

lemma nook (n : Ev (x ∈ tsupport (m.outer j))) : Ev (m.Nook x) :=
  (s.dock n).mono fun ⟨⟨p,r⟩,t⟩ => ⟨r,t,.inl (p.mono (by norm_num) (by norm_num))⟩

lemma capture_safe (b : Ev (m.Dynamic x)) (h : m.Safe j x) :
    Ev (m.deck.Cabin 4.5 (m.back x)) ∧ Ev (m.Aboard x (m.back x)) :=
  s.capture b.left b.right (by ugrow [h b,s.small j])

lemma force_active (n : Ev (m.F j x ≠ 0)) :
    Ev (m.Dynamic x) ∧ m.B j ≺[m.β] m.R x := by
  have v : Ev (j.cut m.D (m.deck.weight (m.back x)) ≠ 0 ∧
      m.Lane x ∧ x ∈ tsupport m.w ∧ m.A x ≠ 0) := by
    filter_upwards [n] with _ n
    unfold F forcing at n
    split at n
    · refine ⟨fun e => n (by rw [e,zero_smul]),by assumption,
        subset_tsupport _ (fun e => n (by simp [e])),fun e => n ?_⟩
      unfold A at e; simp [pulse,e,wavelet_zero]
    · exact False.elim (n (smul_zero _))
  have l : Ev (m.Afloat x ∧ m.Rim x ∧ h m.k * m.s ≤ m.R x) := by
    filter_upwards [v,s.weather,s.input.supp] with _ g w q
    obtain ⟨r,_,k⟩ := q _ g.2.2.1
    exact ⟨w.rim_afloat g.2.1 r,r,k⟩
  have d : m.deck.gap ≺[m.β] m.R x := by simp only [gap]; ugrow [l.right.right,s.price.info]
  have p : Ev (m.Busy x) := by
    by_contra h
    apply h
    filter_upwards [s.quiet l.left (by unfold Deep; ugrow [d]) (ev_not.mpr h),v] with _ q v
    exact False.elim (v.2.2.2 q.eq_of_nhds)
  refine ⟨p.and l.right.left,?_⟩
  have b := (s.capture p l.right.left d).2
  have e : Ev (m.go (m.back x) ∈ tsupport m.w) :=
    filter_all _ => by rw [¡b.right]; exact (¡v).2.2.1
  exact fun g => s.sound.gap b.left e v.left ((s.track b).weight.2.trans g)

lemma force_rest (l : m.R x ≲[m.β] m.B j) : Ev (m.F j x = 0) :=
  by_contra fun n => (s.force_active (ev_not.mpr n)).2 l

lemma idle (n : ¬Ev (m.Dynamic x)) (j) :
    Ev (m.outer j =ᶠ[𝓝 x] 0) ∧ Ev (m.F j x = 0) := by
  have e : Ev (x ∉ tsupport (m.outer j)) := ev_not.mpr fun h => n (s.dock h).left
  exact ⟨e.mono fun h => notMem_tsupport_iff_eventuallyEq.mp h,
    by_contra fun g => n (s.force_active (ev_not.mpr g)).1⟩

lemma sailing (h : m.Safe j x) (b : Ev (m.Dynamic x)) :
    Ev (m.outer j =ᶠ[𝓝 x] m.sail j) :=
  let ⟨e,t⟩ := s.capture_safe b h
  (s.neighborhood t e).mono fun q => q.mono fun _ a => ite_eq_left ⟨_,a⟩

lemma outer_cd (h : m.Safe j x) : Ev (ContDiffAt ℝ ∞ (m.outer j) x) := by
  by_cases b : Ev (m.Dynamic x)
  · filter_upwards [s.sailing h b,s.regular (s.capture_safe b h).2,s.sound.csY j] with _ e t q
    have f : ContDiffAt ℝ ∞ (fun y => m.k.K * m.Φ y + Real.pi/2) x :=
      (contDiffAt_const.mul t.2.2).add contDiffAt_const
    refine ContDiffAt.congr_of_eventuallyEq ?_ e
    exact (contDiffAt_const (c := m.k.a)).smul ((q.1.contDiffAt.comp _ t.1).smul ((cd_wavelet t.2.1 f).prodMk
      (cd_wavelet t.2.1 (f.add contDiffAt_const))))
  · exact (s.idle b j).1.mono fun e => contDiffAt_const.congr_of_eventuallyEq e

end Kit

/-! ### Costs -/

abbrev WaterAt (x : Hy X) (ρ : Hy ℝ) := Water m.k ρ m.Q m.H x

structure Port (x : Hy X) (ρ : Hy ℝ) : Prop where
  water : m.WaterAt x ρ
  boat : Boat m.k ρ m.Q m.H m.Φ m.A x
  wind : Wind m.k ρ m.Φ m.A x

section
variable {m} {x y : Hy X} {ρ r : Hy ℝ}

lemma Port.reset (h : m.Port x ρ) (e : r ≐[m.β] ρ) (p : Ev (0 < r)) :
    m.Port x r :=
  ⟨h.water.reset e p,h.boat.reset e p,h.wind.reset e⟩

lemma Port.at_point (h : m.Port x ρ) (e : Ev (y = x)) : m.Port y ρ := by
  refine ⟨⟨h.water.size,.of_forall (Reduced.psym_sym _), viaNorm ?_ h.water.a,
    viaNorm ?_ h.water.b, viaNorm ?_ h.water.val⟩, ⟨viaNorm ?_ h.boat.wave,
    viaNorm ?_ h.boat.collinear⟩,
    ⟨filter_all _ => by rw [¡e]; exact ¡h.wind.cd,viaNorm ?_ h.wind.val,
      viaNorm ?_ h.wind.pulse, viaNorm ?_ h.wind.slow⟩⟩ <;>
    exact filter_all _ => by simp only [¡e]
end

namespace Kit
variable {m} (s : m.Kit) {x y : Hy X}
include s

lemma sea_port (p : Ev (m.OpenWater x)) (r : Ev (m.Rim x)) : m.Port x 1 := by
  have l : Ev (rad (sp x) ≤ 0.137) :=
    filter_all _ => (¡r).trans ((¡s.weather).rim.2.trans (by norm_num))
  have a := s.input.sea x p
  refine ⟨⟨by ugrow [m.k.K_sub],.of_forall (Reduced.psym_sym _),?_,
    by ugrow [s.lowSea p], by ugrow [a.cost]⟩, a.boat l,a.wind l⟩
  change ‖m.g x‖ ≲[m.β] 1
  have b : ‖m.g x - m.raw x‖ ≲[m.β] m.k.a^2 :=
    (s.bounds.outer x ((s.in_field p.left).and p.right)).val
  vgrow! [b,(s.raw (s.in_field p.left)).val,s.price.info]

lemma bay_water (b : Ev (m.Box y)) : m.WaterAt (m.χ y) (m.rr y) := by
  have r := b.mono Box.put
  exact ⟨by ugrow [s.bay r,m.size (m.χ y),m.sizes y],.of_forall (Reduced.psym_sym _),
    s.bay_g r, by ugrow [s.lowBay b,s.bay r,m.size (m.χ y),s.price.info],
    (s.input.bay y b).cost⟩

lemma bay_port (b : Ev (m.Box y)) (p : Ev (m.Lane (m.χ y))) (h : Ev (m.Bright y)) :
    m.Port (m.χ y) (m.rr y) :=
  let a := (s.input.bay y b).glow (h.and p)
  ⟨s.bay_water b,a.boat,a.wind⟩

lemma port (p : Ev (m.Lane x)) (d : m.Deep x) (r : Ev (m.Rim x)) :
    m.Port x (m.R x) := by
  rcases s.split p with k | ⟨y,k⟩
  · exact (s.sea_port k r).reset ⟨(m.size x).2.1,s.sea_weight k⟩ (m.size x).1
  · exact ((s.bay_port k.left
      (filter_all _ => by rw [¡k.right]; exact ¡p) (s.bright k d).1.left).at_point
      (k.right.mono Eq.symm)).reset (s.bay k).2.2 (m.size x).1

end Kit

abbrev speed [UIdx] (x : X) := m.deck.weight (m.back x)

abbrev Course (v : Hy (X → Bundle)) (x : Hy X) (ρ M : Hy ℝ) :=
  OnCourse m.k m.s (m.fee j) ρ m.Q m.H (m.F j x) (field v) x M

private lemma force_eq [UIdx] {x} (a : Damp.CS (m.hold.f j)) (w : m.deck.Valid)
    (p : m.Lane x) (e : m.deck.Cabin 5 (m.back x)) (r : m.go (m.back x) = x)
    (d : m.net.P (m.back x) 1 0 ≠ 0) :
    m.speed x ^ 2 • m.F j x =
    -(2*m.k.a*m.k.K*(m.net.P (m.back x) 1 0 * pd 0 (m.Y j) (m.back x))) • pulse m.k m.Φ m.A x := by
  rw [Y,Cargo.transport a w (w.bounds (e.mono (by norm_num))).2,Cargo.f,Cargo.ratio]
  simp only [hold,net,F,forcing,ite_eq_left p,r,e.gate (by norm_num : (5:ℝ)<5.25),smul_smul]
  congr 1
  dsimp only [speed]
  unfold net at d
  field_simp

namespace Kit

variable {m j} (s : m.Kit) {x y : Hy X} {M : Hy ℝ}
include s

private lemma passage (h : m.Safe j x) (b : Ev (m.Dynamic x)) (l : m.RateHere j x M) :
    m.R x ≐[m.β] m.speed x ∧
    Outer m.k m.s (m.mass j) (m.fee j) (m.speed x) m.Q m.H m.Φ m.A
      (m.Y j ∘ m.back) (m.F j x) (field (m.outer j)) x M := by
  obtain ⟨e,a⟩ := s.capture_safe b h
  have k := s.track a
  obtain ⟨c,u⟩ := s.seat k.lane
  have p : Patch m.k m.s (m.speed x) m.net.P (m.back x) (m.Q x).a x m.go m.back :=
    (k.grid u).patch
  have d : Ev (m.net.P (m.back x) 1 0 ≠ 0) := by ugrow [p.lead,p.size]
  have t := (s.port k.lane k.deep b.right).reset ⟨k.weight.2,k.weight.1⟩ p.size.1
  refine ⟨k.weight,p.outer (s.price.budget j) (s.price.match_fee ((h b).trans k.weight.1))
    t.boat t.wind t.water ((s.sound.csY j).mono fun v => v.1.contDiffAt.of_le (by decide))
    (l _ a) ?_ (k.phase.mono EventuallyEq.symm) ?_⟩
  · exact (s.sailing h b).mono fun g => g.mono fun _ E => congrArg Prod.fst E
  · exact filter_all _ => m.force_eq j ¡(s.sound.cs j) ¡s.ready.valid ¡k.lane
      ((¡e).mono (by norm_num)) ¡a.right ¡d

lemma outer_course (h : m.Safe j x) (l : m.RateHere j x M) :
    m.Course j (m.outer j) x (m.R x) M := by
  by_cases b : Ev (m.Dynamic x)
  · obtain ⟨e,a⟩ := s.passage h b l
    exact a.onCourse.reset e.1 (by ugrow [])
  · exact OnCourse.zero ((s.idle b j).1.mono fun g => g.mono fun _ E => congrArg Prod.fst E)
      (s.idle b j).2

end Kit

/-! ### At the seam -/

abbrev signal [UIdx] := Drum.Flat.entry (m.Y j ∘ Axis.lift)

abbrev wav [UIdx] (v : X → Bundle) (y : X) :=
  wavJet m.k (m.rr y) (field v) (m.χ y)

open scoped Classical in
/-- Matched jet. -/
def beacon [UIdx] (y : X) :=
  if m.Busy (m.χ y)
  then m.rr y • m.signal j (m.sign (m.χ y)) y • icon m.k m.Φ m.A (m.χ y)
  else 0

def Edge (y : Hy X) := m.B j ≐[m.β] m.rr y

namespace Kit
variable {m j} (s : m.Kit) {x y : Hy X} {M : Hy ℝ}
include s

lemma dynamic (b : Ev (m.Box y)) (p : Ev (m.Busy (m.χ y))) :
    Ev (m.Dynamic (m.χ y)) :=
  filter_all _ => ⟨¡p,(¡s.weather).box_rim (¡b).put⟩

lemma edge_bright (e : m.Edge j y) : Ev (m.Bright y) := by
  have h : Real.log m.k.K ≲[m.β] 1 := m.k.log_slim.1.mono m.k.slim_le
  unfold Edge at e
  unfold Bright; ugrow [e,h,m.sizes y,s.small j,m.k.K_pos]

lemma edge_safe (r : Ev (m.Put x y)) (e : m.Edge j y) : m.Safe j x :=
  fun _ => e.1.trans (s.bay r).2.2.2

lemma read_signal (r : Ev (m.Put x y)) (e : m.Edge j y) (b : Ev (m.Dynamic x)) :
    Ev (m.signal j (m.sign x) y = m.Y j (m.back x)) := by
  have k := s.track (s.capture_safe b (s.edge_safe r e)).2
  have t : m.deck.weight (m.back x) ≲[m.β] m.B j :=
    k.weight.2.trans ((s.bay r).2.2.1.trans e.2)
  have l : Ev (m.deck.weight (m.back x) ≤ m.D) := by ugrow [t,s.small j,s.split_cost]
  have c : Ev (m.Y j (m.back x) = m.Y j (tx 0 (sp (m.back x)))) :=
    s.sound.calm (s.high r.left.left) t
  filter_upwards [k.angle,k.phase,(s.cone r (s.edge_bright e) k.lane).1,
    s.weather,s.own k.lane,r,l,c] with _ a b f w p r l c
  have g : sp (m.back x) 0 = Focus.cone (m.sign x) y :=
    b.eq_of_nhds.trans ((congrArg m.Φ r.2.symm).trans f.eq_of_nhds)
  rw [c,← tx_sp (sp (m.back x)),a l,w.angle p r,g]
  rfl

lemma outer_match (b : Ev (m.Box y)) (e : m.Edge j y) (l : m.RateHere j (m.χ y) M) :
    ‖m.wav (m.outer j) y - m.beacon j y‖ ≲[m.β] M * m.fee j := by
  have r := b.mono Box.put
  by_cases p : Ev (m.Busy (m.χ y))
  · have d := s.dynamic b p
    obtain ⟨q,o⟩ := s.passage (s.edge_safe r e) d l
    let err := fun [UIdx] =>
      wavJet m.k (m.speed (m.χ y)) (field (m.outer j)) (m.χ y) -
      m.speed (m.χ y) • m.Y j (m.back (m.χ y)) • icon m.k m.Φ m.A (m.χ y)
    have g : ‖err‖ ≲[m.β] M * m.fee j := o.approx
    have eq : Ev (m.wav (m.outer j) y - m.beacon j y =
        (m.rr y / m.speed (m.χ y)) • err) := by
      filter_upwards [o.water.size.1,p,s.read_signal r e d] with _ a p h
      rw [beacon,ite_eq_left p,h,wav]
      unfold err
      rw [smul_sub]
      apply congrArg₂ (· - ·)
      · rw [wavJet,wavJet,smul_smul,← mul_div_assoc,div_mul_cancel₀ _ a.ne']
      · symm; rw [smul_smul,div_mul_cancel₀ _ a.ne']
    exact viaNorm eq (smulNorm (by ugrow [q,s.bay r,g,m.size (m.χ y)]))
  · have g : Ev (m.wav (m.outer j) y - m.beacon j y = 0) := by
      filter_upwards [(s.idle (fun h => p h.left) j).1,ev_not.mpr p] with _ k n
      have d : field (m.outer j) =ᶠ[𝓝 (m.χ y)] 0 := k.mono fun _ a => congrArg Prod.fst a
      rw [beacon,ite_eq_right n,wav,wavJet,j2_congr d,j2_zero,scaleJ_zero,smul_zero,sub_zero]
    exact viaNorm g (by simp; ugrow [])

end Kit

/-! ### Coarse regularity after demodulation -/

lemma turn_twice (v : Bundle) (a b : ℝ) : turn (turn v a) b = turn v (a+b) := by
  simp [turn,add_assoc,← wavelet_shift]

lemma turn_add (u v : Bundle) (a) : turn (u+v) a = turn u a + turn v a :=
  Prod.ext (wavelet_add ..) (wavelet_add ..)

lemma turn_smul (v : Bundle) (a c : ℝ) : turn (c • v) a = c • turn v a :=
  Prod.ext (wavelet_smul ..) (wavelet_smul ..)

lemma turn_of_zero (a) : turn 0 a = 0 :=
  Prod.ext (wavelet_zero ..) (wavelet_zero ..)

lemma turn_zero (v : Bundle) : turn v 0 = v := by simp [turn,wavelet]

/-- Crude regularity of a field v after shifting out an oscillation. -/
def Tone (b : Budget) (t r : Hy ℝ) (θ : Hy (X → ℝ)) (v : Hy (X → Bundle))
    (y : Hy X) (A : Hy ℝ) :=
  Magnify b t r y A (fun z => turn (v z) (-θ z))

namespace Tone

variable {b : Budget} {t r A B : Hy ℝ} {θ : Hy (X → ℝ)}
    {u v : Hy (X → Bundle)} {y : Hy X}

lemma mono (h : Tone b t r θ u y A) (l : A ≲[b] B) : Tone b t r θ u y B :=
  JAt.mono h l

lemma congr (h : Tone b t r θ u y A) (e : Ev (v =ᶠ[𝓝 y] u)) : Tone b t r θ v y A :=
  by
    unfold Tone at *
    exact h.local_eq (e.mono fun a => a.mono fun _ b => congrArg (turn · _) b)

lemma add (h : Tone b t r θ u y A) (g : Tone b t r θ v y A) :
    Tone b t r θ (fun z => u z + v z) y A :=
  (JAt.add h g).congr (.of_forall (.of_forall fun _ => turn_add ..))

lemma smul (h : Tone b t r θ u y A) {f : Hy (X → ℝ)} (g : Magnify b t r y B f) :
    Tone b t r θ (fun z => f z • u z) y (B*A) :=
  (g.smul h).congr (.of_forall (.of_forall fun _ => turn_smul ..))

lemma zero (e : Ev (u =ᶠ[𝓝 y] 0)) : Tone b t r θ u y A :=
  congr (JAt.zero.congr (.of_forall (.of_forall fun _ => turn_of_zero ..))) e

lemma modulated (h : Magnify b t r y A u) {ψ : Hy (X → ℝ)}
    (p : Magnify b t r y 1 (fun z => ψ z - θ z - (ψ y - θ y))) :
    Tone b t r θ (fun z => turn (u z) (ψ z)) y A := by
  simp only [Tone,Magnify,turn_twice,← sub_eq_add_neg]
  unfold turn
  apply JAt.prodMk
  · exact sj_wavelet h (by simpa only [zoom_zero])
  · exact sj_wavelet h (by simpa only [zoom_zero,add_sub_add_right_eq_sub])

end Tone

/-- Compose a slow profile on a smaller viewing scale. -/
private lemma slow_mag {b : Budget} {t r d A : Hy ℝ} {y : Hy X}
    {g : Hy (X → X)} {f : Hy (X → ℝ)}
    (h : Damp.Slow b t A f) (u : Magnify b 1 d y 1 g)
    (n : Ev (d ≠ 0)) (p : Ev (t ≠ 0)) (a : t ≲[b] 1) (k : r ≲[b] t*d) :
    Magnify b t r y A (f ∘ g) := by
  let l : Hy (X → X) := fun z => tx (t*z 0) ((r/d) • sp z)
  have e : Step b t 0 0 l := by
    constructor
    · exact .of_forall (by simp [l])
    · simp only [l,sub_zero]; fjgrow [sj_id_zero X,k]
  refine ((e.comp a u).via_slow p h).congr ?_
  filter_upwards [n] with _ s
  refine .of_forall fun z => congrArg (f ∘ g) ?_
  simp [l,zoom,smul_smul,mul_div_cancel₀ _ s]

abbrev depth : Hy ℝ := (m.k.K^2)⁻¹

/-- Microscope scale used to see demodulated waves in radar coordinates. -/
abbrev UltraMag {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  Magnify (E := E) m.β (h m.k) m.depth

abbrev SeaTone (v : Hy (X → Bundle)) :=
  Tone m.β (h m.k) (h m.k) (fun z => m.k.K*m.Φ z) v

abbrev BayTone (v : Hy (X → Bundle)) :=
  Tone m.β (h m.k) m.depth (fun z => m.k.K*z 0) (v ∘ m.χ)

structure Sighting (C : Hy ℝ) : Prop where
  poly : C ≲[m.k.poly] 1
  sea (x : Hy X) : Ev (m.OpenWater x) → m.SeaTone (m.outer j) x C
  bay (y : Hy X) : Ev (m.Box y) → m.Safe j (m.χ y) → m.BayTone (m.outer j) y C

namespace Kit
variable {m} (s : m.Kit) {x y : Hy X} {C : Hy ℝ}
include s

lemma hcost : Ev (h m.k ≠ 0) ∧ h m.k ≲[m.β] 1 := by ugrow [s.price.info]

lemma depth (y : Hy X) : m.depth ≲[m.β] h m.k * m.rr y := by
  unfold Mission.depth; ugrow [m.sizes y,s.price.info]

lemma shrink {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (X → E)} (u : m.Mag y C f) :
    m.UltraMag y C f :=
  Magnify.shrink u (.of_forall one_ne_zero) (rr_ne m.k y) s.hcost.2
    (by ugrow [s.depth y,s.hcost])

lemma bay_congr {u v : Hy (X → Bundle)} (b : Ev (m.Box y)) (h : m.BayTone u y C)
    (e : Ev (v =ᶠ[𝓝 (m.χ y)] u)) : m.BayTone v y C :=
  Tone.congr h (filter_all _ => (¡e).comp_tendsto ((¡s.weather).χ_cd ¡b).continuousAt)

lemma sea_safe (p : Ev (m.OpenWater x)) : m.Safe j x := by
  intro _
  ugrow [s.small j,s.split_cost,s.sea_weight p]

private lemma sea_tone (l : Damp.Slow m.β (h m.k) C (m.Y j)) (p : Ev (m.OpenWater x)) :
    m.SeaTone (m.outer j) x (C*m.k.K) := by
  by_cases b : Ev (m.Dynamic x)
  swap; · exact Tone.zero (s.idle b j).1
  have k := s.track (s.capture_safe b (s.sea_safe j p)).2
  have u : m.Seat x (m.deckScope x) := .inl ⟨p,rfl⟩
  have a := (s.toCharts.surface k.afloat k.deep u).carrier
  have g : Magnify m.β 1 1 x 1 m.back :=
    Magnify.of_sj (k.grid u).back (by ugrow []) (by ugrow [])
  refine Tone.congr ?_ (s.sailing (s.sea_safe j p) b)
  unfold sail
  refine Tone.mono (Tone.smul (Tone.smul
    (Tone.modulated (Magnify.of_sj a s.hcost.2 s.hcost.2) ?_)
    (slow_mag l g (.of_forall one_ne_zero) s.hcost.1 s.hcost.2 (by ugrow [])))
    (JAt.const' _)) ?_
  · simp only [add_sub_cancel_left, sub_self]
    exact JAt.zero
  · ugrow [m.size x,s.price.info]

private lemma corner (b : Ev (m.Box y)) (p : Ev (m.Lane (m.χ y)))
    (l : Ev (m.Bright y)) :
    m.UltraMag y 1 (fun z => m.k.K*m.Φ (m.χ z) + Real.pi/2 - m.k.K*z 0 -
      (m.k.K*m.Φ (m.χ y) + Real.pi/2 - m.k.K*y 0)) := by
  have e := (s.cone (b.mono Box.put) l p).1
  unfold Bright at l
  have d : m.UltraMag y m.depth (fun z => radius z - radius y) :=
    Drum.mag_radius_var _ (by ugrow [l,m.k.log_pos,m.k.K_pos])
      (by unfold Mission.depth; ugrow [l,m.log_big,m.k.K_sub,m.k.K_pos])
  have a : Ev (|Focus.sign (m.sign (m.χ y))| = 1) :=
    .of_forall (by intro; unfold Focus.sign; split <;> norm_num)
  have j : m.UltraMag y 1 (fun z => (m.k.K * Focus.sign (m.sign (m.χ y))) *
        (radius z - radius y)) :=
    ((JAt.const' _).mul d).mono (by unfold Mission.depth; ugrow [a,m.k.K_sub])
  apply Magnify.local_eq j
  filter_upwards [e] with _ g
  have q := g.eq_of_nhds
  filter_upwards [g] with z r
  simp only [Function.comp_apply,Focus.cone] at q r
  rw [r,q]; ring

lemma sighting : ∃ C : Hy ℝ, m.Sighting j C := by
  obtain ⟨A,p,l⟩ := s.sound.crudeY j
  refine ⟨_,?_,fun _ => s.sea_tone j l, ?_⟩
  · ugrow [p,m.k.K_poly]
  intro y b h
  by_cases t : Ev (m.Dynamic (m.χ y))
  swap
  · exact Tone.zero (filter_all _ => (¡(s.idle t j).1).comp_tendsto
      ((¡s.weather).χ_cd ¡b).continuousAt)
  have k := s.track (s.capture_safe t h).2
  have r := b.mono Box.put
  have u : m.Seat (m.χ y) (m.boxScope (m.χ y)) := .inr ⟨_,r,rfl⟩
  have a := (s.radar_iff r).mp (s.toCharts.surface k.afloat k.deep u).carrier
  have g := (s.radar_iff r).mp (k.grid u).back
  refine s.bay_congr b ?_ (s.sailing h t)
  unfold BayTone sail
  exact Tone.mono (Tone.smul (Tone.smul
    (Tone.modulated (ψ := fun z => m.k.K * m.Φ (m.χ z) + Real.pi/2)
      (s.shrink a) (s.corner b k.lane (s.bright r k.deep).1.left))
    (slow_mag l g (rr_ne m.k y) s.hcost.1 s.hcost.2 (s.depth y))) (JAt.const' _))
    (by ugrow [m.size (m.χ y),s.price.info])

end Kit
end Mission
end

/-!
# Stitching the diffraction core to the profile

Interface for the inner solution of each leg
and procedure assembling it with the outer solution to give all
through-packet estimates.
-/

namespace Mission

open WJ Ultra Stab.Laser Stab.Laser.Focus
open Filter Gauge MeasureTheory
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open Stab.Port Stab.Laser.Ray

variable (m : Mission) (j : Leg) (v : Hy (X → Bundle)) (d : Hy Flux)

/-- Side of the seam where inner field may be used. -/
def Inside [UIdx] (y : X) := radius y ≤ 2*m.B j

/-- Side of the seam where outer field may be used. -/
def Outside [UIdx] (y : X) := m.B j ≤ radius y

def Test [UIdx] (y : X) := radius y ≤ m.seam / 2

def FluxCD : Prop :=
  ∀ i k : Fin 3, ∀ y : Hy X,
    Ev (m.Box y ∧ m.Test y) → Ev (ContDiffAt ℝ 1 (d i k) y)

structure InnerCosts (y : Hy X) (M : Hy ℝ) : Prop where
  gain : Gain m.k m.s (m.rr y) m.Q 0 (field v) (m.χ y) M
  matched : Ev (m.Outside j y) → ‖m.wav v y - m.beacon j y‖ ≲[m.β] M * m.fee j
  outer : Ev (m.seam / 4 ≤ radius y) →
    ‖interaction m.k (m.rr y) m.H (field v) (m.χ y)‖ ≲[m.β] M * m.fee j
  torque : Ev (m.Test y) → m.Torque v d y M

def InnerHere (x : Hy X) (M : Hy ℝ) :=
  ∀ y : Hy X, Ev (m.Put x y) → Ev (m.Inside j y) → m.InnerCosts j v d y M

/-- Specification of the solution near the diffraction core. -/
structure Inner : Prop where
  smooth {y : Hy X} : Ev (m.Box y) → Ev (m.Inside j y) → Ev (ContDiffAt ℝ ∞ v (m.χ y))
  support {y : Hy X} : Ev (m.Box y) → Ev (m.Inside j y) → Ev (m.χ y ∈ tsupport v) →
    Ev (‖y‖ ≤ Way.L/500 ∧ m.t0 - 0.1 ≤ m.χ y 0)
  tone : ∃ A : Hy ℝ, A ≲[m.k.poly] 1 ∧
    ∀ y : Hy X, Ev (m.Box y) → Ev (m.Inside j y) → m.BayTone v y A
  quiet : j = .near → Ev (d = 0)
  cd : m.FluxCD d
  costs : m.Ring (m.InnerHere j v d)

section
variable [UIdx]

def dye (x : X) := shade 1 2 (radius (m.κ x) / m.B j)

open scoped Classical in
def blend (v : X → Bundle) (x : X) :=
  if m.Moored x then m.outer j x + m.dye j x • (v x - m.outer j x) else m.outer j x

private lemma dye_cont {x y : X} (w : m.Weather) (r : m.Put x y) :
    Tendsto (radius ∘ m.κ) (𝓝 x) (𝓝 (radius y)) := by
  rw [← w.κ r]
  exact (continuous_radius.tendsto _).comp (w.κ_cd r).continuousAt

lemma Weather.blend_high {x y : X} (w : m.Weather) (r : m.Put x y) (h : ¬m.Inside j y)
    (p : 0 < m.B j) (v : X → Bundle) :
    m.blend j v =ᶠ[𝓝 x] m.outer j := by
  have l : 2*m.B j < radius y := lt_of_not_ge h
  filter_upwards [(dye_cont m w r).eventually (lt_mem_nhds l)] with x e
  have k : m.dye j x = 0 := shade.zero (by norm_num) ((le_div_iff₀ p).mpr e.le)
  simp [blend,k]

lemma Weather.blend_off {x : X} (w : m.Weather) (h : ¬m.Moored x) (v : X → Bundle) :
    m.blend j v =ᶠ[𝓝 x] m.outer j := by
  filter_upwards [w.moored_compact.isClosed.isOpen_compl.mem_nhds h] with _ e
  exact ite_eq_right e

/-- A packet reaching the focal core is also away from the edge of the focal box. -/
lemma Weather.tight {x y : X} (w : m.Weather) (r : m.Put x y) (p : m.Lane x)
    (l : radius y ≤ Way.L / 500) : ‖y‖ < Way.L / 12 := by
  have a := w.phase (w.lane_on p)
  have b := w.phase_loc (w.lane_on p) r
  rw [w.loc r] at b
  have k := (w.radar r.1.1).back
  have t : |m.radar.back y 0 - y 0| ≤ _ :=
    (time_le (m.radar.back y - y)).trans (k.near y)
  refine lt_of_le_of_lt (box_le (a := Way.L/50) ?_ (l.trans (by norm_num [Way.L]))) (by norm_num [Way.L])
  unfold Way.tw at a
  rw [abs_le]; constructor <;>
    linarith only [abs_lt.mp a,abs_le.mp b,abs_le.mp t,(k.ratio y).2,l, Way.L_pos]

end

namespace Kit
variable {m j v d} (s : m.Kit) {x y : Hy X}
include s

lemma off_safe (g : Ev (¬m.Moored x)) : m.Safe j x := by
  intro b
  rcases s.split (b.left.mono busy_lane) with p | ⟨z,r⟩
  · exact s.sea_safe j p b
  · exact False.elim ((ev_not.mp g) (r.mono fun e => ⟨_,e⟩))

lemma high_safe (r : Ev (m.Put x y)) (h : Ev (m.Outside j y)) : m.Safe j x := by
  intro _
  unfold Outside at h
  ugrow [h,s.small j,s.bay r,m.sizes y,m.k.K_pos]

lemma outside (h : ¬Ev (m.Inside j y)) : Ev (m.Outside j y) := by
  unfold Inside at h
  filter_upwards [ev_not.mpr h,(s.small j).1] with _ a b
  unfold Outside; linarith

lemma low (r : Ev (m.Inside j y)) : m.rr y ≲[m.β] m.B j := by
  unfold Inside at r
  ugrow [m.sizes y,s.small j,r]

lemma edge (r : Ev (m.Inside j y)) (h : Ev (m.Outside j y)) : m.Edge j y := by
  unfold Outside at h; unfold Edge
  ugrow [m.sizes y,s.low r,s.small j,m.k.K_pos,h]

lemma dye_cost (b : Ev (m.Box y)) (e : m.Edge j y) :
    Ev (ContDiffAt ℝ ∞ (m.dye j) (m.χ y)) ∧ m.UltraMag y 1 (m.dye j ∘ m.χ) ∧
    Latch m.k (m.rr y) (m.dye j) (m.χ y) := by
  have r := b.mono Box.put
  have c := (s.tile r (s.bay r).2.2).center
  unfold Edge at e
  have p : m.Mag y (m.B j) radius := by
    have a : Ev (0 < radius y) ∧ m.rr y ≲[m.β] radius y ∧ radius y ≲[m.β] m.B j := by
      ugrow [m.sizes y,s.small j,e,m.k.K_pos]
    exact (mag_radius 1 a.1 a.2.1).mono a.2.2
  have h : (m.boxScope (m.χ y)).SJ 1 (m.dye j) := s.view r
    (f := fun z => shade 1 2 (radius z / m.B j))
    (shade.sj_unit (by norm_num)
      (by unfold Mag Magnify at p; jgrow [p]))
  refine ⟨c.sm h,s.shrink ((s.radar_iff r).mp h),
    (c.sm h).mono (fun g => g.of_le (by decide)),by ugrow [c.val h],
    c.val (c.grad h), ?_⟩
  apply piNorm (I := Fin 4)
  intro i
  apply piNorm (I := Fin 4)
  intro k
  exact (c.val (c.der (c.der h k) i)).trans (by ugrow [])

lemma off_germ (v : Hy (X → Bundle)) (h : Ev (¬m.Moored x)) (j) :
    Ev (m.blend j v =ᶠ[𝓝 x] m.outer j) :=
  filter_all _ => (¡s.weather).blend_off m j ¡h v

lemma high_germ (v : Hy (X → Bundle)) (r : Ev (m.Put x y)) (h : ¬Ev (m.Inside j y)) :
    Ev (m.blend j v =ᶠ[𝓝 x] m.outer j) :=
  filter_all _ => (¡s.weather).blend_high m j ¡r ¡(ev_not.mpr h) ¡(s.small j).1 v

lemma sea_germ (v : Hy (X → Bundle)) (p : Ev (m.OpenWater x)) (j) :
    Ev (m.blend j v =ᶠ[𝓝 x] m.outer j) := by
  by_cases b : Ev (m.Moored x)
  · obtain ⟨y,r⟩ := ev_exists.mp b
    change Ev (m.Put x y) at r
    have d : m.B j ≺[m.β] m.rr y := by
      ugrow [s.sea_weight p,s.bay r,s.small j,s.split_cost]
    exact s.high_germ v r (fun h => d (s.low h))
  exact s.off_germ v (ev_not.mpr b) j

variable (i : m.Inner j v d)
include i

lemma inside_germ (b : Ev (m.Box y)) (h : Ev (m.Inside j y)) :
    Ev (m.blend j v =ᶠ[𝓝 (m.χ y)] m.outer j + m.dye j • (v - m.outer j)) := by
  by_cases g : Ev (‖y‖ < Way.L/12)
  · exact filter_all _ => ((¡s.weather).moored_nhds (¡b).put ¡g).mono
      fun _ a => ite_eq_left a
  have n : Ev (m.χ y ∉ tsupport v) :=
    ev_not.mpr fun t => g ((i.support b h t).left.mono fun a => a.trans_lt (by norm_num [Way.L]))
  have p : ¬Ev (m.Dynamic (m.χ y)) := by
    intro d
    have l : Ev (radius y ≤ Way.L /500) := by
      ugrow [s.low h,m.sizes y,s.small j,s.split_cost,Way.L_pos,m.k.K_pos]
    exact g (filter_all _ => (¡s.weather).tight m (¡b).put (busy_lane (¡d).1) ¡l)
  filter_upwards [n,(s.idle p j).1] with _ n a
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp n,a] with x n a
  simp [blend,n,a]

lemma low_germ (b : Ev (m.Box y)) (h : Ev (m.Inside j y)) (n : ¬Ev (m.Outside j y)) :
    Ev (m.blend j v =ᶠ[𝓝 (m.χ y)] v) := by
  filter_upwards [s.inside_germ i b h,b,ev_not.mpr n,s.weather,(s.small j).1]
    with _ e b n w p
  have l : radius y < m.B j := lt_of_not_ge n
  filter_upwards [e,(dye_cont m w b.put).eventually (gt_mem_nhds l)] with x e l
  have a : m.dye j x = 1 := shade.one (by norm_num) ((div_le_one p).mpr l.le)
  simp [e,a]

lemma smooth_blend : Ev (ContDiff ℝ ∞ (m.blend j v)) := by
  have h : Ev (∀ x, ContDiffAt ℝ ∞ (m.blend j v) x) := by
    rw [ev_forall]; intro x
    by_cases t : Ev (m.Moored x)
    swap
    · exact filter_all _ => (¡(s.outer_cd (s.off_safe (ev_not.mpr t)))).congr_of_eventuallyEq
        ¡(s.off_germ v (ev_not.mpr t) j)
    obtain ⟨y,r⟩ := ev_exists.mp t
    change Ev (m.Put x y) at r
    by_cases h : Ev (m.Inside j y)
    swap
    · exact filter_all _ => (¡(s.outer_cd (s.high_safe r (s.outside h)))).congr_of_eventuallyEq
        ¡(s.high_germ v r h)
    by_cases g : Ev (m.Outside j y)
    · filter_upwards [r.right,s.outer_cd (s.high_safe r g),i.smooth r.left h,
        (s.dye_cost r.left (s.edge h g)).1,s.inside_germ i r.left h] with _ e a b c q
      rw [← e] at a
      rw [← e]
      exact (a.add (c.smul (b.sub a))).congr_of_eventuallyEq q
    · filter_upwards [r.right,i.smooth r.left h,s.low_germ i r.left h g] with _ e a q
      rw [← e]; exact a.congr_of_eventuallyEq q
  exact h.mono contDiff_iff_contDiffAt.mpr

omit i in
lemma compact_blend (v : Hy (X → Bundle)) (j) : Ev (HasCompactSupport (m.blend j v)) := by
  filter_upwards [s.outer_compact j,s.weather] with _ k w
  apply (k.union w.moored_compact).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ (k.union w.moored_compact).isClosed
  intro x h
  by_cases b : m.Moored x
  · exact Or.inr b
  · exact Or.inl (subset_tsupport _ (fun n => h ((ite_eq_right b).trans n)))

lemma supp_blend : Ev (∀ x ∈ tsupport (m.blend j v), m.Nook x) := by
  rw [ev_forall]; intro x; rw [ev_imp]; intro p
  by_cases n : Ev (x ∈ tsupport (m.outer j))
  · exact s.nook n
  have impossible (e : Ev (m.blend j v =ᶠ[𝓝 x] m.outer j)) : False :=
    n (filter_all _ => by_contra fun h => (notMem_tsupport_iff_eventuallyEq.mpr
      ((¡e).trans (notMem_tsupport_iff_eventuallyEq.mp h))) ¡p)
  obtain ⟨y,r⟩ := ev_exists.mp (show Ev (m.Moored x) from
    by_contra fun t => impossible (s.off_germ v (ev_not.mpr t) j))
  change Ev (m.Put x y) at r
  have h := by_contra fun t => impossible (s.high_germ v r t)
  have t : Ev (m.χ y ∈ tsupport v) := by
    by_contra l; apply impossible
    filter_upwards [s.inside_germ i r.left h,r.right,ev_not.mpr l,ev_not.mpr n]
      with _ e q f g
    rw [q] at e f
    filter_upwards [e,notMem_tsupport_iff_eventuallyEq.mp f,notMem_tsupport_iff_eventuallyEq.mp g]
      with _ a b c
    simp [a,b,c]
  filter_upwards [i.support r.left h t,r,s.weather] with _ c r w
  exact ⟨w.box_rim r,by rw [← r.2]; exact c.2, .inr ⟨_,r.1,c.1,r.2.symm⟩⟩

end Kit

lemma Tone.sub {b : Budget} {t r A : Hy ℝ} {θ : Hy (X → ℝ)}
    {u v : Hy (X → Bundle)} {y : Hy X}
    (h : Tone b t r θ u y A) (g : Tone b t r θ v y A) :
    Tone b t r θ (fun z => u z - v z) y A :=
  (JAt.sub h g).congr (.of_forall (.of_forall fun _ =>
    eq_sub_iff_add_eq.mpr (by rw [← turn_add,sub_add_cancel])))

namespace Kit
variable {m j v d} (s : m.Kit) (i : m.Inner j v d) {x y : Hy X} {M : Hy ℝ}
include s i

lemma lift_blend : ∃ A : Hy ℝ, m.Lift (m.blend j v) A := by
  obtain ⟨A,a⟩ := s.sighting j
  obtain ⟨B,p,t⟩ := i.tone
  refine ⟨|A| + |B|, by ugrow [a.poly,p], ?_, ?_⟩
  · intro x k
    change m.SeaTone (m.blend j v) x (|A| + |B|)
    exact Tone.mono (Tone.congr (a.sea x k) (s.sea_germ v k j)) (by ugrow [])
  intro y b
  change m.BayTone (m.blend j v) y (|A| + |B|)
  have r := b.mono Box.put
  by_cases h : Ev (m.Inside j y)
  swap
  · exact Tone.mono (s.bay_congr b (a.bay _ b (s.high_safe r (s.outside h)))
      (s.high_germ v r h)) (by ugrow [])
  by_cases g : Ev (m.Outside j y)
  · refine s.bay_congr b ?_ (s.inside_germ i b h)
    have u : m.BayTone (m.outer j) y (|A| + |B|) := Tone.mono
      (a.bay _ b (s.high_safe r g)) (by ugrow [])
    exact Tone.add u (Tone.mono (Tone.smul
      (Tone.sub (Tone.mono (t y b h) (by ugrow [])) u) (s.dye_cost b (s.edge h g)).2.1)
      (by ugrow []))
  · exact s.bay_congr b (Tone.mono (t y b h) (by ugrow [])) (s.low_germ i b h g)

end Kit

private lemma part {f g : Hy (X → Bundle)} {x : Hy X} (e : Ev (f =ᶠ[𝓝 x] g)) :
    Ev (field f =ᶠ[𝓝 x] field g) :=
  e.mono fun a => a.mono fun _ h => congrArg Prod.fst h

lemma Torque.local_eq {m : Mission} {v w : Hy (X → Bundle)} {d : Hy Flux}
    {y : Hy X} {M : Hy ℝ} (h : m.Torque v d y M)
    (e : Ev (w =ᶠ[𝓝 (m.χ y)] v)) :
    m.Torque w d y M := by
  refine ⟨h.flux,viaNorm ?_ h.spin⟩
  simp only [interaction_flat]
  filter_upwards [part e] with _ a; rw [j2_congr a]

/-- At radar points. -/
structure Dock (y : Hy X) (M : Hy ℝ) : Prop where
  gain : Gain m.k m.s (m.rr y) m.Q (m.F j (m.χ y)) (field v) (m.χ y) M
  course : Ev (m.seam / 4 ≤ radius y) → m.Course j v (m.χ y) (m.rr y) M
  torque : Ev (m.Test y) → m.Torque v d y M

namespace Kit
variable {m j v d} (s : m.Kit) (i : m.Inner j v d) {x y : Hy X} {M : Hy ℝ}
include s i

private lemma dock_course (g : Ev (m.Outside j y))
    (c : m.Course j (m.blend j v) (m.χ y) (m.rr y) M) :
    m.Dock j (m.blend j v) d y M := by
  refine ⟨c.toGain,fun _ => c,fun l => ?_⟩
  unfold Test seam at l
  have e : j = .near := by
    cases j
    · rfl
    · obtain ⟨_,u⟩ := (show Ev False from filter_all _ => by
        have a : m.B .far ≤ m.B .far/2 := (¡g).trans ¡l
        linarith only [a,¡(s.small .far).1]).exists
      exact u.elim
  have t : m.k.K*m.rr y*m.fee j ≲[m.β] m.s := by
    rw [e]; simp only [fee,Leg.fee]; ugrow [s.price.info,m.sizes y,l]
  constructor
  · intro k j
    apply viaNorm (show Ev (d k j y = 0) from filter_all _ => by rw [¡(i.quiet e)]; rfl)
    simp; ugrow []
  · have z : Ev (spin d y = 0) := by
      filter_upwards [i.quiet e] with _ h
      rw [h]; simp [spin,rot,pd]
    apply viaNorm (filter_all _ => by rw [¡z,sub_zero])
    exact smulNorm (by ugrow [c.inter,t])

lemma dock_blend (r : Ev (m.Put x y)) (l : m.RateHere j x M) (t : m.InnerHere j v d x M) :
    m.Dock j (m.blend j v) d y M := by
  have a := r.left.mono Box.put
  have b := l.at_point r.right
  have c (g : Ev (m.Outside j y)) : m.Course j (m.outer j) (m.χ y) (m.rr y) M :=
    (s.outer_course (s.high_safe a g) b).reset (s.bay a).2.2.2 (by ugrow [])
  by_cases h : Ev (m.Inside j y)
  swap
  · exact s.dock_course i (s.outside h) ((c (s.outside h)).congr (part (s.high_germ v a h))
      (.of_forall rfl))
  have q := t y r h
  have force : Ev (m.F j (m.χ y) = 0) :=
    s.force_rest ((s.bay a).2.2.1.trans (s.low h))
  by_cases g : Ev (m.Outside j y)
  swap
  · have e := s.low_germ i r.left h g
    refine ⟨q.gain.congr (part e) force, fun n => ?_,fun k => (q.torque k).local_eq e⟩
    exact (OnCourse.mk q.gain (q.outer n)).congr (part e) force
  have f := s.edge h g
  have delta : ‖m.wav v y - m.wav (m.outer j) y‖ ≲[m.β] M*m.fee j :=
    viaNorm (.of_forall (sub_sub_sub_cancel_right ..).symm)
      (subNorm (q.matched g) (s.outer_match r.left f b))
  have cd : Ev (ContDiffAt ℝ 2 (field (m.outer j)) (m.χ y)) :=
    (s.outer_cd (s.high_safe a g)).mono fun h => h.fst.of_le (by decide)
  have cd' : Ev (ContDiffAt ℝ 2 (field v) (m.χ y)) :=
    (i.smooth r.left h).mono fun h => h.fst.of_le (by decide)
  exact s.dock_course i g (((c g).splice
    (q.gain.congr (.of_forall EventuallyEq.rfl) force)
    (s.bay_water r.left) s.price (s.price.fee _).2.1 (s.dye_cost r.left f).2.2
    cd cd' delta).congr (part (s.inside_germ i r.left h)) (.of_forall rfl))

lemma targets_blend (l : m.RateHere j x M) (t : m.InnerHere j v d x M) :
    m.Targets (m.blend j v) (m.F j) d x M := by
  have a : Gain m.k m.s (m.R x) m.Q (m.F j x) (field (m.blend j v)) x M ∧
      (Ev (¬m.Sheltered x) → m.Course j (m.blend j v) x (m.R x) M) := by
    by_cases h : Ev (m.Moored x)
    swap
    · have k := ev_not.mpr h
      have c := (s.outer_course (s.off_safe k) l).congr (part (s.off_germ v k j)) (.of_forall rfl)
      exact ⟨c.toGain,fun _ => c⟩
    obtain ⟨y,r⟩ := ev_exists.mp h
    change Ev (m.Put x y) at r
    have dock := s.dock_blend i r l t
    have g := dock.gain.reset (s.bay r).2.2.1 (N := M) (by ugrow [])
    have g' : Gain m.k m.s (m.R x) m.Q (m.F j x) (field (m.blend j v)) x M :=
      ⟨via (filter_all _ => by simp only [¡r.right]) g.wave,
        viaNorm (filter_all _ => by simp only [¡r.right]) g.jet⟩
    refine ⟨g',fun n => ⟨g',?_⟩⟩
    have c : Ev (m.seam / 4 ≤ radius y) :=
      filter_all _ => le_of_not_gt fun b => (¡n) ⟨_,(¡r).1,b,(¡r).2.symm⟩
    have q := (dock.course c).reset (s.bay r).2.2.1 (N := M) (by ugrow [])
    exact viaNorm (filter_all _ => by simp only [¡r.right]) q.inter
  refine ⟨a.1, ?_, fun y r =>
    (s.dock_blend i (r.mono fun h => ⟨h.1,h.2.2.symm⟩) l t).torque r.right.left⟩
  intro h
  exact (a.2 h).inter.trans (by unfold fee; ugrow [s.price.fee j])

theorem result : m.Result (m.blend j v) (m.F j) where
  smooth := s.smooth_blend i
  compact := s.compact_blend v j
  supp := s.supp_blend i
  lift := s.lift_blend i
  targets := by
    refine ⟨d,i.cd,?_⟩
    majorize [s.rateHere j,i.costs] with x M l t
    exact s.targets_blend i l t

end Kit

/-! ### Combining the legs -/

lemma spin_add {d e : Flux} {y : X}
    (h : ∀ i j, ContDiffAt ℝ 1 (d i j) y) (k : ∀ i j, ContDiffAt ℝ 1 (e i j) y) :
    spin (d+e) y = spin d y + spin e y := by
  unfold spin
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have a n := pd_add (i := n) ((h i j).differentiableAt (by decide)) ((k i j).differentiableAt (by decide))
  simp only [Pi.add_apply,rot,a,smul_add]; abel

variable {m j v d} {w : Hy (X → Bundle)} {e : Hy Flux} {x y : Hy X} {M : Hy ℝ}

lemma FluxCD.at_y (h : m.FluxCD d) (l : Ev (m.Box y ∧ m.Test y)) :
    Ev (∀ i j, ContDiffAt ℝ 1 (d i j) y) := by
  exact eventually_all.mpr fun i => eventually_all.mpr fun j => h i j y l

variable {F G : Hy (X → EAlg.Ten ℝ)}

lemma Targets.add (h : m.Targets v F d x M) (k : m.Targets w G e x M)
    (c : Ev (ContDiffAt ℝ 2 (field v) x)) (g : Ev (ContDiffAt ℝ 2 (field w) x))
    (a : m.FluxCD d) (b : m.FluxCD e) :
    m.Targets (v+w) (F+G) (d+e) x M := by
  refine ⟨h.gain.add k.gain c g, fun n =>
    viaNorm (filter_all _ => interaction_add _ ¡c ¡g) (addNorm (h.outer n) (k.outer n)),
    fun y t => ?_⟩
  have p := h.torque y t
  have q := k.torque y t
  refine ⟨fun i j => addNorm (p.flux i j) (q.flux i j),
    viaNorm ?_ (addNorm p.spin q.spin)⟩
  have l := t.left.and t.right.left
  filter_upwards [a.at_y l,b.at_y l,c,g,t.right.right] with _ cd ce h k E
  rw [E] at h k
  rw [spin_add cd ce,show field (v+w) = field v + field w from rfl,
    interaction_add _ h k,smul_add,add_sub_add_comm]

lemma Result.reg (h : m.Result v F) (x : Hy X) : Ev (ContDiffAt ℝ 2 (field v) x) :=
  h.smooth.mono fun g => g.contDiffAt.fst.of_le (by decide)

lemma Lift.add {A B : Hy ℝ} (h : m.Lift v A) (k : m.Lift w B) :
    m.Lift (v+w) (|A|+|B|) := by
  refine ⟨by ugrow [h.poly,k.poly], fun x a => ?_, fun y b => ?_⟩
  · have p : m.SeaTone v x A := h.sea x a
    have q : m.SeaTone w x B := k.sea x a
    change m.SeaTone (v+w) x (|A|+|B|)
    exact Tone.add (Tone.mono p (by ugrow [])) (Tone.mono q (by ugrow []))
  · have p : m.BayTone v y A := h.bay y b
    have q : m.BayTone w y B := k.bay y b
    change m.BayTone (v+w) y (|A|+|B|)
    exact Tone.add (Tone.mono p (by ugrow [])) (Tone.mono q (by ugrow []))

lemma Result.add (h : m.Result v F) (k : m.Result w G) :
    m.Result (v+w) (F+G) where
  smooth := filter_all _ => (¡h.smooth).add ¡k.smooth
  compact := filter_all _ => (¡h.compact).add ¡k.compact
  supp := by
    filter_upwards [h.supp,k.supp] with _ a b x t
    exact Or.elim (tsupport_add _ _ t) (a x) (b x)
  lift :=
    let ⟨_,a⟩ := h.lift
    let ⟨_,b⟩ := k.lift
    ⟨_,a.add b⟩
  targets := by
    obtain ⟨d,c,g⟩ := h.targets
    obtain ⟨e,p,q⟩ := k.targets
    refine ⟨d+e,fun i j y l => filter_all _ => (¡(c i j y l)).add ¡(p i j y l), ?_⟩
    majorize [g,q] with x N a b
    exact a.add b (h.reg x) (k.reg x) c p

lemma Kit.solve (s : m.Kit) (plane : ∀ j, ∃ v d, m.Inner j v d) :
    ∃ v, m.Output v := by
  obtain ⟨_,_,a⟩ := plane .near
  obtain ⟨_,_,b⟩ := plane .far
  have h := (s.result a).add (s.result b)
  have e : @Eq (Hy _) (m.F .near + m.F .far) m.forcing := by
    funext u x
    rw [Pi.add_apply,Mission.F,Mission.F,← add_smul,Leg.total,one_smul]
  rw [e] at h
  exact ⟨_,h⟩

end Mission

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Travel
