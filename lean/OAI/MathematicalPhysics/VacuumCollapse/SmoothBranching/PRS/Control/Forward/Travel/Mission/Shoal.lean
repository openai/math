module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Travel.Sail

/-!
# Crossing through the focus

PRS III.G4: diffraction. We use the exact flat solution on the inner
portion of each leg, reducing to properties of this solution expressed
in radar coordinates ("Flat"). We transfer these properties across the
change of coordinates, identify the leading part for the seam jet
approximation, and exploit angular cancellation in the remainder.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Travel.Mission

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix FilterAll Ultra.Grow

open WJ Ultra Stab.Laser Stab.Laser.Focus
open Filter Gauge MeasureTheory
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

/-! ### Jet in a new chart -/

section
open scoped Ultra.JGrow

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {b : Budget} {y : Hy X} {A : Hy ℝ}

lemma sj_test {L : Hy (X → E →L[ℝ] F)}
    (h : ∀ v : E, SmoothJetAt b A (fun z => L z v) y) :
    SmoothJetAt b A L y := by
  let c := Module.finBasis ℝ E
  let r i := ContinuousLinearMap.smulRightL ℝ E F ((c.coord i).toContinuousLinearMap)
  have a : SmoothJetAt b A (fun z => ∑ i, r i (L z (c i))) y := by
    exact JAt.sum fun i _ => by jgrow [h (c i)]
  refine a.congr (.of_forall (.of_forall fun z => ?_))
  apply ContinuousLinearMap.ext; intro v
  rw [sum_apply]
  exact (congrArg (L z) (c.sum_repr v).symm).trans (by rw [map_sum]; simp [r])

/-- The chart action ignoring the Hessian of the chart. -/
def linearPart (g : Fin 4 → X) : Jet2 E →L[ℝ] Jet2 E :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => v.comp ((0,g),0)
      map_add' := fun _ _ => Jet2.add_comp ..
      map_smul' := fun _ _ => Jet2.smul_comp .. }

lemma linearPart_sj {g : Hy (X → Fin 4 → X)} (h : SmoothJetAt b 1 g y) :
    SmoothJetAt b 1 (fun z => linearPart (E := E) (g z)) y := by
  apply sj_test; intro v
  change SmoothJetAt b 1 (fun z => v.comp ((0,g z),0)) y
  simp only [Jet2.comp,Jet1.comp,Pi.zero_apply,zero_smul,Finset.sum_const_zero,add_zero]
  exact .prodMk (.prodMk (by jgrow []) (.pi fun i => .sum fun k _ => by jgrow [h]))
    (.pi fun i => .pi fun j => .sum fun k _ => .sum fun l _ => by jgrow [h])

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
lemma middleNorm {v : Hy (Jet2 E)} (h : ‖v‖ ≲[b] A) :
    ‖v.1.2‖ ≲[b] A :=
  sndNorm (fstNorm (z := v) h)

lemma linear_error {v : Hy (Jet2 E)} {c : Hy (Jet2 X)} {C : Hy ℝ}
    (h : ‖v‖ ≲[b] A) (k : ‖c.2‖ ≲[b] C) :
    ‖v.comp c - linearPart c.1.2 v‖ ≲[b] C*A := by
  have e : Ev (v.comp c - linearPart c.1.2 v =
      (0,fun i j => ∑ k, c.2 i j k • v.1.2 k)) := by
    refine .of_forall (by
      intro
      change v.comp _ - v.comp ((0,c.1.2),0) = _
      simp [Jet2.comp,Jet1.comp]; funext i j; simp)
  refine viaNorm e (pairNorm (by vgrow [])
    (piNorm fun i => piNorm fun j => sumNorm fun l => smulNorm ?_))
  ugrow [entry (middleNorm (v := v) h) l,entry (entry (entry k i) j) l]

end

open EAlg Stab.Laser.Focus.Drum

/-- Pushing the operator costs also the Hessian of the chart. -/
lemma b_push {b : Budget} {I : Type} [Fintype I] [DecidableEq I] {Q : Hy (LC I ℝ)}
    {c : Hy (Jet2 X)} {A : Hy ℝ} (h : ‖Q.a‖ ≲[b] 1) (l : ‖Q.b‖ ≲[b] A)
    (d : ‖c.1.2‖ ≲[b] 1) (k : ‖c.2‖ ≲[b] A) :
    ‖(Q.push c).b‖ ≲[b] A := by
  apply piNorm; intro i
  simp only [LC.b_push]
  refine addNorm (sumNorm fun j => smulNorm ?_) (by fvgrow [h,k])
  ugrow [entry (entry d j) i,entry l j]

/-! ### The flat solution as a chamber field -/

abbrev Sheet := Flat.Plate SymIx
abbrev Jet := Jet2 (Ten ℝ)

variable (m : Mission) (j : Leg)

section
variable [UIdx]

abbrev entry := Axis.axial (m.Y j) (m.P.trace m.i)
abbrev pair := Flat.pair m.k.K (m.entry j)
abbrev paint (p : Sheet) := Drum.paint m.k.K p.wave

def inner (p : Sheet) (x : X) :=
  let y := m.κ x
  m.k.a • turn (p.base y) (m.k.K * y 0)

abbrev printJet (p : Sheet) := m.wav (m.inner p)

/-- Principal part of the action of the coordinates on the normalized jet. -/
def plain (y : X) : Jet →L[ℝ] Jet :=
  linearPart (grad m.κ (m.χ y))

def gust (y : X) : Jet →L[ℝ] Ten ℝ :=
  m.rr y • LC.residL SymIx ℝ (m.H (m.χ y))

def push (y : X) :=
  (m.Q (m.χ y)).push (j2 m.κ (m.χ y))

abbrev G := m.radar.G m.way m.i m.P

end

abbrev Solution (p : Hy Sheet) :=
  Flat.Result m.k m.s (m.mass j) (m.entry j) p

/-- Working in the box at the diffraction radius, with a flat
solution and estimates on an L² envelope. -/
structure Shoal (p : Hy Sheet) (y : Hy X) (M : Hy ℝ) : Prop extends m.Kit where
  solution : m.Solution j p
  box : Ev (m.Box y)
  inside : Ev (m.Inside j y)
  positive : Ev (0 < radius y)
  spread : Flat.Spread m.k m.s (m.mass j) (m.entry j) p y M
  tone : Ev (m.Bright y) → ∀ c, m.signal j c y ≲[m.β] m.mass j * m.s^8 * M

lemma clmNorm {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {b : Budget} {A : Hy ℝ} {f : Hy (E →L[ℝ] F)} {x : Hy E}
    (h : ‖f‖ * ‖x‖ ≲[b] A) : ‖f x‖ ≲[b] A := by vgrow [h]

variable {m j} {p : Hy Sheet} {y : Hy X} {M : Hy ℝ}

lemma tinyBox (b : Ev (m.Box y)) : Ev (‖y‖ ≤ 0.15) :=
  b.right.mono fun d => d.trans (by norm_num [Way.L])

namespace Kit
variable (s : m.Kit)
include s

lemma optics (b : Ev (m.Box y)) : Radar.View m.l m.i m.radar y :=
  (s.clear b.left).globe.view y (tinyBox b)

lemma plainMag (b : Ev (m.Box y)) : m.Mag y 1 m.plain :=
  linearPart_sj (s.optics b).grad_κ

end Kit

namespace Shoal
variable (t : m.Shoal j p y M)
include t

lemma mass : m.mass j ≲[m.β] 1 := (t.price.budget j).2.2.1

lemma scale : m.rr y ≲[m.β] m.k.a^2/m.s :=
  (t.low t.inside).trans (t.price.join j).2.2

lemma plain : ‖m.plain y‖ ≲[m.β] 1 := (t.plainMag t.box).value

lemma optics : Radar.View m.l m.i m.radar y := t.toKit.optics t.box

lemma chain : Ev (j2 (field (m.inner p)) (m.χ y) =
    m.k.a • (j2 p.wave y).comp (j2 m.κ (m.χ y))) := by
  filter_upwards [t.solution.tone,t.solution.smooth,t.optics.cd,t.optics.left_inv]
    with _ tone cd l e
  rw [show field (m.inner p) = m.k.a • (p.wave ∘ m.κ) from
      funext fun x => by rw [Pi.smul_apply,Function.comp_apply,tone]; rfl,
    j2_const_smul,j2_comp (cd.2.contDiffAt.of_le (by decide)) (l.2.of_le (by decide)),e]

lemma bend :
    ‖m.printJet p y - m.plain y (m.paint p y)‖ ≲[m.β] M*m.k.a^2*m.s^2 := by
  have c : ‖(scaleChart m.k.K⁻¹ (j2 m.κ (m.χ y))).2‖ ≲[m.β] m.k.a^2 := by
    change ‖_ • hess m.κ (m.χ y)‖ ≲[m.β] m.k.a^2
    have h := t.optics.hess_κ.value
    simp only [Function.comp_apply] at h
    vgrow [h,t.price.info,m.sizes y]
  have e : Ev (m.printJet p y =
      (m.paint p y).comp (scaleChart m.k.K⁻¹ (j2 m.κ (m.χ y)))) := by
    filter_upwards [t.chain,m.k.a_pos] with _ q a
    unfold printJet wav wavJet paint Drum.paint
    rw [q,Jet2.smul_comp,scaleJ_smul,scaleJ_comp,smul_smul,div_mul_cancel₀ _ a.ne']
  exact viaNorm (filter_all _ => by rw [¡e]; rfl) ((linear_error t.spread.jet c).trans
    (by ugrow [t.mass,t.price.info]))

lemma jet : ‖m.printJet p y‖ ≲[m.β] M*m.s :=
  approxNorm _ (t.bend.trans (by ugrow [t.price.info]))
    (clmNorm (by unfold paint; ugrow [t.plain,t.spread.jet,t.mass,t.price.info]))

lemma principal :
    m.k.a^2 * m.rr y^2 * ‖boxJet (m.push y).a (hess p.wave y)‖ ≲[m.β] M*m.s := by
  have e : Ev (boxJet (m.G y) (hess p.wave y) =
      m.span^2 • boxJet (m.push y).a (hess p.wave y)) := by
    refine .of_forall ?_; intro
    change boxJet (m.span^2 • (m.push y).a) _ = _
    simp [boxJet,Finset.smul_sum,mul_smul]
  have c := t.clear t.box.left
  have h := t.spread.wave t.scale (m.G y) _ ((c.flat y (tinyBox t.box)).near.value) (fun j => by
    have v := c.eik y j ((t.box.right.mono fun a => a.trans (by norm_num [Way.L])).and t.positive)
    unfold Drum.pitch G
    ugrow [v])
  vgrow [h,e,t.span,t.price.info]

lemma push_cost :
    ‖(m.push y).b‖ ≲[m.β] 1 + m.k.a^2/m.rr y :=
  b_push (t.bay_water t.box).a (t.lowBay t.box) t.optics.grad_κ.value t.optics.hess_κ.value

lemma grad_cost : ‖grad p.wave y‖ ≲[m.β] m.k.K*M*m.s^8/m.rr y := by
  have h : ‖m.rr y • m.k.K⁻¹ • grad p.wave y‖ ≲[m.β] _ :=
    middleNorm (v := m.paint p y) t.spread.jet
  vgrow [h,t.mass,t.price.info,m.sizes y]

lemma lower :
    m.k.a^2 * m.rr y^2 * ‖(m.push y).lower (j1 p.wave y)‖ ≲[m.β] M*m.s := by
  have k : ‖(m.push y).lower (j1 p.wave y)‖ ≲[m.β]
      (1 + m.k.a^2/m.rr y) * (m.k.K*M*m.s^8/m.rr y) := by
    apply viaNorm (filter_all _ => by
      rw [LC.lower,show (m.push y).c = 0 from rfl,Matrix.zero_mulVec,add_zero])
    simp only [j1]
    exact sumNorm fun i => by fvgrow [Travel.entry t.push_cost i,Travel.entry t.grad_cost i]
  ugrow [k,t.price.info,t.scale,m.sizes y]

lemma gain : Gain m.k m.s (m.rr y) m.Q 0 (field (m.inner p)) (m.χ y) M := by
  have w : m.k.a^2 * m.rr y^2 * ‖(m.push y).resid (j2 p.wave y)‖ ≲[m.β] M*m.s :=
    negW (addW t.principal t.lower)
  refine ⟨viaW (filter_all _ => by
    rw [add_zero,wc,¡t.chain,LC.resid_smul,← LC.resid_push]) (smulW ?_), t.jet⟩
  unfold push at w; ugrow [w,t.price.info]

end Shoal

/-! ### Matching the cone jet -/

lemma ideal_smul (K : ℝ) (c : Bool) (y : X) (r : ℝ) (v : Bundle) :
    ideal K c y (r • v) = r • ideal K c y v := by
  simp only [ideal_carrier,Focus.carrier_smul]

lemma ideal_sub (K : ℝ) (c : Bool) (y : X) (u v : Bundle) :
    ideal K c y (u - v) = ideal K c y u - ideal K c y v := by
  have w (θ) : wavelet (u-v) θ = wavelet u θ - wavelet v θ := by
    simp [wavelet,smul_sub]; abel
  simp only [ideal,w,Prod.mk_sub_mk]
  refine Prod.ext (Prod.ext rfl (funext fun i => ?_)) (funext fun i => funext fun l => ?_)
  · simp [modGrad,smul_sub]; abel
  · simp [topHess,smul_sub]; abel

lemma ideal_zero (K : ℝ) (c : Bool) (y : X) : ideal K c y (0 : Bundle) = 0 := by
  rw [ideal_carrier,Focus.carrier_zero]

section
open SmoothBranching.Extensions
variable [UIdx] (m j)

def peak (y : X) (c : Bool) := m.P.tr m.i c (cone c y) (dir (sp y))

def shell (y : X) (c : Bool) := radius y • m.P.branch m.site m.b c (m.χ y)

def align (y : X) :=
  ∑ c : Bool, m.signal j c y • ideal m.k.K c y (m.shell y c)

lemma pair_sum (y : X) :
    m.pair j y = ∑ c : Bool, m.signal j c y • ideal m.k.K c y (m.peak y c) := by
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [entry,peak,Pattern.tr,Flat.entry,Axis.axial,signal,Function.comp_apply,ideal_smul]
  rw [smul_comm]

variable {m} {y : X}

lemma align_busy (n : m.Busy (m.χ y)) :
    m.align j y = radius y • m.signal j (m.sign (m.χ y)) y •
      ideal m.k.K (m.sign (m.χ y)) y (m.A (m.χ y)) := by
  have a := lane_aperture (busy_lane n)
  rw [align,Finset.sum_eq_single (m.sign (m.χ y))]
  · rw [shell,Pattern.branch,ite_eq_left ⟨a,rfl⟩,ideal_smul,smul_comm]
  · intro c _ h
    rw [shell,Pattern.branch,ite_eq_right (fun e => h e.2.symm),smul_zero,ideal_zero,smul_zero]
  · simp

lemma align_zero (n : m.A (m.χ y) = 0) : m.align j y = 0 := by
  unfold A at n
  simp [align,shell,Pattern.branch,n,ideal_zero]

lemma carry_ideal (c : Bool) (e : m.Φ ∘ m.χ =ᶠ[𝓝 y] cone c)
    (w : m.Weather) (b : m.Box y) (r : 0 < radius y) :
    m.plain y (ideal m.k.K c y (m.A (m.χ y))) = icon m.k m.Φ m.A (m.χ y) := by
  let x := m.χ y
  have l : m.κ x = y := (w.χ_germ b).self_of_nhds
  have d : ContDiffAt ℝ ∞ m.κ x := w.κ_cd b.put
  have r₁ : Tendsto m.κ (𝓝 x) (𝓝 y) := l ▸ d.continuousAt.tendsto
  have q : cone c ∘ m.κ =ᶠ[𝓝 x] m.Φ :=
    (e.symm.comp_tendsto r₁).trans ((w.κ_germ b.put).fun_comp m.Φ)
  have a : DifferentiableAt ℝ (cone c) (m.κ x) := by
    rw [l]; exact (cd_cone (n := 1) r c).differentiableAt one_ne_zero
  have g : grad m.Φ x = (j1 m.κ x).jacᵀ *ᵥ grad (cone c) y := by
    have h := j1_comp a (d.differentiableAt (by decide))
    rw [l] at h
    exact (show grad m.Φ x = grad (cone c ∘ m.κ) x from funext fun _ => q.symm.pd_eq).trans
      (congrArg Prod.snd h)
  change (ideal _ _ _ _).comp ((j1 m.κ x),0) = icon _ _ _ x
  rw [ideal_carrier,carrier_comp,icon,g,← e.self_of_nhds]
  rfl

end

lemma opened (l : Ev (m.Bright y)) : Flat.Opened m.k y := by
  unfold Bright at l; unfold Flat.Opened
  ugrow [l,m.log_big,m.k.log_pos]

lemma exact_rr (l : Ev (m.Bright y)) : Ev (m.rr y = radius y) := by
  filter_upwards [opened l,m.k.K_pos] with _ h k
  exact rr_large k ((mul_inv_le_iff₀ k).mpr (by rw [mul_comm]; exact h))

namespace Shoal
variable (t : m.Shoal j p y M)
include t

section
variable (l : Ev (m.Bright y))
include l

lemma align : Ev (m.plain y (m.align j y) = m.beacon j y) := by
  have r := t.box.mono Box.put
  by_cases h : Ev (m.Busy (m.χ y))
  · filter_upwards [h,(t.cone r l (h.mono busy_lane)).1,t.weather,t.box,t.positive,exact_rr l]
      with _ n e w b p d
    rw [align_busy j n,map_smul,map_smul,carry_ideal _ e w b p,beacon,ite_eq_left n,d]
  · filter_upwards [ev_not.mpr h,t.hush r l (ev_not.mpr h)] with _ n z
    rw [align_zero j z.self_of_nhds,map_zero,beacon,ite_eq_right n]

lemma drift_pair :
    ‖m.align j y - m.pair j y‖ ≲[m.β] M*m.k.a^2*m.s^2 := by
  simp only [Mission.align,pair_sum,← Finset.sum_sub_distrib,← smul_sub,← ideal_sub]
  simp only [ideal_carrier]
  refine sumNorm fun c => smulNorm ?_
  have a := (t.sharp t.box l).axis c
  change ‖m.shell y c - m.peak y c‖ ≲[m.β] m.rr y + m.k.a^2 at a
  have b := carrier_cost (cone_grad_cost t.positive c)
    (m.shell y c - m.peak y c) (m.k.K * cone c y + Real.pi/2)
  ugrow [a,b,t.tone l c,t.scale,t.price.info,t.mass]

/-- The jet on the bright part: a leading term, an angular
divergence (under the coordinate action), and a smaller remainder. -/
lemma split :
    ‖m.printJet p y - m.beacon j y -
        Drum.pitch m.k y • m.plain y (Flat.scratch p.ink y)‖
      ≲[m.β] M*m.k.a^2*m.s^2 := by
  let a : Hy Jet :=
    m.paint p y - m.align j y - Drum.pitch m.k y • Flat.scratch p.ink y
  have d : ‖a‖ ≲[m.β] M*m.k.a^2*m.s^2 := by
    refine viaNorm ?_ (subNorm ((t.spread.error (opened l)).trans (by ugrow [t.price.info]))
      (t.drift_pair l))
    unfold a pair paint
    exact .of_forall (by intro; abel)
  refine viaNorm ?_ (addNorm t.bend (clmNorm (f := m.plain y) (x := a) (by ugrow [d,t.plain])))
  filter_upwards [t.align l] with _ e
  simp only [a,map_sub,map_smul,e]; abel

end

lemma matched (h : Ev (m.Outside j y)) :
    ‖m.printJet p y - m.beacon j y‖ ≲[m.β] M*m.fee j := by
  have e := t.edge t.inside h
  have l := t.edge_bright e
  have f := t.price.fee j
  refine approxNorm _ ((t.split l).trans (by unfold fee; ugrow [f])) (smulNorm (clmW ?_))
  unfold Edge B at e; unfold Drum.pitch fee
  ugrow [e,t.plain,t.spread.scratch (opened l),f]

end Shoal

/-! ### The residual interaction -/

def forceCL (m : Mission) [UIdx] (y : X) := (m.gust y).comp (m.plain y)

abbrev forceScratch (m : Mission) [UIdx] (p : Sheet) (y : X) :=
  m.forceCL y (Flat.scratch p.ink y)

abbrev torqueJet (m : Mission) [UIdx] (p : Sheet) (y : X) :=
  (m.k.K*m.rr y) • m.gust y (m.printJet p y)

namespace Shoal
variable (t : m.Shoal j p y M)
include t

lemma gust : ‖m.gust y‖ ≲[m.β] 1 :=
  smulNorm (clmW (x := m.H (m.χ y)) (by ugrow [(t.bay_water t.box).val]))

lemma forceCL : ‖m.forceCL y‖ ≲[m.β] 1 := by
  unfold Mission.forceCL
  vgrow [t.gust,t.plain]

lemma crude (h : m.k.K*m.rr y ≲[m.β] 1) :
    ‖m.torqueJet p y‖ ≲[m.β] M*m.s :=
  smulNorm (clmW (by ugrow [h,t.jet,t.gust]))

section
variable (l : Ev (m.Bright y))
include l

lemma scratch :
    ‖m.forceScratch p y‖ ≲[m.β] M*m.mass j :=
  clmNorm (by ugrow [t.forceCL,t.spread.scratch (opened l)])

lemma head :
    m.k.K*m.rr y * ‖m.gust y (m.beacon j y)‖ ≲[m.β] M*m.s := by
  by_cases n : Ev (m.Busy (m.χ y))
  swap
  · apply viaW (filter_all _ => by rw [beacon,ite_eq_right ¡(ev_not.mpr n),map_zero])
    simp; ugrow []
  obtain ⟨c,e⟩ := bool_select (m.sign (m.χ y))
  have a := (t.bay_port t.box (n.mono busy_lane) l).boat.collinear
  apply viaW (filter_all _ => by rw [beacon,ite_eq_left ¡n,¡e,map_smul,map_smul,Mission.gust,
    smul_apply,LC.residL_apply])
  exact smulW (smulW (smulW (by ugrow [a,t.tone l c,t.mass,t.price.info,t.scale,m.sizes y])))

/-- Interaction after removing the angular divergence part. -/
lemma residual :
    ‖m.torqueJet p y - m.forceScratch p y‖ ≲[m.β] M*m.s := by
  let u : Hy Jet := m.printJet p y - m.beacon j y -
    Drum.pitch m.k y • m.plain y (Flat.scratch p.ink y)
  have a : ‖(m.k.K*m.rr y) • m.gust y u‖ ≲[m.β] M*m.s := by
    exact smulNorm (clmW (by unfold u; ugrow [t.gust,t.split l,t.scale,t.price.info]))
  refine viaNorm ?_ (addNorm a (smulNorm (t.head l)))
  have k : Ev (m.k.K*m.rr y ≠ 0) := by ugrow [m.sizes y,t.price.info]
  filter_upwards [k] with _ n
  dsimp only [u]
  have e : Drum.pitch m.k y = (m.k.K*m.rr y)⁻¹ := rfl
  rw [map_sub,map_sub,map_smul,smul_sub,smul_sub,e,smul_inv_smul₀ n]
  unfold torqueJet forceScratch Mission.forceCL
  rw [ContinuousLinearMap.comp_apply]; abel

end

lemma outer (n : Ev (m.seam/4 ≤ radius y)) :
    ‖interaction m.k (m.rr y) m.H (field (m.inner p)) (m.χ y)‖ ≲[m.β] M*m.fee j := by
  have h : Ev (0 < m.seam) := by unfold seam; ugrow [t.price.info]
  have e : m.Edge j y := ⟨by ugrow [n,h,m.sizes y,m.k.K_pos,t.small j],t.low t.inside⟩
  have l := t.edge_bright e
  have f := t.price.fee j
  unfold Edge B at e
  unfold seam at n
  have d : ‖m.torqueJet p y‖ ≲[m.β] (m.k.K*m.rr y)*(M*m.fee j) := by
    refine approxNorm _ ((t.residual l).trans ?_) ((t.scratch l).trans ?_)
    · unfold fee; ugrow [f,n,m.sizes y,t.price.info]
    · unfold Mission.mass fee; ugrow [e,f,t.price.info,m.sizes y]
  have w := of_smulNorm d
  change ‖m.gust y (m.printJet p y)‖ ≲[m.β] _
  ugrow [w,m.sizes y,m.k.K_pos]

end Shoal

/-! ### Angular flux -/

section

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {b : Budget} {A B : Hy ℝ} {f : Hy (X → E)} {g : Hy (X → F)}

structure TurnCost (b : Budget) (y : Hy X) (A : Hy ℝ) (f : Hy (X → E)) : Prop where
  cd : Ev (ContDiffAt ℝ 1 f y)
  value : ‖f y‖ ≲[b] A
  spin (i : Idx) : ‖Flat.spin i f y‖ ≲[b] A

lemma TurnCost.mono (h : TurnCost b y A f) (e : A ≲[b] B) : TurnCost b y B f :=
  ⟨h.cd,h.value.trans e,fun i => (h.spin i).trans e⟩

lemma TurnCost.bil (L : E →L[ℝ] F →L[ℝ] G) (h : TurnCost b y A f) (k : TurnCost b y B g) :
    TurnCost b y (A*B) (fun z => L (f z) (g z)) := by
  refine ⟨filter_all _ => (L.contDiff.contDiffAt.comp y ¡h.cd).clm_apply ¡k.cd,
    by vgrow [h.value,k.value],fun i => ?_⟩
  refine viaNorm (filter_all _ => rot_bilinear _ _ L
    ((¡h.cd).differentiableAt one_ne_zero) ((¡k.cd).differentiableAt one_ne_zero)) ?_
  have a := h.spin i; have c := k.spin i
  unfold Flat.spin at a c
  vgrow [a,c,h.value,k.value]

lemma TurnCost.mag (h : m.Mag y A f) : TurnCost m.β y A f := by
  have p : Ev ((1:ℝ) ≠ 0) := .of_forall one_ne_zero
  have q : Ev (m.rr y ≠ 0) := by ugrow [m.sizes y]
  exact ⟨(h.cd p q).mono fun e => e.of_le (by decide),h.value,
    fun _ => (h.rot p q (by ugrow [m.sizes y,m.k.K_pos]) _ _).value⟩

lemma TurnCost.clm (L : E →L[ℝ] G) (h : TurnCost b y A f) :
    TurnCost b y A (fun z => L (f z)) := by
  refine ⟨filter_all _ => L.contDiff.contDiffAt.comp y ¡h.cd,by vgrow [h.value],fun i => ?_⟩
  have e : Ev (Flat.spin i (fun z => L (f z)) y = L (Flat.spin i f y)) := by
    filter_upwards [h.cd] with _ d
    exact (rot_comp _ _ L.differentiableAt (d.differentiableAt one_ne_zero)).trans
      (by rw [L.fderiv])
  exact viaNorm e (by vgrow [h.spin i])

lemma scratch_clm {f : X → E →L[ℝ] F} {g : Idx → X → E} {y : X}
    (hf : ContDiffAt ℝ 1 f y) (hg : ∀ i, ContDiffAt ℝ 1 (g i) y) :
    Flat.scratch (fun i z => f z (g i z)) y =
      (∑ i, Flat.spin i f y (g i y)) + f y (Flat.scratch g y) := by
  rw [Flat.scratch,Flat.scratch,map_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => rot_bilinear _ _ (.id ℝ (E →L[ℝ] F))
    (hf.differentiableAt one_ne_zero) ((hg i).differentiableAt one_ne_zero)

end

def encode (f : Idx → X → Ten ℝ) : Flux :=
  fun k l => if l = prv (prv k) then f (prv k) else 0

lemma spin_encode (f : Idx → X → Ten ℝ) (y : X) :
    spin (encode f) y = Flat.scratch f y := by
  have e (i : Idx) : ∑ l, rot (nxt i) l (encode f (nxt i) l) y = Flat.spin i (f i) y := by
    unfold encode
    rw [show prv (nxt i) = i by fin_cases i <;> rfl,Finset.sum_eq_single (prv i),ite_eq_left rfl]
    · intro l _ n
      rw [ite_eq_right n]; simp [rot,pd]
    · simp
  simp only [spin,Flat.scratch,← e]
  rw [Fin.sum_univ_three,add_rotate]
  conv => rhs; rw [Fin.sum_univ_three]
  rfl

section
variable [UIdx] (m j)

def flag (r : ℝ) : ℝ :=
  match j with
  | .near => 0
  | .far => 1 - shade 1 2 (m.k.K*r/(Real.log m.k.K)^4)

def ribbon (y : X) : Jet →L[ℝ] Ten ℝ :=
  ((m.flag j (radius y) * radius y) • LC.residL SymIx ℝ (m.H (m.χ y))).comp (m.plain y)

def stream (p : Sheet) (i : Idx) (y : X) := m.ribbon j y (p.ink i y)

abbrev flux (p : Sheet) := encode (m.stream j p)

lemma stream_zero {r : X} (h : m.flag j (radius r) = 0) (p : Sheet) (i : Idx) :
    m.stream j p i r = 0 := by
  simp [stream,ribbon,h]

lemma flux_zero (p : Sheet) : m.flux .near p = 0 := by
  funext k l
  unfold flux encode
  split
  · exact funext fun _ => m.stream_zero _ rfl p _
  · rfl

lemma flag_range (r) : Closed (m.flag j r) := by
  cases j
  · exact ⟨le_rfl,zero_le_one⟩
  · unfold flag
    constructor
    · exact sub_nonneg.mpr (shade.closed ..).2
    · exact sub_le_self 1 (shade.closed ..).1

lemma flag_cd : ContDiff ℝ ∞ (m.flag j) := by
  cases j
  · exact contDiff_const
  · exact contDiff_const.sub ((shade.cd ..).comp
      ((contDiff_const.mul contDiff_id).div_const _))

end

lemma log_cost (m : Mission) : Real.log m.k.K ≲[m.β] 1 :=
  m.k.log_slim.1.mono m.k.slim_le

lemma dim (l : ¬Ev (m.Bright y)) : m.k.K*m.rr y ≲[m.β] 1 := by
  unfold Bright at l
  ugrow [l,m.sizes y,m.log_cost,m.k.K_pos]

lemma flag_size (m : Mission) (j) (y : Hy X) :
    m.flag j (radius y) ≲[m.β] 1 := by
  have h : Ev (0 ≤ m.flag j (radius y) ∧ m.flag j (radius y) ≤ 1) := .of_forall (m.flag_range j _)
  ugrow [h]

lemma flag_not (n : ¬Ev (m.flag .far (radius y) = 1)) :
    m.k.K*m.rr y ≲[m.β] 1 := by
  have d : ¬Ev (2 ≤ m.k.K * radius y / (Real.log m.k.K)^4) := by
    intro l; apply n
    exact l.mono fun a => by rw [flag,shade.zero (by norm_num) a,sub_zero]
  ugrow [d,m.sizes y,m.log_cost,m.k.K_pos,m.k.log_pos]

lemma dark (l : ¬Ev (m.Bright y)) (j) (p : Hy Sheet) (i) :
    Ev (m.stream j p i =ᶠ[𝓝 y] 0) := by
  unfold Bright at l
  filter_upwards [ev_not.mpr l,m.k.log_pos] with _ d n
  filter_upwards [((continuous_const.mul continuous_radius).continuousAt).eventually
    (gt_mem_nhds (not_le.mp d))] with x a
  apply m.stream_zero
  cases j
  · rfl
  · simp only [Pi.mul_apply] at a
    rw [flag,shade.one (by norm_num) ((div_le_one (pow_pos n _)).mpr a.le),sub_self]

lemma positive (l : Ev (m.Bright y)) : Ev (0 < radius y) := by
  unfold Bright at l; ugrow [l,m.k.K_pos,m.k.log_pos]

lemma radial_turn (l : Ev (m.Bright y)) (j) :
    TurnCost m.β y (m.rr y) (fun x => m.flag j (radius x) * radius x) := by
  have c : Ev (ContDiffAt ℝ 1 (fun r => m.flag j r * r) (radius y)) :=
    .of_forall (((m.flag_cd j).mul contDiff_id).contDiffAt.of_le (by decide))
  have d : Ev (ContDiffAt ℝ 1 radius y) := (positive l).mono cd_radius
  refine ⟨filter_all _ => (¡c).comp y ¡d,
    by ugrow [m.flag_size j y,m.sizes y,m.k.K_pos],fun i => ?_⟩
  have e : Ev (Flat.spin i (fun x => m.flag j (radius x) * radius x) y = 0) :=
    filter_all _ => (rot_comp _ _ ((¡c).differentiableAt one_ne_zero)
      ((¡d).differentiableAt one_ne_zero)).trans (by rw [rot_radius,map_zero])
  ugrow [e]

namespace Kit
variable (s : m.Kit)
include s

lemma ribbon_cost (b : Ev (m.Box y)) (k : Ev (m.Test y)) (l : Ev (m.Bright y)) (j) :
    TurnCost m.β y (1 / m.s^2) (m.ribbon j) := by
  unfold Test seam at k
  have bay := s.input.bay _ b
  have d := bay.current (by unfold seam; ugrow [k,s.price.info])
  have w : TurnCost m.β y (1 / (m.s^2 * m.rr y)) (m.H ∘ m.χ) :=
    ⟨d.cd,bay.cost.trans (by ugrow [s.price.info]), fun _ => d.turn _ _⟩
  have h := TurnCost.bil (ContinuousLinearMap.compL ℝ Jet Jet (Ten ℝ))
    (TurnCost.bil (ContinuousLinearMap.lsmul ℝ ℝ) (radial_turn l j)
      (w.clm (LC.residL SymIx ℝ))) (TurnCost.mag (s.plainMag b))
  exact h.mono (by ugrow [])

lemma inner_flux_cd (q : m.Solution j p) : m.FluxCD (m.flux j p) := by
  intro i n y b
  unfold flux encode
  by_cases h : n = prv (prv i)
  swap
  · simp only [ite_eq_right h]
    exact .of_forall contDiffAt_const
  simp only [ite_eq_left h]
  by_cases l : Ev (m.Bright y)
  · exact filter_all _ => (¡(s.ribbon_cost b.left b.right l j).cd).clm_apply
      (((¡q.ink) _ _ ¡(positive l)).of_le (by decide))
  · exact filter_all _ => contDiffAt_const.congr_of_eventuallyEq ¡(dark l j p (prv i))

end Kit

namespace Shoal
variable (t : m.Shoal j p y M)
include t

lemma stream_cost (k : Ev (m.Test y)) (i) :
    ‖m.stream j p i y‖ ≲[m.β] M*m.s := by
  by_cases l : Ev (m.Bright y)
  · apply clmNorm
    ugrow [(t.ribbon_cost t.box k l j).value,t.spread.ink (opened l) i,t.mass,t.price.info]
  · apply viaNorm (filter_all _ => (¡(dark l j p i)).self_of_nhds)
    simp; ugrow []

/-- Modulo the indicated piece of the angular divergence. -/
lemma flagged (l : Ev (m.Bright y)) :
    ‖m.torqueJet p y - m.flag j (radius y) • m.forceScratch p y‖ ≲[m.β] M*m.s := by
  by_cases e : Ev (m.flag j (radius y) = 1)
  · exact viaNorm (filter_all _ => by rw [¡e,one_smul]) (t.residual l)
  have c : ‖m.forceScratch p y‖ ≲[m.β] M*m.s := by
    cases j
    · exact (t.scratch l).trans (by simp only [Mission.mass,Leg.mass]; ugrow [t.price.info])
    · exact approxNorm _ (viaNorm (.of_forall (neg_sub ..).symm) (by vgrow [t.residual l]))
        (t.crude (flag_not e))
  exact subNorm (approxNorm _ (t.residual l) c)
    (smulNorm (by ugrow [c,m.flag_size j y]))

lemma angular (k : Ev (m.Test y)) :
    ‖m.torqueJet p y - Flat.scratch (m.stream j p) y‖ ≲[m.β] M*m.s := by
  by_cases l : Ev (m.Bright y)
  swap
  · refine subNorm (t.crude (dim l)) (sumNorm fun i => ?_)
    have e : Ev (Flat.spin i (m.stream j p i) y = 0) :=
      filter_all _ => (rot_congr _ _ ¡(dark l j p i)).trans (by simp [rot,pd])
    vgrow [e]
  have b := t.ribbon_cost t.box k l j
  have c : ‖∑ i, Flat.spin i (m.ribbon j) y (p.ink i y)‖ ≲[m.β] M*m.s :=
    sumNorm fun i => clmNorm (by ugrow [b.spin i,t.spread.ink (opened l) i,t.mass,t.price.info])
  have e : Ev (m.ribbon j y (Flat.scratch p.ink y) =
      m.flag j (radius y) • m.forceScratch p y) := by
    filter_upwards [exact_rr l] with _ d
    simp only [ribbon,forceScratch,Mission.forceCL,Mission.gust,d,
      ContinuousLinearMap.comp_apply,smul_apply,mul_smul]
  refine viaNorm ?_ (subNorm (t.flagged l) c)
  filter_upwards [b.cd,t.solution.ink,t.positive,e] with _ hf hg r e
  unfold stream
  rw [scratch_clm hf (fun i => (hg i y r).of_le (by decide)),e,add_comm,sub_add_eq_sub_sub]

theorem costs : m.InnerCosts j (m.inner p) (m.flux j p) y M := by
  refine ⟨t.gain,t.matched,t.outer,fun k => ⟨?_,?_⟩⟩
  · intro i n
    unfold flux encode
    by_cases h : n = prv (prv i)
    · simp only [ite_eq_left h]; exact t.stream_cost k _
    · simp [h]; ugrow []
  · simp only [flux,spin_encode]
    exact t.angular k

end Shoal

/-! ### Pulling the estimates back -/

lemma radius_ae : ∀ᵐ y : X ∂volume, 0 < radius y := by
  have k : ∀ᵐ y : X ∂volume, y 1 ≠ 0 := by
    simpa only [ae_iff,not_not,volume_pi] using
      Measure.pi_hyperplane (fun _ : Fin 4 => (volume : Measure ℝ)) 1 0
  exact k.mono fun _ n => rad_pos_iff.mpr fun h => n (congrFun h 0)

namespace Kit
variable (s : m.Kit)
include s

lemma costs_radar (home : Ev m.Home) (q : m.Solution j p) :
    RingMajor m.k fun y M => Ev (m.Box y) → Ev (m.Inside j y) →
      m.InnerCosts j (m.inner p) (m.flux j p) y M := by
  have a : RingMajor m.k fun y M => ∀ c, Flat.Band y → Flat.Opened m.k y →
      ‖m.signal j c y‖ ≲[m.β] m.mass j*m.s^8*M :=
    Major.all ((s.axis j home).entry)
  have h : RingMajor m.k fun y _ => Ev (0 < radius y) := Major.ae (.of_forall radius_ae)
  unfold RingMajor
  majorize [h,q.bounds,a] with y M r w f b d
  have c : Flat.Band y := (tinyBox b).mono fun e => e.trans (by norm_num)
  exact Shoal.costs ⟨s,q,b,d,r,w c,fun l k => by ugrow [f k c (opened l)]⟩

lemma jac {x : Hy X} (r : Ev (m.Put x y)) :
    1 ≲[m.β] (jacmat m.κ x).det := by
  have o := s.optics r.left
  have b : ‖grad m.κ x‖ ≲[m.β] 1 :=
    viaNorm (filter_all _ => by rw [← ¡r.right]; rfl) o.grad_κ.value
  refine ((show 1 ≲[m.β] ((1:ℝ)^3)⁻¹ by ugrow []).trans
    (det_both (.of_forall zero_lt_one)
      (filter_all _ => (¡s.weather).κ ¡r)
      (filter_all _ => (¡s.weather).κ_germ ¡r)
      (o.cd.left.mono fun g => g.of_le (by decide))
      (filter_all _ => ((¡s.weather).κ_cd ¡r).of_le (by decide))
      ?_ ?_).2.2)
  · intro i
    exact (Travel.entry o.grad_χ.value i).trans (by simp [Travel.pitch]; ugrow [])
  · intro i k
    have h : ‖pd i m.κ x k‖ ≲[m.β] 1 := Travel.entry (Travel.entry b i) k
    simp [Travel.pitch]
    ugrow [h]

lemma mu : Ev (JacRegular m.κ {x | m.Moored x}) := by
  have d : Ev (∀ x, m.Moored x → (jacmat m.κ x).det ≠ 0) := by
    rw [ev_forall]; intro x; rw [ev_imp]; intro h
    obtain ⟨y,r⟩ := ev_exists.mp h
    ugrow [s.jac r]
  filter_upwards [s.weather,d] with _ w d
  exact ⟨w.moored_compact.measurableSet,
    Set.LeftInvOn.injOn (fun _ ⟨_,r⟩ => (w.κ_germ r).self_of_nhds),
    fun _ ⟨_,r⟩ => (w.κ_cd r).differentiableAt (by decide),d⟩

end Kit

lemma robust {P : Hy X → Hy ℝ → Prop} (h : Major volume P) :
    Major volume (fun y M => ∀ z : Hy X, Ev (z = y) → P z M) := by
  obtain ⟨s,w,a,b,k⟩ := h
  refine ⟨s,w,a,b,fun y M r p d z e =>
    k _ _ (filter_all _ => by rw [¡e]; exact ¡r) p ?_⟩
  have t : Ev (w z = w y) := e.mono fun h => congrArg w h
  ugrow [d,t]

lemma InnerCosts.mono {v : Hy (X → Bundle)} {d : Hy Flux}
    (h : m.InnerCosts j v d y M) {N : Hy ℝ} (l : M ≲[m.β] N) :
    m.InnerCosts j v d y N :=
  ⟨h.gain.reset (by ugrow []) l,fun e => (h.matched e).trans (by ugrow [l]),
    fun e => (h.outer e).trans (by ugrow [l]),
    fun e => ⟨fun i n => ((h.torque e).flux i n).trans (by ugrow [l]),
      (h.torque e).spin.trans (by ugrow [l])⟩⟩

lemma Kit.costs (s : m.Kit) (home : Ev m.Home) (q : m.Solution j p) :
    m.Ring (m.InnerHere j (m.inner p) (m.flux j p)) := by
  refine Major.mono (Major.jacobian (robust (s.costs_radar home q)) s.mu) ?_
  intro x M f y r d
  refine (f (r.mono fun h => ⟨_,h⟩) y (filter_all _ => ((¡s.weather).κ ¡r).symm)
    r.left d).mono ?_
  ugrow [s.bay r,s.jac r,m.size x]

/-! ### Solving and locating -/

lemma support_y [UIdx] {y : X} {p : Sheet}
    (w : m.Weather) (b : m.Box y)
    (q : ∀ z a, radius z < a →
      (∀ t : ℝ, |t-z 0| < a → ∀ n, circle n → m.entry j (0,t,n) = 0) → p.base z = 0)
    (r : radius y < Way.tw) (n : m.χ y ∈ tsupport (m.inner p)) :
    ∃ z : X, m.Y j z ≠ 0 ∧ z 0 = 0 ∧ |z 1 - y 0| < 2 * Way.tw := by
  by_contra h
  have t : Tendsto m.κ (𝓝 (m.χ y)) (𝓝 y) := by
    simpa only [w.κ b.put] using (w.κ_cd b.put).continuousAt.tendsto
  have near : ∀ᶠ z : X in 𝓝 y, |z 0 - y 0| < Way.tw :=
    ((continuous_apply 0).sub continuous_const).abs.continuousAt.eventually
      (gt_mem_nhds (by simp; norm_num [Way.tw,Way.L]))
  refine notMem_tsupport_iff_eventuallyEq.mpr ?_ n
  filter_upwards [t.eventually (continuous_radius.continuousAt.eventually (gt_mem_nhds r)),
    t.eventually near] with x s e
  have a : p.base (m.κ x) = 0 := by
    refine q _ _ s fun u l c _ => ?_
    have g : m.Y j (Axis.lift (0,u,c)) = 0 := by
      by_contra v
      exact h ⟨_,v,rfl,(abs_sub_le u (m.κ x 0) (y 0)).trans_lt (by linarith only [l,e])⟩
    simp [entry,Axis.axial,g]
  simp [inner,a,turn_of_zero]

namespace Kit
variable (s : m.Kit)
include s

lemma slice_time {z : Hy X} (n : Ev (z ∈ tsupport (m.Y j))) : Ev (|z 1| ≤ 3 * Way.tw) :=
  filter_all _ => ((¡s.ready.valid).aperture
    ((Cargo.Y_width ¡n).trans (by norm_num))).1

lemma flat_input (home : Ev m.Home) (j) :
    Flat.Input m.k m.s (m.mass j) (m.entry j) := by
  refine (s.axis j home).flat fun z r n => (s.pattern home).trace _ _ (Ev.and ?_ r)
  exact (s.slice_time n).mono fun d => d.trans (by norm_num [Way.tw,Way.L])

lemma inner_support (q : m.Solution j p) (b : Ev (m.Box y)) (h : Ev (m.Inside j y))
    (n : Ev (m.χ y ∈ tsupport (m.inner p))) :
    Ev (‖y‖ ≤ Way.L/500 ∧ m.t0 - 0.1 ≤ m.χ y 0) := by
  have r : Ev (radius y < Way.tw) := by
    have d := s.low h
    unfold B at d
    unfold Way.tw Way.L
    ugrow [d,s.price.join j,s.price.info,m.sizes y]
  obtain ⟨z,e⟩ := ev_exists.mp (filter_all _ =>
    support_y ¡s.weather ¡b ¡q.support ¡r ¡n)
  have t := s.slice_time (j := j) (z := z) (e.left.mono fun h => subset_tsupport _ h)
  have a := s.axis_stamp e.left e.right.left
  filter_upwards [s.weather,b,r,t,a,e.right.right] with _ w b r t a l
  constructor
  · rw [← tx_sp y,norm_tx,Real.norm_eq_abs]
    refine max_le ((show |y 0| ≤ 5 * Way.tw from ?_).trans (by norm_num [Way.tw,Way.L]))
      ((norm_le_rad _).trans (r.le.trans (by norm_num [Way.tw,Way.L])))
    exact abs_le.mpr (by constructor <;> linarith only [abs_le.mp t,abs_lt.mp l])
  · linarith only [abs_le.mp (w.box_time b.put),w.span.2,a]

lemma inner_tone (q : m.Solution j p) :
    ∃ A : Hy ℝ, A ≲[m.k.poly] 1 ∧
      ∀ y : Hy X, Ev (m.Box y) → m.BayTone (m.inner p) y A := by
  obtain ⟨A,h,u⟩ := q.crude
  refine ⟨A,h,fun y b => ?_⟩
  have d : m.UltraMag y A (fun z => m.k.a • p.base z) := by
    simp only [UltraMag,← inv_pow]
    exact ((JAt.const (A := 1) (by ugrow [s.price.info])).smul (u y)).mono (by ugrow [])
  unfold BayTone Tone
  refine Magnify.local_eq d ?_
  filter_upwards [b,s.weather] with _ b w
  filter_upwards [w.χ_germ b] with z e
  change m.κ (m.χ z) = z at e
  simp [inner,e,turn_smul,turn_twice,turn_zero]

lemma inner_cd (q : m.Solution j p) (b : Ev (m.Box y)) :
    Ev (ContDiffAt ℝ ∞ (m.inner p) (m.χ y)) := by
  filter_upwards [q.smooth,b,s.weather] with _ u b w
  have g := w.κ_cd b.put
  have d := u.1.contDiffAt.comp _ g
  have e : ContDiffAt ℝ ∞ (fun x => m.k.K * m.κ x 0) (m.χ y) :=
    contDiffAt_const.mul (contDiffAt_pi.mp g 0)
  exact (contDiffAt_const (c := m.k.a)).smul
    ((cd_wavelet d e).prodMk (cd_wavelet d (e.add contDiffAt_const)))

lemma inside (home : Ev m.Home) (q : m.Solution j p) :
    m.Inner j (m.inner p) (m.flux j p) where
  smooth b _ := s.inner_cd q b
  support b h := s.inner_support q b h
  tone := by
    obtain ⟨A,h,t⟩ := s.inner_tone q
    exact ⟨A,h,fun y b _ => t y b⟩
  quiet e := by subst j; exact .of_forall (m.flux_zero _)
  cd := s.inner_flux_cd q
  costs := s.costs home q

omit s in
lemma away (n : ¬Ev m.Home) (j) : m.Inner j 0 0 where
  smooth b _ := (n b.left).elim
  support b := (n b.left).elim
  tone := ⟨1,by ugrow [],fun _ b => (n b.left).elim⟩
  quiet _ := .of_forall rfl
  cd _ _ _ b := (n b.left.left).elim
  costs := Major.of_forall fun _ _ _ r => (n r.left.left).elim

theorem solve_of_flat
    (h : ∀ j : Leg, Flat.Input m.k m.s (m.mass j) (m.entry j) →
      ∃ p : Hy Sheet, m.Solution j p) :
    ∃ v : Hy (X → Bundle), m.Output v := by
  apply s.solve
  intro j
  by_cases home : Ev m.Home
  · obtain ⟨_,q⟩ := h j (s.flat_input home j)
    exact ⟨_,_,s.inside home q⟩
  · exact ⟨_,_,away home j⟩

end Kit

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Travel.Mission
