module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge.FiberCalc.Residue
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Frame derivatives on the real torus

We prove the local formulas for the two components of $d\log W$.
In particular $H$ is bounded even near the poles, without any
regularity assignment at the poles.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge.FiberCalc

open Filter Set MeasureTheory Complex
open scoped Real
open scoped Topology ComplexConjugate


section
variable (W : ℂ → Tor → ℂ)

def chart (x : Tor) (y : ℂ × Row ℝ) : ℂ := W y.1 (x + proj y.2)

@[simp] lemma chart_zero (x) (z) : chart W x (z,0) = W z x := by simp [chart]

def vert (z : ℂ) (x : Tor) : ℂ :=
  fderiv ℝ (chart W x) (z,0) (0,Pi.single 1 1) / W z x

def horiz (z : ℂ) (x : Tor) : ℂ :=
  fderiv ℝ (chart W x) (z,0) (1,0) / W z x

end

structure Expands (W : ℂ → Tor → ℂ) (z : ℂ) (x : Tor) (V H : ℂ) : Prop where
  ne : W z x ≠ 0
  diff : DifferentiableAt ℝ (chart W x) (z,0)
  deriv (b : ℂ × Row ℝ) :
    fderiv ℝ (chart W x) (z,0) b = W z x * (V * coord z b.2 + H * b.1)

variable {W : ℂ → Tor → ℂ} {p : Tor} {z : ℂ}

lemma Expands.both {x : Tor} {V H} (h : Expands W z x V H) :
    vert W z x = V ∧ horiz W z x = H := by
  simp [vert,horiz,h.deriv,coord_apply,h.ne]

private def q (a : Row ℝ) (y : ℂ × Row ℝ) :=
  coord y.1 (a+y.2)

private lemma q_d (a : Row ℝ) (z : ℂ) :
    DifferentiableAt ℝ (q a) (z,0) ∧
    ∀ b, fderiv ℝ (q a) (z,0) b = coord z b.2 + a 0 * b.1 := by
  let L (i : Fin 2) : (ℂ × Row ℝ) →L[ℝ] ℂ :=
    ofRealCLM.comp ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ..))
  have h (i : Fin 2) : HasFDerivAt (fun y : ℂ × Row ℝ => ((a+y.2) i : ℂ)) (L i) (z,0) := by
    simp only [Pi.add_apply,ofReal_add]
    exact (L i).hasFDerivAt.const_add _
  have H := ((h 0).mul (hasFDerivAt_fst ..)).add (h 1)
  refine ⟨H.differentiableAt,fun b => ?_⟩
  change HasFDerivAt (q a) _ _ at H
  rw [H.fderiv]
  simp [L,coord_apply]
  ring

private lemma expanded {x} (a : Row ℝ) (m : ℤ) (w : ℂ) (hw : q a (z,0) = w)
    (hm : m = 0 ∨ w ≠ 0)
    (g : ℂ × ℂ → ℂ) (hd : DifferentiableAt ℂ g (z,w)) (hn : g (z,w) ≠ 0)
    (he : chart W x =ᶠ[𝓝 (z,0)] fun y => g (y.1,q a y) * q a y ^ m) :
    let V := fderiv ℂ g (z,w) (0,1) / g (z,w) + m / w
    Expands W z x V (fderiv ℂ g (z,w) (1,0) / g (z,w) + a 0 * V) := by
  subst w
  let w := q a (z,0)
  have e : W z x = g (z,w) * w ^ m := by rw [← chart_zero W]; exact he.eq_of_nhds
  have dh := (q_d a z).1.hasFDerivAt
  have dm : HasDerivAt (fun w : ℂ => w^m) (w^m * (m / w)) w := by
    rcases hm with rfl|h
    · simpa using hasDerivAt_const w (1:ℂ)
    · convert! hasDerivAt_zpow m w (Or.inl h) using 1
      rw [zpow_sub₀ (show w ≠ 0 from h),zpow_one]
      ring
  have der := ((((hd.hasFDerivAt.restrictScalars ℝ).comp (z,0)
    (hasFDerivAt_fst.prodMk dh)).mul (dm.comp_hasFDerivAt (f:=q a) (z,0) dh))).congr_of_eventuallyEq he
  refine ⟨?_,der.differentiableAt,?_⟩
  · rw [e]
    exact mul_ne_zero hn (hm.elim (fun h => by simp [h]) (zpow_ne_zero m))
  intro b
  rw [der.fderiv,e]
  simp
  have pair_eq (u v : ℂ) : (u,v) = u • (1,0) + v • (0,1) := by ext <;> simp
  rw [pair_eq b.1 _, map_add,map_smul,map_smul,(q_d a z).2]
  simp only [smul_eq_mul,w]
  generalize (_ : ℂ) / q a (z, 0) = r
  field_simp
  ring

private lemma proj_eq_eventually (a : Row ℝ) :
    ∀ᶠ x in 𝓝 a, proj x = proj a → x = a := by
  filter_upwards [Metric.ball_mem_nhds a zero_lt_one] with x hx h
  obtain ⟨n,en⟩ := (proj_eq_zero (x-a)).mp (by simp [h])
  rw [Metric.mem_ball,dist_eq_norm,en] at hx
  have : n = 0 := by
    ext i
    have k := lt_of_le_of_lt (norm_le_pi_norm (rowCast ℝ n) i) hx
    rw [rowCast_apply,Real.norm_eq_abs] at k
    have : |n i| < 1 := by exact_mod_cast k
    change n i = 0
    rw [abs_lt] at this
    omega
  exact sub_eq_zero.mp (by rw [en,this,map_zero])

lemma coord_sub_ne (hz : 0 < z.im) {x a} (h : x ≠ a) : coord z (x-a) ≠ 0 := by
  rw [map_sub]
  exact sub_ne_zero.mpr ((coordHomeo hz).injective.ne h)

lemma expansion (fw : Frame p W) (hz : 0 < z.im) (a : Row ℝ) :
    ∃ A B : ℂ → ℂ, DifferentiableAt ℂ A 0 ∧ DifferentiableAt ℂ B 0 ∧
      ∀ᶠ x in 𝓝 a, ord p (proj a) = 0 ∨ x ≠ a →
        let w := coord z (x-a)
        let V := A w + ord p (proj a) / w
        Expands W z (proj x) V (B w + (x-a) 0 * V) := by
  obtain ⟨g,hg,hn,he⟩ := fw z hz a
  let f (v : ℂ × ℂ) (w : ℂ) := fderiv ℂ g (z,w) v / g (z,w)
  have df (v) : DifferentiableAt ℂ (f v) 0 :=
    let d : DifferentiableAt ℂ (fun w : ℂ => (z,w)) 0 := by fun_prop
    ((hg.fderiv.differentiableAt.comp 0 d).clm_apply (differentiableAt_const _)).div
      (hg.differentiableAt.comp 0 d) hn
  refine ⟨_,_,df (0,1),df (1,0),?_⟩

  have near : ∀ᶠ x in 𝓝 a, ord p (proj a) = 0 ∨ x ≠ a → proj x ≠ 0 := by
    by_cases h : proj a = 0
    · filter_upwards [proj_eq_eventually a] with x hx ho he
      exact ho.elim (fun e => (ord_eq_zero.mp e).1 h) (fun n => n (hx (he.trans h.symm)))
    · filter_upwards [continuous_proj.continuousAt.eventually_ne h] with _ hx _
      exact hx
  have t : Tendsto (fun x => (z,coord z (x-a))) (𝓝 a) (𝓝 (z,0)) := by
    simpa using (show Continuous fun x => (z,coord z (x-a)) by fun_prop).tendsto a
  filter_upwards [near,t.eventually hg.eventually_analyticAt,
    t.eventually (hg.continuousAt.eventually_ne hn),
    (continuous_const.prodMk continuous_id').continuousAt.eventually
      (eventually_eventually_nhds.mpr he)] with x hx hgd hgn hloc ho
  refine expanded (x-a) (ord p (proj a)) _ (by simp [q]) ?_ g
    hgd.differentiableAt hgn ?_
  · exact ho.imp_right (coord_sub_ne hz)
  · have t : Tendsto (fun y => (y.1,x+y.2)) (𝓝 (z,0)) (𝓝 (z,x)) := by
      simpa using (show Continuous fun y : ℂ × Row ℝ => (y.1,x+y.2) by fun_prop).tendsto (z,0)
    filter_upwards [t.eventually hloc,t.eventually
      ((continuous_proj.comp continuous_snd).continuousAt.eventually_ne (hx ho))]
      with y hy hn
    simpa only [chart,q,map_add,show x + y.2 - a = x-a+y.2 by abel] using hy hn

variable (fw : Frame p W) (hz : 0 < z.im)
include fw hz

lemma expands {x} (hx : ord p x = 0) :
    Expands W z x (vert W z x) (horiz W z x) := by
  obtain ⟨a,rfl⟩ := proj_surjective x
  obtain ⟨_,_,_,_,h⟩ := expansion fw hz a
  have e := h.self_of_nhds (.inl hx)
  rw [e.both.1,e.both.2]
  exact e

lemma operators (a) (ha : ord p (proj a) = 0) :
    HasD z (vert W z ∘ proj) a 0 ∧
    HasD z (horiz W z ∘ proj) a (vert W z (proj a)) := by
  obtain ⟨A,B,hA,hB,he⟩ := expansion fw hz a
  rw [ha] at he
  simp only [true_or,true_implies,Int.cast_zero,zero_div,add_zero] at he
  have d (C : ℂ → ℂ) (hC : DifferentiableAt ℂ C 0) :
      HasD z (fun x => C (coord z (x-a))) a 0 := by
    simpa using (HasD.coord_sub (x:=a) (z:=z) a).comp
      (show HasDerivAt C (deriv C 0) _ from by simpa using hC.hasDerivAt)
  have va : HasD z (vert W z ∘ proj) a 0 :=
    (d _ hA).congr (he.mono fun _ e => e.both.1)
  refine ⟨va,?_⟩
  have dx : HasD z (fun x => (x-a) 0) a 1 := by
    let L : Row ℝ →L[ℝ] ℂ := ofRealCLM.comp (ContinuousLinearMap.proj 0)
    change HasD z (fun x => L (x-a)) a 1
    simp_rw [map_sub]
    have h : HasD z L a 1 := ⟨by fun_prop,by rw [L.fderiv]; simp [L]⟩
    simpa using h.sub (HasD.const (L a))
  rw [he.self_of_nhds.both.1]
  have h := (d _ hB).add (dx.mul (d _ hA))
  simp only [one_mul,mul_zero,add_zero,zero_add] at h
  exact h.congr (he.mono fun _ e => e.both.2)

lemma vert_res (a) :
    Tendsto (fun x => vert W z (proj x) * coord z (x-a))
      (𝓝[≠] a) (𝓝 (ord p (proj a))) := by
  obtain ⟨A,B,hA,hB,he⟩ := expansion fw hz a
  have t : Tendsto (fun x => coord z (x-a)) (𝓝[≠] a) (𝓝 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using (show (Continuous fun x => coord z (x-a)) by fun_prop).tendsto a
  have h := ((hA.continuousAt.tendsto.comp t).mul t).add_const (ord p (proj a) : ℂ)
  rw [mul_zero,zero_add] at h
  apply h.congr'
  filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x e hx
  rw [(e (.inr hx)).both.1,add_mul,div_mul_cancel₀ _ (coord_sub_ne hz hx)]; rfl

lemma vert_growth (a) :
    ∃ C : ℝ, ∀ᶠ x in 𝓝 a, ‖x-a‖ * ‖vert W z (proj x)‖ ≤ C := by
  let r : ℝ := ‖(ord p (proj a) : ℂ)‖ + 1
  refine ⟨‖pair z‖*r,?_⟩
  have h := (vert_res fw hz a).norm.eventually
    (gt_mem_nhds (show _ < r from lt_add_one _))
  filter_upwards [eventually_nhdsWithin_iff.mp h] with x hx
  by_cases e : x = a
  · subst x
    simp only [sub_self,norm_zero,zero_mul]
    unfold r
    positivity
  have i := (pair z).le_opNorm (coord z (x-a))
  rw [pair_coord hz] at i
  refine (mul_le_mul_of_nonneg_right i (norm_nonneg _)).trans ?_
  rw [mul_assoc,mul_comm _ ‖vert ..‖,← norm_mul]
  gcongr
  exact (hx e).le

lemma continuous_at {p' : Tor} (h : ord p p' = 0) :
    ContinuousAt (vert W z) p' ∧ ContinuousAt (horiz W z) p' := by
  obtain ⟨a,rfl⟩ := proj_surjective p'
  obtain ⟨v,k⟩ := operators fw hz a h
  simp only [ContinuousAt,← isOpenMap_proj.map_nhds_eq continuous_proj.continuousAt,tendsto_map'_iff]
  exact ⟨v.diff.continuousAt,k.diff.continuousAt⟩

private lemma horiz_local (a) :
    ∃ C : ℝ, ∀ᶠ x in 𝓝 a, ‖horiz W z (proj x)‖ ≤ C := by
  obtain ⟨A,B,hA,hB,he⟩ := expansion fw hz a
  obtain ⟨C,hC⟩ := vert_growth fw hz a
  let r := ‖B 0‖+1
  have t : Tendsto (fun x => coord z (x-a)) (𝓝 a) (𝓝 0) := by
    simpa using (show (Continuous fun x => coord z (x-a)) by fun_prop).tendsto a
  refine ⟨max (r+C) ‖horiz W z (proj a)‖,?_⟩
  filter_upwards [he,hC,(hB.continuousAt.tendsto.comp t).norm.eventually
    (gt_mem_nhds (show _ < r from lt_add_one _))] with x hx hc hb
  rcases eq_or_ne x a with rfl|h
  · exact le_max_right ..
  obtain ⟨e,f⟩ := (hx (.inr h)).both
  rw [f,← e]
  refine le_max_of_le_left ((norm_add_le ..).trans (add_le_add hb.le ?_))
  rw [norm_mul,norm_real]
  exact (mul_le_mul_of_nonneg_right (norm_le_pi_norm (x-a) _) (norm_nonneg _)).trans hc

lemma horiz_bound : ∃ C : ℝ, ∀ x, ‖horiz W z x‖ ≤ C := by
  suffices ∃ C, ∀ x ∈ univ, ‖horiz W z x‖ ≤ C by simpa
  refine isCompact_univ.induction_on (p := fun s => ∃ C, ∀ x ∈ s, ‖horiz W z x‖ ≤ C)
    ⟨0,by simp⟩ (fun _ _ h ⟨C,hC⟩ => ⟨C,fun x hx => hC x (h hx)⟩)
    (fun _ _ ⟨C,hC⟩ ⟨D,hD⟩ => ⟨max C D,fun x hx => hx.elim
      (fun h => le_max_of_le_left (hC x h)) (fun h => le_max_of_le_right (hD x h))⟩)
    ?_
  intro x _
  obtain ⟨a,rfl⟩ := proj_surjective x
  obtain ⟨C,h⟩ := horiz_local fw hz a
  rw [nhdsWithin_univ,← isOpenMap_proj.map_nhds_eq continuous_proj.continuousAt]
  exact ⟨{x | ‖horiz W z x‖ ≤ C},h,C,fun _ h => h⟩

lemma horiz_res (a) :
    Tendsto (fun x => horiz W z (proj x) * coord z (x-a)) (𝓝[≠] a) (𝓝 0) := by
  obtain ⟨C,h⟩ := horiz_bound fw hz
  apply tendsto_nhdsWithin_of_tendsto_nhds
  apply squeeze_zero_norm (a := fun x => C * ‖coord z (x-a)‖)
  · intro x
    rw [norm_mul]
    gcongr
    exact h _
  · simpa using (show Continuous (fun x => C * ‖coord z (x-a)‖) by fun_prop).tendsto a

lemma measurable : Measurable (vert W z) ∧ Measurable (horiz W z) := by
  have h (f : Tor → ℂ) (hf : ∀ x, ord p x = 0 → ContinuousAt f x) : Measurable f :=
    measurable_of_measurable_on_compl_finite {0,p,-p} (by simp)
      (_root_.ContinuousOn.domRestrict (fun x hx =>
        (hf x (by simpa [ord_eq_zero] using hx)).continuousWithinAt)).measurable
  exact ⟨h _ fun _ h => (continuous_at fw hz h).1,
    h _ fun _ h => (continuous_at fw hz h).2⟩

lemma horiz_integrable : Integrable (horiz W z) := by
  obtain ⟨C,h⟩ := horiz_bound fw hz
  exact (integrable_const C).mono' (measurable fw hz).2.aestronglyMeasurable (.of_forall h)

lemma vert_integrable : Integrable (vert W z) := by
  apply ((proj_meas 0).integrable_comp (measurable fw hz).1.aestronglyMeasurable).mp
  suffices LocallyIntegrable (vert W z ∘ proj) volume from
    this.integrableOn_isCompact isCompact_Icc
  intro a
  obtain ⟨C,h⟩ := vert_growth fw hz a
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨_,Metric.ball_mem_nhds a hr,?_⟩
  apply ((measurePreserving_add_right volume a).integrableOn_comp_preimage
    (Homeomorph.addRight a).measurableEmbedding).mp
  have eq : (fun x => x+a) ⁻¹' Metric.ball a r = Metric.ball 0 r := by
    ext
    simp [Metric.mem_ball,dist_eq_norm]
  rw [eq]
  refine integrableOn_ball_of_norm_le_rpow (C:=C) (α:=1) (by simp [Row])
    (by norm_num [Row]) ?_ ((measurable fw hz).1.comp
      (continuous_proj.comp (continuous_id'.add continuous_const)).measurable).aestronglyMeasurable
  rw [ae_restrict_iff' Metric.isOpen_ball.measurableSet]
  have e : ∀ᵐ x : Row ℝ, x ≠ 0 := by simp [ae_iff]
  filter_upwards [e] with x hx hb
  rw [Real.rpow_neg_one,← div_eq_mul_inv,le_div_iff₀' (norm_pos_iff.mpr hx)]
  simpa using hs (show x+a ∈ Metric.ball a r from
    show x ∈ (fun x => x+a) ⁻¹' Metric.ball a r by rwa [eq])

omit fw hz

def gap (p : Tor) (F : Tor → ℂ) (x : Tor) : ℂ := F (x-p) - F x

include fw hz in
lemma ratio_diff (a) (ha : ord p (proj a) = 0) (hp : ord p (proj a-p) = 0) :
    DifferentiableAt ℝ (ratio W p) (z,a) ∧
    ∀ b, fderiv ℝ (ratio W p) (z,a) b = ratio W p (z,a) *
      (gap p (vert W z) (proj a) * coord z b.2 + gap p (horiz W z) (proj a) * b.1) := by
  have A := expands fw hz ha
  have B := expands fw hz hp
  have n := A.ne
  have n' : chart W (proj a) (z,0) ≠ 0 := by simpa
  have d := B.diff.hasFDerivAt.mul ((hasDerivAt_inv n').comp_hasFDerivAt _ A.diff.hasFDerivAt)
  have tr := (hasFDerivAt_id (𝕜:=ℝ) (z,a)).sub_const (0,a)
  conv at d => arg 3; rw [show (z,(0:Row ℝ)) = id (z,a)-(0,a) by simp]
  have dc := d.comp (f:=fun x => id x-(0,a)) (z,a) tr
  have de := dc.congr_of_eventuallyEq (f₁:=ratio W p) (by
    apply Eventually.of_forall
    intro y
    simp [Function.comp,ratio,chart,div_eq_mul_inv])
  refine ⟨de.differentiableAt,fun b => ?_⟩
  rw [de.fderiv]
  simp [A.deriv,B.deriv,gap,ratio]
  field_simp
  ring

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge.FiberCalc
