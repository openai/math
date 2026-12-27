module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Behavior.Travel
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory InnerProductSpace Filter Real Asymptotics Laplacian Function Metric Set
open scoped Topology ContDiff

noncomputable section

open BSD.P3.Potential
namespace BSD.P5.Behavior

open BSDSpec.Track
namespace FiniteGrowth

variable {P : ℂ → ℝ} (h : FiniteGrowth P)
variable {x z w : ℂ} {k n : ℕ} {R : ℝ}

open BSDSpec.P5 (initial)
open scoped ComplexOrder
variable {r : ℕ} {L : ℂ → ℂ} {a b d : ℝ}

lemma conjugate {s : Set ℂ} (ho : IsOpen s) (hc : Convex ℝ s)
    (hp : HarmonicOnNhd P s) (hx : x ∈ s) :
    ∃ g, AnalyticOnNhd ℂ g s ∧ g x = (P x : ℂ) ∧ ∀ z ∈ s, (g z).re = P z := by
  have ha : AnalyticOnNhd ℂ (twPartial P) s :=
    fun z hz => HarmonicAt.analyticAt_complex_partial (hp z hz)
  obtain ⟨f,hf⟩ := hc.exists_forall_hasDerivWithinAt ha.differentiableOn
  let g (z) := f z - f x + P x
  have gd (z) (hz : z ∈ s) : HasDerivAt g (twPartial P z) z :=
    (((hf z hz).hasDerivAt (ho.mem_nhds hz)).sub_const _).add_const _
  have hg : AnalyticOnNhd ℂ g s :=
    DifferentiableOn.analyticOnNhd
      (fun z hz => (gd z hz).differentiableAt.differentiableWithinAt) ho
  have hr : HarmonicOnNhd (fun z => (g z).re) s :=
    fun z hz => (hg z hz).harmonicAt_re
  have diff {u : ℂ → ℝ} (h : HarmonicOnNhd u s) : DifferentiableOn ℝ u s :=
    fun z hz => ((h z hz).1.differentiableAt (by decide)).differentiableWithinAt
  refine ⟨g,hg,by simp [g],fun z hz => hc.eqOn_of_fderivWithin_eq (𝕜 := ℝ)
    (diff hr) (diff hp) ho.uniqueDiffOn ?_ hx (by simp [g]) hz⟩
  intro z hz
  rw [fderivWithin_of_isOpen ho hz, fderivWithin_of_isOpen ho hz]
  have e := Complex.ext_iff.mp (twPartial_eq_deriv (gd z hz))
  simp [twPartial] at e
  ext w
  rw [show w = w.re • (1:ℂ) + w.im • Complex.I by simp [Complex.real_smul]]
  rw [map_add,map_add,map_smul,map_smul,map_smul,map_smul,e.1,e.2]

def lane (d : ℝ) : Set ℂ :=
  {z | -d < z.re ∧ |z.im| < d}

lemma lane_open (d) : IsOpen (lane d) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_im.abs continuous_const)

lemma lane_convex (d) : Convex ℝ (lane d) := by
  simp only [lane,abs_lt]
  exact (convex_halfSpace_re_gt _).inter
    ((convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _))

lemma lane_real (hd : 0 < d) (hb : 0 ≤ b) : (b:ℂ) ∈ lane d := by
  simpa [lane] using And.intro ((neg_neg_of_pos hd).trans_le hb) hd

lemma unit_initial (hl : UnitOn L initial) (hm : EqOn (regular P) (logModulus L) initial)
    (hz : z ∈ initial) : UnitGerm (regular P) L z := by
  refine ⟨hl.1 _ hz,?_⟩
  filter_upwards [(Chart.isOpen_half _).mem_nhds hz] with w hw
  rw [hm hw, logModulus, exp_log (norm_pos_iff.mpr (hl.2 _ hw))]

def cuts (P : ℂ → ℝ) (s : Finset ℝ) (z : ℂ) :=
  ∑ b ∈ s, residue P b * log ‖z-b‖

structure Tube (P : ℂ → ℝ) (L : ℂ → ℂ) (a : ℝ) (r : ℕ) where
  half : 1/2 < a
  positive : RayPositive L
  unit : ∀ z ∈ initial, UnitGerm (regular P) L z
  s : Finset ℝ
  mem (b : ℝ) : b ∈ s ↔ b ∈ Ioc (0:ℝ) (1/2) ∧ residue P b ≠ 0
  d : ℝ
  width : 0 < d
  clear : ∀ z ∈ lane d, residue P z ≠ 0 → z.im = 0
  g : ℂ → ℂ
  analytic : AnalyticOnNhd ℂ g (lane d)
  normed : g a = ((g a).re:ℂ)
  eqn : ∀ z ∈ lane d, regular P z = (g z).re + r * log ‖z‖ + cuts P s z

include h in
lemma tube_exists (hl : UnitOn L initial) (hm : EqOn (regular P) (logModulus L) initial)
    (hp : RayPositive L) (ha : 1/2 < a) (hr : residue P 0 = r) :
    Nonempty (Tube P L a r) := by
  have hf : {b : ℝ | b ∈ Ioc (0:ℝ) (1/2) ∧ residue P b ≠ 0}.Finite := by
    refine Set.Finite.of_finite_image ?_ Complex.ofReal_injective.injOn
    apply (h.cubic.finite_inter (isCompact_closedBall 0 (1/2))).subset
    rintro _ ⟨b,⟨⟨hb,hb'⟩,hw⟩,rfl⟩
    exact ⟨by simpa [abs_of_pos hb] using hb',hw⟩
  let s := hf.toFinset
  let t := insert 0 (s.image Complex.ofReal)
  have : ∀ᶠ d in 𝓝 (0:ℝ), ∀ z ∈ h.atoms 2, z ∈ lane d → z.im = 0 ∧ 0 ≤ z.re := by
    rw [eventually_all_finset]
    intro z _
    by_cases hi : z.im = 0
    · rcases le_or_gt 0 z.re with hz|hz
      · exact Eventually.of_forall fun _ _ => ⟨hi,hz⟩
      · filter_upwards [gt_mem_nhds (neg_pos.mpr hz)] with d hd hz'
        exact ((not_lt.mpr (le_of_lt hd)) (by linarith [hz'.1])).elim
    · filter_upwards [gt_mem_nhds (abs_pos.mpr hi)] with d hd hz
      exact (hz.2.not_ge (le_of_lt hd)).elim
  obtain ⟨d,⟨hd,hd'⟩,hc⟩ := (Eventually.and (Ioo_mem_nhdsGT zero_lt_one)
    (this.filter_mono nhdsWithin_le_nhds)).exists
  have cover (z) (hz : z ∈ lane d) (hb : residue P z ≠ 0) : z.im = 0 ∧ z ∈ t := by
    have hr : z.re ≤ 1/2 :=
      le_of_not_gt fun hz => hb (residue_of_unit h.atomic (unit_initial hl hm hz))
    have hn : ‖z‖ ≤ 2 := by
      refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
      cases abs_cases z.re <;> linarith [hz.1,hz.2]
    obtain ⟨hi,hz'⟩ := hc z (h.mem_atoms.mpr ⟨hn,hb⟩) hz
    refine ⟨hi, Finset.mem_insert.mpr ?_⟩
    rcases hz'.eq_or_lt with he|he
    · exact .inl (Complex.ext he.symm hi)
    have e : (z.re : ℂ) = z := Complex.ext rfl hi.symm
    exact .inr (Finset.mem_image.mpr ⟨_, hf.mem_toFinset.mpr ⟨⟨he,hr⟩,by rwa [e]⟩,e⟩)
  have hh : HarmonicOnNhd (peel P t) (lane d) :=
    fun z hz => peel_harmonicAt h.atomic fun hb => (cover z hz hb).2
  obtain ⟨g,hg,hg0,hg'⟩ := conjugate (lane_open d) (lane_convex d) hh
    (lane_real hd (by linarith : 0 ≤ a))
  refine ⟨ha,hp,fun _ => unit_initial hl hm,s,fun _ => hf.mem_toFinset,d,hd,
    fun z hz hb => (cover z hz hb).1,g,hg,by simp [hg0],fun z hz => ?_⟩
  have h0 : 0 ∉ s.image Complex.ofReal := by simp [s]
  rw [hg' z hz,peel,Finset.sum_insert h0,sub_zero,hr,
    Finset.sum_image Complex.ofReal_injective.injOn,cuts]
  ring

namespace Tube

variable (T : Tube P L a r)

include T in
lemma apos : 0 < a := by linarith [T.half]

def highLog (z : ℂ) :=
  Complex.log (-Complex.I * z) + π/2 * Complex.I

lemma highLog_re (z) : (highLog z).re = log ‖z‖ := by
  simp [highLog,Complex.log_re]

lemma highLog_pos (hb : 0 < b) : highLog b = (log b : ℂ) := by
  rw [highLog,Complex.log_mul_ofReal _ hb _ (by simp),Complex.log_neg_I]
  ring

lemma highLog_neg (hb : 0 < b) : highLog (-b) = log b + π * Complex.I := by
  rw [highLog, neg_mul_neg,Complex.log_mul_ofReal _ hb _ (by simp),Complex.log_I]
  ring

def swirl (z : ℂ) := ∑ b ∈ T.s, (residue P b : ℂ) * highLog (z-b)

def u (z : ℂ) := Complex.exp (T.g z + T.swirl z)

def f (z : ℂ) := z^r * T.u z

lemma swirl_re (z) : (T.swirl z).re = cuts P T.s z := by
  simp [swirl,cuts,Complex.re_sum,highLog_re]

lemma u_analytic (hz : z ∈ lane T.d)
    (hc : ∀ b ∈ T.s, 0 < z.im ∨ z.re ≠ b) :
    AnalyticAt ℂ T.u z := by
  unfold u swirl highLog
  refine ((T.analytic _ hz).add (Finset.analyticAt_fun_sum _ fun b hb => ?_)).cexp
  have h : -Complex.I * (z-b) ∈ Complex.slitPlane := by
    simpa [Complex.mem_slitPlane_iff,sub_eq_zero,eq_comm] using hc b hb
  fun_prop

lemma f_analytic (hz : z ∈ lane T.d) (hc : ∀ b ∈ T.s, 0 < z.im ∨ z.re ≠ b) :
    AnalyticAt ℂ T.f z :=
  (analyticAt_id.pow _).mul (T.u_analytic hz hc)

lemma initial_analytic : AnalyticOnNhd ℂ T.f (lane T.d ∩ initial) :=
  fun _ hz => T.f_analytic hz.1 fun b hb =>
    .inr (ne_of_gt (((T.mem b).mp hb).1.2.trans_lt hz.2))

lemma home : (a:ℂ) ∈ lane T.d ∩ initial :=
  ⟨lane_real T.width T.apos.le,T.half⟩

lemma f_unit : UnitGerm (regular P) T.f a := by
  refine ⟨T.initial_analytic _ T.home,?_⟩
  filter_upwards [(lane_open _).mem_nhds T.home.1,
    eventually_ne_nhds (show (a:ℂ) ≠ 0 by exact_mod_cast T.apos.ne')] with z hz hne
  rw [f,u,norm_mul,norm_pow,Complex.norm_exp,Complex.add_re,T.swirl_re,T.eqn _ hz,
    exp_add, exp_add, exp_add, exp_nat_mul, exp_log (norm_pos_iff.mpr hne)]
  ring

lemma real_test {y : ℝ} (hy : 1/2 < y) :
    T.f y = L y ↔ Complex.exp (T.g y) = Complex.exp ((T.g y).re : ℂ) := by
  have e : (‖L y‖ : ℂ) = L y := by
    have hp := T.positive y hy
    have : ((L y).re:ℂ) = L y := Complex.ext rfl hp.2
    nth_rw 1 [← this]
    rw [Complex.norm_of_nonneg hp.1.le,this]
  have hs : T.swirl y = (cuts P T.s y : ℂ) := by
    rw [swirl,cuts,Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hd := sub_pos.mpr (((T.mem b).mp hb).1.2.trans_lt hy)
    rw [← Complex.ofReal_sub,highLog_pos hd,Complex.norm_of_nonneg hd.le,Complex.ofReal_mul]
  have yp : 0 < y := by linarith
  rw [f,u,hs,Complex.exp_add,← e,(T.unit y hy).2.self_of_nhds,
    T.eqn _ (lane_real T.width yp.le),exp_add,exp_add,exp_nat_mul,Complex.norm_of_nonneg yp.le,
    exp_log yp]
  rw [Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_exp,
    Complex.ofReal_exp,← mul_assoc,mul_left_inj' (Complex.exp_ne_zero _),
    mul_comm,mul_left_inj' (pow_ne_zero _ (by exact_mod_cast yp.ne'))]

lemma start (ha : Atomic P) : T.f =ᶠ[𝓝 (a:ℂ)] L := by
  have hg := T.unit _ T.home.2
  obtain ⟨c,_,e⟩ := (represents_of_unit ha T.f_unit).phase (represents_of_unit ha hg) ha
  have : c = 1 := by
    apply mul_right_cancel₀ (unit_nonzero hg)
    rw [← e.eq_of_nhds, one_mul]
    exact (T.real_test T.half).mpr (congrArg Complex.exp T.normed)
  simpa [this] using e

/-- The peeled exponential is real-positive along the ray by analytic continuation
of a real-analytic identity from the initial segment. -/
lemma reflects (ha : Atomic P) :
    Complex.exp (T.g 0) = Complex.exp ((T.g 0).re : ℂ) := by
  have hg : AnalyticOnNhd ℝ (fun y : ℝ => T.g y) (Ici 0) :=
    fun _ hy => (T.analytic _ (lane_real T.width hy)).restrictScalars.comp
      (Complex.ofRealCLM.analyticAt _)
  have hf : AnalyticOnNhd ℝ (fun y : ℝ => Complex.exp (T.g y)) (Ici 0) :=
    fun y hy => analyticAt_cexp.restrictScalars.comp (hg y hy)
  have hf' : AnalyticOnNhd ℝ (fun y : ℝ => Complex.exp ((T.g y).re : ℂ)) (Ici 0) :=
    fun y hy => analyticAt_cexp.restrictScalars.comp
      ((Complex.ofRealCLM.analyticAt _).comp ((Complex.reCLM.analyticAt _).comp (hg y hy)))
  rw [← Complex.ofReal_zero]
  refine hf.eqOn_of_preconnected_of_eventuallyEq hf' isPreconnected_Ici
    (mem_Ici.mpr T.apos.le) ?_ self_mem_Ici
  filter_upwards [lt_mem_nhds T.half,
    Complex.continuous_ofReal.continuousAt.eventually (T.start ha)] with y hy he
  exact (T.real_test hy).mp he

lemma center : 0 ∈ lane T.d := by simpa using lane_real T.width (le_refl 0)

lemma ray_sum :
    (∑ᶠ y ∈ Ioc (0:ℝ) (1/2), residue P y) = ∑ b ∈ T.s, residue P b := by
  have e : Ioc (0:ℝ) (1/2) ∩ support (fun y : ℝ => residue P y) = T.s :=
    Set.ext fun b => (T.mem b).symm
  have h := e.symm ▸ T.s.finite_toSet
  rw [finsum_mem_eq_sum _ h,show h.toFinset = T.s by simpa [← Finset.coe_inj] using e]

lemma leads (ha : Atomic P) : Leads r T.f (upper (regular P) (residue P)) := by
  have hs : T.swirl 0 =
      cuts P T.s 0 + ((∑ b ∈ T.s, residue P b : ℝ) : ℂ) * (π * Complex.I) := by
    rw [swirl,cuts,Complex.ofReal_sum,Complex.ofReal_sum,Finset.sum_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hp := ((T.mem b).mp hb).1.1
    rw [zero_sub, highLog_neg hp, norm_neg,Complex.norm_of_nonneg hp.le,mul_add,
      Complex.ofReal_mul]
  rw [upper,T.ray_sum]
  refine ⟨mul_ne_zero (by simp) (turn_ne _), T.u, T.u_analytic T.center
    (fun b hb => .inr (((T.mem b).mp hb).1.1).ne), ?_, EventuallyEq.rfl⟩
  rw [u, hs, turn, Complex.ofReal_exp, T.eqn 0 T.center, norm_zero, log_zero, mul_zero,
    add_zero, Complex.exp_add, T.reflects ha, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

open scoped unitInterval

lemma detour {γ : Path (a:ℂ) 0} (ha : Atomic P) (hγ : Detour (residue P) T.d γ) :
    Drive L γ T.f := by
  refine (Drive.single fun t => ?_).congr₁ (T.start ha)
  obtain ⟨hr,⟨hi,hi'⟩,hb⟩ := hγ t
  refine T.f_analytic ⟨by linarith [T.width],by rwa [abs_of_nonneg hi]⟩ ?_
  intro b hs
  obtain ⟨⟨hp,_⟩,hn⟩ := (T.mem b).mp hs
  rcases hi.lt_or_eq with hi|hi
  · exact .inl hi
  right
  intro he
  by_cases ht : t = 1
  · rw [ht,γ.target] at he
    exact hp.ne he
  exact hn ((show γ t = (b:ℂ) from Complex.ext he hi.symm) ▸ hb ht)

lemma detour_exists (ha : Atomic P) : ∃ γ : Path (a:ℂ) 0, Detour (residue P) T.d γ := by
  let g (t : I) := T.d * t * (1-t)
  have hr (t : I) : 0 ≤ a * (1-t) :=
    mul_nonneg T.apos.le (sub_nonneg.mpr t.prop.2)
  have hi (t : I) : g t ∈ Ico 0 T.d := by
    refine ⟨mul_nonneg (mul_nonneg T.width.le t.prop.1) (sub_nonneg.mpr t.prop.2),?_⟩
    unfold g
    rw [mul_assoc]
    nth_rw 2 [← mul_one T.d]
    exact (mul_lt_mul_iff_right₀ T.width).mpr (by nlinarith [sq_nonneg ((t:ℝ)-1/2)])
  let γ : Path (a:ℂ) 0 := ⟨⟨fun t => Complex.equivRealProdCLM.symm (a * (1-t),g t),
    by unfold g; fun_prop⟩, by apply Complex.ext <;> simp [g], by simp [g]⟩
  refine ⟨γ, fun t => ⟨hr t, hi t, fun ht => ?_⟩⟩
  by_cases h0 : t = 0
  · rw [h0,γ.source]
    exact residue_of_unit ha (T.unit _ T.home.2)
  have hγ : γ t ∈ lane T.d := ⟨(neg_neg_of_pos T.width).trans_le (hr t),
    (abs_of_nonneg (hi t).1).trans_lt (hi t).2⟩
  by_contra hn
  have hg : g t ≠ 0 := mul_ne_zero (mul_ne_zero T.width.ne' (fun e => h0 (Subtype.ext e)))
    (sub_ne_zero.mpr fun e => ht (Subtype.ext e.symm))
  exact hg (T.clear _ hγ hn)

include T in
lemma intact (ha : Atomic P) (hem : ∀ b ∈ Ioc (0:ℝ) (1/2), residue P b = 0) :
    ∃ F, AnalyticOnNhd ℂ F (initial ∪ {z | z.im = 0 ∧ 0 ≤ z.re}) ∧
      EqOn F L initial ∧ Leads r F (exp (regular P 0)) := by
  have empty (b) : b ∉ T.s :=
    fun hb => (((T.mem b).mp hb).2) (hem b (((T.mem b).mp hb).1))
  classical
  let F (z : ℂ) := if z ∈ initial then L z else T.f z
  have i : EqOn F L initial := fun _ hz => _root_.ite_eq_left hz
  have j : EqOn F T.f (lane T.d) := by
    intro z hz
    by_cases hi : z ∈ initial
    · rw [i hi]
      exact (T.initial_analytic.eqOn_of_preconnected_of_eventuallyEq
        (fun w hw => (T.unit w hw.2).1)
        ((lane_convex _).inter (convex_halfSpace_re_gt _)).isPreconnected
        T.home (T.start ha) ⟨hz,hi⟩).symm
    exact _root_.ite_eq_right hi
  refine ⟨F,?_,i,?_⟩
  · rintro z (hz | ⟨hi,hr⟩)
    · exact (T.unit _ hz).1.congr (i.symm.eventuallyEq_of_mem
        ((Chart.isOpen_half _).mem_nhds hz))
    have hz : z ∈ lane T.d :=
      ⟨(neg_neg_of_pos T.width).trans_le hr,by rw [hi,abs_zero]; exact T.width⟩
    exact (T.f_analytic hz (fun b hb => (empty b hb).elim)).congr
      (j.symm.eventuallyEq_of_mem ((lane_open _).mem_nhds hz))
  have hu := T.leads ha
  rw [upper,T.ray_sum,Finset.eq_empty_iff_forall_notMem.mpr empty,Finset.sum_empty,
    zero_div,turn_zero,mul_one] at hu
  obtain ⟨ne,u,h1,h2,h3⟩ := hu
  exact ⟨ne,u,h1,h2,(j.eventuallyEq_of_mem ((lane_open _).mem_nhds T.center)).trans h3⟩

end Tube

lemma leads_scale {f g : ℂ → ℂ} {c : ℂ} (u : ℂˣ) (hg : Leads r g c)
    (he : f =ᶠ[𝓝 0] fun z => (u : ℂ) * g z) :
    Leads r f ((u:ℂ) * c) := by
  obtain ⟨ne,_,ha,rfl,h⟩ := hg
  refine ⟨mul_ne_zero (Units.ne_zero u) ne,_,analyticAt_const.mul ha,rfl,he.trans ?_⟩
  filter_upwards [h] with z hz
  rw [hz,mul_left_comm,Pi.mul_apply]

include h in
lemma phase (hl : UnitOn L initial) (hm : EqOn (regular P) (logModulus L) initial)
    (hp : RayPositive L) (hr : residue P 0 = r) (ha : 1/2 < a) :
    Phase (regular P) (residue P) L r a := by
  obtain ⟨T⟩ := h.tube_exists hl hm hp ha hr
  have hu := T.unit _ T.home.2
  have hc := T.leads h.atomic
  obtain ⟨δ,hδ⟩ := T.detour_exists h.atomic
  have hd := T.detour h.atomic hδ
  refine ⟨⟨_, T.width, ⟨δ,hδ⟩, ?_⟩,?_,?_,T.intact h.atomic⟩
  · intro γ hγ
    obtain ⟨F,hF,e⟩ := T.detour h.atomic hγ
    exact ⟨F, branch_iff.mp hF, by simpa using leads_scale (f := F 1) 1 hc (by simpa)⟩
  · intro γ F hF
    obtain ⟨u,hu,e⟩ := h.compare hu (branch_iff.mpr hF).drive hd
    exact ⟨u,hu,leads_scale u hc e⟩
  · intro u eu
    obtain ⟨γ,hγ,hg⟩ := h.loop hu eu
    obtain ⟨F,hF,e⟩ := hg.trans (hd.scale _)
    refine ⟨_,F,fun t ht => ?_, branch_iff.mp hF, leads_scale u hc e⟩
    rw [Path.trans_apply]
    split
    · exact hγ _
    · apply (hδ _).2.2
      intro he
      have : 2 * (t:ℝ)-1 = 1 := congrArg Subtype.val he
      exact ht (Subtype.ext (show (t:ℝ) = 1 by linarith))

end FiniteGrowth
end BSD.P5.Behavior

end
end OAI.NumberTheory.BirchSwinnertonDyer
