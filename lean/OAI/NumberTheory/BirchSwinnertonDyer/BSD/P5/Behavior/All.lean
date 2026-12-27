module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Behavior.FiniteGrowth.Products
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Behavior.Branch


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory InnerProductSpace Filter Real Asymptotics Laplacian Function Metric Set
open scoped Topology ContDiff

noncomputable section

open BSD.P3.Potential
namespace BSD.P5.Behavior

variable {P : ℂ → ℝ} {L G : ℂ → ℂ} {ρ : ℝ} {r : ℕ} {B : ℝ} {z : ℂ}

private lemma near_re (hz : ρ < z.re) : ∀ᶠ w in 𝓝 z, ρ < w.re :=
  Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hz)

private lemma identity {s : Set ℂ} (hs : IsPreconnected s) {z w : ℂ} {F G : ℂ → ℂ}
    (hf : MeromorphicOn F s) (hg : MeromorphicOn G s)
    (hz : z ∈ s) (he : F =ᶠ[𝓝[≠] z] G) (hw : w ∈ s) :
    F =ᶠ[𝓝[≠] w] G := by
  have e : meromorphicOrderAt (F-G) z = ⊤ :=
    meromorphicOrderAt_eq_top_iff.mpr (he.mono fun _ h => sub_eq_zero.mpr h)
  have e' : meromorphicOrderAt (F-G) w = ⊤ := by
    by_contra h
    exact (hf.sub hg).meromorphicOrderAt_ne_top_of_isPreconnected hs hw hz h e
  exact (meromorphicOrderAt_eq_top_iff.mp e').mono fun _ h => sub_eq_zero.mp h

open BSDSpec.Track FiniteGrowth

variable {U V u : ℂ → ℂ} {n : ℕ}

lemma Represents.pow (h : Represents P u z) (n : ℕ) :
    Represents ((n:ℝ) • P) (u^n) z := by
  refine ⟨h.analytic.pow _, h.nonzero.mono (fun _ hw => pow_ne_zero n hw), ?_⟩
  filter_upwards [h.germ] with w hw
  simp [hw, norm_pow, log_pow]

lemma Represents.order_pow (h : Represents P u z) (ha : Atomic P)
    (hg : Meromorphic G) (he : G =ᶠ[𝓝[≠] z] u ^ n) (w : ℂ) :
    meromorphicOrderAt G w ≠ ⊤ ∧
    n * residue P w = (meromorphicOrderAt G w).untop₀ := by
  have hn : meromorphicOrderAt G z ≠ ⊤ := by
    rw [Ne, meromorphicOrderAt_eq_top_iff]
    intro hh
    obtain ⟨_,h1,h2⟩ := ((h.pow n).nonzero.and (he.symm.trans hh)).exists
    exact h1 h2
  refine ⟨hg.meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
    isPreconnected_univ (mem_univ z) (mem_univ w) hn, ?_⟩
  -- Compare logarithmic derivatives.
  let T := (n:ℝ) • P
  let S z := log ‖G z‖
  have t : Atomic T := ha.smul _
  have s : Atomic S := atomicOn_log_norm hg.meromorphicOn
  have e : Q T =ᶠ[𝓝[≠] w] Q S := by
    apply identity isPreconnected_univ (Q_meromorphicOn t) (Q_meromorphicOn s)
      (mem_univ z) _ (mem_univ w)
    have h₀ : T =ᶠ[𝓝 z ⊓ ae volume] S :=
      (h.pow n).germ.trans ((he.symm.fun_comp (fun a => log ‖a‖)).filter_mono
        (nhds_ae_le_nhdsNE z))
    obtain ⟨v,hz,hv,h₀⟩ := germ_iff.mp h₀
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hv.mem_nhds hz)] with y hy
    exact Q_congr (t.at_point y) (h₀.germ hv hy)
  have r : (residue T w : ℂ) = residue S w := tendsto_nhds_unique
    ((Q_tendsto (t.at_point w)).congr' (.mul (.refl _ _) e))
    (Q_tendsto (s.at_point w))
  rw [← (ha.at_point w).residue_smul, ← residue_log_norm (hg w)]
  exact Complex.ofReal_injective r

lemma Represents.integral (h : Represents P u z) (ha : Atomic P)
    (hg : Meromorphic G) (he : G =ᶠ[𝓝[≠] z] u ^ n) :
    IntegralAtoms (residue P) n :=
  fun w => ⟨_,(h.order_pow ha hg he w).2⟩

lemma FiniteGrowth.Presents.phase (p : Presents P n U V)
    (h : Represents P u z) (ha : Atomic P) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ (fun w => c * U w / V w) =ᶠ[𝓝[≠] z] u ^ n := by
  have hv : ∀ᶠ w in 𝓝[≠] z, V w ≠ 0 := by
    refine (p.bottom z trivial).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun e => ?_
    obtain ⟨x,hx⟩ := p.nonzero
    exact hx (p.bottom.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (mem_univ z) e (mem_univ x))
  let F := u ^ n * V
  have hf : ∀ᶠ w in 𝓝[≠] z, F w ≠ 0 := by
    filter_upwards [(h.pow n).nonzero,hv] with w hw hv using mul_ne_zero hw hv
  have norm_eq : ∀ᶠ w in 𝓝[≠] z, ‖U w‖ = ‖F w‖ := by
    have z0 : ∀ᶠ w in 𝓝[≠] z, w ≠ 0 := by
      by_cases e : z = 0
      · rw [e]; exact self_mem_nhdsWithin
      exact eventually_ne_nhdsWithin e
    filter_upwards [(ha.at_point z).eventually_residue,z0,h.nonzero,
      (h.eventually ha).filter_mono nhdsWithin_le_nhds] with w hr hw hn h
    unfold F
    rw [p.relation w hw hr, Pi.mul_apply, norm_mul, Pi.pow_apply,
      norm_pow, h.norm hn, exp_nat_mul]
  let T y := log ‖U y‖
  have ht : Atomic T := atomicOn_log_norm p.top.meromorphicOn
  have rep : Represents T F z := by
    refine ⟨(h.analytic.pow _).mul (p.bottom z trivial), hf, ?_⟩
    filter_upwards [norm_eq.filter_mono (nhds_ae_le_nhdsNE z)] with w he using congrArg log he
  have base : Represents T U z := by
    refine ⟨p.top z trivial, ?_, .rfl⟩
    filter_upwards [norm_eq,hf] with w he hn
    rwa [← norm_ne_zero_iff, he, norm_ne_zero_iff]
  obtain ⟨c,hc,h₀⟩ := rep.phase base ht
  refine ⟨c,hc,?_⟩
  filter_upwards [h₀.filter_mono nhdsWithin_le_nhds,hv] with w he hn
  exact (div_eq_iff hn).mpr he.symm

lemma FiniteGrowth.Presents.meromorphic (p : Presents P n U V) (c : ℂ) :
    Meromorphic (fun w => c * U w / V w) :=
  fun w => (analyticAt_const.mul (p.top w trivial)).meromorphicAt.div
    (p.bottom w trivial).meromorphicAt

lemma represents_of_unit (ha : Atomic P) (hu : UnitGerm (regular P) u z) :
    Represents P u z := by
  refine ⟨hu.1, ?_, ?_⟩
  · filter_upwards [hu.2.filter_mono nhdsWithin_le_nhds] with w hw
    rw [← norm_pos_iff,hw]
    exact exp_pos _
  · filter_upwards [(ha.at_point z).germ_regular, hu.2.filter_mono inf_le_left] with w hw he
    rw [he,log_exp,hw]

lemma FiniteGrowth.powers (hg : FiniteGrowth P)
    (rad : ∀ α : ℝ, 0 ≤ α → Sloped (residue P) α → hg.Radial ⌊α⌋₊) (m : ℕ) :
    Powers (regular P) (residue P) m where
  criterion u x hu := by
    have r := represents_of_unit hg.atomic hu
    constructor
    · rintro ⟨G,hG,e⟩
      exact r.integral hg.atomic hG e
    · intro hi
      obtain ⟨f,g,p,_⟩ := hg.products hg.radial_base hi
      obtain ⟨c,_,he⟩ := p.phase r hg.atomic
      exact ⟨_,p.meromorphic c,he⟩
  quotient hi := by
    obtain ⟨f,g,p,hf,hg'⟩ := hg.products_all rad hi
    exact ⟨_,_,hf,hg',p.nonzero, fun _ _ hu =>
      p.phase (represents_of_unit hg.atomic hu) hg.atomic⟩

namespace Base

variable (h : Base P L ρ r B)

include h

lemma integral_pow {m : ℕ} (hext : IsExtension (L ^ m) ρ G) :
    IntegralAtoms (residue P) m := by
  let x : ℂ := ↑(ρ+1)
  have hx : ρ < x.re := by simp [x]
  exact (h.represents hx).integral h.atomic hext.1
    (((near_re hx).filter_mono nhdsWithin_le_nhds).mono (fun _ hw => hext.2 hw))

lemma extend (hg : FiniteGrowth P) (m : ℕ) (hi : IntegralAtoms (residue P) m) :
    ∃ H, IsExtension (L ^ m) ρ H ∧
      ∀ H', IsExtension (L ^ m) ρ H' → QuadraticQuotient H' := by
  let z : ℂ := ↑(ρ+1)
  have zr : ρ < z.re := by simp [z]
  obtain ⟨f,g,p,b⟩ := hg.products hg.radial_base hi
  obtain ⟨bf,bg⟩ := b 2 (Or.inl ⟨rfl,rfl⟩)
  obtain ⟨c,hc,e⟩ := p.phase (h.represents zr) h.atomic
  let F (w : ℂ) := c * f w
  have germ : L^m =ᶠ[𝓝[≠] z] F/g := e.symm
  have q : Meromorphic (F/g) := p.meromorphic c
  let H := toMeromorphicNFOn (F/g) univ
  have nf : MeromorphicNFOn H univ := meromorphicNFOn_toMeromorphicNFOn _ _
  have hn (w) : H =ᶠ[𝓝[≠] w] F/g :=
    q.meromorphicOn.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ _)
  have hL : AnalyticOnNhd ℂ (L^m) {w | ρ < w.re} :=
    fun w hw => (h.analytic w hw).pow m
  refine ⟨H, ⟨fun w => nf.meromorphicOn w (mem_univ _), ?_⟩, ?_⟩
  · intro w hw
    have ew := identity (convex_halfSpace_gt Complex.reCLM.isLinear ρ).isPreconnected
      hL.meromorphicOn q.meromorphicOn (show z ∈ _ from zr)
      germ hw
    exact (((nf (mem_univ w)).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
      (hL w hw).meromorphicNFAt).mp ((hn w).trans ew.symm)).self_of_nhds
  · intro H' he
    have through : H' =ᶠ[𝓝[≠] z] F/g :=
      EventuallyEq.trans (((near_re zr).filter_mono nhdsWithin_le_nhds).mono
        (fun _ hw => he.2 hw)) germ
    have bF : Bound F 2 := bound_phase bf hc
    obtain ⟨A,a,hA⟩ := bound_pos bF
    obtain ⟨C,c,hC⟩ := bound_pos bg
    simp only [rpow_two] at hA hC
    refine ⟨F,g,max A C,analyticOnNhd_const.mul p.top,p.bottom,
      p.nonzero, fun w => identity isPreconnected_univ he.1.meromorphicOn
        q.meromorphicOn (mem_univ z) through (mem_univ w),
      by positivity, fun w => max_le ((hA w).trans ?_) ((hC w).trans ?_)⟩
    · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
    · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))

lemma global_proof (hg : FiniteGrowth P) : Global P L ρ r B where
  toBase := h
  toArriving := h.arriving_proof
  meromorphic := Q_meromorphic h.atomic
  eq_logDeriv := fun _ hz => h.logDeriv_eq hz
  simple := fun _ hz => Q_order (h.atomic.at_point _) (h.mem_poles.mp hz)
  limit := fun z => Q_tendsto (h.atomic.at_point z)
  poles_eq := h.poles_eq
  analytic_off := fun _ hz =>
    (Q_analyticAt_iff (h.atomic.at_point _)).mpr
      (by by_contra hr; exact hz (h.mem_poles.mpr hr))
  re_le := fun _ => h.re_le
  finite_translate := h.finite_translate
  characteristic := hg.characteristic_growth
  cubic := h.poles_eq.symm ▸ hg.cubic
  mass := hg.residue_mass h.atomic
  integrable := hg.Q_local
  mean := hg.mean
  continues_plane := h.continues_plane
  modulus := fun _ _ => h.modulus
  powers := by
    intro m _
    constructor
    · rintro ⟨_,hg⟩
      exact h.integral_pow hg
    · intro hi
      obtain ⟨H,e,_⟩ := h.extend hg m hi
      exact ⟨H,e⟩
  quotient := by
    intro m G _ he
    obtain ⟨_,_,hq⟩ := h.extend hg m (h.integral_pow he)
    exact hq _ he

end Base
end BSD.P5.Behavior

end
end OAI.NumberTheory.BirchSwinnertonDyer
