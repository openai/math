module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Behavior.Arithmetic.Arithmetic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Behavior.Lines.Lines
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Behavior.Zeta.Zeta
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Projected


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory InnerProductSpace Filter Real Asymptotics Laplacian Function Metric Set
open scoped Topology ContDiff

noncomputable section

open BSD.P3.Potential
namespace BSD.P5.Behavior

open BSDSpec BSDSpec.Track Common
open BSDSpec.P5 (initial right centered)
open FiniteGrowth (open_initial Decay)
open Abelian
open scoped TensorProduct
namespace Arithmetic

variable {K : Type} [Field K] [NumberField K] {D : EulerProduct K} {d : ℕ} {z : ℂ}

lemma onward : Continues := by
  intro A e he
  obtain ⟨_,h⟩ := BSD.P7.projected_log A e he
  obtain ⟨_,ha,hn,hm⟩ := h.exists_extension
  exact ⟨_,⟨ha,hn⟩,fun z hz => (hm z hz).symm⟩

lemma overlap : initial ⊆ right :=
  fun _ hz => (show (0:ℝ) < -1/2 + 1 by norm_num).trans (hp hz)

lemma further_log {E : Euler Nat.Primes} (h : E.Good (-1/2)) (he : Further E.L) :
    ∃ g, AnalyticOnNhd ℂ g right ∧ EqOn g E.logL initial := by
  obtain ⟨f,⟨ha,hn⟩,hm⟩ := he
  have hd : AnalyticOnNhd ℂ (logDeriv f) right :=
    fun z hz => (ha z hz).deriv.div (ha z hz) (hn z hz)
  have hc : Convex ℝ right := convex_halfSpace_re_gt _
  have ho : IsOpen right := isOpen_lt continuous_const Complex.continuous_re
  obtain ⟨u,hu⟩ := hc.exists_forall_hasDerivWithinAt hd.differentiableOn
  let g z := u z - u 1 + E.logL 1
  have hg z (hz : z ∈ right) : HasDerivAt g (logDeriv f z) z :=
    (((hu z hz).hasDerivAt (ho.mem_nhds hz)).sub_const _).add_const _
  have hd : DifferentiableOn ℂ g right :=
    fun z hz => (hg z hz).differentiableAt.differentiableWithinAt
  refine ⟨g,hd.analyticOnNhd ho,open_initial.eqOn_of_deriv_eq
    (convex_halfSpace_re_gt _).isPreconnected (hd.mono overlap)
    (fun z hz => (h.analyticAt_logL (hp hz)).differentiableAt.differentiableWithinAt)
    ?_ (show (1:ℂ) ∈ initial by norm_num [initial]) (by simp [g])⟩
  intro z hz
  rw [(hg z (overlap hz)).deriv,← h.logDeriv_L (hp hz)]
  simp only [logDeriv,Pi.div_apply,hm hz,(hm.eventuallyEq_of_mem
    (open_initial.mem_nhds hz)).deriv_eq]

lemma induced [Places K] {E : Euler (FPlace K)} (h : Source E d) :
    ∃ ℓ : Nat.Primes, ∀ p : Nat.Primes, ℓ ≠ p →
      (E.induce ℚ p).natDegree ≤ d * Module.finrank ℚ K := by
  classical
  obtain ⟨ℓ,hd⟩ := h.degree
  refine ⟨ℓ,fun p hp => ?_⟩
  let s := {v : FPlace K | ℓ = v.p}
  have eq : E.induce ℚ p = (E.without s).induce ℚ p := by
    refine Finset.prod_congr rfl ?_
    rintro ⟨v,hv⟩ -
    have : v.p = p := v.below_rat.symm.trans hv
    rw [Euler.without_apply,ite_eq_right (by simpa [s,this])]
  rw [eq]
  apply Euler.natDegree_induce_le
  intro v
  rw [Euler.without_apply]
  split
  · simp
  · exact hd v ‹v ∉ s›

lemma continuation (h : Eligible D d) :
    ∃ g, AnalyticOnNhd ℂ g right ∧ EqOn (fun z => Complex.exp (g z)) (centered D) initial ∧
      EqOn (fun z => (g z).re) (logModulus (centered D)) initial ∧
      Tendsto (fun x : ℝ => g x) atTop (𝓝 0) ∧
      ∀ Q, EqOn (deriv g) Q right → Lines.Absolute g Q (d * Module.finrank ℚ K) := by
  obtain ⟨_,E,rfl,s⟩ := select h
  rw [center]
  have m := s.good.induce ℚ
  have e : EqOn (E.induce ℚ).L E.L initial := fun _ hz => s.good.L_induce ℚ (hp hz)
  obtain ⟨_,hu,he⟩ := s.further onward
  obtain ⟨g,ha,hm⟩ := further_log m ⟨_,hu,e.trans he⟩
  have he' : EqOn (fun z => Complex.exp (g z)) E.L initial := by
    intro z hz
    dsimp only
    rw [hm hz,m.exp_logL (hp hz),e hz]
  refine ⟨g,ha,he',fun z hz => ?_,m.tendsto_logL_real.congr' ?_,fun Q hQ => ?_⟩
  · rw [logModulus,← he' hz,Complex.norm_exp,log_exp]
  · filter_upwards [eventually_gt_atTop ((1:ℝ)/2)] with x hx
    exact hm.symm hx
  · obtain ⟨_,hd⟩ := induced s
    obtain ⟨C,hc,hC⟩ := Zeta.bounds m hd
    refine ⟨C,hc,fun U hU z hz => ?_⟩
    have hx : z ∈ initial := lt_of_lt_of_le (lt_add_of_pos_right _ (by positivity)) hz
    rw [hm hx,← hQ (overlap hx),(hm.eventuallyEq_of_mem (open_initial.mem_nhds hx)).deriv_eq]
    exact hC U hU z hz

lemma farther_le : space ≤ farther := by
  apply Submodule.span_le.mpr
  rintro _ ⟨_,_,_,_,_,h,rfl⟩
  obtain ⟨_,ha,_,he,_⟩ := continuation h
  exact ⟨_,ha,he⟩

theorem addendum : RightGrowth where
  support hs p z hz := by
    obtain ⟨_,ha,he⟩ := farther_le hs
    exact (profile_right p ha he hz).1
  estimate {K} _ _ {D d v b} h p := by
    obtain ⟨g,ha,hex,he,ht,hb⟩ := continuation h
    have eq : EqOn (deriv g) (dLog v b) right := fun _ hz => (profile_right p ha he hz).2.2
    exact ⟨g,ha,hex,fun _ hz => (profile_right p ha he hz).2.1,eq,ht,
      Lines.estimates (factorization.facts (in_space h) p).geometry (hb _ eq) ha eq⟩

end Arithmetic
end BSD.P5.Behavior

end
end OAI.NumberTheory.BirchSwinnertonDyer
