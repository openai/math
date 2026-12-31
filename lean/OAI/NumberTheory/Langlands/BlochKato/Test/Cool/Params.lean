module

public import OAI.NumberTheory.Langlands.BlochKato.Test.Cool.Mass

/-!
# Parameter stack in zero weight

Choose e small, amplitudes and temperatures, transfer rates, projection test level η,
then T huge to make tilt capacities easy; L (number of bins) last. The finite linear
program margin is written in polynomial inequalities in e.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Test

namespace Cool

open Filter Set
open scoped Topology

def loss (e : ℝ) := (1+e)*(1+20*e)

/-- Total charge budget. Main experiment uses surcharge k²(1+e)/e on Frobenius weight d;
all other runs have no charge. -/
def cost (k e : ℝ) :=
  k^2*(1+e) * (2*(1+e)+e^4) + e*(1+e+e^4)

/-- Wallet survives losses, in final aggregation. k main rate; d rate reimbursing D debt;
b rate on bridge band B. J final guarantee units for each band/axis. -/
@[mk_iff]
structure Margin (J k d b e : ℝ) : Prop where
  main : J ≤ k * (1 - e^3)
  taper : J ≤ k * (1 - 2*e^4)
  plateau : J + loss e * (b*(1+2*e^4)+e*(8+2*e^4)) ≤ k * (2-e^4)
  debt : (1+e)*k*(1+e^3) ≤ d * (1-2*e^4)
  bridge : J*e^3 + loss e * (d*(1+2*e+2*e^4) + 3*e*(15+2*e^4) + 2*k*e^3) ≤ b*(1-2*e^3)
  tail : J*e^2 + 240*e ≤ 1-2*e^4
  small : J*e^2 ≤ 1-2*e^3
  axis : J*e + 140*e^3 ≤ 1/2

variable {P : Type}

/-- Constants chosen before other scales. K final Win target; J absorbs stretching. -/
structure Amp where
  K : ℝ
  J : ℝ
  k : ℝ
  d : ℝ
  b : ℝ
  e : ℝ

structure Amp.Good (i : Input P) (u : Amp) : Prop where
  small : u.e ∈ Ioo 0 (1/100)
  K : 1 < u.K
  J : u.K < u.J
  k : u.k ∈ Icc 1 2
  d : u.d ∈ Icc 1 2
  b : u.b ∈ Icc 1 2
  cap : u.K * ((1 + u.e) * i.stretch u.e) ≤ u.J
  weight : 1+10*u.e < u.K
  cost : cost u.k u.e < u.K * i.rank
  margin : Margin u.J u.k u.d u.b u.e

/-- At e=0 the essential LP inequalities are strict for suitably spaced rates. -/
private theorem margin_near {J k d b : ℝ} (h₂ : J + b < 2*k)
    (h₃ : k < d) (h₄ : d < b) : ∀ᶠ e in 𝓝 0, Margin J k d b e := by
  have principle (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
      (h : f 0 < g 0) : ∀ᶠ x in 𝓝 0, f x ≤ g x :=
    ((hf.tendsto _).eventually_lt (hg.tendsto _) h).mono fun _ h => h.le
  simp only [margin_iff, loss, eventually_and]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals apply principle
  all_goals first | fun_prop | norm_num <;> linarith

private theorem amp_exists {i : Input P} (hi : i.Good) :
    ∃ u : Amp, u.Good i ∧ ∃ m : ℕ, 0 < m ∧ u.e * m = 1 := by
  have t : Tendsto (fun x : ℝ => x^2*2) (𝓝[>] 1) (𝓝 2) := by
    have h : Continuous (fun x : ℝ => x^2*2) := by fun_prop
    simpa using (h.tendsto 1).mono_left nhdsWithin_le_nhds
  obtain ⟨k,hcost,hk,hk'⟩ := ((t.eventually (gt_mem_nhds hi.two_lt)).and
    (Ioo_mem_nhdsGT (show (1:ℝ) < 2 by norm_num))).exists
  obtain ⟨J,hJ,hJ'⟩ := exists_between hk
  obtain ⟨K,hK,hK'⟩ := exists_between hJ
  obtain ⟨b,hb,hb'⟩ := exists_between (lt_min (show k < 2*k-J by linarith only [hJ']) hk')
  obtain ⟨d,hd,hd'⟩ := exists_between hb
  have cap : Tendsto (fun e => K * ((1 + e) * i.stretch e)) (𝓝[>] 0) (𝓝 K) := by
    have e := (show Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) from
      tendsto_id.mono_left nhdsWithin_le_nhds)
    simpa using ((e.const_add 1).mul hi.stretch_lim).const_mul K
  obtain ⟨hb₁,hb₂⟩ := lt_min_iff.mp hb'
  have amp : ∀ᶠ e in 𝓝[>] 0, Amp.Good i ⟨K,J,k,d,b,e⟩ := by
    have margin := (margin_near (J:=J) (by linarith only [hb₁]) hd hd').filter_mono
      (nhdsWithin_le_nhds (s:=Ioi 0))
    have ch : cost k 0 < K*i.rank := by
      rw [cost]
      simp
      exact hcost.trans_le (le_mul_of_one_le_left hi.rank_pos.le hK.le)
    have ch' := ((show Continuous (cost k) by unfold cost; fun_prop).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s:=Ioi 0))
    filter_upwards [margin, cap.eventually (gt_mem_nhds hK'), ch'.eventually (gt_mem_nhds ch),
      Ioo_mem_nhdsGT (show (0:ℝ) < 1/100 by norm_num),
      Ioo_mem_nhdsGT (show 0 < (K-1)/10 by linarith only [hK])]
      with e me ce ch small fee
    exact ⟨small,hK,hK',⟨hk.le,hk'.le⟩,⟨(hk.trans hd).le,(hd'.trans hb₂).le⟩,
      ⟨(hk.trans hb).le,hb₂.le⟩,ce.le,(by dsimp; linarith only [fee.2]),ch,me⟩
  have ti : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop
  obtain ⟨m,hm,h⟩ := ((eventually_gt_atTop (0:ℕ)).and (ti.eventually amp)).exists
  exact ⟨_,h,m,hm,inv_mul_cancel₀ (by positivity)⟩

/-- All scales, primes and weights used at zero geometric weight. -/
structure Kit (i : Input P) extends Amp where
  s : Scale
  D : Finset P
  r : P → ℝ
  F : ℝ
  η : ℝ

variable {i : Input P}

namespace Kit

abbrev q (u : Kit i) := Cool.q i u.s
abbrev ν (u : Kit i) := Cool.ν i u.s

structure Good (u : Kit i) : Prop extends Amp.Good i u.toAmp where
  hi : i.Good
  hw : i.w = 0
  hs : u.s.Good i.J
  ε : u.s.Δ = u.e
  taper : 1024*u.s.φ ≤ u.e^4
  align : u.s.align (1+u.e)
  q_mem : ∀ p ∈ u.D, u.q p ∈ Icc 1 10
  ready : u.s.Ready i (1+10*u.e) (Cool.cost u.k u.e) u.K
  one : Clean u.D u.q u.ν u.s 1 (u.e^4)
  two : Clean u.D u.q (fun p => u.ν p * i.d p) u.s 2 (u.e^4)
  move : Clean u.D u.q (fun p => u.ν p * u.r p) u.s 1 (u.e^4)
  r_nonneg : ∀ p, 0 ≤ u.r p
  η_pos : 0 < u.η
  η : (1+1/u.e) * u.η^2 * u.F ≤ u.e^5
  near : ∀ p, 0 < u.r p → ∃ β > 0, i.projects p u.η β ∧ 8/u.e ≤ u.F*β
  F : 2 ≤ u.F
  T : ∀ p, 2*u.F*(1+u.r p) ≤ u.e^5*u.s.T/16
  tiny : 4 ≤ u.e^2*u.s.T
  fast : u.s.B 1 ≤ u.e
  far : u.s.B 1 * u.s.T ≤ 1

theorem exists_good (hi : i.Good) (hw : i.w = 0) : ∃ u : Kit i, u.Good := by
  obtain ⟨u,gu,m,hm,em⟩ := amp_exists hi
  have he := gu.small.1
  have z := hi.zeroWeight hw
  obtain ⟨b,hb,proj⟩ := z.near
  obtain ⟨F,f2,f⟩ : ∃ F, 2 ≤ F ∧ 8/u.e ≤ F*b := by
    refine ((eventually_ge_atTop 2).and ?_).exists
    exact (tendsto_id.atTop_mul_const hb).eventually (eventually_ge_atTop _)
  obtain ⟨η,ηp,ηf⟩ : ∃ η : ℝ, 0 < η ∧ (1+1/u.e)*η^2*F ≤ u.e^5 := by
    have hc : Continuous (fun x : ℝ => (1+1/u.e)*x^2*F) := by fun_prop
    have hlt : (1+1/u.e)*0^2*F < u.e^5 := by simpa using pow_pos he 5
    refine ((eventually_mem_nhdsWithin (a:=0) (s:=Ioi (0:ℝ))).and ?_).exists
    exact ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).eventually (Iic_mem_nhds hlt)
  obtain ⟨r,C,r_mem,r_pnt,r_near⟩ := proj η ηp
  have lim : Tendsto (fun T => u.e^5*T/16) atTop atTop :=
    (tendsto_id.const_mul_atTop (pow_pos he _)).atTop_div_const (by norm_num)
  obtain ⟨T,ht,t₁,t₂⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((lim.eventually (eventually_ge_atTop (2*F*(1+C)))).and
    ((tendsto_id.const_mul_atTop (pow_pos he 2)).eventually (eventually_ge_atTop 4)))).exists
  obtain ⟨φ,hφ,hψ⟩ : ∃ φ ∈ Ioo (0:ℝ) (1/4), 1024*φ ≤ u.e^4 := by
    obtain ⟨φ,hφ,hφ'⟩ := exists_between (lt_min (by norm_num : (0:ℝ)<1/4)
      (show 0 < u.e^4/1024 by positivity))
    exact ⟨φ,⟨hφ,(lt_min_iff.mp hφ').1⟩, by linarith only [(lt_min_iff.mp hφ').2]⟩
  let s := Scale.seq i.J T u.e φ
  have limB : Tendsto (fun n => (s n).B 1) atTop (𝓝 0) := by
    simpa only [Scale.B, one_mul, Function.comp_def] using Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (show Tendsto (fun n => (s n).X) atTop atTop from tendsto_natCast_atTop_atTop.const_mul_atTop he)
  have den : ∀ᶠ n in atTop, (s n).B 1 ≤ u.e ∧ (s n).B 1 * T ≤ 1 :=
    (limB.eventually (Iic_mem_nhds he)).and
      ((limB.mul_const _).eventually (Iic_mem_nhds (by simp)))
  have ready := Scale.ready_eventually hi ht he (φ:=φ) gu.weight gu.cost
  have hd : u.e ∈ Ioo 0 (1/10) := ⟨he,gu.small.2.trans (by norm_num)⟩
  have gt : (1:ℝ) ∈ Icc 0 2 := by constructor <;> norm_num
  have c1 := eventually_clean hi ht hd hφ hψ gt (fun _ => zero_le_one) z.all_mean
  simp only [mul_one] at c1
  have c2 := eventually_clean hi ht hd hφ hψ (d:=2) (by constructor <;> norm_num)
    (fun p => (z.d_range p).1) z.d_mean
  have c3 := eventually_clean hi ht hd hφ hψ gt (fun p => (r_mem p).1) r_pnt
  obtain ⟨n,hn⟩ := eventually_atTop.mp ((eventually_gt_atTop (0:ℕ)).and
    (ready.and (c1.and (c2.and (c3.and den)))))
  obtain ⟨np,rd,c₁,c₂,c₃,fast,far⟩ := hn (m*n) (by nlinarith only [hm])
  have al : (s (m*n)).align (1+u.e) := by
    refine ⟨m*n+n,?_⟩
    change (1 + u.e) * ↑(m*n) = _
    push_cast
    rw [add_mul,one_mul,← mul_assoc u.e,em,one_mul]
  refine ⟨⟨u,s (m*n),primes hi (s (m*n)),r,F,η⟩,
    gu,hi,hw,Scale.good_seq hi.J_pos ht hd hφ np,rfl,hψ,al,fun _ hp => Cool.q_mem (hi:=hi) hp,
    rd,c₁,c₂,c₃,fun p => (r_mem p).1,ηp,ηf,?_,f2,?_,t₂,fast,far⟩
  · intro p hp
    obtain ⟨β,hβ,x⟩ := r_near p hp
    exact ⟨β,hb.trans_le hβ.1,x,f.trans (mul_le_mul_of_nonneg_left hβ.1
      (by linarith only [f2]))⟩
  · intro p
    exact le_trans (mul_le_mul_of_nonneg_left (add_le_add_right (r_mem p).2 _)
      (by linarith only [f2])) t₁

end Kit
end Cool

end OAI.NumberTheory.Langlands.BlochKato.Test
