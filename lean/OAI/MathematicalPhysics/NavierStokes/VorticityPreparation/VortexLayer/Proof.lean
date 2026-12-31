module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Roadmap
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Bridge.Setup
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Frame
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Spec.Vertical
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Spec.BandData

/-!
# Propagation from spectrally prepared launches

Apply the local graph theorems, given the setup. In order:

1. Spectrum theorem. Gives proxy approximations throughout unwinding.
2. Comparison to the stationary launch for the first (deeper) part.
   Gives a good initial value for comparison.
3. Comparison to the planar Euler launch on the last part. Reduces
   the comparison to estimates on the far velocity.

## Spectrum

From a `Line.Ready` launch we have, on each patch, proxy data with
the desired bands. Use local graph propagation at the indicated
weight. For Euler we choose the frame giving a fairly generous
longitude scale, for use also as comparator on the viscous interval.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace VorticityPreparation.VortexLayer.Bridge

open Set Spec
open scoped FastVector ContDiff

def spectrumCost [Graph.Law] (σ : ℝ) {h : ℕ} (hh : 12 ≤ h) : ℕ :=
  (Graph.Law.spectrum σ (h+2) (by omega)).choose

structure SpectralBudget (p : Param) (N : ℝ) (h C : ℕ) : Prop extends Budget p C where
  weight : (p.P ^ 100) ^ C ≤ N
  cap : (10 * p.P ^ 100) ^ (h+2) ≤ N
  interp : tradeCost (h+1) ≤ p.G
  traded : p.eps 9 ^ interpShare (h+1) ≤ p.eps 8.5

section

variable {p : Param} {N : ℝ} {h : ℕ} {d : ℝ} {u v : Bool → R3 → GS}

private lemma interp {y : R3} [Rich p N] (hc : tradeCost (h+1) ≤ p.G)
    (ht : p.eps 9 ^ interpShare (h+1) ≤ p.eps 8.5)
    (hd : 0 < d) (hd' : d ≤ 1)
    (hu : ∀ i, JetBoundOn (h+4) 1 1 (u i) (box y 1 2) (p.eps 4)⁻¹)
    (hv : ∀ i, DJetOn (h+2) d (v i) univ (N^3))
    (he : ∀ i, ∀ x ∈ box y 1 2, ‖u i x - v i x‖ ≤ Real.exp (-p.cap / 4)) :
    DJets (h+1) d p.factor (u - v) (box y 1 1.75) (p.eps 8) := by
  have small (i : Bool) : DJetOn (h+1) d (u i - v i) (box y 1 1.75) (p.eps 8 ^ 2) := by
    have j := DJetOn.of_jet (hu i) (show |d| ≤ 1 by rwa [abs_of_pos hd])
    have j' := (j.order (by omega)).sub ((hv i).subset (subset_univ _))
    intro x hx
    refine (j'.trade (k := h+1) (p.eps_pos 9).le ?_ ?_).weaken ?_
    · exact fun x hx => (he i x hx).trans (by pay [p.eps_cap])
    · exact fun z hz => box_mono (by norm_num) (box_add hd hd' hx hz)
    · pay [hc, ht, tradeCost_nonneg (h+1),
        Rich.eps_gap p (by norm_num : (8:ℝ) + 0.001 ≤ 8.5)]
  exact ⟨fun i => (small i).weaken (by pay []),
    (((small true).sub (small false)).const_smul p.factor).weaken
      (by rw [abs_of_pos p.factor_pos]; pay [])⟩

private lemma jet_of_spectral {w : Weight} {s : ℝ} (hc : (10*w.size) ^ (h+2) ≤ N)
    (hv : ((Vert w d (h+2)).pair s).Bounds (Function.uncurry v) (N^2))
    (hl : ∀ i, Low w (v i) ∧ ContDiff ℝ ∞ (v i)) :
    DJets (h+2) d s v univ (N^3) := by
  have hk (i) : ContDiff ℝ ((h+2:ℕ) : ℕ∞ω) (v i) :=
    (hl i).2.of_le (WithTop.coe_le_coe.mpr le_top)
  have hb : (10*w.size) ^ (h+2) * N^2 ≤ N^3 :=
    (mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans_eq (by ring)
  exact ⟨fun i x _ => ((hv.face i).dJet (hl i).1 (hk i) x).weaken hb,
    fun x _ => (hv.delta.dJet (((hl true).1.sub (hl false).1).smul s)
      (((hk true).sub (hk false)).const_smul s) x).weaken hb⟩

namespace Provision

variable [Graph.Law] [KernelTheory]
    {l : Line} {σ K t : ℝ} {Λ : Carriers} {silent : R2 → Prop} {stat : Bool → R3 → GS}
    [Rich l.p N]
    (pr : Provision l h σ N)
    (cost : SpectralBudget l.p N h (spectrumCost σ pr.hh))
    (init : l.Ready h Λ silent K stat)
    (hK : K ≤ N)
include cost init hK

private lemma local_spec {f : Fluid} (ht : t ∈ l.p.I f) {y : R3} (hy : y ∈ l.p.strip 8)
    {quiet : Bool} (hq : quiet = true → silent (hor y))
    {w : Weight} (hw : Matches l.p Λ quiet w) :
    DJets (h+1) (l.p.d f t) l.p.factor (l.states f t) (box y 1 1.75) (N^4) ∧
    ∃ v : Bool → R3 → GS,
      (∀ i, Low w (v i)) ∧
      (∀ i, ContDiff ℝ ∞ (v i)) ∧
      ((Vert w (l.p.d f t) (h+2)).pair l.p.factor).Bounds (Function.uncurry v) (N^4) ∧
      DJets (h+1) (l.p.d f t) l.p.factor (l.states f t - v) (box y 1 1.75) (l.p.eps 8) := by
  let q := setup l.p l.s f y N (l.p.start f) 1
  have r : Region l.p N f y N (l.p.start f) 1 :=
    ⟨hy, (l.p.start_lt_one _).le, .rfl, le_rfl,
      fun {_} ht => by pay [l.p.rangeI (f := f) ht]⟩
  -- The proxy agrees exactly with the reference launch on a larger patch.
  obtain ⟨u, -, hue, hu⟩ := init.local_spec y hy quiet hq w hw
  have he : ∀ i, ∀ x ∈ q.win 3,
      ‖l.states f q.t₀ i x - u i x‖ ≤ Real.exp (-q.E / 2) := by
    intro i x hx
    change ‖l.states f (l.p.start f) i x - u i x‖ ≤ Real.exp (-l.p.cap / 2)
    rw [hue i (box_mono (by norm_num) hx), pr.start]
    exact (init.initial f i x (r.strip (by norm_num) hx)).trans (by pay [l.p.eps_cap])
  have hvert (t : ℝ) : q.vert f.vis t = l.p.d f t :=
    frame_vert pr.schedule f t
  have hu' : q.Spectral w (h+2) (q.vert f.vis q.t₀) u q.M := by
    rw [hvert]
    have h1 := l.p.d_pos f q.t₀
    have h2 : l.p.d f q.t₀ ≤ l.p.d .euler 0 := by
      cases f
      · exact le_rfl
      · change l.p.d .visc 0 ≤ _
        pay []
    exact Gauge.pair_iff.mpr
      ⟨fun i => ((hu.face i).vert_shrink h1 h2).mono hK,
       (hu.delta.vert_shrink h1 h2).mono hK⟩

  have hw' := (pow_le_pow_left₀ w.size_pos.le hw.size _).trans cost.weight
  obtain ⟨v, hv, hl, he'⟩ :=
    (Graph.Law.spectrum σ (h+2) (by have := pr.hh; omega)).choose_spec
      (r.ok (e := f) pr.schedule id cost.toBudget) (fun _ => r.euler pr.schedule)
      hw.cap (hw.allows.mono cost.sep) hw'
      (pr.good r _) (pr.actual r id)
      hu' he t ht
  rw [hvert] at hv
  change ((Vert w (l.p.d f t) (h+2)).pair l.p.factor).Bounds _ (N^2) at hv

  -- Gain derivatives on the errors, using crude bounds.
  have hc : (10*w.size) ^ (h+2) ≤ N :=
    (pow_le_pow_left₀ (mul_nonneg (by norm_num) w.size_pos.le)
      (mul_le_mul_of_nonneg_left hw.size (by norm_num)) _).trans cost.cap
  have hj := jet_of_spectral hc hv hl
  have hd : l.p.d f t ≤ 1 := by cases f <;> pay [l.p.rangeI ht]
  have hi := interp cost.interp cost.traded (l.p.d_pos _ _) hd
    (fun i => (pr.crude i ht).subset (r.strip (by norm_num))) hj.1 he'
  refine ⟨?_, v, fun i => (hl i).1, fun i => (hl i).2, hv.mono (by pay [l.p.cash]), hi⟩
  rw [← sub_add_cancel (l.states f t) v]
  exact (hi.add ((hj.order (Nat.le_succ _)).subset (subset_univ _))).weaken
    (by pay [l.p.cash])

lemma resolve : l.Resolved h Λ silent (N^4) where
  one := by pay [l.p.cash]
  local_spec _ _ ht _ hy _ hq _ hw := (pr.local_spec cost init hK ht hy hq hw).2
  jet f t ht := by
    obtain ⟨w, hw⟩ := Spec.exists_matches (by pay []) init.carriers false
    have hj (x : R3) (hx : x ∈ l.p.strip 8) :=
      (pr.local_spec cost init hK ht hx (by simp) hw).1
    exact ⟨fun i x hx => (hj x hx).1 i x (center_mem_box.mpr (by norm_num)),
      fun x hx => (hj x hx).2 x (center_mem_box.mpr (by norm_num))⟩

end Provision
end

/-!
## Reduction to far velocity differences

Before Euler launch time, the depth is still high enough that one can
instead compare both states to the stationary data. This gives a good initial
value for the viscosity comparison.
-/

open Graph (Both)

private lemma both_triangle {u v w : Bool → GS} {s A B K L : ℝ}
    (hu : Both s (fun i => u i - w i) A A) (hv : Both s (fun i => v i - w i) B B)
    (hK : A+B ≤ K) (hL : A+B ≤ L) : Both s (fun i => u i - v i) K L := by
  have hc := (hu.add hv.neg).mono hK hL
  simpa only [← sub_eq_add_neg, sub_sub_sub_cancel_right] using hc

def frozenCost [Graph.Law] (σ : ℝ) := (Graph.Law.frozen σ).choose
def compareCost [Graph.Law] (σ : ℝ) := (Graph.Law.compare σ).choose

namespace Provision

variable {l : Line} {h : ℕ} {σ N K M : ℝ}
    {Λ : Carriers} {silent : R2 → Prop} {stat : Bool → R3 → GS}
    [Rich l.p N] (pr : Provision l h σ N)
    (init : l.Ready h Λ silent K stat)
include pr init

private lemma start_both (f : Fluid) {x : R3} (hx : x ∈ l.p.strip 10)
    {A : ℝ} (hA : l.p.eps 9 ≤ A) :
    Both l.p.factor (fun i => l.states f (l.p.start f) i x - stat i x) A A := by
  have hj (i) : ‖l.states f (l.p.start f) i x - stat i x‖ ≤ l.p.eps 10 := by
    rw [pr.start]; exact init.initial f i x hx
  refine ⟨fun i => (hj i).trans (by pay [hA]), ?_⟩
  dsimp only
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos l.p.factor_pos]
  pay [hA, hj true, hj false]

variable (resolved : l.Resolved h Λ silent (N^4))
include resolved

omit init [Rich l.p N] in
private lemma visc_jet {a b : ℝ} {y : R3} (r : Region l.p N .visc y M a b)
    (hs : box y 1 3 ⊆ l.p.strip 8) (hM : N^4 ≤ M) :
    let q := setup l.p l.s .visc y M a b
    ∀ t ∈ q.I, q.PairJet (q.d t) (l.states .visc t) := by
  intro q t ht
  rw [show q.d t = _ from frame_d pr.schedule t]
  exact (((resolved.jet .visc t (r.sub ht)).order (by have := pr.hh; omega)).subset hs).weaken hM

variable [Graph.Law] [KernelTheory] (hK : K ≤ N)
    (frozen : Budget l.p (frozenCost σ))
include frozen hK

private lemma deep {y : R3} (hy : y ∈ l.p.strip 6) :
    let M := l.p.S ^ (1e-6 : ℝ)
    Both l.p.factor (fun i => l.states .visc l.p.ts i y - stat i y) M⁻¹ M⁻¹ := by
  intro M
  let q := setup l.p l.s .visc y M 0 l.p.ts
  have hM : M = l.p.S ^ (1e-6 : ℝ) := rfl
  have r : Region l.p N .visc y M 0 l.p.ts :=
    ⟨l.p.strip_mono (by norm_num) hy, l.p.ts_pos.le, Icc_subset_Icc_right l.p.ts_lt_one.le,
      by pay [hM], fun ht => by pay [hM, l.p.early ht]⟩
  have j := pr.visc_jet resolved r (strip hy (by norm_num) (by norm_num)) (by pay [hM])
  have hs : q.win 3 ⊆ l.p.strip 10 := r.strip (by norm_num)
  have j' : q.PairJet (l.p.d .euler 0) stat :=
    (init.jet.subset hs).weaken (hK.trans r.margin)
  refine (Graph.Law.frozen σ).choose_spec (r.ok (e := .visc) pr.schedule id frozen) (pr.good r _)
    (pr.actual r id) j j' ?_ ?_ ?_ l.p.ts (right_mem_Icc.mpr r.time) y
    (center_mem_box.mpr (by norm_num))
  · intro t ht
    change M^20 * (l.p.frame l.s .visc).d t ≤ _
    rw [frame_d pr.schedule]
    pay [r.range ht]
  · intro t ht i x hx k
    change l.p.gamma * GS.power k * _ = 0
    rw [mul_assoc, init.undamped, mul_zero]
  · exact fun _ hx => pr.start_both init .visc (hs hx)
      (show l.p.eps 9 ≤ (M ^ 10)⁻¹ by pay [hM])

lemma transfer (cost : Budget l.p (compareCost σ))
    (hM : N^4 ≤ M) (hR : M ≤ l.p.Rf ^ (1e-6 : ℝ)) :
    l.Transfer M := by
  intro Δ hΔ far t ht y hy
  have hm : N ≤ M := by pay [l.p.cash, hM]
  let q := setup l.p l.s .visc y M l.p.ts 1
  have re : Region l.p N .euler y M l.p.ts 1 :=
    ⟨l.p.strip_mono (by norm_num) hy, l.p.ts_lt_one.le, .rfl, hm,
      fun hu => by pay [l.p.late hu, hR]⟩
  have r : Region l.p N .visc y M l.p.ts 1 := { re with sub := re.sub' }
  have hs : q.win 3 ⊆ l.p.strip 6 := strip hy (by norm_num) (by norm_num)
  have h8 : q.win 3 ⊆ l.p.strip 8 := hs.trans (l.p.strip_mono (by norm_num))
  have h10 : q.win 3 ⊆ l.p.strip 10 := hs.trans (l.p.strip_mono (by norm_num))
  have j' : ∀ u ∈ q.I, q.PairJet (l.p.d .euler 0) (l.states .euler u) :=
    fun u hu => (((resolved.jet .euler u hu).order (by have := pr.hh; omega)).subset h8).weaken hM
  have hd : Δ ∈ Icc (Real.exp (-q.E / 10)) (q.M^2) :=
    ⟨by change Real.exp (-l.p.cap / 10) ≤ _; pay [l.p.eps_cap, hΔ.1], hΔ.2⟩
  refine (Graph.Law.compare σ).choose_spec
    (r.ok (e := .visc) pr.schedule id cost) rfl
    (pr.good r _) (pr.actual r id) (pr.good re _) (pr.actual re (fun _ => rfl))
    (pr.visc_jet resolved r h8 hM) j' hd ?_ ?_ ?_ ?_
    t ht y (center_mem_box.mpr (by norm_num))
  · intro u hu
    dsimp only [setup]
    rw [frame_d pr.schedule]
    pay [r.range hu, hΔ.1]
  · intro u hu
    dsimp only [setup]
    rw [frame_c pr.schedule, depth pr.schedule]
    change _ / l.p.V ≤ _
    pay [l.p.late hu, hΔ.1, hm, hR]
  · intro u hu x hx
    have hx' := funext (pr.far_diff hu (h10 hx))
    exact hx'.symm ▸ far u hu x (hs hx)
  · intro x hx
    exact both_triangle (pr.deep init resolved hK frozen (hs hx))
      (pr.start_both init .euler (h10 hx) le_rfl)
      (by dsimp only [setup]; pay [hm, hR, hΔ.1])
      (by dsimp only [setup]; pay [hm, hR, hΔ.1])

end Provision
end VorticityPreparation.VortexLayer.Bridge

/-! ## Choosing the margins

First we arrange all the costs that need to remain soft (also for
the spectrum theorem). Then run the two comparisons with margins
that are powers of larger parameters.
-/

namespace VorticityPreparation.VortexLayer

open Bridge Analysis.AsymptoticField

private lemma budget [Scale] {p : RepresentativeSequence Param} (hp : Scales p) (C : ℕ) :
    Ev i, Budget (p i) C := by
  filter_upwards [hp.huge_G C, hp.G_pow 5000 C (by norm_num : (0:ℝ) < 0.985)]
    with i hc hg using ⟨hc, hg⟩

private lemma soft_budget [Scale] {p : RepresentativeSequence Param} {A B : RepresentativeSequence ℝ}
    (hp : Scales p) (ha : A ≼ 1) (hb : B ≼ 1) (h C : ℕ) :
    ∃ N : RepresentativeSequence ℝ, (fun i => N i ^ 4) ≼ 1 ∧
      Ev i, Rich (p i) (N i) ∧ A i ≤ N i ∧ B i ≤ N i ∧
        SpectralBudget (p i) (N i) h C ∧ N i ^ 4 ≤ Scale.n i := by
  have h100 := SoftCost.pow hp.P 100
  have hx := SoftCost.pow h100 C
  have hy := SoftCost.pow (SoftCost.mul (.const 10) h100) (h+2)
  obtain ⟨N, hN, hn⟩ := exists_slack
    (fun i n => Rich (p i) n ∧ A i ≤ n ∧ B i ≤ n ∧ SpectralBudget (p i) n h C)
    (fun e he => by
      filter_upwards [budget hp C, hp.rich_pow e he, SoftCost.le ha he, SoftCost.le hb he,
        SoftCost.le hx he, SoftCost.le hy he, hp.huge_G (tradeCost (h+1)),
        hp.traded (h+1) (by norm_num : (8.5:ℝ) < 9)] with i hc hr ha hb hx hy hg ht
      exact ⟨hr, ha, hb, hc, hx, hy, hg, ht⟩)
  refine ⟨N, (hN.pow 4).growth, ?_⟩
  filter_upwards [hn, (hN.pow 4).le_scalePower zero_lt_one] with i ⟨hr, ha, hb, hs⟩ ht
  exact ⟨hr, ha, hb, hs, ht.trans_eq (scalePower_one i)⟩

public theorem bridgeAPI [Graph.Law] [KernelTheory] : BridgeAPI where
  propagate {_ l h σ Λ silent Kp Kr} good hKp prep hKr regular := by
    obtain ⟨_, _, ok⟩ := good.ok
    have hp := good.scales
    obtain ⟨N, hN, conditions⟩ := soft_budget hp hKp hKr h (spectrumCost σ good.h_ge)
    refine ⟨_, hN, Filter.eventually_and.mp ?_⟩
    filter_upwards [ok, prep, regular, conditions, hp.huge_G TailBS.C, hp.huge_G (2 ^ σ),
      budget hp (frozenCost σ), budget hp (compareCost σ), hp.n_Rf 1e-6 (by norm_num)]
      with i ok ready reg cond bs gev frozen cmp range
    obtain ⟨hr, kp, kr, spec, n⟩ := cond
    obtain ⟨_, init⟩ := ready
    have pr : Provision (l i) h σ (N i) :=
      ⟨good.h_ge, good.σ_ge, ⟨_, ok⟩, reg.mono kr, bs, gev⟩
    have resolved := pr.resolve spec init kp
    exact ⟨resolved, pr.transfer init resolved kp frozen cmp n range⟩

end VorticityPreparation.VortexLayer

end

end OAI.MathematicalPhysics.NavierStokes
