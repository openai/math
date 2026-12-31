module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Stroke.Compact
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.PassiveMotionAndEstimates
import OAI.Analysis.IncompressibleFlow.VolumePreserving.Pull

/-!
# Pressure for sparse aggregates of packets

Combine the impulse and gauge results with the pressure estimate.
We can pay packet-by-packet for the label jet of the physical
impulse. So from the same estimates we get a coarse kick bound,
and a much finer one in heating strokes with good proxies.

Also, weak-size estimates for the emissions.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.IncompressibleFlow.VolumePreserving OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
open Set Metric
open scoped ContDiff

namespace VorticityPreparation.LocalizedVorticity.Stroke
open Lens
open scoped FastVector StrokePay Still

/-- A packet including amplitude, in labels. We allow even very
rough packets; the crude regularity bound will come from parabolic
smoothing. -/
structure Dust (p : Cell) (z : R3) (f : VF) (τ : ℝ) : Prop where
  well : WellField p.L f
  jet : JetBoundOn 1 1 (micro p τ) f univ (p.unit * p.E ^ (0.001 : ℝ))
  tail (x) : clipRad p / 2 ≤ perDist p.L z x → ‖f x‖ ≤ p.V ^ (-500 : ℝ)

/-- The clipped packet can be treated as coming from a source
at level `U`, plus (for heating strokes only) a more regular
component. -/
def Relief (p : Cell) (k : Kind) (z : R3) (f : VF) (U : ℝ) : Prop :=
  SupLe f (p.unit * U) ∨
    k = .heat ∧ ∃ g, WellField p.L g ∧
      JetBoundOn 1 1 p.h g univ (p.unit * p.E ^ (6 : ℝ)) ∧
      ∀ x ∈ closedBall z (clipRad p), ‖f x - g x‖ ≤ p.unit * U

variable {p : Cell} {k : Kind} {A : Set R3} {F : Motion} {t τ U : ℝ}

/-! ## Cost of producing an impulse -/

namespace Still

/-- Label jet budget for a single packet (up to a factor of two). -/
def tariff (q : Still p k A F t) (U : ℝ) : ℝ :=
  p.E ^ (-0.049 : ℝ) * (p.E ^ (-5 : ℝ) + U * q.θ) / p.V

attribute [scoped trop_rule] tariff.eq_def

end Still

/-- After transfer to physical coordinates. -/
def Cheap (q : Still p k A F t) (τ : ℝ) (z : R3) (f : VF) (M : ℝ) : Prop :=
  ∃ b, ContDiff ℝ 1 b ∧ curl b = pullVec (F.symm t) (clip p z f) ∧
    Local p z (lineRad p) (b ∘ F t) ∧
    JetBoundOn 1 1 (q.freq⁻¹ / tw τ) (b ∘ F t) univ M

variable [KernelCash p]

section One

variable {z : R3} {f : VF}
    (hz : p.SeatedIn A z) (ht : 0 < τ) (ht1 : τ ≤ 1) (hU : 0 ≤ U)
include hz ht ht1 hU

omit ht ht1 in
private lemma cheap {q : Still p k A F t} {m : VF}
    (reg : ContDiff ℝ 1 m) (hc : curl m = clip p z f) (near : Local p z (lineRad p) m)
    (jet : JetBoundOn 1 1 (q.freq⁻¹ / tw τ)
      (fun x => ofRealMat ℂ (transp (F.B t x)) (m x)) (region p A) (q.tariff U)) :
    Cheap q τ z f (q.tariff U) := by
  let b := pullOne (F.symm t) m
  have eq (x) : (b ∘ F t) x = ofRealMat ℂ (transp (F.B t x)) (m x) := by
    unfold b
    rw [Function.comp_apply, Motion.pullOne_apply, Motion.symm_apply_apply]
    rfl
  have localize : Local p z (lineRad p) (b ∘ F t) :=
    fun x hx => near x (fun e => hx (by rw [eq, e, map_zero]))
  refine ⟨b, F.symm.contDiff_pullOne t reg, by rw [Motion.curl_pullOne _ _ reg, hc],
    localize, JetBoundOn.global ?_ (localize.region hz) (by pay)⟩
  rw [funext eq]; exact jet

variable [ImpulseTheory]

private lemma small (q : Still p k A F t) (hf : WellField p.L f)
    (jf : JetBoundOn 1 1 (micro p τ) f univ p.V)
    (hb : ∀ x ∈ closedBall z (clipRad p), ‖f x‖ ≤ p.unit * U) :
    Cheap q τ z f (q.tariff U) := by
  obtain ⟨m, h⟩ := Clip.potential hz hf hb
  refine cheap hz hU h.smooth h.curl (h.near.weaken (by pay)) ?_
  intro x hx
  have j : JetBoundAt 1 1 (q.freq⁻¹ / tw τ) (F.B t) x (2 * q.P^2 / q.d) :=
    ⟨(q.view.rough_inv x).smooth.of_le (by decide), by
      rw [jetNorm_one]; pay [q.bwd_active hx, q.dbwd x, ht, ht1]⟩
  exact (JetBoundAt.matrixAction j.mat_transp ((h.jet ht ht1 jf x trivial).shrink
    (by pay))).weaken (by pay)

private lemma soft (q : Still p .heat A F t) (hf : WellField p.L f)
    (jf : JetBoundOn 1 1 p.h f univ (p.unit * p.E ^ (6 : ℝ))) :
    Cheap q τ z f (q.tariff U) := by
  obtain ⟨m, reg, hc, near, jm⟩ := q.gauged hz hf jf
  refine cheap hz hU reg hc near ?_
  have factor (x) : ofRealMat ℂ (transp (F.B t x)) (m x) =
      ofRealMat ℂ (transp (q.ninv F t x)) (q.boost (m x)) := by
    rw [← q.ord.stretch_mul_ninv, transp_mul, ofRealMat_mul]
    rfl
  simp only [factor]
  intro x hx
  have j := q.jet_ninv (q.no_factor (by decide)) hx
  exact (JetBoundAt.matrixAction ((j.shrink (by pay)).mat_transp)
    ((jm x trivial).shrink (by pay))).weaken (by pay)

lemma Dust.cheap (q : Still p k A F t)
    (h : Dust p z f τ) (r : Relief p k z f U) :
    Cheap q τ z f (2 * q.tariff U) := by
  rw [two_mul]
  rcases r with raw|⟨rfl, g, hg, jg, close⟩
  · obtain ⟨b, reg, hc, near, j⟩ :=
      small hz ht ht1 hU q h.well (h.jet.weaken (by pay)) (fun x _ => raw x)
    exact ⟨b, reg, hc, near, j.weaken (by pay)⟩
  obtain ⟨b, reg, hc, near, j⟩ := small hz ht ht1 hU q (h.well.sub hg)
    ((h.jet.sub (jg.shrink (by pay))).weaken (by pay)) close
  obtain ⟨c, sc, cc, nc, jc⟩ := soft hz ht ht1 hU q hg jg
  refine ⟨b+c, reg.add sc, ?_, fun x hx => ?_, j.add jc⟩
  · rw [show curl (b+c) = curl b + curl c from funext fun x =>
      curl_op.add_pi (reg.differentiable (by decide) x) (sc.differentiable (by decide) x),
      hc, cc, ← pullVec_add,
      ← Clip.add (h.well.cont.sub hg.cont) hg.cont, sub_add_cancel]
  · by_cases a : b (F t x) = 0
    · exact nc x (by simpa [a] using hx)
    exact near x a

end One

/-! ## Rough jets -/

def finer (p : Cell) (τ : ℝ) : ℝ := p.V ^ (-4000 : ℝ) * τ
namespace Still
attribute [scoped trop_rule] finer.eq_def
end Still

lemma Dust.residual {z f} (h : Dust p z f τ)
    (hz : p.SeatedIn A z) (ht : 0 < τ) (ht1 : τ ≤ 1) :
    JetBoundOn 1 1 (finer p τ) (f - clip p z f) univ (p.V ^ (-490 : ℝ)) := by
  have j := h.jet.sub (Clip.jet hz ⟨by pay, by pay⟩ h.jet)
  intro x hx
  have b := Clip.residual hz h.well (by pay) h.tail x
  refine ((j x hx).tighten (by pay) (by pay)).weaken ?_
  pay [b, ht, ht1]

lemma Still.push (q : Still p k A F t)
    (ht : 0 < τ) (ht1 : τ ≤ 1) {f : VF} {M}
    (j : JetBoundOn 1 1 (finer p τ) f univ M) :
    JetBoundOn 1 1 (nano p τ) (pullVec (F.symm t) f) univ (p.V ^ 10 * M) := by
  intro x _
  have b := JetBoundAt.matrixAction ((q.view.rough (F.symm t x)).mono (by decide) le_rfl (by pay))
    (j _ trivial)
  rw [funext (Motion.pullVec_apply _ _ _)]
  refine (b.comp' ((F.symm.smooth_at t).of_le (by decide)).contDiffAt ?_).weaken
    (by pay [(j x trivial).nonneg])
  refine (jetSeminorm_mono (by decide : 1 ≤ 2) le_rfl le_rfl).trans
    ((jetSeminorm_shrink' (by pay) (by pay : _ ≤ p.V ^ (-20 : ℝ))).trans ?_)
  pay [q.hjet_inv x, ht]

/-! ## Emission of a packet -/

open _root_.MeasureTheory

lemma Dust.weak [ImpulseTheory] {z f} (h : Dust p z f τ)
    (hz : p.SeatedIn A z) (ht : 0 < τ) (ht1 : τ ≤ 1)
    (q : Still p k A F t) (hF : F.Per p.L) :
    WeakSize p.L (pullVec (F.symm t) f) (p.h^3 * p.E ^ (-0.04 : ℝ) / p.V) := by
  have r := q.push ht ht1 (h.residual hz ht ht1)
  have w := WeakSize.of_sup (by pay : 0 < p.L) (fun x => (r x trivial).norm_le)
  rw [← sub_add_cancel f (clip p z f), pullVec_add]
  obtain ⟨m, hm⟩ := Clip.potential hz h.well (fun x _ => (h.jet x trivial).norm_le)

  have c := F.symm.contDiff_pullOne t hm.smooth
  have i := hF.symm.pullOne t hm.per
  rw [show pullVec (F.symm t) (clip p z f) = curl (pullOne (F.symm t) m)
    from by rw [Motion.curl_pullOne _ _ hm.smooth, hm.curl]]
  refine (w.add (WeakSize.of_curl (by pay) i c)
    r.contDiff.continuous (contDiff_curl c (k := 0) (by decide)).continuous).mono ?_
  rw [← hF.integral_perBox_comp t (by pay)
    (u := fun x => ‖pullOne (F.symm t) m x‖) (fun j x => congrArg norm (i j x))]
  have b := hm.near.integral hz (g := fun x => ‖pullOne (F.symm t) m (F t x)‖)
    (fun x hx => by rw [Motion.pullOne_apply, Motion.symm_apply_apply, hx, map_zero, norm_zero])
    (M := p.E ^ (-0.047 : ℝ) / p.V)
    (fun x hx => by
      rw [norm_norm, Motion.pullOne_apply, Motion.symm_apply_apply]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [norm_ofRealMat, norm_transp, Motion.D_symm_apply]
      have a := hz.buffer (closedBall_subset_closedBall (by pay) hx)
      pay [hm.size x, q.bwd_active (subset_region a)])
  pay [b]

/-! ## Sparse aggregation -/

variable {ι : Type} [Fintype ι] {z : ι → R3} {c : ι → ℂ}

structure Pile (p : Cell) (A : Set R3)
    (z : ι → R3) (c : ι → ℂ) (f : ι → VF) (τ : ℝ) : Prop where
  layout : p.LayoutOK (p.SeatedIn A) z c
  age : 0 < τ
  short : τ ≤ 1
  each : ∀ i, Dust p (z i) (f i) τ

namespace Pile

lemma sparse (l : p.LayoutOK (p.SeatedIn A) z c)
    {f : ι → VF} (hs : ∀ i, Local p (z i) (lineRad p) (f i))
    {r K} (hK : 0 ≤ K) (hj : ∀ i, JetBoundOn 1 1 r (f i) univ K) :
    JetBoundOn 1 1 r (∑ i, f i) univ (p.E ^ (0.001 : ℝ) * K) := by
  intro x _
  obtain ⟨k, hk⟩ := exists_shift_mem_perBox (by pay : 0 < p.L) x
  let P (i) := dist (z i) (x + perShift p.L k) ≤ p.h * p.E ^ 14
  rw [Finset.sum_fn]
  refine (JetBoundAt.sum (B := fun i => if P i then K else 0) ?_).weaken ?_
  · intro i _
    split
    · exact hj i x trivial
    · rename_i bad
      have lt : p.h * p.E ^ 14 < dist (x + perShift p.L k) (z i) := by
        rw [dist_comm]; exact lt_of_not_ge bad
      have d := le_perDist_of_box hk (by pay [(l.region i).loc]) lt.le
      rw [perDist_shift_right] at d
      exact JetBoundAt.zero_of_notMem fun hx => d.not_gt (((hs i).ts hx).trans_lt (by pay))
  · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (l.sparse _) hK

def core (p : Cell) (z : ι → R3) (f : ι → VF) := ∑ i, clip p (z i) (f i)

variable {f : ι → VF} (h : Pile p A z c f τ)
include h

lemma core_jet : JetBoundOn 1 1 (finer p τ) (core p z f) univ (p.unit * p.E ^ (0.003 : ℝ)) := by
  have ht := h.age
  have ht1 := h.short
  exact (sparse h.layout (fun _ => Clip.located.weaken (by pay)) (by pay)
    (fun i => (Clip.jet (h.layout.region i) ⟨by pay, by pay⟩ (h.each i).jet).shrink
      (by pay))).weaken (by pay)

lemma error : JetBoundOn 1 1 (finer p τ) ((∑ i, f i) - core p z f) univ (p.V ^ (-480 : ℝ)) := by
  rw [core, ← Finset.sum_sub_distrib, Finset.sum_fn]
  refine (JetBoundOn.sum
    (fun i _ => (h.each i).residual (h.layout.region i) h.age h.short)).weaken ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  pay [h.layout.card]

lemma size (x) : ‖(∑ i, f i) x‖ ≤ p.unit * p.E ^ (0.004 : ℝ) := by
  rw [← sub_add_cancel (∑ i, f i) (core p z f)]
  exact ((h.error.add h.core_jet) x trivial).norm_le.trans (by pay)

lemma weak [ImpulseTheory] (q : Still p k A F t) (hF : F.Per p.L) (hc : p.SmallVolume ι) :
    WeakSize p.L (pullVec (F.symm t) (∑ i, f i)) (p.E ^ (-90.01 : ℝ) / p.V) := by
  unfold Cell.SmallVolume at hc
  rw [pullVec_sum]
  refine (WeakSize.sum
    (fun i _ => (h.each i).weak (h.layout.region i) h.age h.short q hF)
    (fun i _ => (F.symm.contDiff_pullVec t (h.each i).well.smooth).continuous)).mono ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  pay [hc]

end Pile

/-- Physical velocity produced by label sources. -/
def response (p : Cell) (F : Motion) (t : ℝ) (f : VF) :=
  biotSavart p.L (pullVec (F.symm t) f)

namespace Pile

variable {f : ι → VF} (h : Pile p A z c f τ) (q : Still p k A F t)
include h

variable [ImpulseTheory]

/-- The pressure estimate with relief. Pay for the rough source size
`U` needed in each clipping ball, plus a tiny floor. -/
theorem kick (hU : 0 ≤ U) (r : ∀ i, Relief p k (z i) (f i) U) :
    Kick q τ (response p F t (∑ i, f i))
      (p.E ^ (-0.046 : ℝ) * (p.E ^ (-5 : ℝ) + U * q.θ) / p.V) := by
  choose b reg cur near j using
    fun i => (h.each i).cheap (h.layout.region i) h.age h.short hU q (r i)
  have curl_eq : curl (∑ i, b i) = pullVec (F.symm t) (core p z f) := by
    funext x
    rw [core, pullVec_sum, Finset.sum_apply, Finset.sum_fn, curl_op.sum]
    · simp only [cur]
    exact fun i _ => (reg i).differentiable (by decide) x
  have c := q.push h.age h.short h.core_jet
  have p0 : Prepared q τ (∑ i, b i) (p.E ^ (0.001 : ℝ) * (2 * q.tariff U)) :=
    { time := h.age
      short := h.short
      smooth := by rw [Finset.sum_fn]; exact ContDiff.sum (fun i _ => reg i)
      label := by
        rw [show (∑ i, b i) ∘ F t = ∑ i, b i ∘ F t by ext; simp]
        exact sparse h.layout near (by pay) j
      crude := by rw [curl_eq]; exact c.weaken (by pay) }
  have good := p0.kick (by
    intro x hx
    rw [Finset.sum_apply] at hx
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    exact (near i).region (h.layout.region i) (subset_tsupport _ hi))
  rw [curl_eq] at good

  have e := q.push h.age h.short h.error
  rw [← sub_add_cancel (∑ i, f i) (core p z f), response, pullVec_add,
    biotSavart_add e.contDiff.continuous c.contDiff.continuous (.inl (by pay))]
  exact ((bs_rough h.age h.short e).add good).weaken h.age (by pay)

theorem coarse :
    Kick q τ (response p F t (∑ i, f i))
      (p.E ^ (-0.046 : ℝ) * (p.E ^ (-5 : ℝ) + p.E ^ (0.001 : ℝ) * q.θ) / p.V) :=
  h.kick q (by pay) (fun i => .inl fun x => ((h.each i).jet x trivial).norm_le)

include q in
theorem thru (hF : F.Per p.L) (hc : p.SmallVolume ι) :
    p.Thru (pullVec (F.symm t) (∑ i, f i)) where
  size x := by
    obtain ⟨y, rfl⟩ := (F.bijective t).surjective x
    rw [Motion.pullVec_symm_apply]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [norm_ofRealMat]
    pay [h.size y, q.fwd y]
  speed x := ((h.coarse q).size x).trans (by pay)
  weak := h.weak q hF hc

end Pile
end VorticityPreparation.LocalizedVorticity.Stroke

end

end OAI.MathematicalPhysics.NavierStokes
