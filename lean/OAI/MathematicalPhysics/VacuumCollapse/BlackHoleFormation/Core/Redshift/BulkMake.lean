module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Reduced.ReducedAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.BulkProvider
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.EdgeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.WaveEscapeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.Auxiliary.Collection
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Reduced.TransportAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteWorld
import all OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Redshift.BulkWave
import all OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.GateBulk
import all OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.Lyap
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import all OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.Auxiliary.CollectionProof
import all OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Merger.GateGeometry
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.GateProof
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.PoleClassic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GeometryHorizonCrossing

/-!
# Pure-jet dissipation

Transfer fibre contraction on posting rays to the strict pure-jet
test on the sheet. The Hamilton defect for the periodically normalized
conormal `k` is the infinitesimal log inverse-frequency gain. This
is why we included a commutation-order-dependent multiple of that gain
in the fibre cocycle.

The pure-jet divergence also sees derivatives of the normalization.
To cancel those terms we use the usual scalar weight built from the
time rate and the squared length of `k` (as in single-ray Lyapunov
damping); now it is an ambient function specified along the whole edge.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false

noncomputable section
open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix
section
namespace Core.Redshift.Lab

open SmoothBranching.Gate SmoothBranching.Gate.Bulk SmoothBranching.Gate.Einstein
open _root_.Set _root_.Filter Function SmoothBranching.World
open scoped _root_.Matrix Matrix.Norms.Elementwise Topology
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

variable (l : Lab)

private def ig (x) := (l.g x)⁻¹

lemma principal (x) : (l.p x).1 = l.ig x :=
  congrArg Inv.inv (full_pack (l.slice x).isSymm)

structure Matches (q : Coeff Einstein.Sym) (x : V 4) : Prop where
  one : q.1 = (l.p x).1
  two : q.2.1 = (l.p x).2.1
  pureJet (ξ : V 4) (v : Einstein.Sym) : q.2.2 (Gate.pureJet ξ v) = (l.p x).2.2 (Gate.pureJet ξ v)

private def H (x) := hCLM (l.ig (l.proj x)) (l.k x)

private lemma H_pos (x) : 0 < l.H x := by
  have h := (l.ham x).future (x 0)
  rw [γ_self, ξ_self] at h
  exact h

private lemma kk (x) : l.k x ⬝ᵥ l.k x ≠ 0 := fun e => (l.H_pos x).ne'
  (by rw [H, dotProduct_self_eq_zero.mp e, map_zero])

private lemma cd_ig : ContDiff ℝ 1 l.ig :=
  (l.cd_g.of_le (by decide)).matrix_inv (fun x => (l.slice x).det_ne)

private lemma cd_H {x} (hx : sp x ≠ 0) : ContDiffAt ℝ 1 l.H x :=
  (hCLM.contDiff.contDiffAt.comp _ (l.cd_ig.contDiffAt.comp _ (l.cd_proj hx))).clm_apply
    (l.cd_k hx)

private lemma H_shift (x) : l.H (x + tx l.P 0) = l.H x := by
  rw [H, ig, proj_shift, l.per_g, k_shift]; rfl

private lemma gradient [NFAPI] (x) : (l.p x).2.1 = grad l.ig x := by
  rw [p, comp_apply, metricCoeff, SmoothBranching.Gate.Auxiliary.stationSample, mkCoeff_sample]
  · rw [show (fun y => invMetric ((pack ∘ l.g) y)) = l.ig from funext (l.principal)]
  · rw [comp_apply, full_pack (l.slice _).isSymm]; exact (l.slice _).det_ne
  · exact pack.differentiableAt.comp _ (l.cd_g.differentiable (by decide) _)

/-! ## Extension, marker and weight -/

private def cut (x : V 4) := Real.smoothTransition (2 * rad (sp x) / rim - 1)

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
private def extend (f : V 4 → F) (u : F) (x : V 4) :=
  cut x • f x + (1 - cut x) • u

private lemma cut_cd {x} (hx : sp x ≠ 0) : ContDiffAt ℝ 1 cut x :=
  Real.smoothTransition.contDiff.contDiffAt.comp _
    (((contDiffAt_const.mul ((contDiffAt_rad hx).comp _ contDiffAt_id.sp)).div_const _).sub
      contDiffAt_const)

private lemma ext_axis (f : V 4 → F) (u : F) {x} (hx : sp x = 0) :
    extend f u =ᶠ[𝓝 x] fun _ => u := by
  have hc : Continuous (fun x : V 4 => rad (sp x)) := continuous_rad.comp continuous_sp
  have hf : rad (sp x) < rim / 2 := by rw [hx, rad_zero]; exact half_pos rim_pos
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hf)] with y hy
  change rad (sp y) < _ at hy
  rw [extend, cut, Real.smoothTransition.zero_of_nonpos
      (sub_nonpos.mpr ((div_le_iff₀ rim_pos).mpr (by linarith)))]
  simp

private lemma ext_cd {f : V 4 → F} (hf : ∀ x, sp x ≠ 0 → ContDiffAt ℝ 1 f x) (u) :
    ContDiff ℝ 1 (extend f u) := contDiff_iff_contDiffAt.mpr fun x => by
  by_cases hx : sp x = 0
  · exact contDiffAt_const.congr_of_eventuallyEq (ext_axis _ _ hx)
  exact ((cut_cd hx).smul (hf x hx)).add
    ((contDiffAt_const.sub (cut_cd hx)).smul contDiffAt_const)

private lemma ext_per {P : ℝ} {f : V 4 → F} (hf : Periodic f (tx P 0)) (u) :
    Periodic (extend f u) (tx P 0) := fun x => by
  simp only [extend, cut, hf x, sp_add, sp_tx, add_zero]

private lemma ext_germ (f : V 4 → F) (u) {x} (hx : l.h.gap x = 0) :
    extend f u =ᶠ[𝓝 x] f := by
  have hc : Continuous (fun x : V 4 => rad (sp x)) := continuous_rad.comp continuous_sp
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds (l.bounds hx).1)] with y hy
  change rim < rad (sp y) at hy
  rw [extend, cut, Real.smoothTransition.one_of_one_le
      (le_sub_iff_add_le.mpr ((le_div_iff₀ rim_pos).mpr (by linarith)))]
  simp

def beacon := extend (fun x => (l.h.gap x)^2) 1

def markerFn := extend (fun x => -(l.face x * l.h.gap x)) 0

def wt (m : ℕ) := extend
  (fun x => -(m : ℝ) * Real.log (l.k x ⬝ᵥ l.k x) + - Real.log (l.H x)) 0

private lemma cd_gap {x} (hx : sp x ≠ 0) : ContDiffAt ℝ 1 l.h.gap x :=
  (l.valid.radGraph_reg.cd_gap (mem_univ _) hx).of_le (by decide)

lemma beacon_ok : Potential (tx l.P 0) l.beacon :=
  ⟨ext_per (fun _ => by rw [gap_shift]) _, ext_cd (fun _ hx => (l.cd_gap hx).pow _) _⟩

lemma beacon_pos {x} (hx : l.h.gap x ≠ 0) : 0 < l.beacon x :=
  convex_Ioi (0 : ℝ) (sq_pos_of_ne_zero hx) (mem_Ioi.mpr zero_lt_one)
    (Real.smoothTransition.nonneg _) (sub_nonneg.mpr (Real.smoothTransition.le_one _))
    (add_sub_cancel _ _)

lemma beacon_eq {x} (hx : l.h.gap x = 0) : l.beacon x = 0 :=
  (l.ext_germ _ _ hx).eq_of_nhds.trans (by rw [hx]; simp)

lemma marker_ok : Potential (tx l.P 0) l.markerFn :=
  ⟨ext_per (fun _ => by rw [face_shift, gap_shift]) _,
   ext_cd (fun _ hx => ((l.cd_face hx).mul (l.cd_gap hx)).neg) _⟩

lemma wt_ok (m) : Potential (tx l.P 0) (l.wt m) :=
  ⟨ext_per (fun _ => by rw [k_shift, H_shift]) _,
    ext_cd (fun x hx =>
      (contDiffAt_const.mul (((l.cd_k hx).dotProduct (l.cd_k hx)).log (l.kk x))).add
      (((l.cd_H hx).log (l.H_pos x).ne').neg)) _⟩

private lemma dmarker {x} (hx : l.h.gap x = 0) (v) :
    fderiv ℝ l.markerFn x v = l.k x ⬝ᵥ v := by
  have h := l.sp_ne hx
  have df := (l.cd_face h).differentiableAt one_ne_zero
  have dg := (l.cd_gap h).differentiableAt one_ne_zero
  have eq : l.k x ⬝ᵥ v = -(l.face x * fderiv ℝ l.h.gap (l.proj x) v) := by
    rw [k, neg_dotProduct, l.valid.conormal]; rfl
  rw [markerFn, (l.ext_germ _ _ hx).fderiv_eq, eq, l.proj_eq hx]
  simp [fderiv_fun_mul df dg, hx]

private lemma curve_cd (x) : ContDiff ℝ 1 (l.k ∘ l.γ x) :=
  contDiff_iff_contDiffAt.mpr fun t =>
    (l.cd_k (l.sp_ne (l.gap_γ x t))).comp _ (l.ham x).smooth.contDiffAt

private lemma dwt (m) (x) (t) :
    fderiv ℝ (l.wt m) (l.γ x t) (deriv (l.γ x) t) =
      2 * -(m : ℝ) * (l.k (l.γ x t) ⬝ᵥ deriv (l.k ∘ l.γ x) t) /
          (l.k (l.γ x t) ⬝ᵥ l.k (l.γ x t)) +
      -(deriv (l.H ∘ l.γ x) t / l.H (l.γ x t)) := by
  have dh : DifferentiableAt ℝ (l.H ∘ l.γ x) t :=
    ((l.cd_H (l.sp_ne (l.gap_γ x t))).differentiableAt one_ne_zero).comp _
      ((l.ham x).smooth.differentiable one_ne_zero t)
  have dk := ((l.curve_cd x).differentiable one_ne_zero t).hasDerivAt
  have h := (((dk.dotProduct dk).log (l.kk _)).const_mul (-(m : ℝ))).add
    (dh.hasDerivAt.log (l.H_pos _).ne').neg
  refine (((l.wt_ok m).2.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt _
    ((l.ham x).smooth.differentiable one_ne_zero t).hasDerivAt).unique
    ((h.congr_of_eventuallyEq (.of_forall fun r =>
      by rw [comp_apply, wt, (l.ext_germ _ _ (l.gap_γ x r)).eq_of_nhds]; rfl)).congr_deriv ?_)
  simp only [comp_apply]
  rw [dotProduct_comm (deriv _ _)]
  ring

private lemma dk (x) : deriv (l.k ∘ l.γ x) (x 0) =
    deriv (l.ξ x) (x 0) + l.a x • l.k x := by
  rw [show l.k ∘ l.γ x = l.M x • l.ξ x from funext (l.k_γ x)]
  rw [((l.dM x).smul ((l.ham x).smooth_k.differentiable one_ne_zero _).hasDerivAt).deriv,
    M_self, ξ_self, one_smul]

/-! ## The pure test -/

private lemma lyap_gen (x) {q} (hq : l.Matches q x)
    (k a m B b v) :
    lyap q k ((q.1 *ᵥ k) 0) a m B b v =
      b v v + 2 * B v (gen (l.p x) k a (m + 1 / 2) v) := by
  rw [lyap, gen_alg, gen, map_sub, map_smul, map_smul, map_add, map_smul,
    hq.pureJet, hq.two, hq.one]
  rfl

private lemma start [StressAPI] [NFAPI] {m : ℕ} {B}
    (hb : l.GoodFiber (m + 1/2) B) (cd : ContDiff ℝ 1 B)
    {x} (hx : l.h.gap x = 0) {q} (hq : l.Matches q x) :
    Start q (B x) (grad B x) (fderiv ℝ l.markerFn x) (fderiv ℝ (l.wt m) x) m := by
  have init : l.γ x (x 0) = x := (l.γ_self _).trans (l.proj_eq hx)
  have null := (l.ham x).null (x 0)
  have vel := (l.ham x).velocity (x 0)
  have eq : q.1 = (l.g x)⁻¹ := hq.one.trans (l.principal x)
  rw [init, ξ_self, ← eq] at null vel
  have hz : (q.1 *ᵥ l.k x) 0 = l.H x := by
    rw [eq, H, l.proj_eq hx]; rfl
  rw [hz] at vel
  have db := hasDeriv_comp cd (l.ham x).smooth (x 0)
  rw [init] at db
  refine ⟨l.k x, null, hz.symm ▸ l.H_pos x, l.dmarker hx,
    fun _ hs hw hp =>
      pure_neg (a := l.a x) (k' := deriv (l.k ∘ l.γ x) (x 0))
        (h' := deriv (l.H ∘ l.γ x) (x 0)) null hz vel ?_ ?_ rfl
        (l.H_pos x) (l.kk x) ?_ ?_ hs hw hp⟩
  · intro i
    rw [dk, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_right,
      (l.ham x).ham, init, ξ_self, ← eq, hz, hq.two, l.gradient, zero_mul, add_zero]
    field_simp [(l.H_pos x).ne']
    rfl
  · have he : l.H ∘ l.γ x = (fun t => hCLM (l.ig (l.γ x t)) ((l.k ∘ l.γ x) t)) := by
      funext t
      rw [comp_apply, H, l.proj_eq (l.gap_γ _ _)]; rfl
    rw [he, deriv_h l.cd_ig (l.ham x).smooth (l.curve_cd x),
      comp_apply, init, hq.two, l.gradient, hq.one, l.principal]
  · intro v hv
    rw [← hz, l.lyap_gen x hq]
    exact hb.lyap hx db v hv
  · simpa only [init] using l.dwt m x (x 0)

private lemma fill {B} {ℓ} (hb : l.GoodFiber ℓ B) {I} (hi : PosFiber I) :
    l.GoodFiber ℓ (extend B I) ∧ ContDiff ℝ 1 (extend B I) ∧ ∀ x, PosFiber (extend B I x) := by
  have cd := ext_cd (fun _ => hb.cd) I
  have pos (x) : PosFiber (extend B I x) := by
    by_cases hx : sp x = 0
    · rwa [(ext_axis B I hx).eq_of_nhds]
    exact convex_posFiber (hb.pos hx) hi (Real.smoothTransition.nonneg _)
      (sub_nonneg.mpr (Real.smoothTransition.le_one _)) (add_sub_cancel _ _)
  refine ⟨⟨ext_per hb.per _, fun _ => cd.contDiffAt, fun _ => pos _, ?_⟩, cd, pos⟩
  intro x hx b db
  have eq : extend B I ∘ l.γ x = B ∘ l.γ x :=
    funext fun t => (l.ext_germ _ _ (l.gap_γ x t)).eq_of_nhds
  rw [eq] at db
  rw [(l.ext_germ _ _ hx).eq_of_nhds]
  exact hb.lyap hx db

lemma starts [StressAPI] [NFAPI] [EAlg.Reduced.TransportAPI] {m : ℕ}
    (hν : ((m : ℝ) + 1/2) * l.ν < 1) :
    ∃ B : V 4 → Fiber Einstein.Sym, Periodic B (tx l.P 0) ∧ ContDiff ℝ 1 B ∧ (∀ x, PosFiber (B x)) ∧
      ∀ {x}, l.h.gap x = 0 → ∀ {q}, l.Matches q x →
        Start q (B x) (grad B x) (fderiv ℝ l.markerFn x) (fderiv ℝ (l.wt m) x) m := by
  obtain ⟨B, hb⟩ := l.goodFiber _ (by positivity) hν
  obtain ⟨I, hI⟩ := StressAPI.exists_posFiber Einstein.Sym
  obtain ⟨g,c,p⟩ := l.fill hb hI
  exact ⟨_, g.per, c, p, fun hx => l.start g c hx⟩

end Core.Redshift.Lab
end

/-!
# Strict bulk damping for the VI core

Discharge `BulkProviderAPI`. Inputs are a calibrated duet, the
edge, and avoidance of past-region senders. No pin or NS hypothesis.
-/

section
namespace Core.Redshift

open _root_.Set _root_.Filter SmoothBranching.Gate SmoothBranching.Gate.Auxiliary SmoothBranching.World SmoothBranching.Geometry
open scoped Matrix.Norms.Elementwise Topology
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

/-! ## Trapping and core -/

namespace Lab
variable (l : Lab)

private lemma attracts {R : Gate.Region}
    (hk : ∀ x ∈ R.K, rim ≤ rad (sp x) ∧ l.h.gap x ≤ 0) :
    AttractsTo R (fun x => (Cone.ofSlice (l.g x)).causal) l.beacon := by
  rintro p ⟨L, hp⟩ mem hv
  have cp : (Lor.ofSlice l.g).CausalOn p univ :=
    causalOn hp (fun _ _ h => (hv _ _ h).2)
  have in_shell (s) : p s ∈ shell rim stop := by
    obtain ⟨h, g⟩ := hk _ (mem s)
    exact ⟨h, (sub_nonpos.mp g).trans (l.edge.bounds _ _).2.le⟩
  refine tendsto_const_nhds.congr fun t => (l.beacon_eq ?_).symm
  refine ((hk _ (mem t)).2).eq_or_lt.resolve_right fun ht => ?_
  obtain ⟨T, bound⟩ := l.edge.finite _ ht
  obtain ⟨s, hs⟩ := exists_lt (min t (T - p 0 0))
  obtain ⟨hst, hT⟩ := lt_min_iff.mp hs
  have h := bound _ ((cp.mono (subset_univ _)).causal hst.le (fun u _ => in_shell u))
  change T ≤ p s 0 at h
  rw [time_of_lipschitz hp (fun _ _ h => (hv _ _ h).1)] at h
  exact (lt_sub_iff_add_lt.mp hT).not_ge h

variable [WaveEscapeAPI] [StressAPI] [Einstein.NFAPI] [EAlg.Reduced.TransportAPI]

private lemma core [CollectionAPI] {K : Set (V 4)} (r : Ramps l.P K l.ig)
    (hk : ∀ x ∈ K, rim ≤ rad (sp x) ∧ l.h.gap x ≤ 0)
    (j : ℕ) (hν : ((j : ℝ) + 1/2) * l.ν < 1) : RobustCore l.P K l.p j := by
  obtain ⟨_, _, fit⟩ := r.fit
  obtain ⟨R, pe, rfl⟩ := CollectionAPI.exists_region l.per.pos r.closed r.periodic ⟨_, fit⟩
  obtain ⟨B, per, cd, pos, start⟩ := l.starts hν
  obtain ⟨pd, c⟩ := l.beacon_ok
  have hz := l.marker_ok
  have hw := l.wt_ok j
  rw [← pe] at per pd hz hw ⊢
  intro p pp cp hp
  have eq (x) : (p x).1⁻¹ = l.g x := by
    rw [(hp x).1, l.principal]; exact (l.slice x).inv_inv
  refine Bulk.core_of_start (R := R) (Bulk.step R ▸ pp.time) cp.continuousOn
    (fun x _ => by rw [StressAPI.goodWave_iff, eq]; exact l.slice x)
    pd c.continuous ?_ ?_ per cd pos hz hw ?_
  · exact fun x => by
      by_cases hx : l.h.gap x = 0
      · exact (l.beacon_eq hx).ge
      exact (l.beacon_pos hx).le
  · simpa only [waveCone, eq] using l.attracts hk
  · intro x hx
    exact start (not_not.mp fun h => (l.beacon_pos h).ne' hx)
      ⟨(hp x).1, (hp x).2.1, (hp x).2.2⟩

end Lab

/-! ## Calibration -/

open SmoothBranching.Merger SmoothBranching.BaseStation SmoothBranching.ECore SmoothBranching.Cal

-- If turn costs are controlled on the entire sphere, partial turns
-- cost a bounded additive error.

private lemma grid {f : ℝ → ℝ} {z : ℤ → ℝ} {T ν C : ℝ} (ht : 0 < T) (hn : 0 ≤ ν)
    (near : ∀ (n : ℤ) t, |t - -(n * T)| ≤ T → |f t - z n| ≤ C)
    (jump : ∀ n, z (n+1) - z n ∈ Icc 0 (ν*T)) (s t : ℝ) :
    |f t - f s| ≤ (2*C + ν*(2*T)) + ν*|t-s| := by
  have hz : Monotone z :=
    monotone_int_of_le_succ fun n => sub_nonneg.mp (jump n).1
  have hw : Monotone (fun n : ℤ => ν * (n * T) - z n) := by
    apply monotone_int_of_le_succ
    intro n
    push_cast
    linarith only [(jump n).2]
  have close (r : ℝ) : ∃ n : ℤ, |r - -(n*T)| ≤ T := by
    obtain ⟨n, ⟨h1,h2⟩, -⟩ := existsUnique_add_zsmul_mem_Ico ht r 0
    rw [zsmul_eq_mul] at h1 h2
    exact ⟨n, abs_le.mpr ⟨by linarith only [h1,ht], by linarith only [h2]⟩⟩

  have up (a b : ℝ) : f b - f a ≤ (2*C + ν*(2*T)) + ν*|b-a| := by
    obtain ⟨i,p⟩ := close a
    obtain ⟨j,q⟩ := close b
    have lower := (abs_le.mp (near _ _ p)).1
    have upper := (abs_le.mp (near _ _ q)).2
    have span : (j:ℝ) * T - i * T ≤ 2*T + |b-a| := by
      linarith only [(abs_le.mp q).2, (abs_le.mp p).1, neg_abs_le (b-a)]
    have diff : z j - z i ≤ ν * (2*T + |b-a|) := by
      rcases le_total j i with le|le
      · exact (sub_nonpos.mpr (hz le)).trans (by positivity)
      · apply le_trans _ (mul_le_mul_of_nonneg_left span hn)
        linarith only [hw le]
    linarith only [lower,upper,diff]
  exact abs_sub_le_iff.mpr ⟨up s t, (up t s).trans_eq (by rw [abs_sub_comm])⟩

attribute [local instance] Sheet.makeRay

open SmoothBranching.Geometry.Sheet in
private lemma frequency {h : Sheet} {g : Bichar.Met} {P T ν : ℝ}
    (v : h.Valid g) (hp : h.Periodic g P) (ht : 0 < T) (hn : 0 ≤ ν)
    (price : ∀ (n : ℤ) x, rad x = 1 →
      Listen.cost g h (-(n * T)) (-(((n+1:ℤ):ℝ) * T)) x ∈ Icc 0 (ν*T)) :
    ∃ B, ∀ s x t, |Real.log (h.m g s x t)| ≤ B + ν*|t-s| := by
  have r := v.raw
  let fee s x t := Real.log (h.m g s x t) + Real.log (h.facing s x)

  have st : Steady P (fun s x t => |fee s x t|) := by
    refine ⟨fun s x t => ?_, matches_zero_of_cont fun s x t hx => ?_⟩
    · have eq : h.facing (s+P) x = h.facing s x :=
        congrArg (fun h' : Sheet => h'.facing s x) hp.sheet
      dsimp only [fee]
      rw [r.m_period hp, eq]
    · have c : ContinuousAt (fun y : ℝ × V 3 => h.facing y.1 y.2) (s,x) :=
        (v.reg s hx).continuousAt.snd.dotProduct
          ((contDiffAt_angle (k := 1) (rad_pos_iff.mp (hx.symm ▸ zero_lt_one))).continuousAt.comp
            continuousAt_snd)
      exact (((r.continuousAt_m s hx t).log (r.m_pos ..).ne').add
        ((c.log (v.facing_ne _ _)).comp (x := (s,x,t))
          (continuousAt_fst.prodMk continuousAt_snd.fst))).abs
  obtain ⟨C, short⟩ := st.short hp.pos T
  refine ⟨2*C + ν*(2*T), fun s x t => ?_⟩
  let f a := Real.log (h.m g s x a)
  let y a := h.step g s x a
  let z a := f a - Real.log (h.facing a (y a))
  have diff (a b : ℝ) : f b - z a = fee a (y a) b := by
    dsimp only [z, f, fee, y]
    rw [r.m_comp s x a b, Real.log_mul (r.m_pos ..).ne' (r.m_pos ..).ne']
    ring

  have cost (a b : ℝ) : z b - z a = Listen.cost g h a b (y a) := by
    have eq : h.step g a (y a) b = y b := r.step_comp ..
    change f b - Real.log (h.facing b (y b)) - _ = _
    rw [sub_right_comm, diff, Listen.cost, eq, Real.log_div,
      Real.log_mul (r.m_pos ..).ne' (v.facing_ne _ _)]
    · exact mul_ne_zero (r.m_pos ..).ne' (v.facing_ne _ _)
    · exact v.facing_ne _ _
  have zero : f s = 0 := by unfold f; rw [r.m_self, Real.log_one]
  change |f t| ≤ _
  rw [← sub_zero (f t), ← zero]
  refine grid (z := fun n => z (-(n*T))) ht hn (fun n b hb => ?_) (fun n => ?_) _ _
  · rw [diff]; exact short _ _ _ (h.rad_step ..) hb
  · rw [cost]; exact price n _ (h.rad_step ..)

private lemma ramps [Target] [BaseStation] [BiGauge] [ECore] [EBase] [BaseOK]
    [Sheet.BridgeAPI] [DampingAPI] {h : Sheet} (he : h.Edge e rim stop) (hp : h.Periodic e P)
    (hg : Γ = h.extGraph) :
    Ramps P K (fun x => (e x)⁻¹) := by
  rw [K, hg]
  have front : h.Front e := ⟨he.toValid, he.face⟩
  refine DampingAPI.ramps_annulus BaseOK.P_pos rim_pos (s := stop) (by norm_num [stop])
    (he.ext_reg.of_le (by decide)) (RadGraph.periodic_gap hp.ext_period)
    (fun t u hu => ?_) ⟨BaseOK.period_e, EBase.per⟩ EBase.cd.continuous EBase.sliced
    radial front.outflow
  rw [Sheet.ext_radius (q := (t,u)) hu]
  exact Ioo_subset_Icc_self (he.bounds t u)

public theorem bulkProviderAPI [SiteCore] [SiteData] [Cusp.Engine] [EdgeFacts]
    [Sheet.BridgeAPI] [Einstein.NFAPI] [EAlg.Reduced.ReducedAPI] [EAlg.Reduced.TransportAPI]
    [DampingAPI] [CollectionAPI] [WaveEscapeAPI] [StressAPI] : BulkProviderAPI where
  ready := by
    intro _ _ bs _ _ _ _ env laser s h T hs base gauge hg he clear lower ht price
    have per : h.Periodic e P := he.periodic BaseOK.P_pos (funext BaseOK.period_e)
    have lj : (100 : ℝ) ≤ Plus.j := by
      exact_mod_cast ((show 100 ≤ reserve Target.r by unfold reserve; omega).trans lower)
    have pos : (0 : ℝ) < 4 * Plus.j := by linarith only [lj]
    have upper : Plus.j ≤ ⌈P⌉₊ := by
      obtain ⟨a,b⟩ := price 0 _ (rad_angle 0)
      have le : (Plus.j:ℝ) ≤ T := by linarith only [(le_div_iff₀ pos).mp (a.trans b), lj]
      exact_mod_cast le.trans (ht.2.trans (Nat.le_ceil _))
    let ν := (4 * (Plus.j:ℝ))⁻¹
    have mild : ν ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [lj])
    have room (j : ℕ) (hj : j ≤ Plus.j + 100) : ((j:ℝ)+1/2) * ν < 1 := by
      rw [← div_eq_mul_inv]
      exact (div_lt_one pos).mpr (by
        have le : (j:ℝ) ≤ Plus.j + 100 := by exact_mod_cast hj
        linarith only [lj, le])
    obtain ⟨C,hf⟩ := frequency he.toValid per ht.1
      (show 0 ≤ ν from (inv_pos.mpr pos).le) (fun n x hx =>
        Icc_subset_Icc zero_le_one (show T / (4 * Plus.j) ≤ ν*T from (div_eq_inv_mul ..).le)
          (price n x hx))
    have r := ramps he per hg
    have hk : K = {x | rim ≤ rad (sp x) ∧ h.gap x ≤ 0} := by
      rw [K, hg, Sheet.ext_gap]
    obtain ⟨d, pd, cd, damp⟩ := damp_duet hs base gauge
    let l : Lab := {
      h, g := e, P, edge := he, per
      cd_g := EBase.cd.of_le
        (by exact_mod_cast show 2 ≤ reserve Target.r from by unfold reserve; omega)
      slice := EBase.sliced
      S := BiGauge.e
      cd_S := EBase.smooth.of_le (by decide)
      per_S := EBase.time_s
      d, cd_d := cd, per_d := pd
      damp x hx := by
        have ran : rad (sp x) ∈ Icc rim stop := by
          rw [sub_eq_zero.mp hx]
          exact Ioo_subset_Icc_self (he.bounds _ _)
        exact damp x ran (clear x (hk.symm.subset ⟨ran.1, hx.le⟩))
      C, ν, mild
      freq := hf }
    exact ⟨lower, upper, r,
      fun j hj => l.core r (fun _ hx => hk.subset hx) j (room j hj)⟩

end Core.Redshift
end

namespace Assembly.Core
attribute [scoped instance] BlackHoleFormation.Core.Redshift.bulkProviderAPI
end Assembly.Core

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
