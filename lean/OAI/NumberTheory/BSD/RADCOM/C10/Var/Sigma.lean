module

public import OAI.NumberTheory.BSD.RADCOM.C10.Var.World
import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Lift
import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Rank
import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Cost
import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Degree
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Sorted
import OAI.NumberTheory.BSD.RADCOM.C10.Var.HessAPI
import OAI.NumberTheory.BSD.RADCOM.C10.Slots.ReadingAPI

/-!
# Limiting slope of a template

The derivative of rank in direction Y, ultralimited along a generic
filter, is a modular lower bound on vertical degree at templates.
It is exact at frame endpoints, and bounded from below by the
certificate on strong witnesses.

Frame and limiting slope are stable under extension.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Walk
open Filter Topology DualVar Drift OAI.NumberTheory.HeckeWeil.AR
open scoped RealInnerProductSpace

variable {s : Kit} {Ω : Samples} {D C : Type} {a : D → C}
  [Finite D] {G : Sheet} [G.Length]
  {S T : Stage s Ω a} {g : HMat D} {U : Ultrafilter (HMat D)}

local notation "𝕌" => (U : Filter (HMat D))

namespace Frame
variable [s.Law] [s.CostLimit] (F : Frame S g) (e : S.Ext T)

omit [s.CostLimit] in
lemma lift_mass {Z} (hz : Z ∈ T.dom) : T.mass (e.lift F.K) (e.lift F.T) Z = F.mfun Z := by
  rw [Stage.mass, e.ρ_lift hz, e.ρ_lift hz]
  rfl

lemma lift_input : EndpointIn T (e.lift F.K) (e.lift F.T) F.M := by
  refine ⟨e.lift_mono F.input.le, ?_, F.input.traceLip⟩
  filter_upwards [F.input.near, dom_nhds T] with Z h hz
  constructor
  · rw [e.ρ_lift hz, e.ρ_lift T.zero_mem_dom, h.rankT]
  · intro x; rw [e.h_lift hz, h.hT]
  · intro x; rw [e.h_lift hz, h.hK]
  · intro x t r ht hr
    rw [e.F_lift hz x _ ht hr, e.F_lift hz x _ ht (by positivity)]
    exact h.sat x ht hr
  · intro Y hy
    refine (h.deriv hy).congr_of_eventuallyEq_of_mem ?_ Set.self_mem_Ici
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact F.lift_mass e (T.mem_dom_of_le hz (le_add_of_nonneg_right (smul_nonneg ht hy)))

omit [s.CostLimit] in
lemma lift_center :
    F.M 0 = T.mass (e.lift F.K) (e.lift F.T) 0 • g := by
  rw [F.lift_mass e T.zero_mem_dom]
  exact F.center

def lift : Frame T g where
  K := e.lift F.K
  T := e.lift F.T
  M := F.M
  input := F.lift_input e
  center := F.lift_center e
  nonneg := F.nonneg
  bound := F.bound

lemma mfun_lift : (F.lift e).mfun =ᶠ[𝓝 0] F.mfun :=
  (dom_nhds T).mono fun _ => F.lift_mass e

variable [s.EndpointLaw] [Finite C]

lemma correction_lift (hU : Hess.Generic U) :
    correction (F.lift e).mfun s.a g U = correction F.mfun s.a g U := by
  unfold correction
  rw [(F.lift e).reg.along_congr hU (F.mfun_lift e), (F.mfun_lift e).eq_of_nhds]

lemma euler_lift :
    T.euler (F.lift e).K (F.lift e).T g = S.euler F.K F.T g := by
  have hf := (F.lift e).reg.atZero_congr (F.mfun_lift e)
  have h0 := (F.mfun_lift e).eq_of_nhds
  unfold mfun at hf h0
  unfold Stage.euler
  rw [hf, h0]

end Frame


namespace World

variable (w : World s Ω a G) {i j : w.r.Idx}

def slopeAt (A : (w.r.stage i).Tpl) (Z : HMat D) : ℝ :=
  fderiv ℝ (fun W => (w.r.stage i).ρ W A) Z w.Y

def sigma (U : Ultrafilter (HMat D)) (A : (w.r.stage i).Tpl) : ℝ :=
  (limUnder (U : Filter (HMat D)) (fderiv ℝ (fun W => (w.r.stage i).ρ W A))) w.Y

variable [s.Law] (hU : Hess.Generic U)
include hU

lemma diff_rank (A : (w.r.stage i).Tpl) :
    ∀ᶠ Z in 𝕌, DifferentiableAt ℝ (fun W => (w.r.stage i).ρ W A) Z :=
  hU.rademacher (lipAt_rank (w.r.stage i).zero_mem_dom A)

lemma tendsto_sigma (A : (w.r.stage i).Tpl) :
    Tendsto (w.slopeAt A) 𝕌 (𝓝 (w.sigma U A)) := by
  have h : Continuous (fun f : HMat D →L[ℝ] ℝ => f w.Y) := by fun_prop
  exact (h.tendsto _).comp (hU.tendsto_fderiv (lipAt_rank (w.r.stage i).zero_mem_dom A))

lemma sigma_lift (e : (w.r.stage i).Ext (w.r.stage j)) (A) :
    w.sigma U (e.lift A) = w.sigma U A := by
  have h : (fun Z => (w.r.stage j).ρ Z (e.lift A)) =ᶠ[𝓝 0]
      (fun Z => (w.r.stage i).ρ Z A) :=
    (dom_nhds _).mono fun Z hz => e.ρ_lift hz A
  refine tendsto_nhds_unique_of_eventuallyEq (w.tendsto_sigma hU _) (w.tendsto_sigma hU _) ?_
  filter_upwards [(h.fderiv (𝕜 := ℝ)).filter_mono hU.near] with Z hZ
  rw [slopeAt, slopeAt, hZ]

lemma sigma_val (A B : (w.r.stage i).Tpl) :
    w.sigma U (A ⊓ B) + w.sigma U (A ⊔ B) = w.sigma U A + w.sigma U B := by
  refine tendsto_nhds_unique_of_eventuallyEq
    ((w.tendsto_sigma hU _).add (w.tendsto_sigma hU _))
    ((w.tendsto_sigma hU _).add (w.tendsto_sigma hU _)) ?_
  let f (X : (w.r.stage i).Tpl) (Z) := (w.r.stage i).ρ Z X
  have h : f (A ⊓ B) + f (A ⊔ B) =ᶠ[𝓝 0] f A + f B :=
    (dom_nhds _).mono fun Z hz => (w.r.stage i).ρ_val hz A B
  filter_upwards [(h.fderiv (𝕜 := ℝ)).filter_mono hU.near, w.diff_rank hU A, w.diff_rank hU B,
    w.diff_rank hU (A ⊓ B), w.diff_rank hU (A ⊔ B)] with Z hZ ha hb hi hs
  unfold f at hZ
  rw [fderiv_add hi hs, fderiv_add ha hb] at hZ
  exact congrArg (fun g => g w.Y) hZ

lemma sigma_strong {A : (w.r.stage i).Tpl} {Q} (h : (w.r.stage i).Strong 0 A Q) :
    ⟪Q, w.Y⟫ ≤ w.sigma U A := by
  refine le_of_forall_lt_imp_le_of_dense fun c hc => ge_of_tendsto (w.tendsto_sigma hU A) ?_
  filter_upwards [(h.lower w.hy c hc).filter_mono hU.near, hU.pd, w.diff_rank hU A]
    with Z hZ hz hd using (hZ (by simpa) hd).le


variable [Finite C]

lemma sigma_le [s.FirstVar] [s.PosReturn] (A : (w.r.stage i).Tpl) :
    w.sigma U A ≤ w.v.deg (w.r.eval i A) := by
  refine le_of_forall_gt_imp_ge_of_dense fun b hb => le_of_tendsto (w.tendsto_sigma hU A) ?_
  obtain ⟨ε, hε, h⟩ := Metric.mem_nhdsWithin_iff.mp
    (w.weak.usc _ (w.recover.ok i A) b hb)
  have hρ : ∀ᶠ Z in 𝓝 0, (w.r.stage i).ρ 0 A - (w.r.stage i).ρ Z A < ε :=
    ((lipAt_rank (w.r.stage i).zero_mem_dom A).continuousAt.const_sub _).eventually
      (gt_mem_nhds (by simpa))
  filter_upwards [hρ.filter_mono hU.near, hU.pd, w.diff_rank hU A] with Z hρ hz hd
  obtain ⟨r, _, hle, hr, hl, hu⟩ := w.return_at (i := i) (.refl _) hz
  have ha : r A ≤ w.r.eval i A := by simpa using hle A
  have hdist : dist (r A) (w.r.eval i A) < ε := by
    rw [DistRank.eq, d1_of_le ha, w.law.rank, hl]
    exact hρ
  have hv : w.v.deg (r A) < b := h ⟨hdist, hr A⟩
  have hline : HasDerivAt (fun t : ℝ => Z + t • w.Y) w.Y 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const w.Y).const_add Z
  exact ((hu A).le (hd.hasFDerivAt.comp_hasDerivAt_of_eq _ hline (by simp))).trans hv.le


omit [Finite C] in
lemma sigma_T (F : w.frame i) :
    w.sigma U F.T = w.v.deg (w.r.eval i F.T) := by
  have hv : w.v.deg (w.r.eval i F.T) = 0 := by
    have hq : w.R.q (w.r.eval i F.T) = 0 := Reading.q_eq fun x => by
      rw [w.recover.deg, F.input.near.self_of_nhds.hT, HMat.zero_quad]
    change ⟪w.R.q _, w.Y⟫ = _
    rw [hq, inner_zero_left]
  have he : (fun Z => (w.r.stage i).ρ Z F.T) =ᶠ[𝓝 0] (fun _ => (w.r.stage i).ρ 0 F.T) :=
    F.input.near.mono fun _ h => h.rankT
  rw [hv]
  refine tendsto_nhds_unique_of_eventuallyEq (w.tendsto_sigma hU _) tendsto_const_nhds ?_
  filter_upwards [(he.fderiv (𝕜 := ℝ)).filter_mono hU.near] with Z hZ
  simp [slopeAt, hZ]

lemma sigma_K [s.EndpointLaw] (F : w.frame i) :
    w.sigma U F.K = w.v.deg (w.r.eval i F.K) := by
  have hq : w.R.q (w.r.eval i F.K) = -F.M 0 := Reading.q_eq fun x => by
    rw [w.recover.deg, F.input.near.self_of_nhds.hK, HMat.neg_quad]
  change _ = ⟪w.R.q _, w.Y⟫
  rw [hq, inner_neg_left]
  have ht : Tendsto (fun Z => -⟪F.M Z, w.Y⟫) 𝕌 (𝓝 (-⟪F.M 0, w.Y⟫)) := by
    exact ((F.output.lip.continuousAt.tendsto.mono_left hU.near).inner tendsto_const_nhds).neg
  have he : (fun Z => (w.r.stage i).ρ Z F.K) =ᶠ[𝓝 0]
      (fun Z => (w.r.stage i).ρ 0 F.T - (w.r.stage i).mass F.K F.T Z) :=
    F.input.near.mono fun _ h => by simp only [Stage.mass, h.rankT, sub_sub_cancel]
  refine tendsto_nhds_unique_of_eventuallyEq (w.tendsto_sigma hU _) ht ?_
  filter_upwards [(he.fderiv (𝕜 := ℝ)).filter_mono hU.near, F.output.grad.filter_mono hU.near]
    with Z hZ hgrad
  rw [slopeAt, hZ, fderiv_const_sub, neg_apply, hgrad]

end World
end OAI.NumberTheory.BSD.RADCOM.C10.Walk
