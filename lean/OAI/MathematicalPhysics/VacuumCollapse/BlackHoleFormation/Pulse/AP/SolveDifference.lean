module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveLawCalc
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveEnergyAPI
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Operator

/-! # Linear bound for the difference of two fields -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP

set_option autoImplicit false

noncomputable section

open Filter Set
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {P E : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma local_lip {ι : Type} {l : Filter ι} {x y : P} {f : P → E} {u v : ι → P}
    (hx : ContDiffAt ℝ 1 f x) (hy : ContDiffAt ℝ 1 f y)
    (hu : Tendsto u l (𝓝 x)) (hv : Tendsto v l (𝓝 y)) :
    ∃ C, ∀ᶠ i in l, dist (f (u i)) (f (v i)) ≤ C * dist (u i) (v i) := by
  rcases eq_or_ne x y with rfl | ne
  · obtain ⟨C, s, hs, hC⟩ := hx.exists_lipschitzOnWith
    refine ⟨C, ?_⟩
    filter_upwards [hu hs, hv hs] with i hu hv
    exact hC.dist_le_mul _ hu _ hv
  · obtain ⟨C, hC⟩ := exists_gt (dist (f x) (f y) / dist x y)
    have lim := (hx.continuousAt.tendsto.comp hu).dist (hy.continuousAt.tendsto.comp hv)
    exact ⟨C, (lim.eventually_lt ((hu.dist hv).const_mul C)
      ((div_lt_iff₀ (dist_pos.mpr ne)).mp hC)).mono fun _ h => h.le⟩

namespace Law

@[expose] public def matrix (S : Law P E) (a : Pt → P) (u : Pt → E) (i : Fin 4) (p : Pt) :
    E →L[ℝ] E := S.A i (a p, u p)

variable {S : Law P E} {a : Pt → P} {u v : Pt → E} {p : Pt}

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
private lemma apply_sub (du : DifferentiableAt ℝ u p) (dv : DifferentiableAt ℝ v p) :
    Operator.apply (S.matrix a u) (u - v) p - (S.resid a u p - S.resid a v p) =
      S.eval ((a p, v p), legD v p) - S.eval ((a p, u p), legD v p) := by
  simp only [Operator.apply, fderiv_sub du dv, matrix, sub_apply, map_sub,
    Finset.sum_sub_distrib, resid, eval, legD]
  abel

public lemma Sound.difference (h : S.Sound)
    (ca : ContinuousAt a p) (cu : ContDiffAt ℝ 1 u p) (cv : ContDiffAt ℝ 1 v p)
    (hu : (a p, u p) ∈ S.dom) (hv : (a p, v p) ∈ S.dom) :
    ∃ C, ∀ᶠ q in 𝓝 p,
      ‖Operator.apply (S.matrix a u) (u - v) q - (S.resid a u q - S.resid a v q)‖ ≤
        C * ‖u q - v q‖ := by
  have cd : ContinuousAt (legD v) p := (cd_legD (m := 0) cv (by simp)).continuousAt
  obtain ⟨C, hC⟩ := local_lip ((h.cd_eval hv _).of_le (by simp))
    ((h.cd_eval hu _).of_le (by simp))
    ((ca.prodMk cv.continuousAt).prodMk cd)
    ((ca.prodMk cu.continuousAt).prodMk cd)
  refine ⟨C, ?_⟩
  filter_upwards [cu.eventually (by simp), cv.eventually (by simp), hC] with q cu cv hq
  rw [apply_sub (cu.differentiableAt one_ne_zero) (cv.differentiableAt one_ne_zero),
    ← dist_eq_norm, ← dist_eq_norm, dist_comm (u q)]
  simpa [Prod.dist_eq] using hq

/-- Regular background field for the energy method. -/
public structure Scene (S : Law P E) (D : Set Pt) (a : Pt → P) (u : Pt → E) : Prop where
  ca : ∀ p ∈ D, ContDiffAt ℝ 1 a p
  cu : ∀ p ∈ D, ContDiffAt ℝ 1 u p
  dom : ∀ p ∈ D, (a p, u p) ∈ S.dom
  timely : ∀ r t, 0 < r → ∃ d, ∀ p ∈ restrictQ D r t, S.Timely d (a p, u p)

namespace Scene

variable {D : Set Pt} (h : S.Scene D a u) (hS : S.Sound)
include h hS

public lemma regular : Operator.Regular D S.H (S.matrix a u) where
  mats p hp i := ((hS.cdA i (h.dom p hp)).of_le (by simp)).comp p
    ((h.ca p hp).prodMk (h.cu p hp))
  sym p hp i v w := (hS.sym i _ (h.dom p hp) v w).trans (hS.energy.1 ..)
  timely r t hr := (h.timely r t hr).imp fun _ hd p hp => (hd p hp).2

public lemma unique [FiniteDimensional ℝ E] {σ : ℝ}
    (hD : RingCompact D) (hσ : σ ≠ 0)
    (cv : ∀ p ∈ D, ContDiffAt ℝ 1 v p)
    (hv : ∀ p ∈ D, (a p, v p) ∈ S.dom)
    (eqn : ∀ p ∈ interior D, S.resid a u p = S.resid a v p)
    (bdry : ∀ p ∈ D, u p = v p ∨ Protected D p (fun φ =>
      0 ≤ σ * S.H (Operator.symbol (S.matrix a u) p φ (u p - v p)) (u p - v p))) :
    EqOn u v D := by
  intro p hp
  apply sub_eq_zero.mp
  refine Operator.vanish hσ hD (h.regular hS) (fun q hq => (h.cu q hq).sub (cv q hq)) ?_
    (fun q hq => (bdry q hq).imp_left fun e => sub_eq_zero.mpr e) p hp
  intro q hq
  obtain ⟨C, hC⟩ := hS.difference (h.ca q hq).continuousAt (h.cu q hq) (cv q hq)
    (h.dom q hq) (hv q hq)
  refine ⟨C, hC.mono fun x hx e => ⟨_, rfl, ?_⟩⟩
  rw [eqn x e, sub_self, sub_zero] at hx
  exact hx

end Scene
end Law

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP
