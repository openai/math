module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Cyc.Cyc

/-!
# Transfer of convergence via a linear relation

If the graph in the product of two Banach spaces expresses the values
in one as bounded by those of the other, closure of the graph witnesses the
transfer even if initially defined on nice data only.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TendsCAt

set_option autoImplicit false

open SmoothBranching.Extensions

open _root_.Filter
open scoped Topology

variable {X A B ι : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  {l : Filter ι} {f : ι → X → A} {f₀ : X → A} {g : ι → X → B} {g₀ : X → B}
  {x : X} {m : ℕ}

public theorem reflect_isometry [CompleteSpace A] (L : A →ₗᵢ[ℝ] B)
    (h : TendsCAt m l (fun i => L ∘ f i) (L ∘ f₀) x) : TendsCAt m l f f₀ x := by
  have d₀ := Cyl.Cyc.reflect_contDiffAt L h.contDiffAt
  have d := (h.eventually_contDiffAt le_rfl (by simp)).mono fun z => Cyl.Cyc.reflect_contDiffAt L
  refine ⟨d₀, fun hk _ => d.mono fun _ hd => hd.of_le hk, fun j hj => ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  refine (tendsto_iff_dist_tendsto_zero.mp (h.tendsto_jet j hj)).congr' (d.mono fun z hd => ?_)
  let Q := L.toContinuousLinearMap
  change dist (iteratedFDeriv ℝ j (Q ∘ f z.1) _) (iteratedFDeriv ℝ j (Q ∘ f₀) _) = dist _ _
  rw [Q.iteratedFDeriv_comp_left hd hj, Q.iteratedFDeriv_comp_left d₀ hj,
    dist_eq_norm, dist_eq_norm]
  refine Eq.trans ?_ (L.norm_compContinuousMultilinearMap _)
  congr 1
  ext
  exact (map_sub Q _ _).symm

public theorem transfer [CompleteSpace A] [CompleteSpace B]
    (hf : TendsCAt m l f f₀ x)
    (R : Submodule ℝ (A × B)) (bound : ∀ p ∈ R, ‖p.2‖ ≤ ‖p.1‖)
    (hr : ∀ᶠ z in l ×ˢ 𝓝 x, (f z.1 z.2, g z.1 z.2) ∈ R)
    (hr₀ : ∀ᶠ y in 𝓝 x, (f₀ y, g₀ y) ∈ R) :
    TendsCAt m l g g₀ x := by
  classical
  let S := R.topologicalClosure
  let L : S →ₗᵢ[ℝ] A := {
    (LinearMap.fst ℝ A B).comp S.subtype with
    norm_map' := fun p => (max_eq_left (closure_minimal bound
      (isClosed_le continuous_snd.norm continuous_fst.norm) p.property)).symm
  }
  let send : A × B → S := fun p => if h : p ∈ R then ⟨p, R.le_topologicalClosure h⟩ else 0
  have e p (hp : p ∈ R) : p = (send p).val := by simp [send, hp]
  have t : TendsCAt m l (fun i y => send (f i y, g i y)) (fun y => send (f₀ y, g₀ y)) x :=
    reflect_isometry L (hf.congr (hr.mono fun _ h => congrArg Prod.fst (e _ h))
      (hr₀.mono fun _ h => congrArg Prod.fst (e _ h)))
  exact (t.andThen S.subtypeL.contDiff.contDiffAt.snd.tendsCAt).congr
    (hr.mono fun _ h => (congrArg Prod.snd (e _ h)).symm)
    (hr₀.mono fun _ h => (congrArg Prod.snd (e _ h)).symm)

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TendsCAt
