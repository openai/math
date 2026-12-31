module

public import OAI.NumberTheory.Langlands.BlochKato.Canopy.Velocity
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Orthogonal sums of velocities

Identifying the relevant Hilbert sum with a subspace. This lets us run
the finite-projection argument one phase space at a time.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Canopy

open MeasureTheory Filter
open scoped RealInnerProductSpace Topology

section
variable {F G : Type*} [NormedAddCommGroup F] [NormedAddCommGroup G]
  [InnerProductSpace ℝ F] [InnerProductSpace ℝ G]

private def send (L : F →L[ℝ] G) : Velocity F →L[ℝ] Velocity G :=
  L.compLpL 2 ray

private lemma send_ae (L : F →L[ℝ] G) (x : Velocity F) :
    send L x =ᵐ[ray] fun t => L (x t) := L.coeFn_compLpL x

private lemma inner_send (L : F →L[ℝ] G) (R : G →L[ℝ] F)
    (h : ∀ a b, ⟪L a, b⟫ = ⟪a, R b⟫) (x : Velocity F) (y : Velocity G) :
    ⟪send L x, y⟫ = ⟪x, send R y⟫ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [send_ae L x, send_ae R y] with t ht kt
  simp only [ht, kt, h]

private lemma send_path [CompleteSpace F] [CompleteSpace G] (L : F →L[ℝ] G)
    (x : Velocity F) (s : ℝ) :
    path (send L x) s = L (path x s) := by
  have i : IntegrableOn x (Set.Ioc 0 s) ray :=
    (((Lp.memLp x).locallyIntegrable (by norm_num)).integrableOn_isCompact
      isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  rw [path_eq, path_eq, ← L.integral_comp_comm i]
  exact integral_congr_ae (ae_restrict_of_ae (send_ae L x))
end

variable {ι : Type*} {G : ι → Type*} [∀ i, NormedAddCommGroup (G i)]
  [∀ i, InnerProductSpace ℝ (G i)]

def extract (i : ι) : Velocity (lp G 2) →L[ℝ] Velocity (G i) :=
  send (lp.evalCLM ℝ G 2 i)

lemma path_extract [∀ i, CompleteSpace (G i)]
    (x : Velocity (lp G 2)) (i : ι) (s : ℝ) :
    path (extract i x) s = path x s i := send_path (lp.evalCLM ℝ G 2 i) x s

section
variable [DecidableEq ι]

private def inj (i : ι) : Velocity (G i) →L[ℝ] Velocity (lp G 2) :=
  send (lp.singleContinuousLinearMap ℝ G 2 i)

private lemma inner_inj (i : ι) (x : Velocity (G i)) (y : Velocity (lp G 2)) :
    ⟪inj i x, y⟫ = ⟪x, extract i y⟫ :=
  inner_send (lp.singleContinuousLinearMap ℝ G 2 i) (lp.evalCLM ℝ G 2 i)
    (fun _ _ => lp.inner_single_left ..) x y

private lemma loop_ae (i j : ι) (x : Velocity (G i)) :
    extract j (inj i x) =ᵐ[ray] fun t => (lp.single (E := G) 2 i (x t)) j := by
  refine (send_ae (lp.evalCLM ℝ G 2 j) (inj i x)).trans ?_
  exact (send_ae (lp.singleContinuousLinearMap ℝ G 2 i) x).mono
    (fun _ h => congrArg (lp.evalCLM ℝ G 2 j) h)

private lemma loop (i : ι) (x : Velocity (G i)) : extract i (inj i x) = x := by
  apply Lp.ext
  simpa only [lp.single_apply_self] using loop_ae i i x

private lemma open_zero {i j : ι} (h : i ≠ j) (x : Velocity (G j)) :
    extract i (inj j x) = 0 := by
  apply Lp.ext
  refine EventuallyEq.trans (loop_ae j i x) ?_
  refine EventuallyEq.trans ?_ (Lp.coeFn_zero (G i) 2 ray).symm
  exact .of_forall fun t => by simp [h]

private def place (i : ι) : Velocity (G i) →ₗᵢ[ℝ] Velocity (lp G 2) where
  toLinearMap := (inj i).toLinearMap
  norm_map' x := by
    change ‖inj i x‖ = ‖x‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      ← real_inner_self_eq_norm_sq, inner_inj, loop, real_inner_self_eq_norm_sq]

private lemma ortho : OrthogonalFamily ℝ (fun i => Velocity (G i)) place := by
  intro i j h x y
  change ⟪inj i x, inj j y⟫ = 0
  rw [inner_inj, open_zero h, inner_zero_right]
end

structure Assembly (x : ∀ i, Velocity (G i)) (v : Velocity (lp G 2)) : Prop where
  projected (i) : extract i v = x i
  hasSum_inner (u : Velocity (lp G 2)) :
    HasSum (fun i => ⟪x i, extract i u⟫) ⟪v, u⟫

lemma assemble [∀ i, CompleteSpace (G i)] (x : ∀ i, Velocity (G i)) (hx : Summable (fun i => ‖x i‖ ^ 2)) :
    ∃ v, Assembly x v := by
  classical
  let z : lp (fun i => Velocity (G i)) 2 := ⟨x, memℓp_gen (by simpa using hx)⟩
  let v := ortho.linearIsometry z
  have hs : HasSum (fun i => inj i (x i)) v := ortho.hasSum_linearIsometry z
  refine ⟨v, ?_, ?_⟩
  · intro i
    have hp : HasSum (fun j => extract i (inj j (x j))) (extract i v) :=
      hs.map _ (extract i).continuous
    exact (hp.unique (hasSum_single i (fun _ h => open_zero h.symm _))).trans (loop i _)
  · intro u
    simp_rw [← inner_inj]
    change Tendsto _ _ _
    simpa only [sum_inner] using hs.inner tendsto_const_nhds

variable {x : ∀ i, Velocity (G i)} {v : Velocity (lp G 2)}

lemma Assembly.hasSum (hv : Assembly x v) :
    HasSum (fun i => ‖x i‖ ^ 2) (‖v‖ ^ 2) := by
  simpa only [hv.projected, real_inner_self_eq_norm_sq] using hv.hasSum_inner v

lemma Assembly.eval [∀ i, CompleteSpace (G i)] (hv : Assembly x v) (s : ℝ) (i : ι) :
    path v s i = path (x i) s := by rw [← path_extract, hv.projected]

lemma Assembly.optimal (hv : Assembly x v) (u : Velocity (lp G 2))
    (h : ∀ i, ‖x i‖ ^ 2 ≤ ⟪x i, extract i u⟫) :
    ‖v‖ ^ 2 ≤ ‖u‖ ^ 2 ∧ (‖v‖ ^ 2 = ‖u‖ ^ 2 → v = u) := by
  have hab : ‖v‖ ^ 2 ≤ ⟪v, u⟫ := hasSum_le h hv.hasSum (hv.hasSum_inner _)
  have hn := sq_nonneg ‖v - u‖
  have he := norm_sub_sq_real v u
  constructor
  · linarith
  intro h'
  have : ‖v - u‖ ^ 2 = 0 := by linarith
  simpa [sub_eq_zero] using this

end OAI.NumberTheory.Langlands.BlochKato.Canopy
