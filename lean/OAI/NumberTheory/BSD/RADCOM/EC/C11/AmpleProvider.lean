module

public import OAI.NumberTheory.BSD.RADCOM.EC.C11.AmpleFacts
public import OAI.NumberTheory.BSD.RADCOM.EC.H.Higher
public import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Positive
import OAI.NumberTheory.BSD.RADCOM.EC.Metric.MonoEval
import OAI.NumberTheory.BSD.RADCOM.EC.C11.Sample
import OAI.NumberTheory.BSD.RADCOM.EC.Unary.Grid
import OAI.NumberTheory.BSD.RADCOM.EC.AG.DenseBundle
import OAI.NumberTheory.BSD.RADCOM.EC.AG.Tensor
import OAI.NumberTheory.BSD.RADCOM.EC.H.Serre
import OAI.NumberTheory.BSD.RADCOM.EC.H.TwistExtension

/-! AmpleFacts provider. -/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11EC

open CategoryTheory AG AG.Space

variable {I J : Type} {X : Space KB}
variable [Fintype I] (x : I → (X ⟶ M)) [IsIso (axes x)]

omit [IsIso (axes x)] in
lemma boxL_pullback : boxL x = (boxL axis).pull (axes x) :=
  (pull_boxL axis (axes x)).symm

section Span

open UnaryAux Function

variable (n : ℕ)

lemma eval_grid :
    ∃ y : Curve.Pole (n*2) → M testKB, Bijective (ev (n • (2 • theta)) y) := by
  obtain ⟨y,hs,hi⟩ := Curve.aux.exists_eval_grid (dense_tor.mono (Set.subset_univ _)) (.id KB) (n*2)
  rw [← mul_smul]
  refine ⟨y, fun s t e => hi (funext fun i => ?_),hs⟩
  have h : M.mapValue (.id KB) (y i) = y i := mapOne_id _
  dsimp only
  rw [h]
  exact congrFun e i

variable (y : J → M testKB) (hy : Bijective (ev (n • (2 • theta)) y))

omit [Fintype I] in
def samples (j : I → J) : X testKB := (asIso (axes x)).inv (fun i => y (j i))

omit [Fintype I] in
lemma samples_apply (j : I → J) (i : I) : x i (samples x y j) = y (j i) :=
  congrFun (hom_inv_apply (asIso (axes x)) (fun i => y (j i))) i

include hy in
lemma sample_injective :
    Injective (ev (n • boxL x) (samples x y)) := by
  let e := asIso (axes x)
  have h : Injective (ev ((n • boxL x).pull e.inv)
      (grid (fun _ : I => y))) := by
    rw [Line.pull_nsmul, boxL_pullback, ← Line.pull_comp]
    have he : e.inv ≫ axes x = 𝟙 _ := e.inv_hom_id
    rw [he, Line.pull_id]
    change Injective (ev (n • box _) _)
    rw [nsmul_box]
    refine ev_box_injective _ _ ?_ ?_ (fun _ => hy.1)
    · intro _ _ _ _ _ _ hs ht h
      exact dense_tors.eq_hom_value hs ht (fun _ _ => h _)
    · intro _ p
      rw [Line.pull_nsmul, Line.pull_nsmul, theta, Curve.theta_pt, smul_zero, smul_zero]
  exact fun _ _ k => ((n • boxL x).Γiso e.symm).injective (h k)

def gen (u : I → (n • (2 • theta)).sects) : (n • boxL x).sects :=
  ⟨boxGen x n u, boxGen_mem x n u⟩

lemma gen_eval (u : I → (n • (2 • theta)).sects) (j : I → J) :
    ev _ (samples x y) (gen x n u) j = ∏ i, ev _ y (u i) (j i) := by
  change (Fn.eval (samples x y j) (boxGen x n u) : KB) = _
  rw [boxGen, map_prod]
  exact Finset.prod_congr rfl fun i _ => congrArg (fun z => (u i).val z) (samples_apply x y j i)

include hy in
lemma gen_delta [DecidableEq (I → J)] (j : I → J) :
    ∃ u, ev _ (samples x y) (gen x n u) = Pi.single j 1 := by
  classical
  choose u hu using fun i => hy.2 (Pi.single (j i) 1)
  refine ⟨u, funext fun k => ?_⟩
  simp only [gen_eval, hu]
  rcases eq_or_ne k j with rfl|hne
  · simp
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  rw [Pi.single_eq_of_ne hne]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (Pi.single_eq_of_ne hi _)

lemma box_span :
    (n • boxL x).sects.restrictScalars KB =
      Submodule.span KB (Set.range (boxGen x n)) := by
  classical
  obtain ⟨y,hy⟩ := eval_grid n
  choose u hu using gen_delta x n y hy
  apply le_antisymm
  · intro f hf
    let s : (n • boxL x).sects := ⟨_,hf⟩
    let a := ev _ (samples x y) s
    have h : (∑ j, a j • gen x n (u j)) = s := by
      apply sample_injective x n y hy
      simp only [map_sum, map_smul, hu]
      change _ = a
      funext i
      simp [Finset.sum_apply, Pi.single_apply]
    change s.val ∈ _
    rw [← h, Submodule.coe_sum]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ (a j) (Submodule.subset_span ⟨u j,rfl⟩)
  · exact Submodule.span_le.mpr (Set.range_subset_iff.mpr (boxGen_mem x n))

end Span

open Bundle
open scoped Kronecker

lemma presentable_of_ample {L : Line X} (h : L.AmpleCover) : C11.Presentable X := by
  intro a _ _ V
  obtain ⟨n, ⟨d,f,hf,he⟩, k,g,hg,hm⟩ :=
    ((h.eventually_epi V).and (h.eventually_mono (free X Unit))).exists
  -- Embed the negative twist of rank d by d copies of g.
  let e := (Equiv.prodPUnit (Fin d)).symm
  let U := (free X (Fin d)).twist (-(n • L))
  let p : Matrix (Fin d × Fin k) (Fin d × Unit) X.Fn :=
    (1 : Matrix (Fin d) (Fin d) X.Fn) ⊗ₖ g
  have hp : p ∈ (U.reindex e).hom (free X _) := by
    have t := kron_mem (one_mem (free X (Fin d))) hg
    rw [tensor_twist, tensor_free, tensor_free] at t
    unfold U
    rw [reindex_twist, reindex_free, twist_left, neg_neg]
    exact t
  have hm' : Mat.SplitMono (p * Mat.perm X.Fn e) :=
    ((Mat.SplitMono.of_unit isUnit_one).kron hm).mul ⟨_,Mat.perm_symm_mul e⟩
  exact ⟨⟨_,_,U,p * Mat.perm X.Fn e,f⟩,
    ⟨mul_mem hp (perm_mem U e),hm'⟩,hf,he⟩

variable [Cohigher] [Curve.ThetaPositive]

lemma polar : (boxL x).Polar := by
  rw [boxL_pullback]
  apply Line.Polar.pull _ (asIso (axes x))
  exact Cohigher.polarized_pi (fun _ => 2 • theta) (fun _ =>
    (Curve.aux.theta_polar KB).nsmul (by decide))

public theorem provide_ampleFacts : AmpleFacts where
  presentable _ _ {_} _ _ V := presentable_of_ample (polar axis).ample V
  span := box_span
  mono x _ := (polar x).ample.eventually_mono
  epi x _ := (polar x).ample.eventually_epi
  extend x _ := (polar x).eventually_extend
  lift x _ := (polar x).eventually_lift

end OAI.NumberTheory.BSD.RADCOM.C11EC
