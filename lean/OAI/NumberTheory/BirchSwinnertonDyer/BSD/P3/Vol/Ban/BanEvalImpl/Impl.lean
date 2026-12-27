module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.VolCost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Abelian
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Raw.Realize
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.CostRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.ExactRank

/-!
# Auxiliary proofs with full Banach-space API
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits BSD.Log
namespace BSD.P3.Vol.Ban.BanEvalImpl
universe u
variable {P : Probe.{u}} [P.Saturated] {𝕜 : Type} [RCLike 𝕜] {W : Ban 𝕜 P}

section
variable {R : Type*} [Ring R]
variable (ρ : R →+* End W)

@[instance_reducible]
private def free (m : Shape) : Raw.Frame ρ (Raw.free R m) where
  obj := pi (fun _ : m => W)
  proj := π _
  incl := ι _
  incl_proj i j := by
    change ι (fun _ : m => W) i ≫ π _ j = ρ ((1 : Matrix m m R) j i)
    erw [ι_π, Matrix.one_apply]
    by_cases h : i = j
    · subst j; simp
    · simp [h,Ne.symm h]
  total := pi_total _

private theorem splitBall {A : Ban 𝕜 P} (e : A ⟶ A) (he : e ≫ e = e) :
    ∃ Y : Ban 𝕜 P, ∃ i : Y ⟶ A, ∃ p : A ⟶ Y, i ≫ p = 𝟙 _ ∧ p ≫ i = e ∧
      ∀ r, Y.ball r = (A.ball r).preimage i.hom := by
  let k := e - 𝟙 A
  have w : e ≫ k = 0 := by simp [k,he]
  refine ⟨_, (ker k).ι, kerLift k e w, ?_, kerLift_ι .., (ker k).obj_ball⟩
  rw [← cancel_mono (ker k).ι,Category.assoc,kerLift_ι,Category.id_comp]
  have hk : (ker k).ι ≫ (e - 𝟙 _) = 0 := ker_ι_comp k
  rwa [Preadditive.comp_sub,sub_eq_zero,Category.comp_id] at hk

public theorem exists_ball_frame (X : Raw R) :
    ∃ S : Raw.Frame ρ X, ∀ r, S.obj.ball r = ⨅ i, (W.ball r).preimage (S.proj i).hom := by
  let S := free ρ X.shape
  obtain ⟨Y,i,p,ip,pi,b⟩ := splitBall _ (Raw.Frame.map_op_idem ρ X S)
  refine ⟨Raw.Frame.ofSplitting ρ X S i p ip pi,fun r => (b r).trans ?_⟩
  ext
  simp
  rfl

public theorem frame_size {X : Raw R} (S : Raw.Frame ρ X) (h : W.Finite) :
    S.obj.Finite ∧ S.obj.dim ≤ Fintype.card X.shape * W.dim := by
  have le : S.obj.rank ≤ ∑ _ : X.shape, W.rank := by
    rw [← rk_id,← S.total]
    exact (rk_sum_le ..).trans (Finset.sum_le_sum fun i _ => (rk_comp_le_left ..).trans (rk_le _))
  have ne : ∑ _ : X.shape, W.rank ≠ ⊤ := ENNReal.sum_ne_top.mpr fun _ _ => h.rank_ne_top
  refine ⟨finite_iff.mpr (ne_top_of_le_ne_top ne le),?_⟩
  simpa [toReal_rank] using ENNReal.toReal_mono ne le

end

variable {X Y : Ban 𝕜 P}

public theorem costRank (h : X.Finite) (f : X ⟶ Y) :
    IsCostRank f (Vol.dim (image f.hom)) := by
  rw [← rk_toReal_eq_dim_image h]
  have fin : ENNReal.ofReal (rk f).toReal = rk f :=
    ENNReal.ofReal_toReal (rk_ne_top h f)
  refine IsCostRank.of_tendsto ⟨by positivity,fun t d => ?_⟩ (fin.symm ▸ ocost_limit f)
  apply (ocost_shrink f _ d).trans
  rw [ENNReal.ofReal_mul (by positivity),fin,sub_add_cancel,add_comm |d|]
  gcongr
  exact le_abs_self _

public theorem arrowRank_id (h : X.Finite) :
    Vol.dim (image (Hom.hom (𝟙 X))) = X.dim := by
  rw [← rk_toReal_eq_dim_image h,rk_id,toReal_rank]

/-- Rank drops by at least the rank of a killed subimage. -/
private theorem orth_le {e g : X ⟶ Y} {f : Y ⟶ W}
    (h : X.Finite) (hg : range g ≤ range e) (gf : g ≫ f = 0) :
    rk (e ≫ f) + rk g ≤ rk e := by
  rw [rk_comp e f (rk_ne_top h e)]
  rw [add_comm _ (rk g)]
  gcongr
  exact Space.rank_mono (le_inf hg (range_le_ker_iff.mpr gf))

public theorem arrowRank_add_orthogonal (h : X.Finite) (p q : X ⟶ X)
    (hp : p ≫ p = p) (hq : q ≫ q = q) (qp : q ≫ p = 0) :
    Vol.dim (image (p+q).hom) = Vol.dim (image p.hom) + Vol.dim (image q.hom) := by
  simp only [← rk_toReal_eq_dim_image h, ← ENNReal.toReal_add (rk_ne_top h _) (rk_ne_top h _)]
  congr 1
  refine le_antisymm (rk_add_le ..) ?_
  have hq' : range q ≤ range (p+q) := by
    simpa [hq,qp] using range_comp_le q (p+q)
  simpa [hp,qp] using orth_le h hq' qp

end BSD.P3.Vol.Ban.BanEvalImpl

end OAI.NumberTheory.BirchSwinnertonDyer
