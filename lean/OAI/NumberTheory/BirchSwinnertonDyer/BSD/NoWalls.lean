module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Static
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Locality
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Valid.Compass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.PrismPressure
import Mathlib.Analysis.Normed.Group.Tannery


namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open _root_.CategoryTheory CategoryTheory Filter Topology P3.Vol Depth Log

lemma P3.Vol.Ban.arrowRank_tsum_le {P : Probe} [P.Saturated]
    {𝕜 : Type} [RCLike 𝕜] {X Y : Ban 𝕜 P} (hx : X.Finite)
    {I : Type*} {f : I → (X ⟶ Y)} {p : I → ℝ} (hp : Summable p)
    (h : ∀ i, Ban.arrowRank (f i) ≤ p i) :
    Ban.arrowRank (∑' i, f i) ≤ ∑' i, p i := by
  have np i := (Ban.arrowRank_nonneg _).trans (h i)
  by_cases hf : Summable f
  · exact Ban.arrowRank_le_of_tendsto hx hf.hasSum
      (.of_forall fun s => (Ban.arrowRank_sum hx ..).trans
        ((Finset.sum_le_sum fun i _ => h i).trans (hp.sum_le_tsum s (fun i _ => np i))))
  · rw [tsum_eq_zero_of_not_summable hf,Ban.arrowRank_zero hx]
    exact tsum_nonneg np

namespace P4.OpenPort

section

variable {P : Probe} [P.Saturated] {W : Lat P} {X : RCat W.tameA .L}

private lemma lit_cancel {I : Type} {L : Filter I} [L.NeBot] (h : X.toShape.Nonneg)
    {g : I → (X ⟶ X)} (fade : RCat.Fades L g)
    (f : (lit W).obj X ⟶ (lit W).obj X)
    (e : ∀ᶠ i in L, f ≫ (lit W).map (g i) = f) : f = 0 := by
  have fin x : (((lit W).obj X).obj x).Finite := (W.evalA.obj (X.obj x)).finite
  refine MatSystem.hom_ext (Mat.ext fun y x =>
    (Ban.arrowRank_eq_zero_iff (fin x) _).mp (le_antisymm ?_ (Ban.arrowRank_nonneg _)))
  obtain ⟨p,hp,_,le⟩ := fade.uniform.row y
  have a i z := le i z (h z)
  have t := tendsto_tsum_of_dominated_convergence hp (fade.rank y)
    (.of_forall fun i z => by rw [Real.norm_of_nonneg (RankCat.rk_nonneg _)]; exact a i z)
  rw [tsum_zero] at t
  refine ge_of_tendsto t ?_
  filter_upwards [e] with i ei
  rw [← ei,MatSystem.mat_comp, Mat.comp_apply]
  exact Ban.arrowRank_tsum_le (fin x)
    (Summable.of_nonneg_of_le (fun _ => RankCat.rk_nonneg _) (a i) hp)
    (fun z => Ban.arrowRank_comp_le_right (fin x) (fin z) ..)

end

open P2

public lemma Cove.pondY_free {B : Basin} (c : Cove B) (Y : Entries c.S) (a : c.Test) :
    ((c.pondY_laws Y).proj a).FreeFrom ((c.pondY Y).obj a) := by
  intro i hi j hj ne z f h
  have hx := B.rock_valid (c.bay a)
  have fade := ((hx.asPrim Y.obj 0).prism_fades hi hj ne z).actY
    (opens c.S) 0 0 (arch_mem_opens _)
  refine lit_cancel (W := B.R.W) (litY_nonneg _ _ _ _) fade f ?_
  filter_upwards [self_mem_nhdsWithin] with ε pos
  refine (congrArg (f ≫ ·) ?_).trans (h ε pos)
  exact (archY_eq _ _ _ _ (c.good Y.obj a) (hx.rep_prism Y.obj _ 0)).symm

end P4.OpenPort
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
