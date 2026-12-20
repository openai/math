module
public import OAI.NumberTheory.BSD.C11.C.GrLim.Interpol
public import OAI.NumberTheory.BSD.C11.C.Inputs.API
import OAI.NumberTheory.BSD.C11.C.GrLim.WordAPI
import OAI.NumberTheory.BSD.C11.C.GrLim.Projection
import OAI.NumberTheory.BSD.C11.C.Lift.PrintTag
public import OAI.NumberTheory.BSD.C11.C.Product.API

/-! Interpolation on W -/

namespace OAI.NumberTheory.BSD.C11.RawW.Print

open ShaFiniteness Stage Obj

variable {C : ℕ → Stage} [∀ n, (C n).Tensor] [∀ n, (C n).Full]
variable {B : Stage} [B.Tensor] [B.Full]
variable {R : RawW C} {tr : Transport C B} [tr.Exact]

private theorem projects (p : R.Print tr)
    {k₀ : ∀ n, (C n).KLin Kalg} {garden : R.Garden}
    (hu : tr.Ultra wFilter) (hg : garden.Good k₀) :
    p.grLim.Projects garden.letter (Offset.letter R.T) p.color := by
  classical
  intro w hw d hd t H hH A hA l B hB hc x hx hs
  let σ n : Set (R.P n).L := {i | (R.P n).color i = l}
  refine detect_of_gapLoss hu.toLimit (fun n => (R.P n).mural) p.link
    (fun n => (garden.letter n).code t w H A)
    σ (p.rel_color l) (fun n i => (R.P n).mural.diag.mul_mask (σ n) i)
    {j | j.val ∈ B} (hg.loss w hw d hd t H hH A hA l B hB hc) hx ?_
  exact fun j hj => hs j.val hj

private theorem obtain_letter [Interpolate] (p : R.Print tr)
    {k₀ : ∀ n, (C n).KLin Kalg} {k : B.KLin Kalg} {garden : R.Garden}
    {a : ℝ}
    (hu : tr.Ultra wFilter)
    (hk : tr.Linear (fun n => (k₀ n).toScalars) k.toScalars)
    (ht : RawTagLaw wFilter a (fun n => (R.P n).p) R.tag)
    (hg : garden.Good k₀) :
    ∃ g, Gauge.Letter g k.toScalars (fun n => (k₀ n).toScalars) wFilter
      p.grLim garden.letter (Offset.letter R.T) p.color := by
  refine Interpolate.letter hg.letter (p.grLim_good hu.toLimit hk)
    p.diag_color p.grLim_stable R.symm ?_ ?_ (p.projects hu hg)
  · intro i j
    rw [finsum_eq_sum_of_fintype]
    exact p.sum_color_T hu ht i j
  · rw [finsum_eq_sum_of_fintype]
    exact p.sum_color_det hu ht

public theorem interpolation [Interpolate] [PowerAPI] [WordMatching] :
    Interpolation where
  obtain_gauge := by
    intro C _ _ _ _ B _ _ _ _ R tr _ _ p k₀ k garden _ hu hk ht hg
    obtain ⟨g,hl⟩ := p.obtain_letter hu hk ht hg
    refine ⟨g,hl.good,?_⟩
    intro J _ _ _
    obtain ⟨G,hG,hp⟩ := PowerAPI.exists_power k hl.good J
    refine ⟨G,hp,WordMatching.word hl hp.some
      (fun n => (hg.power J n).some) hG (hg.word J)
      (p.grLimWord_good J hu.toLimit hk)
      (p.tensor_grLim J) (p.grLimWord_stable J)⟩

end OAI.NumberTheory.BSD.C11.RawW.Print
