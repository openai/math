module

public import OAI.NumberTheory.Langlands.AG.TopAPI
public import OAI.NumberTheory.Langlands.AG.IsoAbove
import OAI.NumberTheory.Langlands.AG.ECy.Top
import OAI.NumberTheory.Langlands.AG.Smooth

/-!
# Comparing top cycles across a modification
-/

public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG

open Langlands
open Space

variable {k : Type} [Field k] [ChartDimAPI k] {X Y : Space k} {f : Y ⟶ X}
  {s : Set X.Pt} {n : ℤ}

lemma IsoAbove.dim_hits
    (h : IsoAbove f s) (hs : IsOpen s)
    (hy : Charted Y) (hx : Charted X) (hd : DimLE X n)
    (dense : Dense (ptMap f ⁻¹' s)) :
    DimLE Y n ∧ ∀ y, HasDim y n → ptMap f y ∈ s := by
  let u := (X.onSet s).ι
  have ur : Set.range (ptMap u) = s := range_ptMap_onSet _
  have ou : OpenImm u := openImm_onSet hs
  have cu := hx.openImm ou
  have p := pb.isPullback f u
  have w := h.base_isIso p (by rw [ur])
  have cp := cu.openImm (OpenImm.of_isIso (pb.snd f u))
  have dp := cp.dimLE_etale cu (ChartedAPI.etale_isIso (pb.snd f u))
    (cu.dimLE_etale hx ou.etale hd)
  have r := p.range_ptMap
  rw [ur] at r
  have d : Dense (Set.range (ptMap (pb.fst f u))) := r.symm ▸ dense
  have dy := cp.dimLE_dense hy d dp
  exact ⟨dy,
    fun y hy' => show y ∈ ptMap f ⁻¹' s from r ▸ cp.hits_dense hy d dy hy'⟩

lemma IsoAbove.ecy_bijective
    [BM (Space k)] [Biv (Space k)] [ChartChow k] [ECyAPI k]
    (h : IsoAbove f s) (hs : IsOpen s) (pf : PQPProper f)
    (hy : Charted Y) (hx : Charted X) (hd : DimLE X n)
    (dense : Dense (ptMap f ⁻¹' s))
    (hit : ∀ x, HasDim x n → x ∈ s) :
    Function.Bijective (ECy.push f (n := n)) := by
  obtain ⟨dy,hit'⟩ := h.dim_hits hs hy hx hd dense
  let u := (X.onSet s).ι
  have ur : Set.range (ptMap u) = s := range_ptMap_onSet _
  have ou : OpenImm u := openImm_onSet hs
  have inj := ECy.pull_injective hx (hx.openImm ou) ou.etale hd (fun x h => ur.symm ▸ hit x h)
  have p := pb.isPullback f u
  have w := h.base_isIso p (by rw [ur])
  have ov := ou.pb_fst f
  have i := ECy.pull_injective hy (hy.openImm ov) ov.etale dy (fun y h =>
    by rw [p.range_ptMap,ur]; exact hit' y h)
  have j := ECy.pull_surjective hy (hy.openImm ov) ov.etale dy ov.injective
  refine ⟨fun a b e => i ?_, fun c => ?_⟩
  · apply (ECy.bijective_push_iso (pb.snd f u)).1
    rw [← ECy.pull_push pf ou.etale p, e, ECy.pull_push pf ou.etale p]
  · obtain ⟨w,hw⟩ := j (ECy.pull (pb.snd f u) (ECy.pull u c))
    exact ⟨w, inj (by rw [ECy.pull_push pf ou.etale p,hw,ECy.push_pull_iso])⟩

end OAI.NumberTheory.Langlands.AG
