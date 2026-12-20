module
import Mathlib.Topology.Order.LiminfLimsup
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length

/-!
# Minimizing in an intersection filter

A nontrivial cut filter closed under taking meets has a
minimum-length cluster point (on a complete interval), realizing
the filter liminf length. Indeed focusing on this length gives a
Cauchy filter by the valuation metric identity.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Drum
open Sheet OAI.NumberTheory.HeckeWeil.AR Filter Topology

variable {C : Sheet} [C.Length] [C.Complete]

lemma compact_meet (F : Filter C.Cut) [F.NeBot]
    (meet : Tendsto (fun p => p.1 ⊓ p.2) (F ×ˢ F) F)
    {U : C.Cut} (bound : ∀ᶠ x in F, x ≤ U) :
    ∃ x : C.Cut, (∀ r < len x, ∀ᶠ y in F, r < len y) ∧
      ∃ G ≤ F, G.NeBot ∧ G ≤ 𝓝 x := by
  let m := liminf len F
  have low : F.IsBoundedUnder (· ≥ ·) len :=
    ⟨0, eventually_map.mpr (Eventually.of_forall fun x => x.len_nonneg)⟩
  have high : F.IsBoundedUnder (· ≤ ·) len :=
    ⟨len U, eventually_map.mpr (bound.mono fun _ h => len_mono h)⟩
  have cl : MapClusterPt m F len := .liminf high.isCoboundedUnder_ge low
  let G := F ⊓ comap len (𝓝 m)
  have sub : G ≤ F := inf_le_left
  have tl : Tendsto len G (𝓝 m) := tendsto_iff_comap.mpr inf_le_right
  have nb : G.NeBot := by
    rw [←map_neBot_iff (f := len)]
    unfold G
    rwa [Filter.push_pull, inf_comm]
  have cauchy : Cauchy G := by
    refine Metric.cauchy_iff.mpr ⟨nb, fun ε hε => ?_⟩
    have lm := eventually_lt_of_lt_liminf (show m - ε/4 < m by linarith) low
    obtain ⟨s,hs,t,ht,h⟩ := mem_prod_iff.mp (meet.eventually lm)
    have u := tl.eventually (gt_mem_nhds (show m < m + ε/4 by linarith))
    refine ⟨_, inter_mem (inter_mem (sub hs) (sub ht)) u, ?_⟩
    rintro x ⟨⟨xs,_⟩,hx⟩ y ⟨⟨_,yt⟩,hy⟩
    change len x < m + ε/4 at hx
    change len y < m + ε/4 at hy
    have hxy : m - ε/4 < len (x ⊓ y) := h (a := (x,y)) ⟨xs,yt⟩
    rw [Cut.dist_eq,d1,gap,gap,inf_comm y]
    linarith
  obtain ⟨x,_,hx⟩ := U.isComplete_Iic G cauchy (le_principal_iff.mpr (sub bound))
  have e := tendsto_nhds_unique ((continuous_len.tendsto x).mono_left hx) tl
  exact ⟨x, fun _ hr => eventually_lt_of_lt_liminf (hr.trans_eq e) low, G, sub, nb, hx⟩

end OAI.NumberTheory.BSD.RADCOM.C14.Drum
