module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SystemGrouping
import all OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.SectorGrouping
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.SectorSpace
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.SectorAverage

/-! Restriction from lattices to points of the local systems. -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open MeasureTheory

variable {R : Arith} [Grouping R] [GroupingEval R] [HaveSys]
  {u v : R.Place} {A : Row R.B}

private theorem Groups.dist_sq_pt {ι : Type} [Fintype ι] {v : ι → R.Place}
    (h : u.Groups v) (x y : u.Lat A.bdl) :
    u.weight * dist x.pt y.pt ^ 2 =
      ∑ i, (v i).weight * dist (u.resLat (v i) x).pt (u.resLat (v i) y).pt ^ 2 := by
  rw [← u.sections.integral_dist_sq, h.weight_integral (u.sections.integrable_dist_sq ..)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← (v i).sections.integral_dist_sq]
  congr 1
  refine integral_congr_ae (.of_forall ?_)
  intro e
  obtain ⟨f,hf,_⟩ := (h.sector i).expanded_space e
  dsimp only
  rw [Lat.rep_pt, Lat.rep_pt, Lat.rep_pt, Lat.rep_pt, ← f.dist_map, hf, hf]

namespace SectorOf
variable (h : v.SectorOf u)
include h

private theorem uniformContinuous_aux :
    UniformContinuous (Lat.pt ∘ u.resLat v (A := A.bdl)) := by
  have hd (x y : u.Lat A.bdl) :
      v.weight * dist (u.resLat v x).pt (u.resLat v y).pt ^ 2 ≤
        u.weight * dist x.pt y.pt ^ 2 := by
    obtain ⟨ι,v,h,i,rfl⟩ := h
    have := h.finite
    let := Fintype.ofFinite ι
    rw [h.dist_sq_pt]
    exact Finset.single_le_sum
      (f := fun j => (v j).weight * dist (u.resLat (v j) x).pt (u.resLat (v j) y).pt ^ 2)
      (fun j _ => mul_nonneg (v j).weight_pos.le (sq_nonneg _)) (Finset.mem_univ i)
  refine Metric.uniformContinuous_iff.mpr fun ε hε => ?_
  have ht : 0 < v.weight * ε ^ 2 / u.weight :=
    div_pos (mul_pos v.weight_pos (by positivity)) u.weight_pos
  obtain ⟨δ,hδ,H⟩ := Metric.uniformContinuous_iff.mp
    (Lat.isUniformEmbedding_pt (v := u) (A := A)).uniformContinuous _ (Real.sqrt_pos.mpr ht)
  refine ⟨δ,hδ, fun {x y} hx => ?_⟩
  have hx2 := (sq_lt_sq₀ dist_nonneg (Real.sqrt_nonneg _)).mpr (H hx)
  rw [Real.sq_sqrt ht.le, lt_div_iff₀' u.weight_pos] at hx2
  exact (sq_lt_sq₀ dist_nonneg hε.le).mp
    ((mul_lt_mul_iff_right₀ v.weight_pos).mp ((hd x y).trans_lt hx2))

public theorem continuous_res : Continuous (u.res v (A := A)) :=
  (uniformContinuous_uniformly_extend Lat.isUniformEmbedding_pt.isUniformInducing
    (denseRange_pt u A) h.uniformContinuous_aux).continuous

public theorem res_pt (x : u.Lat A.bdl) :
    u.res v x.pt = (u.resLat v x).pt :=
  uniformly_extend_of_ind Lat.isUniformEmbedding_pt.isUniformInducing
    (denseRange_pt u A) h.uniformContinuous_aux x

end SectorOf

namespace Groups
open Filter
open scoped _root_.Topology

variable {ι : Type} {v : ι → R.Place} (h : u.Groups v)
include h

private theorem dist_sq_res [Fintype ι] (x y : u.system A) :
    u.weight * dist x y ^ 2 =
      ∑ i, (v i).weight * dist (u.res (v i) x) (u.res (v i) y) ^ 2 := by
  refine (u.denseRange_pt A).induction_on₂ ?_ ?_ x y
  · apply isClosed_eq
    · fun_prop
    · exact continuous_finsetSum _ fun i _ =>
        continuous_const.mul (((((h.sector i).continuous_res).comp continuous_fst).dist
          (((h.sector i).continuous_res).comp continuous_snd)).pow _)
  · intro x y
    rw [h.dist_sq_pt]
    exact Finset.sum_congr rfl fun i _ => by rw [(h.sector i).res_pt, (h.sector i).res_pt]

public theorem group_res : GroupSystemLaw u v where
  dist_sq := dist_sq_res h
  onto A x := by
    have := h.finite
    let := Fintype.ofFinite ι
    choose z hz hz' using fun i => mem_closure_iff_seq_limit.mp
      ((v i).denseRange_pt A (x i))
    choose y hy using hz
    choose g hg using fun n => h.resLat_onto (fun i => y i n)
    let p n := (g n).pt
    have hp i : Tendsto (fun n => u.res (v i) (p n)) atTop (𝓝 (x i)) := by
      refine (hz' i).congr fun n => ?_
      dsimp [p]
      rw [(h.sector i).res_pt, hg, hy]
    have hc : CauchySeq p := by
      rw [cauchySeq_iff_tendsto_dist_atTop_0]
      let F i (n : ℕ × ℕ) := (v i).weight *
        dist (u.res (v i) (p n.1)) (u.res (v i) (p n.2)) ^ 2
      have hF i : Tendsto (F i) atTop (𝓝 0) := by
        have h0 := cauchySeq_iff_tendsto_dist_atTop_0.mp (hp i).cauchySeq
        simpa using (h0.pow 2).const_mul (v i).weight
      have hs : Tendsto (fun n => ∑ i, F i n) atTop (𝓝 0) := by
        simpa using tendsto_finsetSum Finset.univ (fun i _ => hF i)
      simpa [F, ← h.dist_sq_res, mul_div_cancel_left₀ _ u.weight_pos.ne',
        Real.sqrt_sq dist_nonneg] using (hs.div_const u.weight).sqrt
    obtain ⟨p,hp'⟩ := cauchySeq_tendsto_of_complete hc
    exact ⟨p, fun i => tendsto_nhds_unique
      (((h.sector i).continuous_res.tendsto _).comp hp') (hp i)⟩

end Groups

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
