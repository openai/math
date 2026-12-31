module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SystemGrouping
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.SourcePlace
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.SectorResMetric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.SectorAverage
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.SectorSpace
import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.NumberTheory.Langlands.LMS.Sequence

/-! Sector restriction on local systems. -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

variable {R : Arith} [Grouping R] [GroupingEval R] [HaveSys]

namespace Place.SectorOf

open Filter MeasureTheory
open scoped _root_.Topology

variable {u v : R.Place} (h : v.SectorOf u) {A : Row R.B}
include h

private theorem rep_ae (f : ∀ e : v.Eval, (e.expand u).system.Embedding e.system)
    (hf : ∀ e (x : u.Lat A.bdl), f e ((e.expand u).pt x) = e.pt (u.resLat v x))
    (x : u.system A) :
    ∀ᵐ e ∂v.law,
      f e (u.sections.rep x (e.expand u)) = v.sections.rep (u.res v x) e := by
  obtain ⟨p,hp,hx⟩ := mem_closure_iff_seq_limit.mp (u.denseRange_pt A x)
  have he n (e : v.Eval) :
      f e (u.sections.rep (p n) (e.expand u)) = v.sections.rep (u.res v (p n)) e := by
    obtain ⟨_, hn⟩ := hp n
    rw [← hn, h.res_pt, Lat.rep_pt, Lat.rep_pt, hf]
  obtain ⟨i,hi,hi'⟩ := u.sections.subseq_tendsto hx
  obtain ⟨j,hj,hj'⟩ := v.sections.subseq_tendsto
    (((h.continuous_res.tendsto x).comp hx).comp hi.tendsto_atTop)
  filter_upwards [h.ae_expand hi', hj'] with e hx hy
  have fc : Isometry ((f e).toFun (A := A)) := Isometry.of_dist_eq (f e).dist_map
  refine tendsto_nhds_unique
    ((fc.continuous.tendsto _).comp (hx.comp hj.tendsto_atTop)) ?_
  exact hy.congr fun n => (he _ e).symm

private theorem rep_good (f : ∀ e : v.Eval, (e.expand u).system.Embedding e.system)
    (hf : ∀ e (x : u.Lat A.bdl), f e ((e.expand u).pt x) = e.pt (u.resLat v x))
    {x : u.system A} (hx : u.sections.Good x) :
    v.sections.Good (u.res v x) ∧ ∀ e,
      f e (u.sections.rep x (e.expand u)) = v.sections.rep (u.res v x) e := by
  have approx (ε) (hε : 0 < ε) :
      ∃ y : v.system A, v.sections.Good y ∧ ∀ e,
        dist (f e (u.sections.rep x (e.expand u))) (v.sections.rep y e) ≤ ε := by
    obtain ⟨_, _, ⟨z, rfl, rfl⟩, _, hz⟩ := u.sections_generatedBy.approx hx ε hε
    refine ⟨(u.resLat v z).pt, Lat.good_pt _, fun e => ?_⟩
    rw [Lat.rep_pt, ← hf, (f e).dist_map]
    exact hz _
  have ae := rep_ae h f hf x
  have hg : v.sections.Good (u.res v x) := by
    refine v.sections.complete _ fun ε hε => ?_
    obtain ⟨y,hy,hd⟩ := approx ε hε
    refine ⟨y,hy, ?_⟩
    filter_upwards [ae] with e he
    rw [← he]
    exact hd e
  refine ⟨hg, fun e => ?_⟩
  apply dist_le_zero.mp
  apply le_of_forall_gt_imp_ge_of_dense
  intro ε hε
  obtain ⟨y,hy,hd⟩ := approx (ε/2) (half_pos hε)
  have hae : ∀ᵐ e ∂v.law,
      dist (v.sections.rep (u.res v x) e) (v.sections.rep y e) ≤ ε/2 := by
    filter_upwards [ae] with e he
    rw [← he]
    exact hd e
  refine (dist_triangle _ (v.sections.rep y e) _).trans
    ((add_le_add (hd e) ?_).trans (add_halves ε).le)
  rw [dist_comm]
  exact (isClosed_le (v.sections.continuous_dist hg hy) continuous_const).closure_subset
    (Measure.dense_of_ae hae e)

private theorem law : SectorSystemLaw u v where
  resLat_grow a b A := h.resLat_grow a b
  res_pt := h.res_pt
  res_zero A := by
    rw [← Lat.pt_zero, h.res_pt, h.resLat_zero, Lat.pt_zero]
  res_shift {A} x t := by
    refine (u.denseRange_pt A).induction_on x ?_ ?_
    · exact isClosed_eq (h.continuous_res.comp (BTMetric.continuous_shift.comp
        (continuous_id.prodMk continuous_const)))
        (BTMetric.continuous_shift.comp (h.continuous_res.prodMk continuous_const))
    · intro x
      rw [← Lat.pt_shift, h.res_pt, h.res_pt, h.resLat_shift, Lat.pt_shift]
  res_act {A B} e x := by
    refine (u.denseRange_pt A).induction_on x ?_ ?_
    · exact isClosed_eq (h.continuous_res.comp (u.system.continuous_act e))
        ((v.system.continuous_act e).comp h.continuous_res)
    · intro x
      rw [Lat.act_pt, h.res_pt, h.res_pt, Lat.act_pt, h.resLat_act]
  res_sum {A B} hs x y := by
    refine congrFun (((u.denseRange_pt A).prodMap (u.denseRange_pt B)).equalizer
      (h.continuous_res.comp (u.system.continuous_sum hs))
      ((v.system.continuous_sum hs).comp (h.continuous_res.prodMap h.continuous_res)) ?_) (x,y)
    funext z
    simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, Lat.sum_pt,
      h.res_pt, h.resLat_bip]
  res_mul {A B} x y := by
    refine congrFun (((u.denseRange_pt A).prodMap (u.denseRange_pt B)).equalizer
      (h.continuous_res.comp (u.system.continuous_mul A B))
      ((v.system.continuous_mul A B).comp (h.continuous_res.prodMap h.continuous_res)) ?_) (x,y)
    funext z
    simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, Lat.mul_pt,
      h.res_pt, h.resLat_tensor]
  res_sup {A} x y := by
    refine (u.denseRange_pt A).induction_on₂ ?_ ?_ x y
    · exact isClosed_eq (h.continuous_res.comp BTMetric.lipschitz_sup.continuous)
        (BTMetric.lipschitz_sup.continuous.comp (h.continuous_res.prodMap h.continuous_res))
    · intro x y
      rw [← Lat.pt_sup, h.res_pt, h.res_pt, h.res_pt, h.resLat_sup, Lat.pt_sup]
  res_inf {A} x y := by
    refine (u.denseRange_pt A).induction_on₂ ?_ ?_ x y
    · exact isClosed_eq (h.continuous_res.comp BTMetric.lipschitz_inf.continuous)
        (BTMetric.lipschitz_inf.continuous.comp (h.continuous_res.prodMap h.continuous_res))
    · intro x y
      rw [← Lat.pt_inf, h.res_pt, h.res_pt, h.res_pt, h.resLat_inf, Lat.pt_inf]
  eval := by
    choose f hf hs using h.expanded_space
    exact ⟨f, hf, hs, fun x => rep_ae h f (fun e => hf e) x,
      fun hx => rep_good h f (fun e => hf e) hx⟩

end Place.SectorOf

public theorem SystemGrouping.of_grouping : SystemGrouping R where
  res_self {u} {A} x := by
    refine (u.denseRange_pt A).induction_on x
      (isClosed_eq u.sector_self.continuous_res continuous_id) ?_
    intro x
    rw [u.sector_self.res_pt, Place.resLat_self]
  res_res {u v w} h g {A} x := by
    refine (u.denseRange_pt A).induction_on x
      (isClosed_eq (g.continuous_res.comp h.continuous_res) (g.in_sector h).continuous_res) ?_
    intro x
    rw [h.res_pt, g.res_pt, (g.in_sector h).res_pt, h.resLat_resLat g]
  sector := Place.SectorOf.law
  group h := h.group_res

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
