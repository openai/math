module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.SectorLattice
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GroupingKit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveSys
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.SectorOf.PartOutEval
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lat.LatPeek
import OAI.NumberTheory.Langlands.LMS.Basic

/-! Sector isomorphism at expanded evaluations. -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac
open _root_.Topology

private theorem extend_iso {I S T : Type} [MetricSpace S] [MetricSpace T] [CompleteSpace T]
    (a : I → S) (b : I → T) (ha : DenseRange a)
    (h : ∀ i j, dist (a i) (a j) = dist (b i) (b j)) :
    ∃ f : S → T, Isometry f ∧ ∀ i, f (a i) = b i := by
  let g : Set.range a → T := fun x => b x.2.choose
  have hg : Isometry g := Isometry.of_dist_eq fun x y => by
    rw [show dist (g x) (g y) = _ from (h x.2.choose y.2.choose).symm,
      x.2.choose_spec, y.2.choose_spec]
    rfl
  have hf := (Dense.uniformContinuous_extend ha hg.uniformContinuous).continuous
  have he i : Dense.extend ha g (a i) = b i := by
    let x : Set.range a := ⟨a i, Set.mem_range_self i⟩
    refine (Dense.extend_eq ha hg.continuous x).trans (dist_eq_zero.mp ?_)
    rw [show dist (g x) (b i) = _ from (h x.2.choose i).symm, x.2.choose_spec]
    exact dist_self _
  refine ⟨_, Isometry.of_dist_eq ?_, he⟩
  intro x y
  refine ha.induction_on₂ ?_ ?_ x y
  · exact isClosed_eq ((hf.comp continuous_fst).dist (hf.comp continuous_snd))
      (continuous_fst.dist continuous_snd)
  · intro i j
    rw [he, he, h]

variable {R : Arith} [Grouping R] {u v : R.Place}

namespace SectorOf

variable (h : v.SectorOf u)
include h

public theorem resLat_act {A B : R.B} (e : IsoA A B) (x : u.Lat A) :
    u.resLat v (x.act e) = (u.resLat v x).act e :=
  h.resLat_eq ((h.coNear_resLat x).reframe _)

public theorem resLat_shift {A : R.Bundle} (x : u.Lat A) (c : ℝ) :
    u.resLat v (BT.shift x c) = BT.shift (u.resLat v x) c :=
  h.resLat_move x c

variable [GroupingEval R]

private theorem value (e : v.Eval) {A : R.Bundle} (x : u.Lat A) :
    (e.expand u).value x = e.value (u.resLat v x) := by
  obtain ⟨a,b,hx⟩ := x.exists_between
  rw [← hx.grow_peek, h.resLat_grow, Eval.value_grow, Eval.value_grow,
    h.len_expand_partOut]

variable [HaveSys] (e : v.Eval) {A : Row R.B}

private theorem gap_eq (x y : u.Lat A.bdl) :
    gap ((e.expand u).pt x) ((e.expand u).pt y) =
      gap (e.pt (u.resLat v x)) (e.pt (u.resLat v y)) := by
  simp only [gap, ← Eval.pt_inf, Eval.rank_pt, h.value, h.resLat_inf]

private theorem dist_eq (x y : u.Lat A.bdl) :
    dist ((e.expand u).pt x) ((e.expand u).pt y) =
      dist (e.pt (u.resLat v x)) (e.pt (u.resLat v y)) := by
  simp only [dist_eq_d₂, d₂, ← Eval.pt_shift, h.gap_eq, h.resLat_shift]

public theorem expanded_space :
    ∃ f : (e.expand u).system.Embedding e.system,
      (∀ {A : Row R.B} (x : u.Lat A.bdl), f ((e.expand u).pt x) = e.pt (u.resLat v x)) ∧
      ∀ A, Function.Surjective (f.toFun (A := A)) := by
  let e' := e.expand u
  choose f hi hf using fun (A : Row R.B) =>
    extend_iso _ (fun x => e.pt (u.resLat v x)) (e'.denseRange_pt A) (h.dist_eq e)
  have hc A := (hi A).continuous
  have surj A : Function.Surjective (f A) := by
    intro x
    refine (e.denseRange_pt A).induction_on x ((hi A).isClosedEmbedding.isClosed_range) ?_
    intro y
    obtain ⟨y,rfl⟩ := h.resLat_surjective y
    exact ⟨_, hf A y⟩
  refine ⟨⟨f _, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun x => hf _ x, surj⟩
  · exact fun x y => (hi _).dist_eq x y
  · intro A
    rw [← e'.pt_zero, hf, h.resLat_zero, e.pt_zero]
  · intro A B i x
    refine (e'.denseRange_pt A).induction_on x (isClosed_eq
      ((hc B).comp (e'.system.continuous_act i)) ((e.system.continuous_act i).comp (hc A))) ?_
    intro x
    rw [Eval.act_pt, hf, hf, Eval.act_pt, h.resLat_act]
  · intro A x t
    refine (e'.denseRange_pt A).induction_on x ?_ ?_
    · exact isClosed_eq ((hc A).comp (BTMetric.continuous_shift.comp
        (continuous_id.prodMk continuous_const)))
        (BTMetric.continuous_shift.comp ((hc A).prodMk continuous_const))
    · intro x
      rw [← Eval.pt_shift, hf, hf, h.resLat_shift, Eval.pt_shift]
  · intro A B g x y
    refine congrFun (((e'.denseRange_pt A).prodMap (e'.denseRange_pt B)).equalizer
      ((hc _).comp (e'.system.continuous_sum g))
      ((e.system.continuous_sum g).comp ((hc A).prodMap (hc B))) ?_) (x,y)
    funext z
    simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, Eval.sum_pt, hf,
      h.resLat_bip]
  · intro A B x y
    refine congrFun (((e'.denseRange_pt A).prodMap (e'.denseRange_pt B)).equalizer
      ((hc _).comp (e'.system.continuous_mul A B))
      ((e.system.continuous_mul A B).comp ((hc A).prodMap (hc B))) ?_) (x,y)
    funext z
    simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, Eval.mul_pt, hf,
      h.resLat_tensor]

end SectorOf

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
