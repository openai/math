module

public import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Planes.Pair
public import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Frame.Supply
public import OAI.NumberTheory.BSD.RADCOM.C05.FrameBridge.Output
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Service.Basic
import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Planes.HandEnergy
import OAI.NumberTheory.BSD.RADCOM.C05.FrameBridge.LaneAPI

/-!
# Extracting pairs
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.CAL
open Filter Frames FrameBridge

lemma polar_lane (A : FrameBridge.Data) (L : Axis →ₗ[ℝ] Param A.r) (x y : Axis) :
    polar (fun x y => A.cgram (L x) (L y)) x y =
    A.lane.dot (A.lane.polar (L x) (L y)) (A.lane.polar (L x) (L y)) := by
  simp only [polar, Data.cgram, LaneData.dot, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  have diff (z w) : A.lane.c (z+w) i - A.lane.c (z-w) i = 4 * A.lane.polar z w i := by
    have e (u : Param A.r) : A.lane.c u = A.lane.cBi u.1 u.2 := rfl
    simp [LaneData.polar, e]
    ring
  rw [map_add,map_sub,sub_eq_iff_eq_add.mp (diff (L x) (L y))]
  ring

namespace Hand

variable [SectionBasic] {C : Sheet} [C.Tensor] [C.Linear KB] [C.Length] [C.Complete]
  [C.Rectangle] [C.Ab] {G : Guard C} {β : Beta}

lemma Valid.defect {H : Hand C β} (h : H.Valid G) (x y) :
    (H.b.p false).defect β false x y = H.F.eError false false (H.z false x) (H.z false y) := by
  change (H.p false).e x y -
    (H.b.g false false x y - β.val * polar (H.b.g false false) x y) = _
  have g : H.b.g false false = fun x y => H.F.cgram (H.z false x) (H.z false y) := by
    ext; rw [h.gram, h.safe.gram]
  erw [g, H.e, polar_lane H.F (H.z false)]
  rfl

lemma sequence {f : Filter ℕ} {α M} {H : ℕ → Hand C β}
    (h : ∀ n, (H n).Valid G) (pos : 0 < α)
    (out : FrameBridge.Output f (kappa β) (fun n => (H n).F) α M
      (fun n => (H n).c true) (fun n => (H n).W)) :
    Pair.Sequence f β G α (fun n => (H n).b) where
  valid n := (h n).pair
  pos := pos
  v i x := out.energy i (arg i x)
  safe x y := (out.err false false (arg false x) (arg false y)).congr
    (fun n => ((h n).defect x y).symm)
  bound k i x := by
    simp only [fun n => (h n).gram]
    cases k
    · simp only [fun n => (h n).safe.gram]
      exact out.c_bound (arg i x)
    · exact out.g_bound i (arg i x)
  h x y := by
    simp only [fun n => (h n).gram, fun n => (h n).safe.gram]
    have t := out.covariance false false (arg false x) (arg false y)
    simp [J,arg] at t
    exact t
  d x y := by
    simp only [fun n => (h n).gram]
    have t := out.covariance true true (arg true x) (arg true y)
    have w (n u) : (H n).F.cgram u (eval (H n).W (arg true y)) = 0 := (H n).cgram u y
    simp only [w, sub_zero] at t
    simp only [J,arg,Bool.cond_true,dotProduct_zero,sub_zero] at t
    exact t
  mix x y := by
    simp only [fun n => (h n).gram_all]
    have t := out.covariance false true (arg false x) (arg true y)
    have w (n u) : (H n).F.cgram u (eval (H n).W (arg true y)) = 0 := (H n).cgram u y
    simp only [w, sub_zero] at t
    simp only [J,arg,Bool.cond_false,Bool.cond_true,dotProduct_zero,sub_zero,sub_self,
      mul_zero,zero_mul,add_zero] at t
    exact t

end Hand

public lemma pairs [SectionBasic] [Supply] [FrameBridge.Extraction.{1}]
    {C : Sheet} [C.Ab] [C.Tensor] [C.Biexact] [C.Rectangle] [C.PureRects]
    [C.Length] [C.ProductLength] [C.Complete] [C.Linear KB] [C.Compatible KB]
    {β} {u : Ultrafilter ℕ} {A : ℕ → StageA C} {G : Guard C}
    (hu : (u : Filter ℕ) ≤ atTop)
    (ha : StageA.ValidSeq β u A) (hg : ∀ n, G.Holds (A n).raw) :
    ∃ α b, Pair.Sequence u β G α b := by
  obtain ⟨m,hm,hj,input⟩ := Supply.inputs ha
  obtain ⟨α,M,pos,h⟩ := FrameBridge.Extraction.extract hu input
  obtain ⟨c,W,dense,out⟩ := h 2 le_rfl (fun n => Hand.dense (m n))
    (fun n => Hand.dense_dense (hm n))
  choose s hs using fun n => harbor (input.valid n)
  let H (n) : Hand C β := ⟨A n, m n, W n, fun k => cond k (c n) (s n)⟩
  refine ⟨α, _, Hand.sequence (H := H) ?_ pos out⟩
  obtain ⟨_,_,_,_,_,_,v⟩ := ha.valid
  intro n
  refine ⟨?_, hm n, hj n, dense n, out.graded n, hs n⟩
  have a := (v n).2
  exact ⟨a.raw,hg n,a.grid,Grid.Selection.spare_inr (),a.integral⟩

end OAI.NumberTheory.BSD.RADCOM.C11.CAL
