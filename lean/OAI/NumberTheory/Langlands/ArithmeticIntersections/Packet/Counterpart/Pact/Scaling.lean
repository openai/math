module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Counterpart.Grasp
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Counterpart.Splits
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.MDS.CornerMDS
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Chart

/-!
# Height scaling under comparison (P1 stabilization:scaling)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Counterpart
open scoped Ac ENNReal Topology
open Set _root_.Filter Station Duet

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι : Type} [LinearOrder ι] {K : WordKit} {M : Mill}
variable {A : Station G ι K} {P Q : Slice G ι} {z : TimeGroup G}
variable {a : Mat}
variable (T : K.Stabilization)

namespace Pact

open Langlands

variable (w : Pact A P Q z) (B : SceneBox P.w Q.w) (e : B.H.Placement) {j : ι}

/-- Corresponding predicates in stabilization (for the span placed using e). -/
structure Aligned (x y : T.space.pred a) : Prop where
  left : (w.left B).Live T e x
  right : (w.right B).Live T e y
  close : w.M.Close ((w.left B).grasp T e (w.cloth B) x) ((w.right B).grasp T e (w.cloth B) y)

/-- In particular for the predicates compared by :compare. -/
theorem aligned {x : (K.sys B.X).pred a} {y}
    (h : w.Pairing B x y) :
    w.Aligned T B e (T.put (e.pull B.l) x) (T.put (e.pull B.r) y) := by
  refine ⟨(w.left B).live_put T e _ h.left, (w.right B).live_put T e _ h.right, ?_⟩
  unfold Mill.Close
  change w.M.pos.Le (fun i => dist
    ((w.left B).grasp T e _ (T.put (e.pull (w.left B).f) x) i)
    ((w.right B).grasp T e _ (T.put (e.pull (w.right B).f) y) i)) _
  simp only [Arm.grasp_put]
  exact h.close.put T e

open Langlands.TimeGroup
variable [NoMinOrder ι] [T2Space G]
variable (s : A.MDS)
include s

private theorem cap (n : ℕ) (q : ℝ) (hq : 0 < q)
    (u : M.α → MP G ι)
    (h : ∀ᶠ i in M.l, Early j (u i) ∧ stationSize n - (u i).mass = q * M.m i) :
    ∀ᶠ i in M.l, ∃ C : Cap (A.gauge j) (stationWord n),
      A.slot n (u i) = C.cell ∧ 1 - C.scale = (q / stationSize n) * M.m i := by
  have t : Tendsto (fun i => q * M.m i) M.l (𝓝 0) := by simpa using M.small.const_mul q
  have hp := stationSize_pos n
  filter_upwards [M.pos.pos, t.eventually (gt_mem_nhds hp), h] with i pos small hc
  obtain ⟨early, eq⟩ := hc
  have ub : (u i).mass ≤ stationSize n := by linarith [mul_pos hq pos]
  obtain ⟨v, vf, back, _⟩ := s.complement n j (u i) (u i) rfl ub
  have len := (s.len n (u i)).trans (min_eq_right ub)
  have cp : 0 < size (K := K) (A.slot n (u i)) := by
    apply pos_of_mul_pos_right _ hp.le
    unfold size
    rw [len]
    linarith
  refine ⟨⟨_, cp, s.flat n j (u i) early, _, vf, back.disjoint, back.sup_eq_top⟩, rfl, ?_⟩
  change 1 - (K.sys _).len (A.slot n (u i)) = _
  rw [div_mul_eq_mul_div, eq_div_iff hp.ne']
  linarith

/-- Scaling of heights, including infinite height. In normalized units
the formula is `l h(x) = r h(y)`, with `l,r` the amplification rates. -/
theorem scaling (h : w.Treaty j) (p : Early j P.base) (q : Early j Q.base)
    {x y : T.space.pred a} (u : w.Aligned T B e x y) :
    ENNReal.ofReal (1 / stationSize Q.level) * T.gauge (A.gauge j) x =
      ENNReal.ofReal (scale z / stationSize P.level) * T.gauge (A.gauge j) y := by
  have l : (w.left B).Hush (A.gauge j) := by
    refine ⟨flat_cyl (s.flat P.level j P.base p) _, ?_⟩
    refine cap (M := w.M) s Q.level 1 one_pos w.b ?_
    filter_upwards [h.flat p q, h.size] with i e t
    exact ⟨e.2.1, by simpa using t.2⟩
  have r : (w.right B).Hush (A.gauge j) := by
    refine ⟨flat_cyl (s.flat Q.level j Q.base q) _, ?_⟩
    refine cap (M := w.M) s P.level (scale z) (scale_pos z) w.a ?_
    filter_upwards [h.flat p q, h.size] with i e t
    exact ⟨e.1, t.1⟩
  have d : ∀ᶠ i in w.M.l, A.gauge j B.H (w.cloth B i) = 0 := by
    filter_upwards [h.flat p q] with i e
    exact flat_cyl e.2.2 _
  let g := T.gauge (A.gauge j)
  have core := (h.generic B).related
  refine tendsto_nhds_unique
    (ENNReal.Tendsto.const_mul (tendsto_press g x) (.inr ENNReal.ofReal_ne_top))
    ((ENNReal.Tendsto.const_mul (tendsto_press g y) (.inr ENNReal.ofReal_ne_top)).congr' ?_)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with c hc
  have ml := u.left.bill l core.left d hc
  have mr := (u.close.press_match g hc).trans (u.right.bill r core.right d hc)
  have eq := tendsto_nhds_unique (w.M.pos.match_const_iff.mp ml) (w.M.pos.match_const_iff.mp mr)
  rw [← ENNReal.ofReal_mul (div_nonneg (scale_pos z).le (stationSize_pos _).le),
    ← ENNReal.ofReal_mul (div_nonneg zero_le_one (stationSize_pos _).le)]
  exact congrArg _ eq.symm

end Pact
end Counterpart
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
