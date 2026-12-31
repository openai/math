module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Duet.Realize
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.Gauge.SoftLimit
import OAI.NumberTheory.Langlands.CutMetric

/-!
# Uniform lower bounds
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set
open scoped ENNReal

namespace Duet
variable {K : WordKit} {u v : Word} {h : K.Height}
variable {T : K.Stabilization} {i : u.Placement} {j : v.Placement}
open _root_.Filter

theorem floor_bid (T : K.Stabilization) (h : K.Height) (i : u.Placement)
    {n d : ℝ} (hn : 0 < n) (lo x : Row K u) (hd : 0 ≤ d) :
    FloorBid h n lo x d (price T h i n lo x d) := by
  intro b lt
  have lim := ((((T.gauge h).tendsto_soft_bid hd (dot T i x)).add_const
    (d * (dot T i x).rk)).sub_const (d * size lo)).const_mul n
  rw [sub_add_cancel] at lim
  obtain ⟨a, ha, k⟩ := ((eventually_ge_atTop (0 : ℝ)).and (lim.eventually_const_le lt)).exists
  refine ⟨a+d, add_nonneg ha hd, ?_⟩
  intro v C y c pay
  obtain ⟨j, w⟩ := off i v
  let p := i.pair j w
  have u := (pay.paid T p).soft_le_add hd ha (dot T p (C.pad x))
  change (T.gauge h).soft d a (dot T (i.pair j w) _) ≤ _ at u
  rw [C.pad_soft w hd ha, Space.Gauge.drift,
    Cut.gap_def, Cut.gap_def, inf_comm] at u
  rw [Cap.score, C.size_pad T i, ← dot_miss (T := T) (i := p), Cut.gap_def]
  -- use inf form; relate rank dot cap x by exact factor
  have r : (dot T p (C.pad x)).rk = (dot T i x).rk * C.scale := by
    rw [dot_rk, dot_rk]; exact C.size_pad T i x
  rw [r, dot_rk T p] at u
  rw [r]
  have pos : 0 < C.scale := C.pos
  linear_combination C.scale * k + n * u + n * pay.cash T p

theorem floor_height (T : K.Stabilization) (h : K.Height) (i : u.Placement)
    {n : ℝ} (hn : 0 < n) (x : Row K u) :
    FloorHeight h n x (value T h i n x) := by
  intro b lt
  have lim := ENNReal.Tendsto.const_mul ((T.gauge h).tendsto_soft (dot T i x))
    (a := ENNReal.ofReal n) (.inr ENNReal.ofReal_ne_top)
  obtain ⟨a, ha, k⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (lim.eventually (eventually_gt_nhds lt))).exists
  rw [← ENNReal.ofReal_mul hn.le] at k
  have k' : b ≤ n * (T.gauge h).soft a a (dot T i x) :=
    (lt_of_not_ge (fun e => k.not_ge (ENNReal.ofReal_le_ofReal e))).le
  refine ⟨a, ha, ?_⟩
  intro v C y c pay
  obtain ⟨j, w⟩ := off i v
  have u := (pay.paid T (i.pair j w)).soft_le_add ha ha
    (dot T (i.pair j w) (C.pad x))
  rw [C.pad_soft w ha ha, Space.Gauge.drift, ← mul_add, ← Cut.dist_eq_gap,
    dot_dist, dist_comm] at u
  have cp : 0 < C.scale := C.pos
  linear_combination C.scale * k' + n * u + n * pay.cash T (i.pair j w)

end Duet
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
