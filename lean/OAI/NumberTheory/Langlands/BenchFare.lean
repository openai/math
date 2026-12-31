module

public import OAI.NumberTheory.Langlands.FareUtil
public import OAI.NumberTheory.Langlands.BenchNear
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Chart.Quotes
import OAI.NumberTheory.Langlands.Price.Comparison
import OAI.NumberTheory.Langlands.Price.Mass
import Mathlib.Topology.ExtendFrom
import Mathlib.Topology.Algebra.Polynomial

/-!
# Fares on a benchmarked chart

Prices need not extend everywhere, but the numerical triple
`Fare` extends continuously to the closed tube, with the same
vertical rise estimates.

-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab
open _root_.Filter Topology

namespace Chart.Bench

open Langlands

variable {ι : Type} {L : Lab ι} {C : TriCat} {P : L.Chart C} {d : ℕ}
  (h : P.Bench d) {z w : ι → ℂ} {y : ι → ℝ}

private theorem lift_pos (hz : z ∈ L.ctube) (hy : L.Pos y) : z + ic y ∈ L.tube := by
  rw [add_comm]
  exact add_mem_tube (by simpa [mem_tube]) hz

include h

theorem tendsto_open (hz : z ∈ L.tube) (X) :
    Tendsto (fun w => (P.price w).fare X) (𝓝 z) (𝓝 ((P.price z).fare X)) :=
  ((Price.continuous_fare X).tendsto _).comp
    ((h.cont z hz).continuousAt (L.open_tube.mem_nhds hz))

theorem fare_eq (hz : z ∈ L.tube) (X) : P.fare z X = (P.price z).fare X := by
  have := neBot_tube (L.tube_subset_ctube hz)
  exact ((h.tendsto_open hz X).mono_left nhdsWithin_le_nhds).limUnder_eq

private theorem tendsto_lifted (hz : z ∈ L.ctube) (hy : L.Pos y) (X) :
    Tendsto (fun w => (P.price (w + ic y)).fare X) (𝓝[L.tube] z)
      (𝓝 ((P.price (z + ic y)).fare X)) :=
  (h.tendsto_open (lift_pos hz hy) X).comp
    (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.add_const _))

private theorem cluster (hz : z ∈ L.ctube) (hy : L.Pos y) (X) {a : Fare}
    (c : MapClusterPt a (𝓝[L.tube] z) (fun w => (P.price w).fare X)) :
    Tendsto (fun t : ℝ => (P.price (z + ic (t • y))).fare X) (𝓝[>] 0) (𝓝 a) := by
  let f := fun w => (P.price w).fare X
  let l := comap f (𝓝 a) ⊓ 𝓝[L.tube] z
  have : l.NeBot := neBot_inf_comap_iff_map'.mpr c
  have ta : Tendsto f l (𝓝 a) := map_le_iff_le_comap.mpr inf_le_left
  have openL : ∀ᶠ w in l, w ∈ L.tube :=
    eventually_mem_nhdsWithin.filter_mono inf_le_right
  have tδ : Tendsto (fun t => vertK d * t * (f (z + ic y)).m) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show ContinuousWithinAt (fun t => vertK d * t * (f (z + ic y)).m)
      (Set.Ioi 0) 0 by fun_prop).tendsto
  apply Fare.tendsto_of_rise_delta (K := vertK d) tδ
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
  have le : l ≤ 𝓝[L.tube] z := inf_le_right
  have b := (h.tendsto_lifted hz (hy.smul ht.1) X).mono_left le
  refine ⟨Fare.rise_lim ta b (openL.mono fun _ hw => h.rise hw (hy.smul ht.1).nn X),
    le_of_tendsto_of_tendsto (b.fare_m.sub ta.fare_m)
      (((h.tendsto_lifted hz hy X).mono_left le).fare_m.const_mul _) ?_⟩
  exact openL.mono fun w hw => by
    rw [map_smul]
    exact h.delta hw hy.nn ⟨ht.1.le, ht.2⟩ X

theorem tendsto_fare (hz : z ∈ L.ctube) (X) :
    Tendsto (fun w => (P.price w).fare X) (𝓝[L.tube] z) (𝓝 (P.fare z X)) := by
  have := neBot_tube hz
  obtain ⟨y, hy⟩ := L.exists_pos
  let f := fun w => (P.price w).fare X
  obtain ⟨K, hK⟩ := exists_gt (f (z + ic y)).m
  obtain ⟨S, compact, cage⟩ := Fare.compact_cage K
  have mem : ∀ᶠ w in 𝓝[L.tube] z, f w ∈ S := by
    filter_upwards [((h.tendsto_lifted hz hy X).fare_m.eventually (gt_mem_nhds hK)),
      eventually_mem_nhdsWithin] with w hw hw'
    exact cage _ ((P.price w).fare_basic X) ((h.rise hw' hy.nn X).le.trans hw.le)
  obtain ⟨a, _, c⟩ := compact.exists_mapClusterPt_of_frequently mem.frequently
  have lim : Tendsto f (𝓝[L.tube] z) (𝓝 a) :=
    compact.tendsto_nhds_of_unique_mapClusterPt mem fun b _ c' =>
      tendsto_nhds_unique (h.cluster hz hy X c') (h.cluster hz hy X c)
  rw [show P.fare z X = a from lim.limUnder_eq]
  exact lim

theorem continuousOn_fare (X) : ContinuousOn (fun z => P.fare z X) L.ctube := by
  let : RegularSpace Fare := inferInstanceAs (RegularSpace (ℝ × ℂ × (ℝ → ℝ)))
  exact continuousOn_extendFrom (by rw [L.closure_tube]) (fun z hz => ⟨_, h.tendsto_fare hz X⟩)

theorem fare_basic (hz : z ∈ L.ctube) (X) : (P.fare z X).Basic := by
  have := neBot_tube hz
  exact Fare.basic_lim (h.tendsto_fare hz X) (.of_forall fun _ => Price.fare_basic ..)

private theorem tendsto_base (hz : z ∈ L.ctube) (X) :
    Tendsto (fun t : ℝ => (P.price (z + t • L.base)).fare X) (𝓝[>] 0) (𝓝 (P.fare z X)) :=
  (h.tendsto_fare hz X).comp (tendsto_lift hz L.base_mem)

omit h in
private theorem shift_mem (hz : z ∈ L.ctube) {t : ℝ} (ht : 0 < t) :
    z + t • L.base ∈ L.tube := by
  rw [base, ← map_smul]
  exact lift_pos hz (L.unit_pos.smul ht)

theorem fare_Z (hz : z ∈ L.ctube) (X) :
    (P.fare z X).Z = MvPolynomial.eval (-z) (P.χ X) := by
  have c : Continuous (fun t : ℝ => (P.line z L.base X).eval (t : ℂ)) :=
    (P.line z L.base X).continuous.comp Complex.continuous_ofReal
  have e : (P.fare z X).Z = (P.line z L.base X).eval ((0:ℝ) : ℂ) := by
    refine tendsto_nhds_unique_of_eventuallyEq (h.tendsto_base hz X).fare_Z
      ((c.tendsto 0).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [h.line_eval (by rw [Complex.coe_smul]; exact shift_mem hz ht), Complex.coe_smul]
    rfl
  simpa [line, Euler.eval_line] using e

omit h in
private theorem lift_closed (hz : z ∈ L.ctube) (hy : L.NN y) :
    z + ic y ∈ L.ctube :=
  add_mem_ctube hz (by simpa [mem_ctube])

theorem fare_rise (hz : z ∈ L.ctube) (hy : L.NN y) (X) :
    Fare.Rise (vertK d) (P.fare z X) (P.fare (z + ic y) X) := by
  apply Fare.rise_lim (h.tendsto_base hz X) (h.tendsto_base (lift_closed hz hy) X)
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [add_right_comm z (ic y)]
  exact h.rise (shift_mem hz ht) hy X

theorem fare_delta (hz : z ∈ L.ctube) (hy : L.NN y)
    {s : ℝ} (hs : s ∈ Set.Icc 0 1) (X) :
    (P.fare (z + s • ic y) X).m - (P.fare z X).m ≤
      vertK d * s * (P.fare (z + ic y) X).m := by
  rw [← map_smul]
  apply le_of_tendsto_of_tendsto
    ((h.tendsto_base (lift_closed hz (hy.smul hs.1)) X).fare_m.sub
      (h.tendsto_base hz X).fare_m)
    ((h.tendsto_base (lift_closed hz hy) X).fare_m.const_mul _)
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [add_right_comm z (ic y), add_right_comm z (ic (s • y)), map_smul]
  exact h.delta (shift_mem hz ht) hy hs X

theorem fare_cost [Price.InitialAPI] (hz : z ∈ L.ctube) (hw : w ∈ L.ctube)
    {s : ℝ} (hs : 0 ≤ s) (b : L.FitsC (w-z) (s • im z)) (X) :
    (P.fare w X).m ≤ Real.exp (6*d*(1+s)) * (P.fare z X).m := by
  apply le_of_tendsto_of_tendsto (h.tendsto_base hw X).fare_m
    ((h.tendsto_base hz X).fare_m.const_mul _)
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  refine h.mass_cost (shift_mem hz ht) (shift_mem hw ht) hs ?_ _
  rw [add_sub_add_right_eq_sub]
  exact b.mono (Le.smul (by simpa [le_iff, base] using L.unit_pos.nn.smul ht.le) hs)

variable [Price.InitialAPI] {X : C} {p : ℝ}

theorem fare_ge (hz : z ∈ L.tube) (hw : w ∈ L.ctube)
    (x : (P.price z).Ge p X) (q : ℝ) (hq : q + 1 < p - 4*d) :
    (P.fare w X).r q = 0 := by
  have := neBot_tube hw
  refine tendsto_nhds_unique_of_eventuallyEq
    ((h.tendsto_fare hw X).fare_r q) tendsto_const_nhds ?_
  filter_upwards [eventually_mem_nhdsWithin] with v hv
  exact (P.price v).ge_iff_r.mp ((h.disp hz hv).ge x) q hq

theorem fare_low (hz : z ∈ L.tube) (hw : w ∈ L.ctube)
    (x : (P.price z).Low p X) (q : ℝ) (hq : p + 4*d < q) :
    (P.fare w X).r q = 0 := by
  have := neBot_tube hw
  refine tendsto_nhds_unique_of_eventuallyEq
    ((h.tendsto_fare hw X).fare_r q) tendsto_const_nhds ?_
  filter_upwards [eventually_mem_nhdsWithin] with v hv
  exact (P.price v).low_iff_r.mp ((h.disp hz hv).low x) q hq

end Chart.Bench

open CategoryTheory

theorem _root_.OAI.NumberTheory.Langlands.Price.fare_iso {C : TriCat} (P : Price C) {X Y}
    (i : X ≅ Y) : P.fare X = P.fare Y :=
  Fare.ext (P.mass_iso i) (P.Z_iso i) (fun _ => P.r_iso _ i)

theorem Chart.fare_iso {ι : Type} {C : TriCat} {L : Lab ι} (P : L.Chart C)
    (z) {X Y} (i : X ≅ Y) : P.fare z X = P.fare z Y := by
  simp [Chart.fare, fun w => (P.price w).fare_iso i]

namespace Chart.Quotes

variable {ι κ : Type} {C D : TriCat} {L : Lab ι} {M : Lab κ}
  {P : L.Chart C} {Q : M.Chart D} {z : ι → ℂ} {w : κ → ℂ} {r : ℝ}

theorem iso {F G : C → D} (f : P.Quotes Q F z w r)
    (i : ∀ X, Nonempty (F X ≅ G X)) : P.Quotes Q G z w r :=
  ⟨f.pos, fun X => (Q.fare_iso w (i X).some).symm.trans (f.fare X)⟩

variable {d e : ℕ} {F : C ⥤ D}
    (f : P.Quotes Q F.obj z w r) (h : P.Bench d) (k : Q.Bench e)

include f h k

/-- A quote at a source face and target open price gives a coarse bound
on phase transport, uniform even if the quote position varies. -/
theorem coarse [Price.InitialAPI] (hz : z ∈ L.ctube) (hw : w ∈ M.tube)
    {x y} (hx : x ∈ L.tube) (hy : y ∈ M.tube) :
    (P.price x).Sends (Q.price y) F (4*d + 4*e) := by
  suffices g : (P.price x).Sends (Q.price w) F (4*d) from
    g.trans (k.disp hw hy).sends
  have eq (X) (q) : (Q.price w).r q (F.obj X) = r * (P.fare z X).r q := by
    rw [← Price.fare_r, ← k.fare_eq hw, f.fare, Fare.smul_r]
  constructor
  · intro p X u
    exact (Q.price w).ge_iff_r.mpr fun q g => by rw [eq, h.fare_ge hx hz u q g, mul_zero]
  · intro p X u
    exact (Q.price w).low_iff_r.mpr fun q g => by rw [eq, h.fare_low hx hz u q g, mul_zero]

theorem open_fare (hz : z ∈ L.tube) (hw : w ∈ M.tube) (X) :
    (Q.price w).fare (F.obj X) = r • (P.price z).fare X := by
  rw [← k.fare_eq hw, f.fare, h.fare_eq hz]

theorem strict (hz : z ∈ L.tube) (hw : w ∈ M.tube) (ex : TriCat.Exact F) :
    (P.price z).Strict (Q.price w) F 0 := by
  refine Price.Sends.strict_of_regular (K := r) ?_ ex (h.regular hz)
    (fun X => le_of_eq (congrArg Fare.m (f.open_fare h k hz hw X)))
  have eq (X) (q) : (Q.price w).r q (F.obj X) = r * (P.price z).r q X :=
    congrArg (fun a => Fare.r a q) (f.open_fare h k hz hw X)
  constructor
  · intro p X u
    rw [sub_zero]
    exact (Q.price w).ge_iff_r.mpr fun q g => by rw [eq, (P.price z).ge_iff_r.mp u q g, mul_zero]
  · intro p X u
    rw [add_zero]
    exact (Q.price w).low_iff_r.mpr fun q g => by rw [eq, (P.price z).low_iff_r.mp u q g, mul_zero]

omit f h k in
theorem display (f : P.Quotes Q F.obj z w 1) (h : P.Bench d) (k : Q.Bench e)
    (hz : z ∈ L.tube) (hw : w ∈ M.tube) (ex : TriCat.Exact F) :
    (P.price z).Display (Q.price w) F :=
  (f.strict h k hz hw ex).display ex fun X => congrArg Fare.Z
    ((f.open_fare h k hz hw X).trans (one_smul ℝ _))

end Chart.Quotes
end OAI.NumberTheory.Langlands.LatticeModifications.Lab
