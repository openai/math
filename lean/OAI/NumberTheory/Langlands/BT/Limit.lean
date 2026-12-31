module

public import OAI.NumberTheory.Langlands.BT.LimitDefs
import OAI.NumberTheory.Langlands.BT.LimitIntegral
import Mathlib.Tactic.Linarith

/-!
# BT limit properties

For weak representatives x,y of p,q write D for the ultralimit of their
distances, d for the distance between p,q. Then d ≤ D, and at each
strike the `tail₂` square is smaller than the ultralimit by exactly
D² − d². In particular √(D²−d²) obeys a triangle inequality.
-/

@[expose] public section

open Filter Topology
namespace OAI.NumberTheory.Langlands.BT

variable {ι : Type*} {u : Ultrafilter ι}
    {X : ι → Type*} [∀ i, Zero (X i)] [∀ i, MetricSpace (X i)]
    {x y z : ∀ i, X i}

theorem bounded_zero : Bounded u (fun i => (0 : X i)) :=
  ⟨0, Eventually.of_forall fun _ => (dist_self _).le⟩

theorem Bounded.of_tendsto_dist (hx : Bounded u x) {d : ℝ}
    (hd : Tendsto (fun i => dist (x i) (y i)) u (𝓝 d)) : Bounded u y := by
  obtain ⟨C, hC⟩ := hx
  obtain ⟨r, hr⟩ := exists_gt d
  refine ⟨r + C, ?_⟩
  filter_upwards [hC, hd.eventually (ge_mem_nhds hr)] with i hi hi'
  exact (dist_triangle _ (x i) _).trans (add_le_add ((dist_comm ..).le.trans hi') hi)

theorem Bounded.congr (hx : Bounded u x) (h : ∀ᶠ i in u, x i = y i) : Bounded u y := by
  obtain ⟨C, hC⟩ := hx
  refine ⟨C, ?_⟩
  filter_upwards [hC, h] with i hi hi'
  rwa [← hi']

theorem Bounded.exists_tendsto_dist (hx : Bounded u x) (hy : Bounded u y) :
    ∃ d, Tendsto (fun i => dist (x i) (y i)) u (𝓝 d) := by
  obtain ⟨C, hC⟩ := hx
  obtain ⟨D, hD⟩ := hy
  obtain ⟨d, _, hd⟩ := (isCompact_Icc (a := 0) (b := C + D)).ultrafilter_le_nhds
    (u.map (fun i => dist (x i) (y i)))
    (le_principal_iff.mpr ((hC.and hD).mono fun i hi =>
      ⟨dist_nonneg, (dist_triangle_right _ _ 0).trans (add_le_add hi.1 hi.2)⟩))
  exact ⟨d, hd⟩

variable [∀ i, Lattice (X i)] [∀ i, Ranked (X i)] [∀ i, BT (X i)]
    {Y : Type*} [Zero Y] [Lattice Y] [Ranked Y] [BT Y]
    {L : Limit u X Y} {p q r : Y}

namespace Limit.Rep

theorem bounded (hx : L.Rep x p) : Bounded u x := (L.rep_iff x).mp ⟨_, hx⟩

theorem tendsto_gap (hx : L.Rep x p) (hy : L.Rep y q) :
    Tendsto (fun i => gap (x i) (y i)) u (𝓝 (gap p q)) :=
  (L.tendsto_rk hx).sub (L.tendsto_rk (L.rep_inf hx hy))

theorem tendsto_rdist (hx : L.Rep x p) (hy : L.Rep y q) :
    Tendsto (fun i => rdist (x i) (y i)) u (𝓝 (rdist p q)) :=
  (hx.tendsto_gap hy).add (hy.tendsto_gap hx)

theorem eq_iff (hx : L.Rep x p) (hy : L.Rep y q) :
    p = q ↔ Tendsto (fun i => rdist (x i) (y i)) u (𝓝 0) := by
  rw [← rdist_eq_zero]
  exact ⟨fun h => h ▸ hx.tendsto_rdist hy, tendsto_nhds_unique (hx.tendsto_rdist hy)⟩

theorem unique (hx : L.Rep x p) (hy : L.Rep x q) : p = q := by
  rw [hx.eq_iff hy]; simp

theorem of_rdist (hx : L.Rep x p) (hy : Bounded u y)
    (h : Tendsto (fun i => rdist (x i) (y i)) u (𝓝 0)) : L.Rep y p := by
  obtain ⟨q, hq⟩ := (L.rep_iff y).mpr hy
  rwa [(hx.eq_iff hq).mpr h]

theorem congr (hx : L.Rep x p) (h : ∀ᶠ i in u, x i = y i) : L.Rep y p :=
  hx.of_rdist (hx.bounded.congr h) (tendsto_const_nhds.congr'
    (h.mono fun _ hi => (rdist_eq_zero.mpr hi).symm))

protected theorem chop (hx : L.Rep x p) (hy : L.Rep y q) (t : ℝ) :
    L.Rep (fun i => chop (x i) (y i) t) (chop p q t) :=
  L.rep_sup (L.rep_inf hy (L.rep_shift hx t)) (L.rep_shift hx (-t))

theorem tendsto_sqGap_sub_shift (hx : L.Rep x p) (hy : L.Rep y q) (t : ℝ) :
    Tendsto (fun i => sqGap (x i) (y i) - sqGap (x i) (shift (y i) t)) u
      (𝓝 (sqGap p q - sqGap p (shift q t))) := by
  simp only [sqGap_sub_shift]
  exact (tendsto_integral_gap L.tendsto_mass
    (f := fun s => gap p (shift q s)) (fun s => hx.tendsto_gap (L.rep_shift hy s)) _ _).const_mul 2

end Limit.Rep

variable [∀ i, BTMetric (X i)] [MetricSpace Y] [BTMetric Y]

namespace Limit.Rep
variable {D : ℝ}

private theorem tail_eq {Z : Type*} [Lattice Z] [Ranked Z] [BT Z]
    [MetricSpace Z] [BTMetric Z] (a b : Z) (t : ℝ) :
    tail₂ a b t ^ 2 = dist a b ^ 2 -
      ((sqGap a b - sqGap a (shift b t)) + (sqGap b a - sqGap b (shift a t))) := by
  rw [tail₂_sq, BTMetric.dist_sq]; ring

theorem tendsto_tail_sq (hx : L.Rep x p) (hy : L.Rep y q)
    (hD : Tendsto (fun i => dist (x i) (y i)) u (𝓝 D)) (t : ℝ) :
    Tendsto (fun i => tail₂ (x i) (y i) t ^ 2) u
      (𝓝 (D ^ 2 - dist p q ^ 2 + tail₂ p q t ^ 2)) := by
  simp only [tail_eq, sub_add_sub_cancel]
  exact (hD.pow 2).sub
    ((hx.tendsto_sqGap_sub_shift hy t).add (hy.tendsto_sqGap_sub_shift hx t))

theorem dist_le (hx : L.Rep x p) (hy : L.Rep y q)
    (hD : Tendsto (fun i => dist (x i) (y i)) u (𝓝 D)) : dist p q ≤ D := by
  refine le_of_sq_le_sq (sub_nonneg.mp ?_) (ge_of_tendsto' hD (fun _ => dist_nonneg))
  have h : Tendsto (fun t => D ^ 2 - dist p q ^ 2 + tail₂ p q t ^ 2) atTop
      (𝓝 (D ^ 2 - dist p q ^ 2)) := by
    simpa using ((tendsto_tail₂ p q).pow 2).const_add (D ^ 2 - dist p q ^ 2)
  exact ge_of_tendsto' h (fun t => ge_of_tendsto' (hx.tendsto_tail_sq hy hD t)
    (fun _ => sq_nonneg _))

theorem tendsto_tail (hx : L.Rep x p) (hy : L.Rep y q)
    (hD : Tendsto (fun i => dist (x i) (y i)) u (𝓝 D)) (t : ℝ) :
    Tendsto (fun i => tail₂ (x i) (y i) t) u
      (𝓝 (√(D ^ 2 - dist p q ^ 2 + tail₂ p q t ^ 2))) := by
  simpa only [Real.sqrt_sq (tail₂_nonneg ..)] using (hx.tendsto_tail_sq hy hD t).sqrt

omit [Zero Y] [MetricSpace Y] [BTMetric Y] in
private theorem tendsto_sqrt_add (p q : Y) (a : ℝ) :
    Tendsto (fun t => √(a + tail₂ p q t ^ 2)) atTop (𝓝 (√a)) := by
  simpa using (((tendsto_tail₂ p q).pow 2).const_add a).sqrt

theorem residual_triangle (hx : L.Rep x p) (hy : L.Rep y q) (hz : L.Rep z r)
    {A B : ℝ}
    (hD : Tendsto (fun i => dist (x i) (z i)) u (𝓝 D))
    (hA : Tendsto (fun i => dist (x i) (y i)) u (𝓝 A))
    (hB : Tendsto (fun i => dist (y i) (z i)) u (𝓝 B)) :
    √(D ^ 2 - dist p r ^ 2) ≤ √(A ^ 2 - dist p q ^ 2) + √(B ^ 2 - dist q r ^ 2) := by
  apply ge_of_tendsto' ((tendsto_sqrt_add p q _).add (tendsto_sqrt_add q r _))
  intro t
  refine le_trans ?_ (le_of_tendsto_of_tendsto' (hx.tendsto_tail hz hD (t + t))
    ((hx.tendsto_tail hy hA t).add (hy.tendsto_tail hz hB t))
    (fun _ => tail₂_triangle _ _ _ t t))
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

theorem tendsto_dist_iff (hx : L.Rep x p) (hy : L.Rep y q) :
    Tendsto (fun i => dist (x i) (y i)) u (𝓝 (dist p q)) ↔
      ∀ ε : ℝ, 0 < ε → ∃ t, 0 ≤ t ∧ ∀ᶠ i in u, tail₂ (x i) (y i) t < ε := by
  constructor
  · intro h ε hε
    obtain ⟨t, ht, ht'⟩ :=
      ((eventually_ge_atTop 0).and ((tendsto_tail₂ p q).eventually (gt_mem_nhds hε))).exists
    refine ⟨t, ht, (hx.tendsto_tail hy h t).eventually (gt_mem_nhds ?_)⟩
    simpa [Real.sqrt_sq (tail₂_nonneg ..)]
  · intro h
    obtain ⟨D, hD⟩ := hx.bounded.exists_tendsto_dist hy.bounded
    suffices dist p q = D by rwa [this]
    refine le_antisymm (hx.dist_le hy hD) (le_of_sq_le_sq ?_ dist_nonneg)
    rw [← sub_nonpos, ← not_lt, ← Real.sqrt_pos, not_lt]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    obtain ⟨t, _, ht⟩ := h ε hε
    refine le_trans ?_ (le_of_tendsto (hx.tendsto_tail hy hD t)
      (ht.mono fun _ hi => hi.le))
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

theorem strong_iff (hx : L.Rep x p) :
    L.Strong x p ↔ Tendsto (fun i => dist (x i) 0) u (𝓝 (dist p 0)) := by
  rw [hx.tendsto_dist_iff L.rep_zero]
  exact ⟨fun h => h.tame.tails, fun h => ⟨hx, hx.bounded, h⟩⟩

theorem of_dist (hx : L.Rep x p)
    (h : Tendsto (fun i => dist (x i) (y i)) u (𝓝 0)) : L.Rep y p := by
  obtain ⟨q, hq⟩ := (L.rep_iff _).mpr (hx.bounded.of_tendsto_dist h)
  rwa [dist_eq_zero.mp (le_antisymm (hx.dist_le hq h) dist_nonneg)]

end Limit.Rep

namespace Limit.Strong

theorem zero (L : Limit u X Y) : L.Strong (fun _ => 0) 0 := by
  rw [L.rep_zero.strong_iff]
  simp

theorem tendsto_dist (hx : L.Strong x p) (hy : L.Strong y q) :
    Tendsto (fun i => dist (x i) (y i)) u (𝓝 (dist p q)) := by
  rw [hx.rep.tendsto_dist_iff hy.rep]
  intro ε hε
  obtain ⟨s, hs, hs'⟩ := hx.tame.tails _ (half_pos hε)
  obtain ⟨t, ht, ht'⟩ := hy.tame.tails _ (half_pos hε)
  refine ⟨s + t, add_nonneg hs ht, ?_⟩
  filter_upwards [hs', ht'] with i hi hi'
  refine (tail₂_triangle _ 0 _ _ _).trans_lt ?_
  rw [tail₂_comm 0]
  linarith

theorem iff_tendsto_dist (hx : L.Strong x p) (hy : L.Rep y q) :
    L.Strong y q ↔ Tendsto (fun i => dist (x i) (y i)) u (𝓝 (dist p q)) := by
  refine ⟨hx.tendsto_dist, fun h => ⟨hy, hy.bounded, fun ε hε => ?_⟩⟩
  obtain ⟨s, hs, hs'⟩ := (hx.rep.tendsto_dist_iff hy).mp h _ (half_pos hε)
  obtain ⟨t, ht, ht'⟩ := hx.tame.tails _ (half_pos hε)
  refine ⟨s + t, add_nonneg hs ht, ?_⟩
  filter_upwards [hs', ht'] with i hi hi'
  refine (tail₂_triangle _ (x i) _ _ _).trans_lt ?_
  rw [tail₂_comm]
  linarith

theorem of_dist (hx : L.Strong x p)
    (h : Tendsto (fun i => dist (x i) (y i)) u (𝓝 0)) : L.Strong y p := by
  rw [hx.iff_tendsto_dist (hx.rep.of_dist h), dist_self]
  exact h

theorem congr (hx : L.Strong x p) (h : ∀ᶠ i in u, x i = y i) : L.Strong y p :=
  hx.of_dist (tendsto_const_nhds.congr' (h.mono fun _ hi => (dist_eq_zero.mpr hi).symm))

protected theorem shift (hx : L.Strong x p) (t : ℝ) :
    L.Strong (fun i => shift (x i) t) (shift p t) := by
  rw [hx.iff_tendsto_dist (L.rep_shift hx.rep t)]
  rw [dist_comm p, BTMetric.dist_shift_self]
  refine (L.tendsto_mass.sqrt.mul_const |t|).congr' (Eventually.of_forall fun i => ?_)
  dsimp only
  rw [dist_comm, BTMetric.dist_shift_self]

theorem between (hx : L.Strong x p) (hy : L.Strong y q) (hz : L.Rep z r)
    (h : ∀ᶠ i in u, z i ∈ Set.Icc (x i ⊓ y i) (x i ⊔ y i)) : L.Strong z r := by
  rw [hx.iff_tendsto_dist hz, hx.rep.tendsto_dist_iff hz]
  intro ε hε
  obtain ⟨t, ht, ht'⟩ := (hx.rep.tendsto_dist_iff hy.rep).mp (hx.tendsto_dist hy) ε hε
  refine ⟨t, ht, ?_⟩
  filter_upwards [h, ht'] with i hi hi'
  refine lt_of_le_of_lt ?_ hi'
  rw [← sq_le_sq₀ (tail₂_nonneg ..) (tail₂_nonneg ..),
    tail₂_sq_eq_sqGap _ _ ht, tail₂_sq_eq_sqGap _ _ ht]
  exact (sqGap_mono_left (sup_le le_sup_left hi.2) _).trans
    (sqGap_anti_right (shift_mono_left _ (le_inf inf_le_left hi.1)) _)

protected theorem sup (hx : L.Strong x p) (hy : L.Strong y q) :
    L.Strong (fun i => x i ⊔ y i) (p ⊔ q) :=
  hx.between hy (L.rep_sup hx.rep hy.rep)
    (Eventually.of_forall fun _ => ⟨inf_le_left.trans le_sup_left, le_rfl⟩)

protected theorem inf (hx : L.Strong x p) (hy : L.Strong y q) :
    L.Strong (fun i => x i ⊓ y i) (p ⊓ q) :=
  hx.between hy (L.rep_inf hx.rep hy.rep)
    (Eventually.of_forall fun _ => ⟨le_rfl, inf_le_left.trans le_sup_left⟩)

/-- Chopping a weak representative gives a strong representative. -/
protected theorem chop (hx : L.Strong x p) (hy : L.Rep y q) {t : ℝ} (ht : 0 ≤ t) :
    L.Strong (fun i => chop (x i) (y i) t) (chop p q t) :=
  (hx.shift (-t)).between (hx.shift t) (hx.rep.chop hy t)
    (Eventually.of_forall fun _ => ⟨inf_le_left.trans (le_chop ..),
      (chop_le _ _ ht).trans le_sup_right⟩)

end Limit.Strong
end OAI.NumberTheory.Langlands.BT
