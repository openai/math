module
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Single.Strip

/-!
# Sweeping a triangle

Compare missed ranks at two prices, via horizontal discount and touch.
Localize to accommodate variable conversion of depth to price.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Cones.Single
open Set

variable {P Q : Price} {s : Side} {u v d a c m : ℝ} {D : Cell}

lemma bump_zero : bump P s 0 = P :=
  Price.ext (by funext; simp [bump]) rfl

lemma bump_twice : bump (bump P s u) s v = bump P s (u+v) :=
  Price.ext (by funext; simp only [bump]; ring) rfl

lemma surplus_bump (x) (hd : 0 ≤ d) :
    P.surplus x ≤ (bump P s d).surplus x :=
  bump_surplus x ▸ le_add_of_nonneg_right (mul_nonneg (s.scale_pos _).le hd)

lemma q_bump (x) (hd : 0 ≤ d) :
    (bump P s d).q x ≤ P.q x + s.scale x.1 * d := by
  rw [Price.q,bump_surplus]
  exact max_le (add_le_add (le_max_left ..) le_rfl)
    (add_nonneg Price.q_nonneg (mul_nonneg (s.scale_pos _).le hd))

lemma rate_add {l r} (sp : D.Split l r) (ha : 0 < a) (hc : 0 < c)
    (hp : P.Valid D.band) :
    rate P s D m a c = rate P s l m a c + rate P s r m a c := by
  unfold rate
  rw [sp.integral_add (continuous_touchDensity hp ha hc).continuousOn, mul_add]

private lemma rate_eq (ha : 0 < a) (hc : 0 < c)
    (hp : P.Valid D.band) (hq : Q.Valid D.band) :
    d * (rate Q s D m a c - rate P s D m a c) =
      m * D.integral (fun x => touchDensity Q s d a c x - touchDensity P s d a c x) := by
  rw [mul_sub, ← rate_mul, ← rate_mul,
    Cell.integral_sub (continuous_touchDensity hq ha hc).continuousOn
      (continuous_touchDensity hp ha hc).continuousOn, mul_sub]

private lemma via_horiz (ha : 0 < a) (hc : 0 < c) (hm : 0 ≤ m)
    (hp : P.Valid D.band) (hq : Q.Valid D.band) (pq : ∀ x, P.surplus x ≤ Q.surplus x)
    {b} (le : ∀ t ∈ D.cc, b ≤ s.scale t * d) :
    b * (rate Q .horiz D m a c - rate P .horiz D m a c) ≤
      d * (rate Q s D m a c - rate P s D m a c) := by
  rw [rate_eq ha hc hp hq, rate_eq ha hc hp hq]
  have con (s d) : Continuous (fun x => touchDensity Q s d a c x - touchDensity P s d a c x) :=
    (continuous_touchDensity hq ha hc).sub (continuous_touchDensity hp ha hc)
  refine mul_le_mul_of_nonneg_left (Cell.integral_mono
    (con _ _).continuousOn (con _ _).continuousOn ?_) hm
  intro x hx
  simp only [touchDensity, Side.scale, one_mul]
  rw [← sub_div, ← sub_div, ← sub_mul, ← sub_mul]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le _ hx.1)
    (sub_nonneg.mpr (max_le_max (pq _) le_rfl))) (by positivity)

variable {Λ L : Type*} [Lattice L]

private lemma gap_inc {lo hi x y k k' : L} {r : L → ℝ} (v : IsValOn lo hi r)
    (hx : x ∈ Icc lo hi) (hy : y ∈ Icc lo hi)
    (hk : k ∈ Icc lo hi) (hk' : k' ∈ Icc lo hi)
    (le : k' ≤ k) (discount : k ⊓ x ≤ y) :
    rankGap r k y - rankGap r k' y ≤ r (k ⊔ x) - r (k' ⊔ x) := by
  have a := v.gap_mono (inf_mem_Icc hk hx) hk' (inf_mem_Icc hk hy) hk'
    (le_inf inf_le_left discount) le_rfl
  rw [rankGap,rankGap,inf_right_comm,inf_right_comm k y,inf_eq_right.mpr le] at a
  unfold rankGap
  linarith only [a, v.val hk hx, v.val hk' hx]

namespace Frame.Steady

variable [SupSet L] [InfSet L] {F : Frame Λ L} {B : Box} {r : L → ℝ} {g : Λ}
  (h : F.Steady B r m a c) (hD : D.box ≤ B)
include h hD

private lemma local_inc (hp : P.Valid D.band) (hq : Q.Valid D.band)
    (bp : Balance P D a c) (bq : Balance Q D a c)
    (pq : ∀ x, P.surplus x ≤ Q.surplus x) {b z}
    (rb : RatReal b) (hb : 0 ≤ b) (bc : b ≤ c/2)
    (band : ∀ t ∈ D.cc, b ∈ Icc (s.scale t * d) (s.scale t * z)) :
    F.miss r (F.cone P) (F.triangle (bump P s d) g) D -
      F.miss r (F.cone Q) (F.triangle (bump P s d) g) D ≤
        z * (rate Q s D m a c - rate P s D m a c) := by
  obtain ⟨discount,tp⟩ := h.horizontal hD hp bp g rb hb bc
  have tq := (h.horizontal hD hq bq g rb hb bc).2
  refine le_trans ?_ (via_horiz h.a_pos h.c_pos h.mass.nonneg hp hq pq (fun t ht => (band t ht).2))
  rw [mul_sub, ← touch_iff.mp tq, ← touch_iff.mp tp, earn,earn,sub_sub_sub_cancel_left]
  refine gap_inc h.val (h.nested_slab.onCell_mem h.grid hD)
    (h.nested_triangle.onCell_mem h.grid hD)
    (h.nested_cone.onCell_mem h.grid hD) (h.nested_cone.onCell_mem h.grid hD) ?_ ?_
  · refine Grid.onCell_mono (h.le_span hD (h.span_le_hi hD) ?_)
    intro i y z _ A le paid
    exact h.cone_le_rect hD le ⟨paid.y_nonneg,paid.z_nonneg,
      fun t ht => (paid.le t ht).trans (pq _)⟩
  · refine discount.trans (Grid.onCell_mono (h.le_span hD (h.span_le_hi hD) ?_))
    rintro _ y z rfl A le paid
    refine h.triangle_le_rect hD le ⟨paid.y_nonneg,paid.z_nonneg, fun t ht => ?_⟩
    apply (paid.le t ht).trans
    rw [bump_surplus,bump_surplus,Side.scale,one_mul]
    exact add_le_add le_rfl (band t (Band.cc_mono le.1 ht)).1

variable [Infinite Λ] [IsModularLattice L]

private lemma miss_add {l r'} (sp : D.HSplit l r') :
    F.miss r (F.cone P) (F.triangle Q g) D =
      F.miss r (F.cone P) (F.triangle Q g) l + F.miss r (F.cone P) (F.triangle Q g) r' := by
  rw [miss_eq,miss_eq,miss_eq,
    Grid.amount_hsplit h.grid h.val (h.nested_cone.inf h.nested_triangle)
      (h.exact_span.inf h.exact_span) hD sp,
    Grid.amount_hsplit h.grid h.val h.nested_cone h.exact_span hD sp]
  exact add_sub_add_comm ..

open Filter Topology

theorem sweep (hp : P.Valid D.band) (hq : Q.Valid D.band)
    (bp : Balance P D a c) (bq : Balance Q D a c)
    (pq : ∀ x, P.surplus x ≤ Q.surplus x)
    (hd : 0 ≤ d) (small : ∀ t ∈ D.cc, s.scale t * d < c/2) :
    F.miss r (F.cone P) (F.triangle (bump P s d) g) D -
      F.miss r (F.cone Q) (F.triangle (bump P s d) g) D ≤
        d * (rate Q s D m a c - rate P s D m a c) := by
  have lim : Tendsto (fun x : ℝ => x) (𝓝[>] d) (𝓝 d) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  apply ge_of_tendsto (lim.mul_const _)
  filter_upwards [self_mem_nhdsWithin] with z (dz : d < z)
  let Good (E : Cell) :=
    F.miss r (F.cone P) (F.triangle (bump P s d) g) E -
      F.miss r (F.cone Q) (F.triangle (bump P s d) g) E ≤
        z * (rate Q s E m a c - rate P s E m a c)
  refine Band.patch (I := D.band) (P := fun J => Good (D.withBand J)) ?_ ?_
  · intro J L R le bin hl hr
    have hB := (Cell.withBand_le (c := D) le).1.trans hD
    have sp : (D.withBand J).HSplit (D.withBand L) (D.withBand R) :=
      Cell.hsplit_withBand (c := D.withBand J) bin
    unfold Good
    rw [h.miss_add hB sp,h.miss_add hB sp,
      rate_add sp.split h.a_pos h.c_pos (hq.mono le),
      rate_add sp.split h.a_pos h.c_pos (hp.mono le),
      add_sub_add_comm, add_sub_add_comm (rate ..), mul_add]
    exact add_le_add hl hr
  · intro t ht
    obtain ⟨b,l,u⟩ := exists_rat_btwn
      (lt_min (small t ht) (mul_lt_mul_of_pos_left dz (s.scale_pos _)))
    obtain ⟨bc,u⟩ := lt_min_iff.mp u
    have op : IsOpen {x | s.scale x * d < b} :=
      isOpen_lt (s.continuous_scale.mul continuous_const) continuous_const
    have op' : IsOpen {x | b < s.scale x * z} :=
      isOpen_lt continuous_const (s.continuous_scale.mul continuous_const)
    refine ⟨_, inter_mem (op.mem_nhds l) (op'.mem_nhds u), ?_⟩
    intro J le _ sub
    have le' := Cell.withBand_le (c := D) le
    exact h.local_inc (le'.1.trans hD) (hp.mono le) (hq.mono le)
      (bp.mono le') (bq.mono le') pq ⟨b,rfl⟩
      ((mul_nonneg (s.scale_pos _).le hd).trans l.le) bc.le
      (fun x hx => ⟨le_of_lt (sub hx).1,le_of_lt (sub hx).2⟩)

end Frame.Steady
end OAI.NumberTheory.BSD.RADCOM.Cones.Single
