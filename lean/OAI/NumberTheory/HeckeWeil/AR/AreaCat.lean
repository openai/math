module

public import OAI.NumberTheory.HeckeWeil.AR.Area
public import OAI.NumberTheory.HeckeWeil.AR.Fold

/-!
# Area metric curvature

For bounded pairs the midpoint CN inequality follows by repeated
opposite shifting and sorting, halving the difference range.
The CN quadratic upper bound functional is invariant under the
shifts and decreases on sorting; follow down to a single point.
Then use completeness for the full CN condition.

Uses the `Fold.thin` algorithm. The other application in `Fold`
is for costs on an already-established complete BT geometry.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Filter OAI.NumberTheory.Transcendence.Schanuel.CAT
open scoped Topology unitInterval

namespace CN

variable {X : Type*} [MetricSpace X]

/-- Right side of the CN inequality for weight `t` (as a function of test point `z`). -/
def penalty (x y : X) (t : I) (z : X) :=
  (1 - (t : ℝ)) * dist z x ^ 2 + t * dist z y ^ 2 - (1 - (t : ℝ)) * t * dist x y ^ 2

/-- Solution of the CN inequality. -/
def Sol (x y : X) (t : I) (a : X) : Prop := ∀ z, dist z a ^ 2 ≤ penalty x y t z
def Has (x y : X) (t : I) : Prop := ∃ a, Sol x y t a

/-- Upper bound on squared distance between solutions of two CN problems. -/
def mixed (x y : X) (t : I) (u v : X) (s : I) :=
  (1 - (s : ℝ)) * penalty x y t u + s * penalty x y t v - (1 - (s : ℝ)) * s * dist u v ^ 2

lemma mixed_self (x y : X) (t : I) : mixed x y t x y t = 0 := by
  unfold mixed penalty
  rw [dist_self, dist_self, dist_comm y]; ring

lemma mixed_sym (x y : X) (t : I) (u v : X) (s : I) :
    mixed x y t u v s = mixed u v s x y t := by
  unfold mixed penalty
  rw [dist_comm u x, dist_comm u y, dist_comm v x, dist_comm v y]
  ring

lemma mixed_mono {x y x' y' : X} {t t' : I}
    (h : penalty x y t ≤ penalty x' y' t') (u v : X) (s : I) :
    mixed x y t u v s ≤ mixed x' y' t' u v s :=
  sub_le_sub (add_le_add
    (mul_le_mul_of_nonneg_left (h _) (sub_nonneg.mpr s.2.2))
    (mul_le_mul_of_nonneg_left (h _) s.2.1)) le_rfl

lemma mixed_half (x y u v : X) :
    dist x u ≤ √(4 * mixed x y halfTime u v halfTime + dist x y ^ 2 + dist u v ^ 2) := by
  apply Real.le_sqrt_of_sq_le
  simp only [mixed, penalty, coe_halfTime, dist_comm x u]
  linarith [sq_nonneg (dist u y), sq_nonneg (dist v x), sq_nonneg (dist v y)]

lemma _root_.Filter.Tendsto.cn_penalty {ι : Type*} {l : Filter ι} {x y z : ι → X}
    {t : ι → I} {u v w : X} {s : I}
    (hx : Tendsto x l (𝓝 u)) (hy : Tendsto y l (𝓝 v)) (ht : Tendsto t l (𝓝 s))
    (hz : Tendsto z l (𝓝 w)) :
    Tendsto (fun i => penalty (x i) (y i) (t i) (z i)) l (𝓝 (penalty u v s w)) := by
  have h := (continuous_subtype_val.tendsto _).comp ht
  exact (((h.const_sub 1).mul ((hz.dist hx).pow 2)).add
    (h.mul ((hz.dist hy).pow 2))).sub (((h.const_sub 1).mul h).mul ((hx.dist hy).pow 2))

lemma penalty_diag (x z : X) : penalty x x halfTime z = dist z x ^ 2 := by
  rw [penalty, dist_self]; ring

variable {x y : X} {t : I}

/-- Produce a solution in the limit from approximate solutions of approximating
problems. Indeed `mixed` on the approximate solutions (pairs with distance tending
to zero) has asymptotic upper bound zero by comparison with `mixed` for the
approximating problems. Thus Cauchy. -/
lemma approx [CompleteSpace X] {u v p q : ℕ → X} {s : ℕ → I}
    (hu : Tendsto u atTop (𝓝 x)) (hv : Tendsto v atTop (𝓝 y)) (hs : Tendsto s atTop (𝓝 t))
    (he : Tendsto (fun n => dist (p n) (q n)) atTop (𝓝 0))
    (h : ∀ n, penalty (p n) (q n) halfTime ≤ penalty (u n) (v n) (s n)) :
    Has x y t := by
  have hp : CauchySeq p := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0, ← prod_atTop_atTop_eq]
    let l := (atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ)
    have i : Tendsto Prod.fst l atTop := tendsto_fst
    have j : Tendsto Prod.snd l atTop := tendsto_snd
    have r := (continuous_subtype_val.tendsto _).comp (hs.comp j)
    have g : Tendsto (fun n : ℕ × ℕ => mixed (u n.1) (v n.1) (s n.1)
        (u n.2) (v n.2) (s n.2)) l (𝓝 (mixed x y t x y t)) :=
      (((r.const_sub 1).mul ((hu.comp i).cn_penalty (hv.comp i) (hs.comp i) (hu.comp j))).add
        (r.mul ((hu.comp i).cn_penalty (hv.comp i) (hs.comp i) (hv.comp j)))).sub
        (((r.const_sub 1).mul r).mul (((hu.dist hv).comp j).pow 2))
    have k := (((g.const_mul 4).add ((he.comp i).pow 2)).add ((he.comp j).pow 2)).sqrt
    rw [mixed_self, mul_zero, zero_pow (by decide), zero_add, zero_add, Real.sqrt_zero] at k
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) k
    apply (mixed_half _ (q n.1) _ (q n.2)).trans
    apply Real.sqrt_le_sqrt (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left _ (by norm_num)) le_rfl) le_rfl)
    apply (mixed_mono (h n.1) ..).trans
    rw [mixed_sym, mixed_sym (u _)]
    exact mixed_mono (h n.2) ..
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hp
  refine ⟨a, fun z => ?_⟩
  rw [← penalty_diag]
  exact le_of_tendsto_of_tendsto'
    (ha.cn_penalty (ha.congr_dist he) tendsto_const_nhds tendsto_const_nhds)
    (hu.cn_penalty hv hs tendsto_const_nhds) fun n => h n z

lemma stable [CompleteSpace X] {ι : Type*} [TopologicalSpace ι]
    [FirstCountableTopology ι] {u v : ι → X} {s : ι → I}
    (hu : Continuous u) (hv : Continuous v) (hs : Continuous s) :
    IsClosed {i | Has (u i) (v i) (s i)} := by
  rw [isClosed_iff_frequently]
  intro i hi
  obtain ⟨f, hf, h⟩ := exists_seq_forall_of_frequently hi
  choose p hp using (show ∀ n, Has (u (f n)) (v (f n)) (s (f n)) from h)
  exact approx (p := p) (q := p) ((hu.tendsto _).comp hf) ((hv.tendsto _).comp hf)
    ((hs.tendsto _).comp hf) (by simp) fun n z => (penalty_diag ..).le.trans (hp n z)

lemma Sol.left {a : X} (ha : Sol x y t a) :
    dist x a = t * dist x y := by
  have h : dist x a ≤ t * dist x y := le_of_sq_le_sq (by
    apply (ha x).trans_eq; rw [penalty, dist_self]; ring)
    (mul_nonneg t.2.1 dist_nonneg)
  have k : dist y a ≤ (1 - (t : ℝ)) * dist x y := le_of_sq_le_sq (by
    apply (ha y).trans_eq; rw [penalty, dist_self, dist_comm]; ring)
    (mul_nonneg (sub_nonneg.mpr t.2.2) dist_nonneg)
  linarith [dist_triangle_right x y a]

/-- Midpoint solutions suffice: use stability and midpoint induction. -/
lemma of_mid [CompleteSpace X] (m : ∀ x y : X, Has x y halfTime) : Space X := by
  refine ⟨fun x y t => show Has x y t from halfTime_induction _ (stable
    continuous_const continuous_const continuous_id) ⟨x, fun _ => by simp [penalty]⟩
    ⟨y, fun _ => by simp [penalty]⟩ ?_ t⟩
  rintro s u ⟨a, ha⟩ ⟨b, hb⟩
  obtain ⟨c, hc⟩ := m a b
  have h : (dist x a - dist x b) ^ 2 ≤ dist a b ^ 2 := by
    rw [← sq_abs]
    gcongr
    rw [dist_comm x a, dist_comm x b]
    exact abs_dist_sub_le ..
  rw [ha.left, hb.left] at h
  refine ⟨c, fun z => (hc z).trans ?_⟩
  have i := ha z
  have j := hb z
  simp only [penalty, Set.Icc.coe_convexComb, coe_halfTime, id_eq] at h i j ⊢
  linarith

end CN

namespace AreaMetric
open CN

variable {X : Type*} [ShiftLat X] [MetricSpace X]
    (H : AreaMetric X)

include H

lemma penalty_sort (x y : X) :
    penalty (x ⊓ y) (x ⊔ y) halfTime ≤ penalty x y halfTime := by
  intro z
  have h := H.sort z z x y
  rw [inf_idem, sup_idem] at h
  rw [penalty, penalty, coe_halfTime, H.diagonal]
  linarith

lemma penalty_shift (x y : X) (s : ℝ) :
    penalty (shift x s) (shift y (-s)) halfTime = penalty x y halfTime := by
  funext z
  rw [penalty, penalty, dist_comm z, dist_comm z (shift ..), dist_comm z x, dist_comm z y,
    H.axial, H.axial, H.axial, dist_comm x (shift ..), H.axial, len_shift, dist_comm y x,
    coe_halfTime]
  ring

lemma penalty_run (l) (p : X × X) :
    penalty (Fold.run l p).1 (Fold.run l p).2 halfTime ≤ penalty p.1 p.2 halfTime := by
  induction l with
  | nil => exact le_rfl
  | cons r _ ih => exact (H.penalty_sort _ _).trans ((H.penalty_shift _ _ r).trans_le ih)

lemma dist_chain_le {x y z : X} (h : x ≤ y) (g : y ≤ z) :
    dist x y ≤ dist x z := by
  have w := H.sort x y z y
  rw [inf_eq_left.mpr h, inf_eq_right.mpr g, dist_self] at w
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg]
  linarith [sq_nonneg (dist (x ⊔ y) (z ⊔ y))]

variable [CompleteSpace X]

private lemma bounded_mid {x y : X} (hx : Capped x) (hy : Capped y) :
    Has x y halfTime := by
  obtain ⟨l, e⟩ := Fold.thin hx hy (fun _ _ _ hr h k =>
    (H.dist_chain_le h k).trans_eq (by rw [dist_comm, H.dist_moved, abs_of_nonneg hr]))
  exact approx (p := fun n => (Fold.run (l n) (x, y)).1) (q := fun n => (Fold.run (l n) (x, y)).2)
    tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds e
    (fun n => H.penalty_run (l n) (x, y))

lemma comparison : Space X := by
  apply of_mid
  intro x y
  apply closure_minimal (t := {p : X × X | Has p.1 p.2 halfTime}) _
    (stable continuous_fst continuous_snd continuous_const) (H.dense.prod H.dense (x, y))
  exact fun _ h => H.bounded_mid h.1 h.2

/-- Complete area metric gives BT. -/
abbrev bt : BT X where
  toShiftLat := inferInstance
  comparison := H.comparison
  complete := inferInstance
  dist_sq_shift := H.axial
  dist_sq_sort := H.sort
  tight := H.dense

end AreaMetric

end OAI.NumberTheory.HeckeWeil.AR
