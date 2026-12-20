module
public import OAI.NumberTheory.HeckeWeil.Flats.Euc.Tools

/-! Fill an isometry from distant anchors.

For wire distances on Euclidean sites bounded by the Euclidean distances (`Contract`),
vectors spanning exact directions form a subspace. One way to force exact directions is via
increasingly distant anchors in a limit.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Euc

open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

open OAI.NumberTheory.Transcendence.Tensor.WireGeometry
open Filter Topology

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Wire distances dominated by ambient distances. -/
def Contract (p : Price ℚ E) : Prop := ∀ x y, p.d x y ≤ dist x y

/-- Displacements parallel to `v` (anywhere) give exact distances. -/
def Exact (p : Price ℚ E) (v : E) : Prop :=
  ∀ t : ℝ, ∀ x, p.d x (x + t • v) = ‖t • v‖

/-- Lower bound for distances between antipodes along `v`. -/
def AxisHit (p : Price ℚ E) (v : E) : Prop :=
  ∀ t : ℝ, 0 ≤ t → 2 * t * ‖v‖ ≤ p.d ((-t) • v) (t • v)

variable {p : Price ℚ E} {u v : E}
variable [Laws]

lemma exact_zero : Exact p 0 := by intro t x; simp [d_self]

omit [Laws] in
lemma Exact.smul (h : Exact p v) (a : ℝ) : Exact p (a • v) :=
  fun _ x => by rw [smul_smul]; exact h _ _

omit [Laws] [InnerProductSpace ℝ E] in
lemma Contract.step (c : Contract p) (x y : E) : p.d x (x + y) ≤ ‖y‖ := by
  simpa using c x (x + y)

omit [Laws] in
lemma Exact.long (h : Exact p v) (x : E) (t : ℝ) :
    p.d (x - t • v) (x + t • v) = 2 * ‖t • v‖ := by
  rw [show x + t • v = x - t • v + (2 * t) • v by module, h,
    mul_smul, norm_smul]
  norm_num

lemma Exact.mid (h : Exact p v) (x : E) (t : ℝ) :
    Between p.d (x - t • v) (x + t • v) x (1 / 2) := by
  have a := h.long x t
  constructor
  · rw [a, d_comm, sub_eq_add_neg, ← neg_smul, h, neg_smul, norm_neg]
    ring
  · rw [a, h]; ring

/-- Exact vectors are closed under addition: see `x+t•u` as midpoint between `x+t•u±t•v`; CAT
from `x` forces the two diagonal lengths exact as well. -/
lemma Contract.add (c : Contract p) (a : Exact p u) (b : Exact p v) :
    Exact p (u + v) := by
  intro t x
  have h := d_mid p (b.mid (x + t • u) t) x
  rw [d_comm _ _ x, a, d_comm _ _ x, d_comm _ (x + _ + _) x,
    b.long, add_sub_assoc, add_assoc] at h
  rw [smul_add]
  apply le_antisymm (c.step ..)
  apply le_of_sq_le_sq _ (d_nn ..)
  have l := pow_le_pow_left₀ (d_nn ..) (c.step x (t • u - t • v)) 2
  linarith [parallelogram_law_with_norm ℝ (t • u) (t • v)]

/-- Antipodal exactness implies exactness on parallel lines, since a broken path between distant
antipodes can capture such a displacement with arbitrarily little excess. -/
lemma Contract.diag (c : Contract p) (hit : AxisHit p v) (x : E) {t : ℝ} (ht : 0 ≤ t) :
    t * ‖v‖ ≤ p.d x (x + t • v) := by
  by_cases hv : v = 0
  · simp [hv, d_self]
  have vn := norm_pos_iff.mpr hv
  let e := t * ‖v‖ - p.d x (x + t • v)
  by_contra! bad
  have ep : 0 < e := sub_pos.mpr bad
  obtain ⟨M, hm, large⟩ : ∃ M : ℝ, 0 ≤ M ∧ ‖x‖ ^ 2 < M * ‖v‖ * e := by
    use (‖x‖ ^ 2 + 1) / (‖v‖ * e), by positivity
    rw [mul_assoc, div_mul_cancel₀ _ (by positivity)]
    linarith
  have h := ((hit (M + t) (by positivity)).trans
    (d_rect p _ x (x + t • v) _)).trans
    (add_le_add (add_le_add ((c _ _).trans (dist_triangle _ (-(M • v)) _)) le_rfl) (c _ _))
  rw [dist_eq_norm, show (-(M + t)) • v - -(M • v) = -(t • v) by module,
    norm_neg, norm_smul_of_nonneg ht, dist_comm _ x, dist_eq_norm, sub_neg_eq_add,
    dist_eq_norm, add_smul, add_sub_add_right_eq_sub] at h
  have h' : 2 * (M * ‖v‖) + e ≤ ‖x + M • v‖ + ‖x - M • v‖ := by unfold e; linarith
  have l := parallelogram_law_with_norm ℝ x (M • v)
  rw [norm_smul_of_nonneg hm] at l
  linarith only [large, l, pow_le_pow_left₀ (by positivity) h' 2,
    sq_nonneg (‖x + M • v‖ - ‖x - M • v‖), sq_nonneg e]

lemma Contract.exact (c : Contract p) (hit : AxisHit p v) :
    Exact p v := by
  intro t x
  apply le_antisymm (c.step ..)
  rw [norm_smul, Real.norm_eq_abs]
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]; exact c.diag hit x ht
  · rw [abs_of_nonpos ht, d_comm]
    simpa using c.diag hit (x + t • v) (neg_nonneg.mpr ht)

variable {ι : Type} {l : Filter ι} [l.NeBot]
variable {P : ι → Price ℚ E} {ε M : ι → ℝ}

/-- In the limit, force lower bounds for any fixed pair of antipodes on the axis of `v` via
controlling distances to receding anchor antipodes. -/
lemma axis_limit
    (lim : ∀ x y, Tendsto (fun i => (P i).d x y) l (𝓝 (p.d x y)))
    (me : Tendsto M l atTop) (zero : Tendsto ε l (𝓝 0))
    (hit : ∀ᶠ i in l, 2 * M i * ‖v‖ ≤ (P i).d ((-M i) • v) (M i • v) + ε i)
    (minus : ∀ x, ∀ᶠ i in l, (P i).d ((-M i) • v) x ≤ dist ((-M i) • v) x + ε i)
    (plus : ∀ x, ∀ᶠ i in l, (P i).d (M i • v) x ≤ dist (M i • v) x + ε i) :
    AxisHit p v := by
  intro t _
  rw [← add_zero (p.d ..), ← mul_zero (3 : ℝ)]
  apply ge_of_tendsto ((lim _ _).add (tendsto_const_nhds.mul zero))
  filter_upwards [me.eventually_ge_atTop t, hit, minus ((-t) • v), plus (t • v)]
    with i ht lo a b
  rw [neg_smul, neg_smul, dist_neg_neg] at a
  rw [← neg_smul, ← neg_smul] at a
  rw [d_comm] at b
  rw [dist_eq_norm, ← sub_smul, norm_smul_of_nonneg (sub_nonneg.mpr ht)] at a b
  linarith [d_rect (P i) ((- M i) • v) ((-t) • v) (t • v) (M i • v)]

variable {k : ℕ}

/-- Coordinate unit vector. -/
def unit (i : Fin k) : Space k := EuclideanSpace.single i 1

omit [Laws] in
@[simp] lemma norm_unit (i : Fin k) : ‖unit i‖ = 1 := by simp [unit]

omit [Laws] in
lemma smul_unit (i : Fin k) (a : ℝ) :
    a • unit i = EuclideanSpace.single i a := by
  ext j
  simp [unit]

lemma Contract.fill {q : Price ℚ (Space k)} (c : Contract q)
    (h : ∀ i, Exact q (unit i)) :
    q.d = dist := by
  funext x y
  have e (v : Space k) : Exact q v := by
    rw [← (EuclideanSpace.basisFun _ ℝ).sum_repr v]
    exact Finset.sum_induction _ (Exact q) (fun _ _ => c.add) exact_zero
      (fun i _ => Exact.smul (by simpa [unit] using h i) _)
  simpa [dist_comm x y, dist_eq_norm] using e (y - x) 1 x

end OAI.NumberTheory.HeckeWeil.Flats.Euc
