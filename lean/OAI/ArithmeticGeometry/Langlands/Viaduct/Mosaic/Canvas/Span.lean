module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Mosaic.Canvas.Fit
import OAI.ArithmeticGeometry.Langlands.Viaduct.Mosaic.Canvas.Density
import Mathlib.Analysis.InnerProductSpace.MeanErgodic

/-!
Why paths suffice for linear prediction.

The residual is orthogonal to all paths of length ≥ 3 between the two
endpoints, and itself is in the closed linear span of paths between those
endpoints (allowing also length 1). Together with equivariance this implies
orthogonality to all off-bit words.

Twice (columns then rows) we show orthogonality of masked residuals to one
another by expanding a residual. In the first step the masks append two edges
to a path. After each such calculation, replicate: if the masked residual is
orthogonal to all its future copies by a shift, it's orthogonal to anything
fixed by that shift.

MS comparison: `bridge:paths`.
-/

public section

set_option autoImplicit false
noncomputable section
open MeasureTheory OAI.NumberTheory.Langlands.Grid
open scoped RealInnerProductSpace

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Mosaic.Canvas

section Averaging

open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable (T : E →ₗᵢ[ℝ] E)

private abbrev invariants := T.toContinuousLinearMap.eqLocus (1 : E →L[ℝ] E)

/-- Limit of shift averages. -/
def average : E →L[ℝ] E := (invariants T).starProjection

theorem average_limit (x : E) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, T^[k] x) atTop (𝓝 (average T x)) :=
  T.toContinuousLinearMap.tendsto_birkhoffAverage_orthogonalProjection
    (T.toContinuousLinearMap.opNorm_le_bound zero_le_one fun y => by simp) x

theorem average_fixed {z : E} (hz : T z = z) : average T z = z :=
  Submodule.starProjection_eq_self_iff.mpr hz

private theorem average_image (x : E) : T (average T x) = average T x :=
  (invariants T).starProjection_apply_mem x

private theorem inner_average {z : E} (hz : T z = z) (x : E) :
    ⟪average T x, z⟫ = ⟪x, z⟫ :=
  ((invariants T).inner_starProjection_left_eq_right x z).trans
    (congrArg _ (average_fixed T hz))

/-- If `x` is orthogonal to its future copies then its projection vanishes.
`P` witnesses orthogonality by induction. -/
theorem average_zero (P : E → Prop) {x : E} (hx : P x)
    (step : ∀ y, P y → P (T y) ∧ ⟪x, T y⟫ = 0) :
    average T x = 0 := by
  have iter (n : ℕ) : P (T^[n] x) := by
    induction n with
    | zero => exact hx
    | succ n ih => rw [Function.iterate_succ_apply']; exact (step _ ih).1
  rw [← inner_self_eq_zero (𝕜 := ℝ), inner_average T (average_image T x),
    ← average_image T x]
  have closed : IsClosed {y | ⟪x, T y⟫ = 0} :=
    isClosed_eq (by fun_prop) continuous_const
  apply closed.mem_of_tendsto (average_limit T x)
  exact Eventually.of_forall fun n => by
    simp only [Set.mem_ofPred_eq, map_smul, real_inner_smul_right, map_sum, inner_sum,
      Finset.sum_eq_zero fun k _ => (step _ (iter k)).2, mul_zero]

/-- The same hypothesis gives orthogonality to fixed vectors. -/
private theorem inner_fixed_zero (P : E → Prop) {x z : E} (hz : T z = z)
    (hx : P x) (step : ∀ y, P y → P (T y) ∧ ⟪x, T y⟫ = 0) :
    ⟪x, z⟫ = 0 := by
  rw [← inner_average T hz, average_zero T P hx step, inner_zero_left]

end Averaging

variable (c : Canvas) {i j k l : ℕ} {u v w : Word}

private lemma residual_fresh (h : i ≠ k) (h' : j ≠ l) :
    c.residual (i, j) ∈ c.plane {w | Walk i j w ∧ noRow k w ∧ noCol l w} := by
  unfold residual
  apply Submodule.sub_mem
  · exact c.vec_mem ⟨.one, by simpa [noRow], by simpa [noCol]⟩
  refine c.plane_map 1 ?_ (c.fit_fresh h h')
  exact fun _ hw => c.vec_mem ⟨hw.1.1, hw.2⟩

private lemma shift_mask (σ τ : ℕ ↪ ℕ) (v : Word) (i j : ℕ) :
    c.shift σ τ (c.mask v (c.residual (i, j))) =
      c.mask (v.paint (Prod.map σ τ)) (c.residual (σ i, τ j)) := by
  change _ = c.mask _ (c.residual (Prod.map σ τ (i, j)))
  rw [← c.shift_residual]
  refine c.plane_ind (c.residual_fresh i.lt_succ_self.ne j.lt_succ_self.ne)
    (fun x => c.shift σ τ (c.mask v x) = c.mask _ (c.shift σ τ x))
    ?_ (by simp) ?_ ?_ (isClosed_eq (by fun_prop) (by fun_prop))
  · intro w _
    simp only [mask_vec, shift_vec, Expr.paint_inf]
  · intro x y hx hy; simp only [map_add, hx, hy]
  · intro a x hx; simp only [map_smul, hx]

/-! ### Two replication steps -/

/-- Different columns: after expanding the second residual, the two
masks extend each path by two steps. -/
private lemma col_pair (h : i ≠ k) (h' : j ≠ l) :
    ⟪c.mask (.var (k, j)) (c.residual (i, j)),
      c.mask (.var (k, l)) (c.residual (i, l))⟫ = 0 := by
  rw [← inner_mask]
  apply c.orth_plane (c.residual_fresh h h'.symm)
  rintro w ⟨path, row, col⟩
  rw [inner_mask, mask_vec, inner_mask, mask_vec]
  exact c.residual_orth _ (c.vec_mem (path.extend row col))

private lemma col_word (h : i ≠ k) (col : noCol j v) :
    ⟪c.residual (i, j), c.vec (.inf v (.var (k, j)))⟫ = 0 := by
  obtain ⟨τ, fix, fresh⟩ := fix_away_col col
  let σ := Function.Embedding.refl ℕ
  rw [← mask_vec, ← inner_mask]
  refine inner_fixed_zero (c.shift σ τ)
    (fun x => ∃ l, x = c.mask (.var (k, l)) (c.residual (i, l)))
    ((c.shift_vec _ _ v).trans (congrArg c.vec fix)) ⟨j, rfl⟩ ?_
  rintro _ ⟨l, rfl⟩
  rw [shift_mask]
  exact ⟨⟨τ l, rfl⟩, c.col_pair h (fresh l).symm⟩

private lemma assoc (u v w : Word) :
    c.vec (.inf (.inf u v) w) = c.vec (.inf u (.inf v w)) :=
  congrArg c.atom (Set.inter_assoc _ _ _)

private lemma comm (u v : Word) :
    c.vec (.inf u v) = c.vec (.inf v u) :=
  congrArg c.atom (Set.inter_comm _ _)

/-- Absorb all but the last edge of a path into the test word. -/
private lemma col_walk (path : Walk k j w) (row : noRow i w) (col : noCol j v) :
    ⟪c.residual (i, j), c.vec (.inf v w)⟫ = 0 := by
  cases path with
  | one => exact c.col_word (Walk.one.row_ne row).symm col
  | @step l k' _ w' path _ endCol =>
    rw [noRow_inf] at row
    have ne : k' ≠ i := by simpa [noRow] using row.2
    rw [← assoc]
    refine c.col_word ne.symm ?_
    rw [noCol_inf, noCol_inf]
    exact ⟨col, endCol, by simpa [noCol] using path.col_ne endCol⟩

/-- Different rows. -/
private lemma row_pair (h : i ≠ k) (hu : noCol j u) (hv : noCol j v) :
    ⟪c.mask u (c.residual (i, j)), c.mask v (c.residual (k, j))⟫ = 0 := by
  rw [← inner_mask]
  apply c.orth_plane (c.residual_fresh h.symm j.lt_succ_self.ne)
  rintro w ⟨path, row, _⟩
  rw [inner_mask, mask_vec, inner_mask, mask_vec, assoc, comm]
  exact c.col_walk path row ((noCol_inf ..).mpr ⟨hv, hu⟩)

private lemma row_word (row : noRow i u) (col : noCol j v) :
    ⟪c.residual (i, j), c.vec (.inf u v)⟫ = 0 := by
  obtain ⟨σ, fix, fresh⟩ := fix_away_row row
  let τ := Function.Embedding.refl ℕ
  rw [← mask_vec, ← inner_mask]
  refine inner_fixed_zero (c.shift σ τ)
    (fun x => ∃ k w, noCol j w ∧ x = c.mask w (c.residual (k, j)))
    ((c.shift_vec _ _ u).trans (congrArg c.vec fix)) ⟨i, v, col, rfl⟩ ?_
  rintro _ ⟨k, w, hw, rfl⟩
  rw [shift_mask]
  have newCol := paint_noCol σ τ hw
  exact ⟨⟨σ k, _, newCol, rfl⟩, c.row_pair (fresh k).symm col newCol⟩

/-! ### Generating all off-bit words -/

/-- Products as in `row_word`. -/
private def tests (i j : ℕ) : Set Word :=
  {w | ∃ u v, noRow i u ∧ noCol j v ∧ w = .inf u v}

private lemma tests_mul (hu : c.vec u ∈ c.plane (tests i j))
    (hv : c.vec v ∈ c.plane (tests i j)) :
    c.vec (.inf u v) ∈ c.plane (tests i j) := by
  rw [← mask_vec]
  refine c.plane_map _ ?_ hu
  intro w hw
  rw [mask_vec, comm, ← mask_vec]
  refine c.plane_map _ ?_ hv
  intro t ht
  rw [mask_vec]
  obtain ⟨a, b, ra, cb, rfl⟩ := ht
  obtain ⟨a', b', ra', cb', rfl⟩ := hw
  rw [show c.vec (.inf (.inf a b) (.inf a' b')) =
      c.vec (.inf (.inf a a') (.inf b b')) from congrArg c.atom (inf_inf_inf_comm ..)]
  exact c.vec_mem ⟨_, _, (noRow_inf ..).mpr ⟨ra, ra'⟩, (noCol_inf ..).mpr ⟨cb, cb'⟩, rfl⟩

private lemma tests_span (off : w ∈ free (i, j)) :
    c.vec w ∈ c.plane (tests i j) := by
  have row {u} (r : noRow i u) : c.vec u ∈ c.plane (tests i j) := by
    rw [show c.vec u = c.vec (.inf u .top) by simp [vec]]
    exact c.vec_mem ⟨_, _, r, by simp [noCol], rfl⟩
  have col {u} (s : noCol j u) : c.vec u ∈ c.plane (tests i j) := by
    rw [show c.vec u = c.vec (.inf .top u) by simp [vec]]
    exact c.vec_mem ⟨_, _, by simp [noRow], s, rfl⟩
  induction w with
  | top | bot => exact row (by simp [noRow])
  | var e =>
    obtain ⟨k, l⟩ := e
    by_cases h : k = i
    · subst k
      have ne : j ≠ l := by simpa [free] using off
      exact col (by simpa [noCol] using ne.symm)
    · exact row (by simpa [noRow])
  | inf u v hu hv =>
    simp [free] at off
    exact c.tests_mul (hu off.1) (hv off.2)
  | sup u v hu hv =>
    simp [free] at off
    rw [eq_sub_of_add_eq (c.vec_modular u v)]
    exact Submodule.sub_mem _ (Submodule.add_mem _ (hu off.1) (hv off.2))
      (c.tests_mul (hu off.1) (hv off.2))

/-- Thus the path predictor is already the orthogonal predictor from all
other bits (in the sense of the closed linear span of off-bit words). -/
theorem residual_orth_avoid {e : Edge} {x} (hx : x ∈ c.avoid e) :
    ⟪c.residual e, x⟫ = 0 := by
  obtain ⟨i, j⟩ := e
  apply c.orth_plane hx
  intro w off
  apply c.orth_plane (c.tests_span off)
  rintro _ ⟨u, v, row, col, rfl⟩
  exact c.row_word row col

/-! ### If recovery holds -/

private lemma vec_dist (u v : Word) :
    dist (c.vec v) (c.vec u) ^ 2 = c.μ.real (symmDiff (u.eval light) (v.eval light)) := by
  rw [c.atom_disagreement (word_meas u) (word_meas v)]
  change _ = ⟪c.vec u, c.vec .top - c.vec v⟫ + ⟪c.vec v, c.vec .top - c.vec u⟫
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq]
  simp only [inner_sub_right, inner_sub_left,
    real_inner_comm (c.vec .top), inner_top, inner_self]
  ring

/-- In a recoverable array the fit is the bit. -/
lemma recovered (law : ArrayLaw c.r c.μ) (e : Edge) :
    c.vec (.var e) = c.fit e := by
  have hz : c.vec (.var e) ∈ c.avoid e := by
    apply (c.plane_closed _).closure_subset
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨u, off, small⟩ := law.recover e true (ε ^ 2) (by positivity)
    refine ⟨c.vec u, c.vec_mem off, lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
    rw [vec_dist]
    exact small
  have hr : c.residual e ∈ c.avoid e := (c.avoid e).sub_mem hz (c.fit_avoid e)
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (c.residual_orth_avoid hr))

end OAI.ArithmeticGeometry.Langlands.Viaduct.Mosaic.Canvas
