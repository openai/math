module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Mosaic.Canvas.Glyph
import OAI.ArithmeticGeometry.Langlands.Viaduct.Mosaic.Canvas.Density
import OAI.ArithmeticGeometry.Langlands.Viaduct.Mosaic.Canvas.Span
import OAI.ArithmeticGeometry.Langlands.Viaduct.Mosaic.Canvas.Stair

/-!
Predicting a bit by positive words avoiding that bit.

Use path prediction and compensation for negative path coefficients:
add up the bits along the path and subtract their means.
In the limit of averages along suitable copies this compensation disappears.
This produces approximants increasing in the bits; clip and threshold as in
`Stair` to obtain the barycentric inequality.

MS comparison: `bridge:paths`.
-/

public section

set_option autoImplicit false
noncomputable section
open MeasureTheory OAI.NumberTheory.Langlands.Grid
open scoped RealInnerProductSpace

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Mosaic.Canvas

section Prediction

variable (c : Canvas) (e : Edge) (b : Bool)

/-- Path fit (for predicting false, its complement). -/
def prediction : c.H := if b then c.fit e else c.vec .top - c.fit e

@[expose] def noise : c.H := c.target e b - c.prediction e b

@[expose] def variance : ℝ := ⟪c.noise e b, c.noise e b⟫

lemma prediction_mem : c.prediction e b ∈ c.avoid e := by
  unfold prediction
  split
  · exact c.fit_avoid e
  · exact (c.avoid _).sub_mem (c.vec_mem (by simp [free])) (c.fit_avoid e)

private lemma noise_true : c.noise e true = c.residual e := rfl

private lemma noise_false : c.noise e false = -c.residual e := by
  simp [noise, false_eq, prediction, residual]

lemma variance_symm (f : Edge) : c.variance e b = c.variance f b := by
  cases b <;> simpa only [variance, noise_true, noise_false, inner_neg_neg]
    using c.residual_square e f

lemma noise_orth {x} (hx : x ∈ c.avoid e) : ⟪c.noise e b, x⟫ = 0 := by
  cases b <;> simp [noise_true, noise_false, inner_neg_left, c.residual_orth_avoid hx]

lemma noise_word (u : Word) (hu : u ∈ free e) :
    ⟪c.noise e b, c.vec u⟫ = 0 :=
  c.noise_orth _ _ (c.vec_mem hu)

private lemma prediction_span :
    c.prediction e b ∈ c.plane (insert .top (paths e)) := by
  have hf : c.fit e ∈ c.plane (insert .top (paths e)) :=
    c.plane_map 1 (fun _ hw => c.vec_mem (Set.mem_insert_of_mem _ hw)) (c.fit_mem e)
  unfold prediction
  split
  · exact hf
  · exact (c.plane _).sub_mem (c.vec_mem (Set.mem_insert _ _)) hf

end Prediction

section Compensation

variable {c : Canvas}

/-- Can replace by an increasing stair function under shift averaging. -/
private def Reroute (e : Edge) (T : c.H →ₗᵢ[ℝ] c.H) (x : c.H) :=
  ∃ y, c.Stair e y ∧ average T x = average T y

variable {e : Edge} {T : c.H →ₗᵢ[ℝ] c.H} {x y : c.H}

private lemma reroute (hx : c.Stair e x) : Reroute e T x :=
  ⟨_, hx, rfl⟩

private lemma Reroute.add (hx : Reroute e T x) (hy : Reroute e T y) : Reroute e T (x + y) := by
  obtain ⟨_, hx, ex⟩ := hx
  obtain ⟨_, hy, ey⟩ := hy
  exact ⟨_, hx.add hy, by rw [map_add, ex, ey, map_add]⟩

private lemma Reroute.smul {a : ℝ} (hx : Reroute e T x) (nn : 0 ≤ a) :
    Reroute e T (a • x) := by
  obtain ⟨_, hx, ex⟩ := hx
  exact ⟨_, hx.smul nn, by rw [map_smul, ex, map_smul]⟩

private def Flat (e : Edge) (T : c.H →ₗᵢ[ℝ] c.H) :=
  ∀ t, Expr.var t ∈ free e →
    average T (c.vec (.var t)) = average T (c.density • c.vec .top)

/-- Starting with minus the density per edge and adding joins gives:
negative path plus sum of bits minus length times density. -/
private lemma reroute_path (f : Flat e T) {i j : ℕ} {w : Word}
    (path : Walk i j w) :
    w ∈ free e → Reroute e T (-c.vec w) := by
  let P u := u ∈ free e → Reroute e T (-c.vec u)
  have bit (t) : P (.var t) :=
    fun off => ⟨_, .const (-c.density), by rw [neg_smul, map_neg, map_neg, f _ off]⟩
  have step {u v} (hu : P u) (hv : P v) : P (.inf u v) := by
    intro off
    rw [show -c.vec (.inf u v) = -c.vec u + -c.vec v + c.vec (.sup u v) by
      rw [eq_sub_of_add_eq (c.vec_modular u v)]
      abel]
    have off' : Expr.sup u v ∈ free e := by simpa [free] using off
    simp [free] at off
    exact ((hu off.1).add (hv off.2)).add (reroute (.word off'))
  induction path with
  | one => exact bit _
  | step _ _ _ ih => exact step (step ih (bit _)) (bit _)

private lemma reroute_span (f : Flat e T)
    (hx : x ∈ Submodule.span ℝ (c.vec '' insert .top (paths e))) (a : ℝ) :
    Reroute e T (a • x) := by
  induction hx using Submodule.span_induction generalizing a with
  | mem _ h =>
    obtain ⟨w, hw, rfl⟩ := h
    rcases hw with rfl | ⟨path, off⟩
    · exact reroute (.const a)
    rcases le_total 0 a with nn | np
    · exact reroute ((Stair.word off).smul nn)
    · rw [← neg_smul_neg a]
      exact (reroute_path f path off).smul (neg_nonneg.mpr np)
  | zero => rw [smul_zero]; exact reroute .zero
  | add x y _ _ hx hy => rw [smul_add]; exact (hx a).add (hy a)
  | smul b x _ hx => rw [smul_smul]; exact hx _

/-- Average the compensated expression; then extend by continuity. -/
private lemma stair_average (f : Flat e T) (step : ∀ v, c.Stair e v → c.Stair e (T v))
    (hx : x ∈ c.plane (insert .top (paths e))) :
    average T x ∈ closure {v | c.Stair e v} := by
  have closed : IsClosed {z | average T z ∈ closure {v | c.Stair e v}} :=
    isClosed_closure.preimage (average T).continuous
  change x ∈ ((c.plane _) : Set c.H) at hx
  rw [plane, Submodule.topologicalClosure_coe] at hx
  refine closed.closure_subset_iff.mpr ?_ hx
  intro z hz
  have pay : Reroute e T z := by simpa using reroute_span f hz 1
  obtain ⟨y, hy, eq⟩ := pay
  rw [Set.mem_ofPred_eq, eq]
  apply isClosed_closure.mem_of_tendsto (average_limit T y)
  have iter (k : ℕ) : c.Stair e (T^[k] y) := by
    induction k with
    | zero => exact hy
    | succ k ih => rw [Function.iterate_succ_apply']; exact step _ ih
  have sum (n : ℕ) : c.Stair e (∑ k ∈ Finset.range n, T^[k] y) := by
    induction n with
    | zero => simpa using (Stair.zero (c := c) (e := e))
    | succ n ih => rw [Finset.sum_range_succ]; exact ih.add (iter n)
  exact Filter.Eventually.of_forall fun n => subset_closure ((sum n).smul (by positivity))

end Compensation

section Shift

private def height (t : Edge) := t.1 + t.2

private lemma upward (e : Edge) :
    ∃ σ τ : ℕ ↪ ℕ, Prod.map σ τ e = e ∧
      ∀ t ≠ e, height t < height (Prod.map σ τ t) := by
  obtain ⟨σ, hs, up⟩ := push_others {e.1} 0
  obtain ⟨τ, ht, up'⟩ := push_others {e.2} 0
  simp at hs up ht up'
  refine ⟨σ, τ, Prod.ext hs ht, ?_⟩
  intro t ne
  change t.1 + t.2 < σ t.1 + τ t.2
  by_cases h : t.1 = e.1
  · rw [h, hs]
    have := up' t.2 (fun h' => ne (Prod.ext h h'))
    omega
  have := up t.1 h
  by_cases h' : t.2 = e.2
  · rw [h', ht]; omega
  have := up' t.2 h'
  omega

variable (c : Canvas) (e : Edge)

private def center (t : Edge) := c.vec (.var t) - c.density • c.vec .top

private lemma center_pair {t s : Edge} (ne : t ≠ s) :
    ⟪c.center t, c.center s⟫ = 0 := by
  rw [center, center, inner_sub_left, real_inner_smul_left, inner_sub_right, inner_sub_right,
    real_inner_smul_right, real_inner_smul_right,
    real_inner_comm (c.vec .top) (c.vec (.var t)),
    inner_top, inner_top, inner_top, inner_vec, c.fabric.single, c.fabric.single,
    c.top, c.fabric.pair ne]
  ring

private lemma shift_flat (σ τ : ℕ ↪ ℕ) (fix : Prod.map σ τ e = e)
    (up : ∀ t ≠ e, height t < height (Prod.map σ τ t)) : Flat e (c.shift σ τ) := by
  intro t off
  have ne : t ≠ e := Ne.symm (by simpa [free] using off)
  rw [← sub_eq_zero, ← map_sub]
  change average _ (c.center t) = _
  refine average_zero _ (fun x => ∃ s ≠ e, height t ≤ height s ∧ x = c.center s)
    ⟨t, ne, le_rfl, rfl⟩ ?_
  rintro _ ⟨s, ne, le, rfl⟩
  have eq : c.shift σ τ (c.center s) = c.center (Prod.map σ τ s) := by
    simp [center, shift_vec]
  rw [eq]
  have taller := le.trans_lt (up s ne)
  exact ⟨⟨_, ((σ.prodMap τ).injective.ne ne).trans_eq fix, taller.le, rfl⟩,
    c.center_pair (ne_of_apply_ne height taller.ne)⟩

private lemma shift_stair (σ τ : ℕ ↪ ℕ) (fix : Prod.map σ τ e = e)
    (x : c.H) (hx : c.Stair e x) : c.Stair e (c.shift σ τ x) := by
  induction hx with
  | const => rw [map_smul, shift_vec]; exact .const _
  | step _ off nn ih =>
    rw [map_add, map_smul, shift_vec]
    have off' := paint_free σ τ off
    rw [fix] at off'
    exact ih.step off' nn

private lemma prediction_stair (b : Bool) :
    c.prediction e b ∈ closure {v | c.Stair e v} := by
  obtain ⟨σ, τ, fix, up⟩ := upward e
  have hp : c.shift σ τ (c.prediction e b) = c.prediction e b := by
    unfold prediction
    split <;> simp [shift_fit, shift_vec, fix]
  rw [← average_fixed _ hp]
  exact stair_average (c.shift_flat e σ τ fix up) (c.shift_stair e σ τ fix)
    (c.prediction_span e b)

end Shift

/-- Payment bounds for off-bit words apply also to the prediction. -/
lemma bary (c : Canvas) (e : Edge) (b : Bool) (x : c.H) (t : ℝ)
    (h : ∀ u ∈ free e, ⟪x, c.vec u⟫ ≤ t) :
    ⟪x, c.prediction e b⟫ ≤ t :=
  stair_bary (c.prediction_stair e b) (c.prediction_mem e b)
    (fun _ => c.noise_orth e b) x t h

end OAI.ArithmeticGeometry.Langlands.Viaduct.Mosaic.Canvas
