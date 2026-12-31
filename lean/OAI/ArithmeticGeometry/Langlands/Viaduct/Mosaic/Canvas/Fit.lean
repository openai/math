module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Mosaic.Canvas.Glyph
import OAI.ArithmeticGeometry.Langlands.Viaduct.Mosaic.Canvas.Density
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
Simple paths in the bipartite array. Utilities for moving vertices.
Project the bit onto the span of long paths; equivariance.

MS comparison: `bridge:paths`.
-/

public section

set_option autoImplicit false
noncomputable section
open MeasureTheory OAI.NumberTheory.Langlands.Grid
open scoped RealInnerProductSpace

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Mosaic.Canvas

section Paths

@[expose] def noRow (i : ℕ) (u : Word) := ∀ t ∈ u.inks, t.1 ≠ i
@[expose] def noCol (j : ℕ) (u : Word) := ∀ t ∈ u.inks, t.2 ≠ j

/-- Simple path from row `i` to column `j`, encoded as a word
(the intersection of its edges, associated to the left). -/
inductive Walk (i : ℕ) : ℕ → Word → Prop
  | one {j} : Walk i j (.var (i, j))
  | step {l k j w} (path : Walk i l w) (row : noRow k w) (col : noCol j w) :
    Walk i j (.inf (.inf w (.var (k, l))) (.var (k, j)))

/-- Paths between endpoints of `e`, with the length-one path excluded. -/
@[expose] def paths (e : Edge) : Set Word :=
  {w | Walk e.1 e.2 w} ∩ free e

variable {i j k l : ℕ} {w : Word}

lemma noRow_inf (i : ℕ) (v w : Word) : noRow i (.inf v w) ↔ noRow i v ∧ noRow i w := by
  simp only [noRow, Expr.inks_inf, Finset.mem_union, or_imp, forall_and]

lemma noCol_inf (j : ℕ) (v w : Word) : noCol j (.inf v w) ↔ noCol j v ∧ noCol j w := by
  simp only [noCol, Expr.inks_inf, Finset.mem_union, or_imp, forall_and]

lemma Walk.row_ne (path : Walk i j w) (row : noRow k w) : i ≠ k := by
  induction path with
  | one => simpa [noRow] using row
  | step _ _ _ ih =>
    rw [noRow_inf, noRow_inf] at row
    exact ih row.1.1

lemma Walk.col_ne (path : Walk i j w) (col : noCol l w) : j ≠ l := by
  cases path with
  | one => simpa [noCol] using col
  | step =>
    rw [noCol_inf] at col
    simpa [noCol] using col.2

lemma Walk.extend (path : Walk i l w) (row : noRow k w) (col : noCol j w) :
    .inf (.inf w (.var (k, l))) (.var (k, j)) ∈ paths (i, j) := by
  have avoids : (i, j) ∉ w.inks := fun e => col _ e rfl
  exact ⟨path.step row col, by simp [free, avoids, path.row_ne row]⟩

variable (σ τ : ℕ ↪ ℕ)

lemma paint_free {e : Edge} (hw : w ∈ free e) :
    w.paint (Prod.map σ τ) ∈ free (Prod.map σ τ e) := by
  intro mem
  rw [Expr.inks_paint] at mem
  obtain ⟨t, ht, eq⟩ := Finset.mem_image.mp mem
  exact hw ((σ.prodMap τ).injective eq ▸ ht)

lemma paint_noRow (hw : noRow i w) :
    noRow (σ i) (w.paint (Prod.map σ τ)) := by
  rw [noRow, Expr.inks_paint, Finset.forall_mem_image]
  exact fun _ ht => σ.injective.ne (hw _ ht)

lemma paint_noCol (hw : noCol j w) :
    noCol (τ j) (w.paint (Prod.map σ τ)) := by
  rw [noCol, Expr.inks_paint, Finset.forall_mem_image]
  exact fun _ ht => τ.injective.ne (hw _ ht)

lemma Walk.paint (hw : Walk i j w) :
    Walk (σ i) (τ j) (w.paint (Prod.map σ τ)) := by
  induction hw with
  | one => exact .one
  | step _ row col ih => exact ih.step (paint_noRow σ τ row) (paint_noCol σ τ col)

lemma paint_path {e : Edge} (hw : w ∈ paths e) :
    w.paint (Prod.map σ τ) ∈ paths (Prod.map σ τ e) :=
  ⟨hw.1.paint σ τ, paint_free σ τ hw.2⟩

end Paths

section Moving

/-- Fix a finite set; shift all other indices upward and beyond a bound. -/
lemma push_others (s : Finset ℕ) (b : ℕ) :
    ∃ σ : ℕ ↪ ℕ, (∀ i ∈ s, σ i = i) ∧
      ∀ i ∉ s, i < σ i ∧ b < σ i := by
  let n := s.sup id
  have bound (i) (h : i ∈ s) : i ≤ n := Finset.le_sup (f := id) h
  let f i := if i ∈ s then i else i + (n + b + 1)
  have inj : Function.Injective f := by
    intro x y h
    unfold f at h
    split_ifs at h with hx hy hy
    · exact h
    · have := bound x hx; omega
    · have := bound y hy; omega
    · omega
  exact ⟨⟨f, inj⟩, fun i h => by simp [f, h], fun i h => by simp [f, h]; omega⟩

private lemma push_away (s : Finset ℕ) {b : ℕ} (h : b ∉ s) :
    ∃ σ : ℕ ↪ ℕ, (∀ i ∈ s, σ i = i) ∧ ∀ i, σ i ≠ b := by
  obtain ⟨σ, e, gt⟩ := push_others s b
  refine ⟨σ, e, fun i => ?_⟩
  by_cases hi : i ∈ s
  · rw [e i hi]
    exact fun eq => h (eq ▸ hi)
  · exact (gt i hi).2.ne'

private lemma fix_one_avoid {a b : ℕ} (ne : a ≠ b) :
    ∃ σ : ℕ ↪ ℕ, σ a = a ∧ ∀ i, σ i ≠ b := by
  obtain ⟨σ, he, hn⟩ := push_away {a} (by simpa using ne.symm)
  exact ⟨σ, he a (by simp), hn⟩

lemma fix_away_row {i : ℕ} {w : Word} (h : noRow i w) :
    ∃ σ : ℕ ↪ ℕ, w.paint (Prod.map σ id) = w ∧ ∀ k, σ k ≠ i := by
  obtain ⟨σ, he, hn⟩ := push_away (w.inks.image Prod.fst) (by
    intro mem; obtain ⟨t, ht, eq⟩ := Finset.mem_image.mp mem; exact h _ ht eq)
  refine ⟨σ, Eq.trans (w.paint_congr ?_) w.paint_id, hn⟩
  exact fun _ ht => Prod.ext (he _ (Finset.mem_image_of_mem _ ht)) rfl

lemma fix_away_col {j : ℕ} {w : Word} (h : noCol j w) :
    ∃ τ : ℕ ↪ ℕ, w.paint (Prod.map id τ) = w ∧ ∀ l, τ l ≠ j := by
  obtain ⟨τ, he, hn⟩ := push_away (w.inks.image Prod.snd) (by
    intro mem; obtain ⟨t, ht, eq⟩ := Finset.mem_image.mp mem; exact h _ ht eq)
  refine ⟨τ, Eq.trans (w.paint_congr ?_) w.paint_id, hn⟩
  exact fun _ ht => Prod.ext rfl (he _ (Finset.mem_image_of_mem _ ht))

end Moving

section Fit

attribute [local instance] plane_complete
variable (c : Canvas) (e : Edge)

/-- Predict the edge from paths of length at least three. -/
def fit : c.H := (c.plane (paths e)).starProjection (c.vec (.var e))

@[expose] def residual := c.vec (.var e) - c.fit e

lemma fit_mem : c.fit e ∈ c.plane (paths e) :=
  Submodule.starProjection_apply_mem _ _

lemma residual_orth {x} (hx : x ∈ c.plane (paths e)) :
    ⟪c.residual e, x⟫ = 0 := by
  rw [residual, fit, inner_sub_left, Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr hx, sub_self]

lemma fit_avoid : c.fit e ∈ c.avoid e :=
  c.plane_map 1 (fun _ hw => c.vec_mem hw.2) (c.fit_mem e)

variable (σ τ : ℕ ↪ ℕ)

lemma carry_fit {s} (h : ∀ w ∈ paths e, w.paint (Prod.map σ τ) ∈ s) :
    c.shift σ τ (c.fit e) ∈ c.plane s := by
  refine c.plane_map (c.shift σ τ).toContinuousLinearMap ?_ (c.fit_mem e)
  intro w hw
  change c.shift σ τ _ ∈ _
  rw [shift_vec]
  exact c.vec_mem (h w hw)

/-- Moving to the larger plane of paths can only reduce residual variance. -/
private lemma drop {f} (hf : Prod.map σ τ e = f) :
    let d := c.shift σ τ (c.residual e) - c.residual f
    ⟪d, d⟫ = ⟪c.residual e, c.residual e⟫ - ⟪c.residual f, c.residual f⟫ := by
  intro d
  have hd : d ∈ c.plane (paths f) := by
    dsimp only [d, residual]
    rw [map_sub, shift_vec, Expr.paint_var, hf, sub_sub_sub_cancel_left]
    exact (c.plane _).sub_mem (c.fit_mem f) (c.carry_fit e σ τ (hf ▸ fun _ => paint_path σ τ))
  have orth := c.residual_orth f hd
  rw [← (c.shift σ τ).inner_map_map (c.residual e),
    show c.shift σ τ (c.residual e) = d + c.residual f from (sub_add_cancel _ _).symm,
    inner_add_left, inner_add_right, inner_add_right, real_inner_comm (c.residual f) d,
    orth, add_zero, zero_add, add_sub_cancel_right]

lemma residual_square (f) :
    ⟪c.residual e, c.residual e⟫ = ⟪c.residual f, c.residual f⟫ := by
  have le (e f : Edge) : ⟪c.residual f, c.residual f⟫ ≤ ⟪c.residual e, c.residual e⟫ :=
    sub_nonneg.mp (real_inner_self_nonneg.trans_eq (c.drop e
      (Equiv.swap e.1 f.1).toEmbedding (Equiv.swap e.2 f.2).toEmbedding (by ext <;> simp)))
  exact le_antisymm (le f e) (le e f)

lemma shift_residual :
    c.shift σ τ (c.residual e) = c.residual (Prod.map σ τ e) :=
  sub_eq_zero.mp (inner_self_eq_zero.mp
    ((c.drop e σ τ rfl).trans (sub_eq_zero.mpr (c.residual_square e _))))

lemma shift_fit :
    c.shift σ τ (c.fit e) = c.fit (Prod.map σ τ e) := by
  simpa only [residual, map_sub, shift_vec, Expr.paint_var, sub_right_inj]
    using c.shift_residual e σ τ

/-- Even if we exclude a further row and column the path plane contains the fit. -/
lemma fit_fresh {i j k l : ℕ} (h : i ≠ k) (h' : j ≠ l) :
    c.fit (i, j) ∈ c.plane (paths (i, j) ∩ {w | noRow k w ∧ noCol l w}) := by
  obtain ⟨σ, hi, rk⟩ := fix_one_avoid h
  obtain ⟨τ, hj, cl⟩ := fix_one_avoid h'
  have fix : Prod.map σ τ (i, j) = (i, j) := Prod.ext hi hj
  have eq := c.shift_fit (i, j) σ τ
  rw [fix] at eq
  rw [← eq]
  refine c.carry_fit _ σ τ fun _ hw => ⟨fix ▸ paint_path σ τ hw, ?_, ?_⟩
  · rw [noRow, Expr.inks_paint, Finset.forall_mem_image]
    exact fun _ _ => rk _
  · rw [noCol, Expr.inks_paint, Finset.forall_mem_image]
    exact fun _ _ => cl _

end Fit

end OAI.ArithmeticGeometry.Langlands.Viaduct.Mosaic.Canvas
