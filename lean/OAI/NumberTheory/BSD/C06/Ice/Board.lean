module

public import OAI.NumberTheory.BSD.Cat.Grid.RectDefs
public import OAI.NumberTheory.HeckeWeil.AR.LatticeDefs
import OAI.NumberTheory.HeckeWeil.AR.GapSum
import OAI.NumberTheory.RankCircuits.Cash

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR Finset
namespace OAI.NumberTheory.BSD.C06.Ice

section
variable {L R C D : Type*} [ValLat L] [OrderBot L]
  [Fintype R] [Fintype C] [Fintype D]

/-- Pay a common exceptional piece to control total row-column intersections. -/
private theorem pay (bot : len (⊥ : L) = 0) (row : R → L) (col : C → L)
    {t : ℝ} (ht : 0 ≤ t) :
    ∃ x : L, t * len x ≤ ∑ r, len (row r) ∧
      ∀ c, ∑ r, gap (row r ⊓ col c) x ≤ t * len (col c) := by
  classical
  let score (x : L) := ∑ r, len (row r ⊓ x)
  obtain ⟨S, -, hS⟩ := univ.exists_max_image
    (fun S : Finset C ↦ score (S.sup col) - t * len (S.sup col)) univ_nonempty
  let x := S.sup col
  refine ⟨x, ?_, fun c ↦ ?_⟩
  · have h : 0 ≤ score x - t * len x := by
      simpa [x, score, bot] using hS ∅ (mem_univ _)
    exact (sub_nonneg.mp h).trans (sum_le_sum fun _ _ ↦ len_mono inf_le_left)
  · calc
      ∑ r, gap (row r ⊓ col c) x
          ≤ score (col c ⊔ x) - score x := by
            simp only [score, ← sum_sub_distrib]
            refine sum_le_sum fun r _ ↦ ?_
            rw [← gap_of_ge (inf_le_inf le_rfl le_sup_right)]
            exact gap_mono (inf_le_inf le_rfl le_sup_left) inf_le_right
      _ ≤ t * len (col c) := by
        have h := hS (insert c S) (mem_univ _)
        rw [sup_insert] at h
        have hn := len_mono (bot_le (a := col c ⊓ x))
        rw [bot] at hn
        cash only [ht, h, len_val (col c) x, hn]

/-- Row-column estimate. The cells of an array `D × A` are labeled by distinct
column-row pairs. Suppose each cell carries a cut, under both the corresponding
column and row. Then the sum of lengths of the spans (one per `D`) is at
most `sqrt(card D)` times (sum of row lengths + sum of column lengths). -/
theorem board {A : Type*} [Fintype A]
    (bot : len (⊥ : L) = 0)
    (row : R → L) (col : C → L)
    (pos : D × A → C × R) (inj : Function.Injective pos)
    (z : D × A → L)
    (hr : ∀ k, z k ≤ row (pos k).2)
    (hc : ∀ k, z k ≤ col (pos k).1)
    {t : ℝ} (ht : 0 ≤ t) (ht2 : Fintype.card D ≤ t ^ 2) :
    ∑ d, len (univ.sup fun a ↦ z (d,a)) ≤ t * (∑ r, len (row r)) + t * ∑ c, len (col c) := by
  classical
  obtain ⟨x, hpay, hused⟩ := pay bot row col ht
  have hpart (d : D) :
      len (univ.sup fun a ↦ z (d,a)) ≤ len x + ∑ a, gap (z (d,a)) x := by
    apply le_add_of_sub_left_le
    apply le_trans _ (gap_sup_sum univ (fun a ↦ z (d,a)) x)
    rw [gap_eq]
    exact sub_le_sub_left (len_mono inf_le_right) _
  refine (sum_le_sum fun d _ ↦ hpart d).trans ?_
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
  apply add_le_add
  · have hx := len_mono (bot_le (a := x))
    rw [bot] at hx
    cash only [hx, ht2, ht, hpay]
  · rw [← Fintype.sum_prod_type (fun k ↦ gap (z k) x)]
    let w (p : C × R) := gap (row p.2 ⊓ col p.1) x
    calc
      ∑ k, gap (z k) x ≤ ∑ k, w (pos k) :=
        sum_le_sum fun k _ ↦ gap_mono_left (le_inf (hr k) (hc k)) _
      _ = ∑ p ∈ univ.image pos, w p := (sum_image inj.injOn).symm
      _ ≤ ∑ p, w p :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ gap_nonneg ..
      _ ≤ t * ∑ c, len (col c) := by
        rw [Fintype.sum_prod_type, mul_sum]
        exact sum_le_sum fun c _ ↦ hused c

end

/-! ## Labels for a two-edges packet grid -/

abbrev Cells (n : ℕ) := Fin n × Fin n
abbrev Rows (n : ℕ) := Fin (2*n)

variable {n : ℕ} {G : Type*}

/-- A grid encoding the pair of labels for each rectangle and the sum labels.
We only ever use `mkLow` and `mkHigh`. -/
structure Pattern (n : ℕ) (G : Type*) where
  a : Fin n → G
  b : Fin n → G
  row : Cells n → Rows n
  tag : Rows n → G

namespace Pattern

/-- Checks that the tag encodes the linear combination, injectively. -/
structure Good [Add G] (p : Pattern n G) (i : G → G) : Prop where
  tag_inj : Function.Injective p.tag
  label (x : Cells n) : i (p.a x.2) + p.b x.1 = p.tag (p.row x)

def mkLow [AddCommGroup G] (n : ℕ) (u : G) (i : G → G) : Pattern n G where
  a x := i (-(x.val • u))
  b x := x.val • u
  row x := ⟨x.2.val + x.1.val, by omega⟩
  tag j := j.val • u

def mkHigh [AddCommGroup G] (n : ℕ) (u : G) (i : G → G) (f : G ≃+ G) : Pattern n G where
  a x := f ((mkLow n u i).a x)
  b x := f ((mkLow n u i).b x)
  row x := ⟨n - x.2.val + x.1.val, by omega⟩
  tag j := f (j.val • u - n • u)

section
variable [AddCommGroup G] (u : G) (i : G → G)
  (hi : ∀ g, i (i g) = -g)
  (hu : Function.Injective fun x : Rows n => x.val • u)
  (f : G ≃+ G) (hf : ∀ g, i (f g) = -f (i g))

theorem column_row_inj :
    Function.Injective fun x ↦ ((mkHigh n u i f).row x, (mkLow n u i).row x) := by
  intro x y h
  have h₁ := congrArg (fun z => z.1.val) h
  have h₂ := congrArg (fun z => z.2.val) h
  simp only [mkLow, mkHigh] at h₁ h₂
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

include hi hu

theorem goodLow : (mkLow n u i).Good i :=
  ⟨hu, by simp [mkLow, hi, add_smul]⟩

theorem a_inj : Function.Injective (mkLow n u i).a := by
  intro x y h
  have hv := congrArg i h
  simp only [mkLow, hi, neg_neg] at hv
  have e := hu (a₁ := ⟨x.val, by omega⟩)
    (a₂ := ⟨y.val, by omega⟩) hv
  exact Fin.ext (congrArg (fun z : Rows n ↦ z.val) e)

include hf in
theorem goodHigh : (mkHigh n u i f).Good i := by
  constructor
  · intro x y h
    exact hu (sub_left_inj.mp (f.injective h))
  · intro x
    simp only [mkHigh, mkLow]
    rw [hf, hi, neg_neg, add_smul, sub_nsmul _ x.2.isLt.le,
      map_sub, map_add, map_add, map_neg]
    abel

end

def grid {L : Type*} (p : Pattern n G) (Y : G → G → L) (x : Cells n) : L :=
  Y (p.a x.2) (p.b x.1)

theorem grid_mkHigh [AddCommGroup G] {L : Type*}
    (Y : G → G → L) (u : G) (i : G → G) (f : G ≃+ G) (x : Cells n) :
    (mkHigh n u i f).grid Y x =
    Y (f ((mkLow n u i).a x.2)) (f ((mkLow n u i).b x.1)) := rfl

def fiber (p : Pattern n G) (r : Rows n) : Finset (Cells n) :=
  univ.filter fun x => p.row x = r

variable {L : Type*} [ValLat L] [OrderBot L]

/-- Sum of lengths of spans along each of the rows. -/
def score (p : Pattern n G) (z : Cells n → L) : ℝ :=
  ∑ r, len ((p.fiber r).sup z)

theorem score_le (p : Pattern n G) (z : Cells n → L)
    {L' : Type*} [ValLat L'] [OrderBot L'] (z' : Cells n → L') (k : ℝ)
    (h : ∀ s : Finset (Cells n), len (s.sup z) ≤ len (s.sup z') * k) :
    p.score z ≤ p.score z' * k := by
  rw [score, score, sum_mul]
  exact sum_le_sum fun _ _ ↦ h _

/-- Scores of the two patterns on the low grid.
`L` will be a lattice of dual cuts on a sector interval in the low box. -/
theorem score_sum_lower [AddCommGroup G]
    (u : G) (i : G → G) (f : G ≃+ G)
    (hi : ∀ g, i (i g) = -g)
    (hu : Function.Injective fun x : Rows n => x.val • u)
    (bot : len (⊥ : L) = 0)
    (Y : G → G → L) (k : ℝ)
    (hy : ∀ a : Fin n → G, Function.Injective a → ∀ b : G,
      k ≤ len (univ.sup fun j ↦ Y (a j) b))
    {t : ℝ} (ht : 0 < t) (ht2 : n = t ^ 2) :
    t * k ≤
      (mkLow n u i).score ((mkLow n u i).grid Y) +
      (mkHigh n u i f).score ((mkLow n u i).grid Y) := by
  let p := mkLow n u i
  let q := mkHigh n u i f
  let z := p.grid Y
  let pile (r : Pattern n G) (j : Rows n) := (r.fiber j).sup z
  have cover (r : Pattern n G) (x : Cells n) : z x ≤ pile r (r.row x) :=
    le_sup (by simp [fiber])
  have h := board bot (pile p) (pile q) _ (column_row_inj u i f)
    z (cover p) (cover q) ht.le (by simp [ht2])
  apply le_of_mul_le_mul_left _ ht
  rw [← mul_assoc, ← sq, ← ht2, mul_add]
  refine le_trans ?_ h
  simpa [z, grid] using sum_le_sum (s := univ) fun b _ ↦ hy p.a (a_inj u i hi hu) (p.b b)

end Pattern

/-! ## Upper bounding score via independent rectangles

Used over the generic lattice. Suppose we have vertical and horizontal cuts
`y` and `z` indexed by cells, and a cut `k` containing their products.
All the horizontal cuts have length at least `a`, and they are separated
by row, in that each sits inside a row cut and the row cuts are direct.
Then `len k` dominates `a` times the sum of lengths of the vertical row spans.
-/

section

variable {Y Z W : Type*} [RankLat Y] [RankLat Z] [RankLat W] (r : Rect Y Z W)

private theorem perRow (y : Cells n → Y) (z : Cells n → Z) (a : ℝ) (hz : ∀ x, a ≤ len (z x))
    (s : Finset (Cells n)) :
    len (s.sup y) * a ≤ len (s.sup fun x ↦ r.box (y x) (z x)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s _ ih =>
    rw [sup_insert, sup_insert]
    let b := s.sup fun x ↦ r.box (y x) (z x)
    have hprev : b ≤ r.left (s.sup y) := Finset.sup_le fun i hi ↦
      (r.box_le_left ..).trans (r.left_mono <| le_sup hi)
    have hstep : gap (y x) (s.sup y) * a ≤ gap (r.box (y x) (z x)) b := by
      calc
        _ ≤ gap (y x) (s.sup y) * len (z x) :=
          mul_le_mul_of_nonneg_left (hz x) (gap_nonneg ..)
        _ = gap (r.box (y x) (z x)) (r.left (s.sup y)) := by
          simpa [gap_eq] using (r.gap_box_cross (y x) (z x) (s.sup y) ⊥).symm
        _ ≤ _ := gap_anti_right _ hprev
    rw [gap_eq_sup, gap_eq_sup, sub_mul] at hstep
    cash only [hstep, ih]

theorem Pattern.score_mul_le (p : Pattern n G)
    (y : Cells n → Y) (z : Cells n → Z) (k : W)
    (hbox : ∀ x, r.box (y x) (z x) ≤ k)
    (a : ℝ) (hz : ∀ x, a ≤ len (z x))
    (row : Rows n → Z) (hrow : ∀ x, z x ≤ row (p.row x))
    (direct : len (univ.sup row) = ∑ i, len (row i)) :
    p.score y * a ≤ len k := by
  let b i := (p.fiber i).sup fun x ↦ r.box (y x) (z x)
  have hcol (i) : b i ≤ r.right (row i) := by
    refine Finset.sup_le fun x hx ↦ ?_
    have ex : p.row x = i := (mem_filter.mp hx).2
    rw [← ex]
    exact (r.box_le_right ..).trans (r.right_mono (hrow x))
  calc
    _ ≤ ∑ i, len (b i) := by
      rw [Pattern.score, sum_mul]
      exact sum_le_sum fun i _ ↦ perRow r y z a hz (p.fiber i)
    _ ≤ len (univ.sup b) := by
      rw [← sub_nonpos]
      apply (redundancy_mono (s := univ) (fun i _ ↦ hcol i)).trans
      unfold redundancy
      change _ - len (univ.sup (r.right ∘ row)) ≤ _
      rw [← map_finset_sup, r.len_right, direct, mul_sum]
      simp only [r.len_right, sub_self, le_rfl]
    _ ≤ _ := len_mono (Finset.sup_le fun _ _ ↦ Finset.sup_le fun x _ ↦ hbox x)

end

end OAI.NumberTheory.BSD.C06.Ice
