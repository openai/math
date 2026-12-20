module

public import OAI.NumberTheory.BSD.C11.E.Grid.Amplifies
public import OAI.NumberTheory.BSD.C11.D.Grid.Defs

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C11.Gardening

open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj D

/-- Matrix units. -/
structure Panel (J : Type) (R : Type*) [Fintype J] [Ring R] where
  e : J → J → R
  mul i j k : e i j * e j k = e i k
  orth {i j k l} : j ≠ k → e i j * e k l = 0
  sum : ∑ i, e i i = 1

namespace Panel
variable {J : Type} {R S : Type*} [Fintype J] [Ring R] [Ring S] (p : Panel J R)

def map (f : R →+* S) : Panel J S where
  e i j := f (p.e i j)
  mul _ _ _ := by rw [← map_mul, p.mul]
  orth h := by rw [← map_mul, p.orth h, map_zero]
  sum := by rw [← map_sum, p.sum, map_one]

/-- Install a matrix on the internal columns. -/
def fill (a : Matrix J J R) : R :=
  ∑ i, ∑ j, p.e i j * a i j

lemma cell_ext {x y : R} (h : ∀ i, p.e i i * x = p.e i i * y) : x = y := by
  rw [← one_mul x, ← one_mul y, ← p.sum, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun _ _ => h _)

lemma cell_fill (k i : J) (a : Matrix J J R) :
    p.e k i * p.fill a = ∑ j, p.e k j * a i j := by
  rw [fill, Finset.mul_sum, Fintype.sum_eq_single i]
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by rw [← mul_assoc, p.mul])
  · intro i' h
    rw [Finset.mul_sum]
    exact Finset.sum_eq_zero (fun _ _ => by rw [← mul_assoc, p.orth h.symm, zero_mul])

lemma fill_one [DecidableEq J] : p.fill 1 = 1 := by
  apply p.cell_ext
  intro i
  rw [cell_fill, Fintype.sum_eq_single i, Matrix.one_apply_eq]
  intro j h; rw [Matrix.one_apply_ne h.symm, mul_zero]

lemma fill_mul (a b : Matrix J J R) (h : ∀ k l i j, Commute (p.e k l) (a i j)) :
    p.fill a * p.fill b = p.fill (a * b) := by
  apply p.cell_ext
  intro i
  rw [← mul_assoc, cell_fill, cell_fill, Finset.sum_mul]
  simp only [Matrix.mul_apply, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun k j => p.e i k * (a i j * b j k))]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [h, mul_assoc, cell_fill, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by rw [← mul_assoc, ← mul_assoc, h])

lemma fill_mem (s : Subring R) (hp : ∀ i j, p.e i j ∈ s)
    (a : Matrix J J R) (ha : ∀ i j, a i j ∈ s) : p.fill a ∈ s :=
  sum_mem fun _ _ => sum_mem fun _ _ => s.mul_mem (hp ..) (ha ..)

def patch (a : J → R) : R :=
  ∑ i, p.e i i * a i

lemma cell_patch (k i : J) (a : J → R) :
    p.e k i * p.patch a = p.e k i * a i := by
  rw [patch, Finset.mul_sum, Fintype.sum_eq_single i, ← mul_assoc, p.mul]
  intro j h; rw [← mul_assoc, p.orth h.symm, zero_mul]

end Panel

variable {C : Stage} {X : C.Obj} {P S J : Type} [Fintype J]

/-- Internal columns compatible with grids. -/
structure Rail (g : Display X P S) (h : Grid Kalg (Site P S × J) X) extends Panel J X.End where
  comm i j : g.Lands (Commute (e i j))
  restrict (a) : h.act (fun x => a x.1) = g.ρ a
  col i : h.proj {x | x.2 = i} = e i i

namespace Rail
variable {g : Display X P S} {h : Grid Kalg (Site P S × J) X} (r : Rail g h)

lemma cell_act (k i) (c) :
    r.e k i * h.act c = r.e k i * g.ρ (fun x => c (x, i)) := by
  rw [← r.mul k i i, mul_assoc, mul_assoc, ← r.col, ← r.restrict,
    Grid.proj, ← map_mul, ← map_mul]
  congr 2
  funext x
  rcases x with ⟨x, j⟩
  by_cases hj : j = i <;> simp [hj]

def shift (b : J → P → Tors) : X.End :=
  r.patch (fun i => g.shift (b i))

lemma shift_neg_mul (b : J → P → Tors) : r.shift (-b) * r.shift b = 1 := by
  apply r.cell_ext
  intro i
  rw [shift, ← mul_assoc, r.cell_patch, (r.comm ..).shift, mul_assoc,
    shift, r.cell_patch, (r.comm ..).shift, ← mul_assoc,
    Pi.neg_apply, g.shift_neg_mul, one_mul, mul_one]

lemma shift_mem (s : Subring X.End) (hr : ∀ i j, r.e i j ∈ s)
    (hg : g.Lands (· ∈ s)) (b) : r.shift b ∈ s :=
  sum_mem fun _ _ => s.mul_mem (hr ..) (hg.shift ..)

variable [DecidableEq J]

/-- Base-grid matrix action. -/
def mat : (Site P S → Matrix J J Kalg) →* X.End where
  toFun a := r.fill (Matrix.of fun i j => g.ρ (fun x => a x i j))
  map_one' := by
    rw [← r.fill_one]
    congr; apply Matrix.ext; intro i j
    rw [Matrix.of_apply]
    by_cases h : i = j
    · subst j; simp only [Pi.one_apply, Matrix.one_apply_eq]; exact map_one g.ρ
    · simp only [Pi.one_apply, Matrix.one_apply_ne h]; exact map_zero g.ρ
  map_mul' a b := by
    rw [r.fill_mul]
    swap; · exact fun _ _ _ _ => (r.comm ..).rho _
    congr; apply Matrix.ext; intro i j
    simp only [Matrix.of_apply, Pi.mul_apply, Matrix.mul_apply, ← map_mul, ← map_sum]
    congr; ext x; rw [Finset.sum_apply]; rfl

lemma mat_mem (s : Subring X.End) (hr : ∀ i j, r.e i j ∈ s)
    (hg : g.Lands (· ∈ s)) (a) : r.mat a ∈ s :=
  r.fill_mem s hr _ (fun _ _ => hg.rho _)

variable (a : Site P S → Matrix J J Kalg) (ha : ∀ x, IsUnit (a x))
  (b : J → P → Tors)

include ha in
lemma inverse :
    ∃ d, let u := r.shift (-b) * r.mat a; let v := r.mat d * r.shift b
         u * v = 1 ∧ v * u = 1 := by
  choose d hl hr using fun x => isUnit_iff_exists.mp (ha x)
  have hb : r.shift b * r.shift (-b) = 1 := by
    simpa only [neg_neg] using r.shift_neg_mul (-b)
  refine ⟨d, ?_, ?_⟩
  · rw [mul_assoc, ← mul_assoc (r.mat a), ← map_mul, show a * d = 1 from funext hl, map_one,
      one_mul, r.shift_neg_mul]
  · rw [mul_assoc, ← mul_assoc (r.shift b), hb, one_mul, ← map_mul,
      show d * a = 1 from funext hr, map_one]

/-- Gauge: matrix followed by undoing shifts on each column. -/
def gauge (ha : ∀ x, IsUnit (a x)) (b : J → P → Tors) : X ≅ₒ X where
  hom := r.shift (-b) * r.mat a
  bijective := by
    obtain ⟨d, hl, hr⟩ := r.inverse a ha b
    exact ⟨Function.LeftInverse.injective (g := r.mat d * r.shift b) (DFunLike.congr_fun hr),
      fun x => ⟨(r.mat d * r.shift b) x, DFunLike.congr_fun hl x⟩⟩

lemma gauge_mem (s : Subring X.End) (hr : ∀ i j, r.e i j ∈ s)
    (hg : g.Lands (· ∈ s)) :
    (r.gauge a ha b).hom ∈ s ∧ (r.gauge a ha b).symm.hom ∈ s := by
  refine ⟨s.mul_mem (r.shift_mem s hr hg _) (r.mat_mem s hr hg _), ?_⟩
  obtain ⟨d, hl, -⟩ := r.inverse a ha b
  have : (r.gauge a ha b).symm.hom = r.mat d * r.shift b := by
    refine Hom.ext fun x => (r.gauge a ha b).injective ?_
    exact ((r.gauge a ha b).apply_symm_apply x).trans (DFunLike.congr_fun hl x).symm
  rw [this]
  exact s.mul_mem (r.mat_mem s hr hg _) (r.shift_mem s hr hg _)

/-- Extract an output column, undoing shift. -/
lemma row_gauge (c) (k i) :
    g.shift (b i) * (r.e k i * ((r.gauge a ha b).hom * h.act c)) =
      ∑ j, g.ρ (fun x => a x i j * c (x, j)) * r.e k j := by
  change _ * (_ * (r.patch _ * r.fill _ * _)) = _
  rw [mul_assoc _ (r.fill _), ← mul_assoc (r.e ..), r.cell_patch, (r.comm ..).shift,
      mul_assoc, ← mul_assoc, Pi.neg_apply, g.shift_mul_neg, one_mul,
      ← mul_assoc, r.cell_fill, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.of_apply, (r.comm ..).rho, mul_assoc, r.cell_act, (r.comm ..).rho,
    ← mul_assoc, ← map_mul]
  rfl

end Rail

/-! ## Panels from an auxiliary display -/

/-- Tower for a finite translation group (we use constant shifts). -/
structure Tower (P J : Type) where
  color : (P → Tors) → J
  move : J → J → P → Tors
  comp (i j k) : move i j + move j k = move i k
  shift (q j) : color (q + move (color q) j) = j

namespace Tower

/-- Partition by translates; any indexing J of a finite torsion subgroup. -/
def ofAxis (p : P) {n : ℕ} [NeZero n] (e : J ≃ Tors.grid n) : Tower P J where
  color q := e.symm ⟨q p - Tors.lift n (n • q p), Tors.mem_grid.mpr (by
    rw [smul_sub, Tors.nsmul_lift (NeZero.ne _), sub_self])⟩
  move i j _ := (e j : Tors) - e i
  comp i j k := funext fun _ => by rw [Pi.add_apply]; abel
  shift q j := by
    rw [e.symm_apply_eq]
    refine Subtype.ext ?_
    simp only [Pi.add_apply, smul_add, smul_sub, Tors.mem_grid.mp (e j).property,
      e.apply_symm_apply, Tors.nsmul_lift (NeZero.ne _), sub_self, add_zero]
    abel

def ofLevel (P : Type) [Nonempty P] (n : ℕ) [NeZero n] : Tower P (Fin 2 → Tors.grid n) :=
  ofAxis (Classical.arbitrary _) (n := n ^ 2) (Fintype.equivOfCardEq (by
    rw [Fintype.card_fun, Tors.card_grid, Fintype.card_fin, Tors.card_grid]))

variable (t : Tower P J) (g : Display X P S)

def mask (i : J) : Site P S → Kalg :=
  {x | t.color x.2 = i}.indicator 1

def cell (i j : J) : X.End :=
  g.ρ (t.mask i) * g.shift (t.move i j)

omit [Fintype J] in
lemma diag (i : J) : t.cell g i i = g.ρ (t.mask i) := by
  have : t.move i i = 0 := add_left_cancel ((t.comp i i i).trans (add_zero _).symm)
  rw [cell, this, g.shift_zero, mul_one]

def panel : Panel J X.End where
  e := t.cell g
  mul i j k := by
    rw [cell, cell, mul_assoc, ← mul_assoc (g.shift _), g.shift_mul,
      mul_assoc (g.ρ (fun _ => _)), ← g.shift_add, t.comp, ← mul_assoc, ← map_mul, cell]
    congr 2
    funext x
    by_cases h : t.color x.2 = i
    · subst i; simp [mask, t.shift]
    · simp [mask, h]
  orth {i j k l} hj := by
    rw [cell, cell, mul_assoc, ← mul_assoc (g.shift _), g.shift_mul,
      mul_assoc (g.ρ (fun _ => _)), ← mul_assoc, ← map_mul]
    apply mul_eq_zero_of_left
    rw [← map_zero g.ρ]
    congr
    funext x
    by_cases h : t.color x.2 = i
    · subst i; simp [mask, t.shift, hj]
    · simp [mask, h]
  sum := by
    simp only [t.diag, ← map_sum]
    rw [← map_one g.ρ]
    congr
    funext x
    rw [Finset.sum_apply, Fintype.sum_eq_single (t.color x.2)]
    · simp [mask]
    · intro i h; simp [mask, h.symm]

lemma entry_mem (s : Subring X.End) (hg : g.Lands (· ∈ s)) (i j) :
    (t.panel g).e i j ∈ s :=
  s.mul_mem (hg.rho _) (hg.shift _)

end Tower

end OAI.NumberTheory.BSD.C11.Gardening
