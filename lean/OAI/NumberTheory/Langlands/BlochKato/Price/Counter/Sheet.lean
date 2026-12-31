module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Counter.Mat.Zip
public import OAI.NumberTheory.Langlands.BlochKato.Price.Counter.Duality

/-!
# Scalar sheets

Kronecker and leg action, with explicit formulas.
-/

@[expose] public section

noncomputable section

/-!
## Ordinary tensor operations
-/

namespace OAI.NumberTheory.Langlands.BlochKato.Price.Counter

open scoped Classical

namespace Sheet
variable {k I : Type} [NormedField k]

@[simp]
lemma zip_apply (m n : Mark I) (i) : zip m n i = (m i).pair (n i) := rfl

lemma zip_inj {m n j l : Mark I} :
    zip m n = zip j l ↔ m = j ∧ n = l := by
  constructor
  · intro h
    have e (i) : m i = j i ∧ n i = l i :=
      Nat.pair_eq_pair.mp (show zip m n i = zip j l i by rw [h])
    exact ⟨Finsupp.ext (fun i => (e i).1), Finsupp.ext (fun i => (e i).2)⟩
  · rintro ⟨rfl, rfl⟩
    exact rfl

lemma zip_surj (j : Mark I) : ∃ m n, zip m n = j := by
  refine ⟨Finsupp.mapRange (fun i => i.unpair.1) rfl j,
    Finsupp.mapRange (fun i => i.unpair.2) rfl j,
    Finsupp.ext fun i => Nat.pair_unpair (j i)⟩

def cross : Sheet k I →ₗ[k] Sheet k I →ₗ[k] Sheet k I :=
  Finsupp.linearCombination k fun m =>
    Finsupp.linearCombination k fun n => cell (zip m n)

lemma cross_cell (m n : Mark I) :
    cross (cell m) (cell n) = (cell (zip m n) : Sheet k I) := by
  simp [cross]

lemma cross_val (x y : Sheet k I) (m n) :
    cross x y (zip m n) = x m * y n := by
  induction x using cells_induction with
  | zero => simp
  | add _ _ h g => simp [h, g, add_mul]
  | smul _ _ h => simp [h, mul_assoc]
  | basis i =>
    induction y using cells_induction with
    | zero => simp
    | add _ _ h g => simp [h, g, mul_add]
    | smul _ _ h => simp [h, mul_left_comm]
    | basis j =>
      rw [cross_cell]
      by_cases hi : i = m <;> by_cases hj : j = n <;>
        simp [cell_apply, zip_inj, hi, hj]

lemma cross_kron (x y : Sheet k I) : cross x y = kron x y := by
  conv_lhs => rw [← cells_sum x, ← cells_sum y]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    Finset.smul_sum, cross_cell, ← mul_smul]
  unfold kron Finsupp.sum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [smul_cell, mul_comm]

/-- Agreement outside a window. -/
def Off (p : Finset I) (m n : Mark I) : Prop :=
  ∀ i ∉ p, m i = n i

lemma off_empty {m n : Mark I} : Off ∅ m n ↔ m = n := by
  simp [Off, Finsupp.ext_iff]

lemma off_zip {p} {m n j l : Mark I} :
    Off p (zip m n) (zip j l) ↔ Off p m j ∧ Off p n l := by
  simp [Off, forall_and]

lemma off_update {p} {i} (hi : i ∉ p) {m n : Mark I} {l} :
    Off p (m.update i l) n ↔ Off (insert i p) m n ∧ l = n i := by
  constructor
  · intro h
    refine ⟨?_, by simpa [Finsupp.update_apply] using h i hi⟩
    intro j hj
    simp only [Finset.mem_insert, not_or] at hj
    simpa [Finsupp.update_apply, hj.1] using h j hj.2
  · rintro ⟨h, rfl⟩ j hj
    rw [Finsupp.update_apply]
    split
    · subst j; rfl
    · exact h j (by simp [*])

lemma update_eq {i} {m n : Mark I} {l} :
    m.update i l = n ↔ Off {i} m n ∧ l = n i := by
  rw [← off_empty, off_update (by simp)]
  simp

lemma off_update_one {i} {m n : Mark I} {l} :
    Off {i} (m.update i l) n ↔ Off {i} m n := by
  simp +contextual [Off, Finsupp.update_apply]

end Sheet

end OAI.NumberTheory.Langlands.BlochKato.Price.Counter

/-!
## Action in one leg of a sheet
-/

namespace OAI.NumberTheory.Langlands.BlochKato.Price.Counter

open scoped Classical

namespace Sheet
variable {k I : Type} [NormedField k]
variable [IsUltrametricDist k]

local notation "O" => o k
local notation "al" => algebraMap O k

/-- Sparse sheet from a column in one leg. -/
def strip (i : I) (m : Mark I) : Vec O →ₛₗ[al] Sheet k I where
  toFun v := Finsupp.onFinset (v.support.image (m.update i))
    (fun n => if Off {i} m n then al (v (n i)) else 0) (by
      intro n
      split
      · intro h
        exact Finset.mem_image.mpr ⟨n i, Finsupp.mem_support_iff.mpr
          (fun he => h (by rw [he, map_zero])), update_eq.mpr ⟨by assumption, rfl⟩⟩
      · simp)
  map_add' v w := by
    ext n
    by_cases h : Off {i} m n <;> simp [h]
  map_smul' r v := by
    ext n
    by_cases h : Off {i} m n <;> simp [h, Algebra.smul_def]

lemma strip_val (i) (m : Mark I) (v : Vec O) (n) :
    strip i m v n = if Off {i} m n then al (v (n i)) else 0 := rfl

lemma strip_cell (i) (m : Mark I) (l) :
    strip i m (cell l : Vec O) = cell (m.update i l) := by
  ext n
  by_cases h : Off {i} m n <;> simp [strip_val, h, cell_apply, update_eq]

lemma strip_update (i) (m : Mark I) (l) (v : Vec O) :
    strip i (m.update i l) v = strip i m v := by
  ext n
  simp [strip_val, off_update_one]

def turn (i : I) : Mat O →ₛₗ[al] Module.End k (Sheet k I) where
  toFun a := Finsupp.linearCombination k
    (fun m => strip i m (Mat.run a (cell (m i))))
  map_add' a b := cells_ext (by simp)
  map_smul' r a := cells_ext (by simp)

lemma turn_cell (i) (a : Mat O) (m : Mark I) :
    turn i a (cell m) = strip i m (Mat.run a (cell (m i))) := on_cell _ _

lemma turn_strip (i) (a : Mat O) (m : Mark I) (v : Vec O) :
    turn i a (strip i m v) = strip i m (Mat.run a v) := by
  induction v using cells_induction with
  | zero => simp
  | add _ _ h g => simp [h, g]
  | smul _ _ h => simp [h]
  | basis l => rw [strip_cell, turn_cell, strip_update]; simp

lemma turn_mul (i : I) (a b : Mat O) :
    turn i (a*b) = turn i a * turn i b :=
  cells_ext (by simp [turn_cell, turn_strip])

lemma strip_zip (i) (m n : Mark I) (v w : Vec O) :
    strip i (zip m n) (Mat.zip v w) = cross (strip i m v) (strip i n w) := by
  ext l
  obtain ⟨b, c, rfl⟩ := zip_surj l
  by_cases h : Off {i} m b <;> by_cases g : Off {i} n c <;>
    simp [cross_val, strip_val, off_zip, h, g, Mat.zip_val]

lemma turn_cross (i) (a b : Mat O) (x y : Sheet k I) :
    turn i (Mat.tensor a b) (cross x y) = cross (turn i a x) (turn i b y) := by
  induction x using cells_induction with
  | zero => simp
  | add _ _ h g => simp [h, g]
  | smul _ _ h => simp [h]
  | basis m =>
    induction y using cells_induction with
    | zero => simp
    | add _ _ h g => simp [h, g]
    | smul _ _ h => simp [h]
    | basis n =>
      rw [cross_cell, turn_cell, turn_cell, turn_cell, zip_apply,
        ← Mat.zip_cell, Mat.tensor_zip, strip_zip]

lemma turn_same_cell (i) (m : Mark I) :
    strip i m (cell (m i) : Vec O) = cell m := by
  rw [strip_cell, Finsupp.update_self]

lemma turn_mask (i) (p) (x : Sheet k I) (m) :
    turn i (Mat.mask p) x m = if m i ∈ p then x m else 0 := by
  induction x using cells_induction with
  | zero => simp
  | add _ _ h g => by_cases e : m i ∈ p <;> simp [h, g, e]
  | smul _ _ h => by_cases e : m i ∈ p <;> simp [h, e]
  | basis n =>
    rw [turn_cell, Mat.mask_cell]
    split
    · rw [turn_same_cell]
      by_cases h : n = m
      · subst n; rw [ite_eq_left (by assumption)]
      simp [cell_apply, h]
    rw [map_zero]
    by_cases h : n = m
    · subst n; rw [ite_eq_right (by assumption)]; rfl
    simp [cell_apply, h]

lemma turn_e (i) (x : Sheet k I) (m) :
    turn i Mat.e x m = if m i = 0 then x m else 0 := by
  have h : (Mat.e : Mat O) = Mat.mask {0} := by
    apply Mat.ext_cell
    intro l
    simp +contextual [Mat.e, Mat.piece_cell, Mat.mask_cell, eq_comm]
  rw [h, turn_mask]
  simp

end Sheet

end OAI.NumberTheory.Langlands.BlochKato.Price.Counter

/-!
## Multi-site action formula
-/

namespace OAI.NumberTheory.Langlands.BlochKato.Price.Counter

open scoped Classical

namespace Sheet
variable {k I : Type} [NormedField k]
variable [IsUltrametricDist k]

local notation "O" => o k
local notation "al" => algebraMap O k

def legs (p : Finset I) (a : I → Mat O) (m n : Mark I) : k :=
  ∏ i ∈ p, al (Mat.run (a i) (cell (m i)) (n i))

lemma legs_update {p : Finset I} {i} (hi : i ∉ p)
    (a : I → Mat O) (m : Mark I) (l n) :
    legs p a (m.update i l) n = legs p a m n := by
  unfold legs
  refine Finset.prod_congr rfl (fun j hj => ?_)
  rw [Finsupp.update_apply, ite_eq_right]
  exact fun e => hi (e ▸ hj)

def MatrixOf (p : Finset I) (a : I → Mat O) (f : Module.End k (Sheet k I)) : Prop :=
  ∀ m n, f (cell m) n = if Off p m n then legs p a m n else 0

lemma matrix_empty (a : I → Mat O) : MatrixOf ∅ a 1 := by
  intro m n
  simp [cell_apply, legs, off_empty]

lemma MatrixOf.unique {p} {a : I → Mat O} {f g}
    (hf : MatrixOf p a f) (hg : MatrixOf p a g) : f = g :=
  cells_ext fun m => Finsupp.ext fun n => (hf m n).trans (hg m n).symm

lemma MatrixOf.strip_val {p} {a : I → Mat O} {f} (hf : MatrixOf p a f)
    {i} (hi : i ∉ p) (m) (v : Vec O) (n) :
    f (strip i m v) n =
      if Off (insert i p) m n then al (v (n i)) * legs p a m n else 0 := by
  induction v using cells_induction with
  | zero => simp
  | add _ _ h g =>
    rw [map_add, map_add, Finsupp.add_apply, h, g, Finsupp.add_apply, map_add, add_mul]
    split
    · rfl
    exact add_zero _
  | smul _ _ h =>
    rw [map_smulₛₗ, map_smul, Finsupp.smul_apply, h, Finsupp.smul_apply,
      smul_eq_mul, smul_eq_mul, map_mul, mul_assoc]
    split
    · rfl
    exact mul_zero _
  | basis l =>
    rw [strip_cell, hf, legs_update hi]
    by_cases e : Off (insert i p) m n <;> by_cases g : l = n i <;>
      simp [off_update hi, e, g, cell_apply]

lemma MatrixOf.insert {p} {a : I → Mat O} {f} (hf : MatrixOf p a f)
    {i} (hi : i ∉ p) :
    MatrixOf (insert i p) a (f * turn i (a i)) := by
  intro m n
  rw [Module.End.mul_apply, turn_cell, hf.strip_val hi]
  simp [legs, hi]

lemma matrix_singleton (a : I → Mat O) (i) :
    MatrixOf {i} a (turn i (a i)) := by
  simpa using (matrix_empty a).insert (Finset.notMem_empty i)

lemma turn_commute {i j : I} (h : i ≠ j) (x y : Mat O) :
    Commute (turn i x) (turn j y) := by
  let a (l : I) := if l = i then x else y
  have u := (matrix_singleton a i).insert (i := j) (by simpa using h.symm)
  have v := (matrix_singleton a j).insert (i := i) (by simpa using h)
  rw [Finset.pair_comm] at u
  unfold Commute SemiconjBy
  simpa [a, h.symm] using u.unique v

end Sheet

end OAI.NumberTheory.Langlands.BlochKato.Price.Counter
