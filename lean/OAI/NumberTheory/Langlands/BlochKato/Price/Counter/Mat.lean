module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Counter.Cells
public import Mathlib.Algebra.Algebra.NonUnitalSubalgebra

/-!
# Finitary matrices acting on finitely-supported columns

The nonunital algebra of matrices supported on finitely many entries.
Constructed as a subalgebra of endomorphisms of column vectors for simple
tensor-action calculations.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price.Counter

abbrev Vec (O : Type) [Zero O] := ℕ →₀ O

open scoped Classical
variable {O : Type} [CommRing O]

def Finitary (f : Module.End O (Vec O)) : Prop :=
  ∃ p : Finset ℕ, ∀ i ∉ p, f (cell i) = 0

lemma Finitary.mulLeft (a : Module.End O (Vec O)) {b} (h : Finitary b) :
    Finitary (a * b) := by
  obtain ⟨p,h⟩ := h
  exact ⟨p, fun i hi => by simp [h i hi]⟩

def finitary (O : Type) [CommRing O] :
    NonUnitalSubalgebra O (Module.End O (Vec O)) where
  carrier := {f | Finitary f}
  zero_mem' := ⟨∅, by simp⟩
  add_mem' := by
    rintro a b ⟨p,h⟩ ⟨q,g⟩
    refine ⟨p ∪ q, fun i hi => ?_⟩
    rw [Finset.mem_union, not_or] at hi
    simp [h i hi.1, g i hi.2]
  smul_mem' := by
    rintro r a ⟨p,h⟩
    exact ⟨p,fun i hi => by simp [h i hi]⟩
  mul_mem' _ := Finitary.mulLeft _

def Mat (O : Type) [CommRing O] := ↥(finitary O)

namespace Mat

instance : NonUnitalRing (Mat O) :=
  (inferInstance : NonUnitalRing
    (NonUnitalSubalgebra.toNonUnitalSubring (A := Module.End O (Vec O)) (finitary O)))

instance : Module O (Mat O) :=
  (inferInstance : Module O (finitary O))

instance : IsScalarTower O (Mat O) (Mat O) :=
  (inferInstance : IsScalarTower O (finitary O) (finitary O))

instance : SMulCommClass O (Mat O) (Mat O) :=
  (inferInstance : SMulCommClass O (finitary O) (finitary O))

/-- Action on columns. -/
def run : Mat O →ₗ[O] Module.End O (Vec O) :=
  (finitary O).toSubmodule.subtype

lemma ext_run {a b : Mat O} (h : ∀ x, run a x = run b x) : a = b :=
  Subtype.ext (LinearMap.ext h)

lemma ext_cell {a b : Mat O} (h : ∀ i, run a (cell i) = run b (cell i)) : a = b :=
  Subtype.ext (cells_ext h)

@[simp] lemma run_mul (a b : Mat O) (x) :
    run (a*b) x = run a (run b x) := rfl

def ofColumns (v : ℕ → Vec O) (hv : ∃ p : Finset ℕ, ∀ i ∉ p, v i = 0) : Mat O :=
  ⟨Finsupp.linearCombination O v, by
    obtain ⟨p,h⟩ := hv
    exact ⟨p,fun i hi => by simpa using h i hi⟩⟩

@[simp] lemma run_ofColumns (v : ℕ → Vec O) (hv i) :
    run (ofColumns v hv) (cell i) = v i := on_cell _ _

/-- Matrix unit. -/
def piece (j i : ℕ) : Mat O :=
  ofColumns (fun l => if i = l then cell j else 0)
    ⟨{i}, fun l h => ite_eq_right (by simpa [eq_comm] using h)⟩

lemma piece_cell (j i l) :
    run (piece j i : Mat O) (cell l) = if i = l then cell j else 0 :=
  run_ofColumns _ _ _

lemma run_piece (j i) (x : Vec O) : run (piece j i) x = x i • cell j := by
  induction x using cells_induction with
  | zero => simp
  | add x y h g => simp [h,g,add_smul]
  | smul r x h => simp [h,mul_smul]
  | basis l => by_cases h : i = l <;> simp [piece_cell, cell_apply, h, Ne.symm]

lemma piece_mul (j i k l) :
    (piece j i : Mat O) * piece k l = if i = k then piece j l else 0 := by
  apply ext_cell
  intro m
  by_cases lm : l = m <;> by_cases ik : i = k <;>
    simp [piece_cell, ik, lm]

/-- A finite set containing all occupied rows and columns. -/
def Fits (p : Finset ℕ) (a : Mat O) : Prop :=
  ∀ j i, run a (cell i) j ≠ 0 → j ∈ p ∧ i ∈ p

lemma Fits.mono {p q} {a : Mat O} (h : Fits p a) (hp : p ⊆ q) : Fits q a :=
  fun j i ne => ⟨hp (h j i ne).1,hp (h j i ne).2⟩

lemma exists_fits (a : Mat O) : ∃ p, Fits p a := by
  obtain ⟨p,h⟩ : Finitary (run a) := a.2
  refine ⟨p ∪ p.biUnion fun i => (run a (cell i)).support, fun j i ne => ?_⟩
  have ip : i ∈ p := by
    by_contra hi
    exact ne (by rw [h i hi]; rfl)
  exact ⟨Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨i, ip, Finsupp.mem_support_iff.mpr ne⟩), Finset.mem_union_left _ ip⟩

lemma exists_entries (a : Mat O) :
    ∃ b : ℕ × ℕ →₀ O, ∀ j i, run a (cell i) j = b (j,i) := by
  obtain ⟨p,h⟩ := exists_fits a
  refine ⟨Finsupp.onFinset (p ×ˢ p) (fun ij => run a (cell ij.2) ij.1) ?_,
    fun _ _ => rfl⟩
  exact fun _ ne => Finset.mem_product.mpr (h _ _ ne)

/-- Build a matrix from explicit entries. -/
def fromEntries : (ℕ × ℕ →₀ O) →ₗ[O] Mat O :=
  Finsupp.linearCombination O (fun ij => piece ij.1 ij.2)

lemma fromEntries_cell (j i) :
    fromEntries (cell (j,i)) = (piece j i : Mat O) := by
  unfold fromEntries
  rw [on_cell]

lemma run_fromEntries (b : ℕ × ℕ →₀ O) (j i) :
    run (fromEntries b) (cell i) j = b (j,i) := by
  induction b using cells_induction with
  | zero => simp
  | add _ _ h g => simp [h,g]
  | smul _ _ h => simp [h]
  | basis ij =>
    obtain ⟨k,l⟩ := ij
    by_cases h : l = i <;> simp [fromEntries_cell, piece_cell, cell_apply, h]


lemma fromEntries_surj (a : Mat O) : ∃ b, fromEntries b = a := by
  obtain ⟨b,h⟩ := exists_entries a
  refine ⟨b, ext_cell (fun i => Finsupp.ext (fun j => ?_))⟩
  rw [h, run_fromEntries]

lemma induction {motive : Mat O → Prop} (a : Mat O)
    (zero : motive 0)
    (add : ∀ a b, motive a → motive b → motive (a+b))
    (smul : ∀ (r : O) a, motive a → motive (r • a))
    (unit : ∀ j i, motive (piece j i)) :
    motive a := by
  obtain ⟨b,rfl⟩ := fromEntries_surj a
  induction b using cells_induction with
  | zero => simpa using zero
  | add _ _ h g => simpa using add _ _ h g
  | smul r _ h => simpa using smul r _ h
  | basis ij =>
    obtain ⟨j,i⟩ := ij
    simpa only [fromEntries_cell] using unit j i

/-- Postcompose by an arbitrary endomorphism. -/
def post (f : Module.End O (Vec O)) : Module.End O (Mat O) where
  toFun a := ⟨f * run a, Finitary.mulLeft _ a.2⟩
  map_add' a b := Subtype.ext (mul_add f (run a) (run b))
  map_smul' r a := Subtype.ext (mul_smul_comm r f (run a))

@[simp] lemma run_post (f) (a : Mat O) (x) :
    run (post f a) x = f (run a x) := rfl

/-- Finite coordinate projectors. -/
def Obj (a : Mat O) : Prop :=
  ∀ i, run a (cell i) = cell i ∨ run a (cell i) = 0

lemma obj_zero : Obj (0 : Mat O) := fun _ => .inr (by simp)

lemma Obj.idem {a : Mat O} (ha : Obj a) : a * a = a := by
  apply ext_cell
  intro i
  rcases ha i with h|h <;> simp [h]

lemma Obj.add {a b : Mat O} (ha : Obj a) (hb : Obj b) (h : a*b = 0) :
    Obj (a+b) := by
  intro i
  rcases hb i with g|g
  · left
    have : run a (cell i) = 0 := by
      rw [← g, ← run_mul, h]; simp
    simp [this,g]
  simpa [g] using ha i

lemma obj_piece (i) : Obj (piece i i : Mat O) := by
  intro j
  by_cases h : i = j <;> simp [piece_cell,h]

def mask (p : Finset ℕ) : Mat O :=
  ofColumns (fun i => if i ∈ p then cell i else 0) ⟨p,fun _ h => ite_eq_right h⟩

lemma mask_cell (p) (i) :
    run (mask p : Mat O) (cell i) = if i ∈ p then cell i else 0 := run_ofColumns _ _ _

lemma obj_mask (p) : Obj (mask p : Mat O) := by
  intro i
  rw [mask_cell]
  split <;> simp

lemma run_mask (p) (x : Vec O) (i) :
    run (mask p) x i = if i ∈ p then x i else 0 := by
  induction x using cells_induction with
  | zero => simp
  | add _ _ h g => by_cases hi : i ∈ p <;> simp [h,g,hi]
  | smul _ _ h => by_cases hi : i ∈ p <;> simp [h,hi]
  | basis j =>
    by_cases h : j = i
    · subst j; by_cases hi : i ∈ p <;> simp [mask_cell,hi]
    by_cases hj : j ∈ p <;> simp [mask_cell,hj,cell_apply,h]

lemma Fits.units {p} {a : Mat O} (h : Fits p a) :
    mask p * a = a ∧ a * mask p = a := by
  constructor
  · apply ext_cell
    intro i
    ext j
    rw [run_mul, run_mask]
    split
    · rfl
    · exact (not_ne_iff.mp (fun ne => ‹j ∉ p› (h _ _ ne).1)).symm
  · apply ext_cell
    intro i
    rw [run_mul, mask_cell]
    split
    · rfl
    · rw [map_zero]
      exact (Finsupp.ext (fun j =>
        not_ne_iff.mp (fun ne => ‹i ∉ p› (h _ _ ne).2))).symm

lemma units (a b : Mat O) :
    ∃ c, Obj c ∧ (c*a=a ∧ a*c=a) ∧ c*b=b ∧ b*c=b := by
  obtain ⟨p,h⟩ := exists_fits a
  obtain ⟨q,g⟩ := exists_fits b
  exact ⟨_,obj_mask (p ∪ q), (h.mono Finset.subset_union_left).units,
    (g.mono Finset.subset_union_right).units⟩

end Mat

end OAI.NumberTheory.Langlands.BlochKato.Price.Counter
