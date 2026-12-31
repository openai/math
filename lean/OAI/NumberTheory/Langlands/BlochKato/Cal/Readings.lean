module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Matrix readings and complementation

Input registers are indexed by `m`. Hot directions correspond to surjections (a matrix of rows);
cold directions to injections (a matrix of columns). A dual pair satisfies "columns span
the kernel of the rows". In our two applications (complex numbers and finite words) this
kernel equality only needs an inclusion thanks to dimensions.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal

open Matrix Function

variable {m n p : Type} {R : Type*}

/-- Full row rank, as a linear operation. -/
def On (A : Matrix n m R) [Fintype m] [CommRing R] : Prop :=
  Surjective A.mulVec

/-- Full column rank, as a linear operation. -/
def Into (B : Matrix m p R) [Fintype p] [CommRing R] : Prop :=
  Injective B.mulVec

variable [CommRing R]

/-- Graph row `(x,y) ↦ y - A x`. -/
def graph [DecidableEq n] (A : Matrix n m R) : Matrix n (m ⊕ n) R :=
  fromCols (-A) 1

/-- Graph column `x ↦ (x, A x)`. -/
def cgraph [DecidableEq m] (A : Matrix n m R) : Matrix (m ⊕ n) m R :=
  fromRows 1 A

variable [Fintype m] [Fintype n] [Fintype p]

/-- Full-rank complement. -/
structure Complement (A : Matrix n m R) (B : Matrix m p R) : Prop where
  onto : On A
  into : Into B
  dim : Fintype.card n + Fintype.card p = Fintype.card m
  mul : A * B = 0

lemma On.of_right [DecidableEq n] {A : Matrix n m R} (B : Matrix m n R)
    (h : A * B = 1) : On A :=
  fun y ↦ ⟨B *ᵥ y, by rw [mulVec_mulVec, h, one_mulVec]⟩

lemma Into.of_left [DecidableEq n] {B : Matrix m n R} (A : Matrix n m R)
    (h : A * B = 1) : Into B := by
  intro y z hyz
  simpa only [mulVec_mulVec, h, one_mulVec] using congrArg A.mulVec hyz

lemma on_one [DecidableEq m] : On (1 : Matrix m m R) :=
  On.of_right 1 (Matrix.one_mul _)

lemma into_one [DecidableEq m] : Into (1 : Matrix m m R) :=
  Into.of_left 1 (Matrix.one_mul _)

lemma on_graph [DecidableEq n] (A : Matrix n m R) : On (graph A) := by
  refine On.of_right (fromRows 0 1) ?_
  rw [graph, fromCols_mul_fromRows, Matrix.mul_zero, Matrix.one_mul, zero_add]

omit [Fintype n] in
lemma into_cgraph [DecidableEq m] (A : Matrix n m R) : Into (cgraph A) := by
  intro x y h
  ext j
  simpa only [cgraph, fromRows_mulVec, Sum.elim_inl, one_mulVec] using congrFun h (.inl j)

lemma graph_complement [DecidableEq m] [DecidableEq n] (A : Matrix n m R) :
    Complement (graph A) (cgraph A) where
  onto := on_graph A
  into := into_cgraph A
  dim := by rw [Fintype.card_sum, add_comm]
  mul := by rw [graph, cgraph, fromCols_mul_fromRows, Matrix.mul_one, Matrix.one_mul,
    neg_add_cancel]

end OAI.NumberTheory.Langlands.BlochKato.Cal

/-!
## Physical and complex graphs: matrix calculations for composition

Both matrix calculations below take place on the inputs `(x,z,y)`, in this order:
* stack the rows `y-Ax`, `z-By`; their kernel is the column `(x,BAx,Ax)`;
* stack that column with a fresh column into `y`; these give the kernel of `z-BAx`.

Thus if row and column incidence are dual and each can be stacked (with unused variables
added or removed freely), incident graphs compose.
-/

namespace OAI.NumberTheory.Langlands.BlochKato.Cal

open Matrix

variable {R : Type*} [CommRing R]
variable {m n p : Type}
variable [Fintype m] [Fintype n] [Fintype p]
variable [DecidableEq m] [DecidableEq n] [DecidableEq p]

/-- Joint column in the composition calculation. -/
def joint (B : Matrix p n R) (A : Matrix n m R) : Matrix ((m ⊕ p) ⊕ n) m R :=
  fromRows (cgraph (B * A)) A

theorem stackRows_complement (B : Matrix p n R) (A : Matrix n m R) :
    Complement (fromRows (fromCols (fromCols (-A) 0) 1) (fromCols (fromCols 0 1) (-B)))
      (joint B A) := by
  unfold joint cgraph
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- lifts of (y,z) are (0,z+By,y)
    refine On.of_right
      (fromCols (fromRows (fromRows 0 B) 1) (fromRows (fromRows 0 1) 0)) ?_
    rw [fromRows_mul_fromCols]
    simp [fromCols_mul_fromRows]

  · refine Into.of_left (fromCols (fromCols 1 0) 0) ?_
    simp [fromCols_mul_fromRows]
  · simp only [Fintype.card_sum]; omega
  · rw [fromRows_mul]
    simp [fromCols_mul_fromRows]

theorem stackCols_complement (B : Matrix p n R) (A : Matrix n m R) :
    Complement (fromCols (graph (B * A)) 0)
      (fromCols (joint B A) (fromRows 0 (1 : Matrix n n R))) := by
  unfold joint cgraph graph
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine On.of_right (fromRows (fromRows 0 1) 0) ?_
    simp [fromCols_mul_fromRows]
  · -- recover inputs (x,y) by reading x and y−Ax
    refine Into.of_left
      (fromRows (fromCols (fromCols 1 0) 0) (fromCols (fromCols (-A) 0) 1)) ?_
    rw [fromRows_mul_fromCols]
    simp [fromCols_mul_fromRows]
  · simp only [Fintype.card_sum]; omega
  · rw [mul_fromCols]
    simp [fromCols_mul_fromRows]

end OAI.NumberTheory.Langlands.BlochKato.Cal

/-!
## Product coordinates for readings

Surjective readings on word tuples split as product projections, not necessarily linearly.
Likewise an injective column: translating by its image is translation in one factor of
a product. For complementary readings the splittings can be simultaneous.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal

open Function

variable {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]

private theorem prodExact (f : X →+ Y) (g : Z →+ X) (hf : Surjective f) (hg : Injective g)
    (hfg : ∀ z, f (g z) = 0)
    (surj : (∀ x, f x = 0 → x ∈ Set.range g) ∨
      (∀ j : Y × Z → X, Injective j → Surjective j)) :
    ∃ e : X ≃ Y × Z, (∀ x, (e x).1 = f x) ∧ (∀ x z, e (x + g z) = ((e x).1,(e x).2 + z)) := by
  choose s hs using hf
  let j (p : Y × Z) := s p.1 + g p.2
  have hp (p) : f (j p) = p.1 := by
    simp [j, hs, hfg]
  have hij : Injective j := by
    rintro ⟨y, z⟩ ⟨y', z'⟩ h
    have : y = y' := by simpa only [hp] using congrArg f h
    subst y'
    exact Prod.ext rfl (hg (add_left_cancel h))

  have hsj : Surjective j := by
    rcases surj with ex|h
    · intro x
      obtain ⟨z,hz⟩ := ex (x - s (f x)) (by rw [map_sub, hs, sub_self])
      refine ⟨(f x,z), ?_⟩
      simp [j, hz]
    · exact h j hij
  let e := (Equiv.ofBijective j ⟨hij, hsj⟩).symm
  have he (x) : j (e x) = x := e.symm_apply_apply x
  refine ⟨e, fun x ↦ ?_, fun x z ↦ ?_⟩
  · rw [← hp, he]
  · apply hij
    rw [he]
    calc
      x + g z = j (e x) + g z := by rw [he]
      _ = _ := by simp [j, add_assoc]

open Matrix
variable {m n p R : Type} [Fintype m] [Fintype n] [Fintype p] [CommRing R] [Finite R]

private def matAddHom (A : Matrix n m R) : (m → R) →+ (n → R) where
  toFun := A.mulVec
  map_zero' := mulVec_zero _
  map_add' := mulVec_add _

lemma Complement.equiv {A : Matrix n m R} {B : Matrix m p R} (h : Complement A B) :
    ∃ e : (m → R) ≃ (n → R) × (p → R), (∀ x, (e x).1 = A *ᵥ x) ∧
      (∀ x z, e (x + B *ᵥ z) = ((e x).1,(e x).2 + z)) := by
  refine prodExact (matAddHom A) (matAddHom B) h.onto h.into ?_ (Or.inr ?_)
  · intro z
    change A *ᵥ B *ᵥ z = 0
    rw [mulVec_mulVec, h.mul, zero_mulVec]
  · let f : n ⊕ p ≃ m := Fintype.equivOfCardEq (by rw [Fintype.card_sum, h.dim])
    intro j
    apply (Finite.injective_iff_surjective_of_equiv _).mp
    exact (Equiv.sumArrowEquivProdArrow ..).symm.trans (Equiv.arrowCongr f (Equiv.refl _))

omit [Fintype n] in
lemma On.equiv {A : Matrix n m R} (h : On A) :
    ∃ (Z : Type) (_ : Finite Z) (_ : Nonempty Z) (e : (m → R) ≃ (n → R) × Z),
      ∀ x, (e x).1 = A *ᵥ x := by
  let f := matAddHom A
  obtain ⟨e, he, -⟩ := prodExact f f.ker.subtype h Subtype.val_injective
    (fun x ↦ x.property) (.inl fun x hx ↦ ⟨⟨x,hx⟩,rfl⟩)
  exact ⟨_, inferInstance, inferInstance, e, he⟩

lemma Into.equiv {B : Matrix m p R} (h : Into B) :
    ∃ (Y : Type) (_ : Finite Y) (_ : Nonempty Y) (e : (m → R) ≃ Y × (p → R)),
      ∀ x z, e (x + B *ᵥ z) = ((e x).1,(e x).2 + z) := by
  let g := matAddHom B
  obtain ⟨e, -, he⟩ := prodExact (QuotientAddGroup.mk' g.range) g
    (QuotientAddGroup.mk'_surjective _) h
    (fun z ↦ (QuotientAddGroup.eq_zero_iff _).mpr ⟨z,rfl⟩)
    (.inl fun x ↦ (QuotientAddGroup.eq_zero_iff x).mp)
  exact ⟨_, Finite.of_surjective _ (QuotientAddGroup.mk'_surjective _), inferInstance, e, he⟩

end OAI.NumberTheory.Langlands.BlochKato.Cal
