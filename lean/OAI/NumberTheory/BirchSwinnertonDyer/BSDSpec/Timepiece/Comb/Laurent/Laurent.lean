module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Orbit

/-!
# Laurent coordinates and division by the difference
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb

open _root_.CategoryTheory CategoryTheory BSD.SharedCat BSD.P3.Radial Filter
open scoped Classical

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C] [Length C] {X : C}
variable {I : Type} [Fintype I]

namespace Laurent

omit [Length C] [Fintype I]

/-- Slot inputs in this section lie in a subgroup;
the entire calculation is additive. -/
abbrev Space (I : Type) (X : C) := AddSubgroup (Series I X)

/-- Operator preserves the subgroup. -/
def Stable (A : Space I X) (z : LM I (End X)) : Prop :=
  ∀ ⦃x⦄, x ∈ A → z.act x ∈ A

variable {A B : Space I X} {z : LM I (End X)}

lemma Stable.one : Stable A 1 := fun _ h => by simpa

lemma Stable.mul {y} (h : Stable A z) (k : Stable A y) : Stable A (z*y) := by
  intro _ hx
  rw [LM.act_mul]
  exact h (k hx)

lemma Stable.pow (h : Stable A z) (d : ℕ) : Stable A (z^d) := by
  induction d with
  | zero => rw [pow_zero]; exact .one
  | succ d ih => rw [pow_succ]; exact ih.mul h

lemma Stable.orbitSum (h : Stable A z) {d} {g : Fin d → Series I X}
    (hg : ∀ i, g i ∈ A) : orbitSum z g ∈ A :=
  A.sum_mem fun i _ => h.pow _ (hg i)

/-- Division with remainder: A is B direct sum zA, with z injective there. -/
structure Division (A B : Space I X) (z : LM I (End X)) : Prop where
  le : B ≤ A
  stable : Stable A z
  split {x} : x ∈ A → ∃ b ∈ B, ∃ y ∈ A, x = b + z.act y
  direct {x} : x ∈ A → z.act x ∈ B → x = 0

/-- Polynomial expansion modulo z to a power. -/
lemma Division.expand (h : Division A B z) {x} (hx : x ∈ A) (d : ℕ) :
    ∃ g : Fin d → Series I X, (∀ i, g i ∈ B) ∧ ∃ y ∈ A, x = orbitSum z g + (z^d).act y := by
  induction d generalizing x with
  | zero =>
    exact ⟨fun _ => 0, fun _ => B.zero_mem, x, hx, by simp [orbitSum_nil]⟩
  | succ d ih =>
    obtain ⟨b, hb, w, hw, rfl⟩ := h.split hx
    obtain ⟨g, hg, y, hy, rfl⟩ := ih hw
    refine ⟨Fin.cons b g, Fin.cases (by simpa) (by simpa), y, hy, ?_⟩
    rw [orbitSum_cons, pow_succ', LM.act_mul, map_add, add_assoc]

/--
Laurent polynomials with coefficients in B, the Laurent variable acting by
1 + z.
-/
structure Coordinates (A B : Space I X) (z : LM I (End X)) where
  /-- Coefficient extractors. -/
  coef : ℤ → LM I (End X)
  /-- Laurent monomials to apply to coefficients. -/
  term : ℤ → LM I (End X)
  zero : term 0 = 1
  stable : Stable A z
  shift (i) {x} : x ∈ A →
    (coef i).act (z.act x) = (coef (i-1)).act x - (coef i).act x
  mem_coef {x} : x ∈ A → ∀ i, (coef i).act x ∈ B
  finite {x} : x ∈ A → {i | (coef i).act x ≠ 0}.Finite
  detect {x} : x ∈ A → (∀ i, (coef i).act x = 0) → x = 0
  mem_term {b} : b ∈ B → ∀ i, (term i).act b ∈ A
  single {b} : b ∈ B → ∀ i j, (coef i).act ((term j).act b) = if i = j then b else 0

namespace Coordinates

variable (c : Coordinates A B z) {x y b : Series I X}

include c

lemma le : B ≤ A := fun b h => by simpa [c.zero] using c.mem_term h 0

lemma base (hb : b ∈ B) (i) : (c.coef i).act b = if i = 0 then b else 0 := by
  simpa [c.zero] using c.single hb i 0

lemma ext (hx : x ∈ A) (hy : y ∈ A)
    (h : ∀ i, (c.coef i).act x = (c.coef i).act y) :
    x = y :=
  sub_eq_zero.mp (c.detect (A.sub_mem hx hy) fun i => by rw [map_sub, h, sub_self])

/-- Coefficients of a Laurent expansion. -/
lemma coef_sum (g : ℤ → Series I X) (hg : ∀ i, g i ∈ B) (s : Finset ℤ) (j : ℤ) :
    (c.coef j).act (∑ i ∈ s, (c.term i).act (g i)) = if j ∈ s then g j else 0 := by
  simp only [map_sum, c.single (hg _), Finset.sum_ite_eq]

/-- Every input has a Laurent expansion. -/
lemma resolve (hx : x ∈ A) :
    ∃ s : Finset ℤ, x = ∑ i ∈ s, (c.term i).act ((c.coef i).act x) := by
  refine ⟨(c.finite hx).toFinset, c.ext hx ?_ ?_⟩
  · exact A.sum_mem fun i _ => c.mem_term (c.mem_coef hx i) i
  · intro j
    rw [c.coef_sum _ (c.mem_coef hx)]
    simp

lemma term_step (hb : b ∈ B) (i) :
    (c.term (i+1)).act b - (c.term i).act b = z.act ((c.term i).act b) := by
  apply c.ext (A.sub_mem (c.mem_term hb _) (c.mem_term hb _)) (c.stable (c.mem_term hb _))
  intro j
  rw [map_sub, c.shift _ (c.mem_term hb _), c.single hb, c.single hb, c.single hb]
  simp only [sub_eq_iff_eq_add (a := j)]

/-- Modulo z, Laurent monomials reduce to constants. -/
lemma span (S : Space I X) (base : B ≤ S) (zh : ∀ y ∈ A, z.act y ∈ S) :
    A ≤ S := by
  have inc (b) (hb : b ∈ B) (i) :
      (c.term (i+1)).act b ∈ S ↔ (c.term i).act b ∈ S := by
    rw [sub_eq_iff_eq_add.mp (c.term_step hb i)]
    exact S.add_mem_cancel_left (zh _ (c.mem_term hb i))
  have mon (b) (hb : b ∈ B) (i) : (c.term i).act b ∈ S := by
    induction i using Int.induction_on with
    | zero => simpa [c.zero] using base hb
    | succ _ ih => simpa only [inc b hb]
    | pred _ ih => exact (inc b hb _).mp (by simpa)
  intro x hx
  obtain ⟨s, eq⟩ := c.resolve hx
  exact eq.symm ▸ S.sum_mem (fun i _ => mon _ (c.mem_coef hx i) i)

/-- Only the first d coefficients. -/
def First (d : ℕ) (x : Series I X) : Prop :=
  ∀ i : ℤ, (c.coef i).act x ≠ 0 → 0 ≤ i ∧ i < d

lemma first_zero (hx : x ∈ A) (h : c.First 0 x) : x = 0 :=
  c.detect hx fun i => by by_contra ne; obtain ⟨_, _⟩ := h i ne; omega

lemma first_const (hb : b ∈ B) (d : ℕ) : c.First (d+1) b := by
  intro i ne
  rw [c.base hb] at ne
  split at ne
  · omega
  · exact absurd rfl ne

/-- Multiplication by variable-minus-one can't hide either extremal term. -/
lemma contract (hx : x ∈ A) {d : ℕ} (h : c.First (d+1) (z.act x)) :
    c.First d x := by
  intro i hi
  let S := (c.finite hx).toFinset
  have mem j : j ∈ S ↔ (c.coef j).act x ≠ 0 := by simp [S]
  have iS := (mem i).mpr hi
  have ne : S.Nonempty := ⟨i, iS⟩
  constructor
  · let j := S.min' ne
    have zero : (c.coef (j-1)).act x = 0 := by
      by_contra nz
      have : j ≤ j-1 := S.min'_le _ ((mem _).mpr nz)
      omega
    apply le_trans _ (S.min'_le _ iS)
    refine (h j ?_).1
    rw [c.shift _ hx, zero, zero_sub, neg_ne_zero]
    exact (mem _).mp (S.min'_mem ne)
  · let j := S.max' ne
    have zero : (c.coef (j+1)).act x = 0 := by
      by_contra nz
      have : j+1 ≤ j := S.le_max' _ ((mem _).mpr nz)
      omega
    have nz : (c.coef (j+1)).act (z.act x) ≠ 0 := by
      rw [c.shift _ hx, zero, sub_zero, add_sub_cancel_right]
      exact (mem _).mp (S.max'_mem ne)
    have lt := (h (j+1) nz).2
    have le : i ≤ j := S.le_max' _ iS
    omega

lemma division : Division A B z where
  le := c.le
  stable := c.stable
  split hx := by
    let Z := A.map z.act.toAddMonoidHom
    have incl : Z ≤ B ⊔ Z := le_sup_right
    have h := c.span (B ⊔ Z) le_sup_left (fun y hy => incl ⟨y, hy, rfl⟩)
    obtain ⟨b, hb, _, ⟨y, hy, rfl⟩, eq⟩ := AddSubgroup.mem_sup.mp (h hx)
    exact ⟨b, hb, y, hy, eq.symm⟩
  direct hx h := c.first_zero hx (c.contract hx (c.first_const h 0))

/-- Triangular expansion through degree d-1 in variable-minus-one. -/
lemma expand (hx : x ∈ A) {d : ℕ} (h : c.First d x) :
    ∃ g : Fin d → Series I X, (∀ i, g i ∈ B) ∧ orbitSum z g = x := by
  induction d generalizing x with
  | zero =>
    exact ⟨fun _ => 0, fun _ => B.zero_mem, by rw [orbitSum_nil, c.first_zero hx h]⟩
  | succ d ih =>
    obtain ⟨b, hb, y, hy, rfl⟩ := c.division.split hx
    have k : c.First d y := by
      apply c.contract hy
      intro i ne
      by_cases zero : (c.coef i).act b = 0
      · exact h i (by rwa [map_add, zero, zero_add])
      · exact c.first_const hb d i zero
    obtain ⟨g, hg, e⟩ := ih hy k
    exact ⟨Fin.cons b g, Fin.cases (by simpa) (by simpa), by rw [orbitSum_cons, e]⟩

end Coordinates
end Laurent
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
