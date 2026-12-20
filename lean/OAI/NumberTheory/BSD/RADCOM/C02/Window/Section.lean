module
public import OAI.NumberTheory.BSD.RADCOM.C02.Window.Wire

/-!
# Wiring sections

A section fits between injections of source and target slot types. It
says the big wire restricts on those slots to the little wire and has
zero cross-terms to or from the complement. In particular, it is
compatible with both inclusions and projections.

We also introduce partitions of slots (`Divides`). We allow a
large possibly infinite index type with empty parts.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C02

variable {P : Type*} {I J : P → Type} {ι κ : Type}

structure Divides (e : ∀ p : P, I p → ι) : Prop where
  inj (p) : Function.Injective (e p)
  eq {p q : P} {i j} : e p i = e q j → p = q
  cover (i) : ∃ p j, e p j = i

namespace Divides
variable {e : ∀ p : P, I p → ι} (h : Divides e)
include h

def equiv : (Σ p, I p) ≃ ι := Equiv.ofBijective (fun x => e x.1 x.2)
  ⟨by
    rintro ⟨p,i⟩ ⟨q,j⟩ w
    obtain rfl : p = q := h.eq w
    obtain rfl : i = j := h.inj p w
    rfl, by
    intro i
    obtain ⟨p,j,rfl⟩ := h.cover i
    exact ⟨⟨p,j⟩, rfl⟩⟩

lemma finite [Finite ι] : {p : P | Nonempty (I p)}.Finite := by
  let f (p : {p : P | Nonempty (I p)}) := e p.1 (Classical.choice p.2)
  exact @Set.toFinite _ _ (Finite.of_injective f (fun _ _ w => Subtype.ext (h.eq w)))

def live [Finite ι] : Finset P := h.finite.toFinset

@[simp] lemma mem_live [Finite ι] (p) : p ∈ h.live ↔ Nonempty (I p) := by simp [live]

lemma restrict (s : Set P) (hs : ∀ p, Nonempty (I p) → p ∈ s) :
    Divides (fun p : s => e p.1) where
  inj _ := h.inj _
  eq w := Subtype.ext (h.eq w)
  cover i := by
    obtain ⟨p,j,rfl⟩ := h.cover i
    exact ⟨⟨p,hs p ⟨j⟩⟩, j, rfl⟩

lemma exists_stitch (X : Type*) (d : ∀ p, I p → X) :
    ∃ f : ι → X, ∀ p i, f (e p i) = d p i := by
  let g (x : Σ p, I p) := d x.1 x.2
  exact ⟨fun i => g (h.equiv.symm i), fun p i =>
    congrArg g (h.equiv.symm_apply_apply ⟨p,i⟩)⟩

lemma exists_equiv {f : ∀ p : P, J p → κ} (k : Divides f) (d : ∀ p, I p ≃ J p) :
    ∃ g : ι ≃ κ, ∀ p i, g (e p i) = f p (d p i) := by
  let u := Equiv.sigmaCongrRight d
  exact ⟨h.equiv.symm.trans (u.trans k.equiv), fun p i =>
    congrArg (u.trans k.equiv) (h.equiv.symm_apply_apply ⟨p,i⟩)⟩

end Divides

namespace Wire
open OAI.NumberTheory.HeckeWeil.G

variable {F : Frame} {A B C : F} {τ υ ι' κ' τ' υ' : Type}
variable [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']

structure Section (e : ι → ι') (f : κ → κ') (x : Wire A ι κ) (y : Wire A ι' κ') : Prop where
  col : y * fwd A e = fwd A f * x
  row : back A f * y = x * back A e

namespace Section
variable {e : ι → ι'} {f : κ → κ'} {x : Wire A ι κ} {y : Wire A ι' κ'}
variable [Fintype τ] [Fintype υ] [Fintype τ'] [Fintype υ']

lemma trans {e' : ι' → τ} {f' : κ' → υ} {z : Wire A τ υ}
    (h : Section e f x y) (k : Section e' f' y z) :
    Section (fun i => e' (e i)) (fun j => f' (f j)) x z where
  col := by rw [← fwd_comp e e', ← fwd_comp f f', ← Matrix.mul_assoc, k.col,
    Matrix.mul_assoc, h.col, ← Matrix.mul_assoc]
  row := by rw [← back_comp f f', ← back_comp e e', Matrix.mul_assoc, k.row,
    ← Matrix.mul_assoc, h.row, Matrix.mul_assoc]

lemma add {x' : Wire A ι κ} {y' : Wire A ι' κ'}
    (h : Section e f x y) (k : Section e f x' y') :
    Section e f (x + x') (y + y') where
  col := by rw [Matrix.add_mul, h.col, k.col, Matrix.mul_add]
  row := by rw [Matrix.mul_add, h.row, k.row, Matrix.add_mul]

lemma one [DecidableEq ι] [DecidableEq ι'] : Section (A := A) e e 1 1 :=
  ⟨by simp, by simp⟩

lemma mul {d : τ → τ'} {s : Wire A τ ι} {t : Wire A τ' ι'}
    (h : Section e f x y) (k : Section d e s t) :
    Section d f (x * s) (y * t) where
  col := by rw [Matrix.mul_assoc, k.col, ← Matrix.mul_assoc, h.col, Matrix.mul_assoc]
  row := by rw [← Matrix.mul_assoc, h.row, Matrix.mul_assoc, k.row, ← Matrix.mul_assoc]

lemma refl (x : Wire A ι κ) : Section id id x x := by
  classical
  constructor
  · rw [fwd_id, fwd_id]; simp
  · simp [back, fwd_id]

lemma column (h : Section e f x y) (i : ι) (j : κ') :
    y j (e i) = (fwd A f * x) j i := by rw [← h.col, mul_fwd]

/-- Extensionality test at a column, by a matching pair of sections. -/
lemma test {z : Wire A ι' κ'} (h : Section e f x y) (k : Section e f x z)
    (i : ι) (j : κ') : y j (e i) = z j (e i) :=
  (h.column i j).trans (k.column i j).symm

end Section

omit [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] in
lemma tensor_fwd (z : A ▣ B ⟶ᵍ C) (e : ι → ι') (f : κ → κ') :
    tensor z (fwd A e) (fwd B f) = fwd C (Prod.map e f) := by
  simp [fwd, tensor_line]
  rfl

omit [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] in
lemma tensor_back (z : A ▣ B ⟶ᵍ C) (e : ι → ι') (f : κ → κ') :
    tensor z (back A e) (back B f) = back C (Prod.map e f) :=
  congrArg Matrix.transpose (tensor_fwd z e f)

lemma Section.tensor [Fintype τ] [Fintype υ] [Fintype τ'] [Fintype υ']
    (z : A ▣ B ⟶ᵍ C) {x : Wire A ι κ} {y : Wire A ι' κ'}
    {s : Wire B τ υ} {t : Wire B τ' υ'} {a b c d}
    (h : Section a b x y) (k : Section c d s t) :
    Section (Prod.map a c) (Prod.map b d) (tensor z x s) (tensor z y t) where
  col := by rw [← tensor_fwd z, ← tensor_mul, h.col, k.col, tensor_mul, tensor_fwd]
  row := by rw [← tensor_back z, ← tensor_mul, h.row, k.row, tensor_mul, tensor_back]

omit [Fintype ι] [Fintype κ] in
lemma back_fwd_disjoint [Fintype τ] (e : ι → τ) (f : κ → τ)
    (h : ∀ i j, e i ≠ f j) :
    back A e * fwd A f = 0 := by
  classical
  ext i j : 1
  rw [back_mul, fwd_apply, ite_eq_right (h i j), Matrix.zero_apply]

section pack

variable [∀ p, Fintype (I p)] [∀ p, Fintype (J p)]
  {e : ∀ p, I p → ι} {f : ∀ p, J p → κ}
  (he : Divides e) (hf : Divides f)

omit [∀ p, Fintype (I p)] [Fintype κ] in
lemma eq_of_cover (he : Divides e) (x y : Wire A ι κ)
    (h : ∀ p, x * fwd A (e p) = y * fwd A (e p)) :
    x = y := by
  ext j i : 1
  obtain ⟨p,i,rfl⟩ := he.cover i
  rw [← mul_fwd x (e p), h, mul_fwd]

include he hf

lemma sections_of_col (x : ∀ p, Wire A (I p) (J p)) (y : Wire A ι κ)
    (col : ∀ p, y * fwd A (e p) = fwd A (f p) * x p)
    (p) : Section (e p) (f p) (x p) y := by
  classical
  refine ⟨col p, eq_of_cover he _ _ (fun q => ?_)⟩
  rw [Matrix.mul_assoc, col q, ← Matrix.mul_assoc, Matrix.mul_assoc (x p)]
  by_cases k : p = q
  · subst q
    rw [back_fwd _ (hf.inj p), back_fwd _ (he.inj p), Matrix.one_mul, Matrix.mul_one]
  · rw [back_fwd_disjoint _ _ (fun _ _ h => k (hf.eq h)),
      back_fwd_disjoint _ _ (fun _ _ h => k (he.eq h)), Matrix.zero_mul, Matrix.mul_zero]

lemma exists_sections (x : ∀ p, Wire A (I p) (J p)) :
    ∃ y : Wire A ι κ, ∀ p, Section (e p) (f p) (x p) y := by
  obtain ⟨g,hg⟩ := he.exists_stitch (κ → Entry A)
    (fun p i j => (fwd A (f p) * x p) j i)
  refine ⟨Matrix.of fun j i => g i j, sections_of_col he hf _ _ ?_⟩
  intro p
  ext j i : 1
  rw [mul_fwd]
  exact congrFun (hg p i) j

end pack

omit [Fintype κ'] [Fintype ι] in
lemma line_col {e : ι → ι'} {f : κ → κ'} (σ : ι → κ) (t : ι' → κ')
    (g : ι → (A ⟶ᵍ A)) (h : ι' → (A ⟶ᵍ A))
    (ht : ∀ i, t (e i) = f (σ i)) (hg : ∀ i, h (e i) = g i) :
    line t h * fwd A e = fwd A f * line σ g := by
  rw [fwd, fwd, line_comp, line_comp]
  simp [ht, hg]

lemma section_line {e : ι → ι'} {f : κ → κ'} (σ : ι ≃ κ) (t : ι' ≃ κ')
    (g : ι → (A ⟶ᵍ A)) (h : ι' → (A ⟶ᵍ A))
    (ht : ∀ i, t (e i) = f (σ i)) (hg : ∀ i, h (e i) = g i) :
    Section e f (line σ g) (line t h) := by
  classical
  refine ⟨line_col σ t g h ht hg, ?_⟩
  ext j i' : 1
  obtain ⟨i,rfl⟩ := σ.surjective j
  rw [back_mul, line_mul _ σ.injective, line_apply, back_apply, ← ht]
  by_cases k : e i = i'
  · subst i'; simp [hg]
  · simp [k, Ne.symm k]

lemma section_fwd {e : ι → ι'} {f : κ → κ'} (σ : ι ≃ κ) (t : ι' ≃ κ')
    (ht : ∀ i, t (e i) = f (σ i)) : Section e f (fwd A σ) (fwd A t) :=
  section_line σ t _ _ ht (fun _ => rfl)

omit [Fintype ι] [Fintype ι'] in
lemma back_equiv (e : ι ≃ ι') : back A e = fwd A e.symm := by
  classical
  ext i j : 1
  rw [back_apply, fwd_apply]
  simp [e.eq_symm_apply, eq_comm]

omit [Fintype ι] [Fintype κ'] in
lemma fwd_mul_at (f : κ → κ') (hf : Function.Injective f) (x : Wire A ι κ)
    (j i) : (fwd A f * x) (f j) i = x j i := by
  rw [fwd, line_mul f hf, bead_id, one_mul]

lemma section_equiv (e : ι ≃ ι') (f : κ ≃ κ') (x : Wire A ι κ) (y : Wire A ι' κ') :
    Section e f x y ↔ ∀ j i, y (f j) (e i) = x j i := by
  constructor
  · intro h j i
    rw [h.column, fwd_mul_at _ f.injective]
  · intro h
    constructor
    · ext j i : 1
      obtain ⟨j,rfl⟩ := f.surjective j
      rw [mul_fwd, fwd_mul_at _ f.injective, h]
    · ext j i : 1
      obtain ⟨i,rfl⟩ := e.surjective i
      rw [back_mul, h, back_equiv, mul_fwd, Equiv.symm_apply_apply]

end Wire
end OAI.NumberTheory.BSD.RADCOM.C02
