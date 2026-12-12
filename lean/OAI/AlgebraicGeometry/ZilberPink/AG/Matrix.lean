module

public import OAI.AlgebraicGeometry.ZilberPink.AG.Pi
public import OAI.AlgebraicGeometry.ZilberPink.AG.Scalar

/-!
# Matrix varieties
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

variable {m n : Type} [Finite m] [Finite n]

instance : Var (Matrix m n ℂ) := inferInstanceAs (Var (m → n → ℂ))

instance : QForm (Matrix m n ℂ) := inferInstanceAs (QForm (m → n → ℂ))

variable {X : Type} [Var X] {A : X → Matrix m n ℂ}

lemma morph_matrix_iff : Morph A ↔ ∀ i j, Morph (fun x => A x i j) :=
  morph_pi_iff.trans (forall_congr' fun _ => morph_pi_iff)

@[fun_prop] lemma Morph.matrix_of {a : X → m → n → ℂ}
    (h : ∀ i j, Morph (fun x => a x i j)) : Morph (fun x => Matrix.of (a x)) :=
  morph_matrix_iff.mpr h

lemma morph_matrix_row (i : m) :
    Morph (fun x : Matrix m n ℂ => x i) := morph_apply i

lemma morph_matrix_apply (i : m) (j : n) :
    Morph (fun x : Matrix m n ℂ => x i j) :=
  morph_matrix_iff.mp Morph.id i j

lemma Morph.entry (h : Morph A) (i : m) (j : n) : Morph (fun x => A x i j) :=
  morph_matrix_iff.mp h i j

@[fun_prop] lemma Morph.matrix_neg (h : Morph A) : Morph (fun x => -A x) :=
  morph_matrix_iff.mpr fun i j => (h.entry i j).neg

@[fun_prop] lemma Morph.matrix_add {B : X → Matrix m n ℂ}
    (hA : Morph A) (hB : Morph B) : Morph (fun x => A x + B x) :=
  morph_matrix_iff.mpr fun i j => (hA.entry i j).add (hB.entry i j)

@[fun_prop] lemma Morph.matrix_sub {B : X → Matrix m n ℂ}
    (hA : Morph A) (hB : Morph B) : Morph (fun x => A x - B x) :=
  morph_matrix_iff.mpr fun i j => (hA.entry i j).sub (hB.entry i j)

@[fun_prop] lemma Morph.matrix_smul {c : X → ℂ} (hc : Morph c) (h : Morph A) :
    Morph (fun x => c x • A x) :=
  morph_matrix_iff.mpr fun i j => hc.mul (h.entry i j)

@[fun_prop] lemma Morph.matrix_mul {k : Type} [Finite k] [Fintype n]
    {B : X → Matrix n k ℂ} (hA : Morph A) (hB : Morph B) : Morph (fun x => A x * B x) :=
  morph_matrix_iff.mpr fun i j =>
    Morph.finset_sum _ (fun r _ => (hA.entry i r).mul (hB.entry r j))

@[fun_prop] lemma Morph.det [Fintype n] [DecidableEq n]
    {B : X → Matrix n n ℂ} (h : Morph B) : Morph (fun x => (B x).det) := by
  simp only [Matrix.det_apply']
  exact Morph.finset_sum _ fun σ _ =>
    (Morph.const _).mul (Morph.finset_prod _ fun i _ => h.entry (σ i) i)

@[simp] lemma qconj_matrix_apply (σ : QGal) (B : Matrix m n ℂ) (i : m) (j : n) :
    qconj σ B i j = σ (B i j) := by
  change qconj σ (show m → n → ℂ from B) i j = _
  rw [qconj_pi_apply,qconj_pi_apply,qconj_complex]

variable [QForm X]

private lemma qmorph_intCast (a : ℤ) : QMorph (fun _ : X => (a : ℂ)) :=
  .const_qbar ⟨_,qbar.intCast_mem a⟩

lemma qmorph_matrix_iff : QMorph A ↔ ∀ i j, QMorph (fun x => A x i j) :=
  qmorph_pi_iff.trans (forall_congr' fun _ => qmorph_pi_iff)

@[fun_prop] lemma QMorph.matrix_of {a : X → m → n → ℂ}
    (h : ∀ i j, QMorph (fun x => a x i j)) : QMorph (fun x => Matrix.of (a x)) :=
  qmorph_matrix_iff.mpr h

lemma qmorph_matrix_row (i : m) :
    QMorph (fun x : Matrix m n ℂ => x i) := qmorph_apply i

lemma qmorph_matrix_apply (i : m) (j : n) :
    QMorph (fun x : Matrix m n ℂ => x i j) :=
  qmorph_matrix_iff.mp QMorph.id i j

lemma QMorph.entry (h : QMorph A) (i : m) (j : n) : QMorph (fun x => A x i j) :=
  qmorph_matrix_iff.mp h i j

@[fun_prop] lemma QMorph.matrix_neg (h : QMorph A) : QMorph (fun x => -A x) :=
  qmorph_matrix_iff.mpr fun i j => (h.entry i j).neg

@[fun_prop] lemma QMorph.matrix_add {B : X → Matrix m n ℂ}
    (hA : QMorph A) (hB : QMorph B) : QMorph (fun x => A x + B x) :=
  qmorph_matrix_iff.mpr fun i j => (hA.entry i j).add (hB.entry i j)

@[fun_prop] lemma QMorph.matrix_sub {B : X → Matrix m n ℂ}
    (hA : QMorph A) (hB : QMorph B) : QMorph (fun x => A x - B x) :=
  qmorph_matrix_iff.mpr fun i j => (hA.entry i j).sub (hB.entry i j)

@[fun_prop] lemma QMorph.matrix_smul {c : X → ℂ} (hc : QMorph c) (h : QMorph A) :
    QMorph (fun x => c x • A x) :=
  qmorph_matrix_iff.mpr fun i j => hc.mul (h.entry i j)

@[fun_prop] lemma QMorph.matrix_mul {k : Type} [Finite k] [Fintype n]
    {B : X → Matrix n k ℂ} (hA : QMorph A) (hB : QMorph B) : QMorph (fun x => A x * B x) :=
  qmorph_matrix_iff.mpr fun i j =>
    QMorph.finset_sum _ (fun r _ => (hA.entry i r).mul (hB.entry r j))

@[fun_prop] lemma QMorph.det [Fintype n] [DecidableEq n]
    {B : X → Matrix n n ℂ} (h : QMorph B) : QMorph (fun x => (B x).det) := by
  simp only [Matrix.det_apply']
  exact QMorph.finset_sum _ fun σ _ =>
    (qmorph_intCast _).mul (QMorph.finset_prod _ fun i _ => h.entry (σ i) i)

end OAI.AlgebraicGeometry.ZilberPink.AG
