module

public import OAI.NumberTheory.BSD.C02.Transpose

/-!
# Row calculation: semantics and certificates

A matrix admits a continuation-passing interpretation. Given input label x and continuation
k on output labels, return

    ∑ y, m[y,x] * k(y)

(working at each index i independently). A matrix is extensional for this interpretation.

All the operations in our signature get simple implementations, composed from lambda
calculus, structural maps of the labels (e.g. swapping a pair), linear combinations and this
weighted sum (bind). E.g. the identity wire just returns k(x), and composition becomes

    fun x k ↦ op₁ x (fun y ↦ op₂ y k)

(Kleisli composition). This makes lots of coherence definitional after suitable case splits.

The implementations compute scalar answer *trees*. In the tactic:

* Recursive traversal evaluates the difference of the two trees (for arbitrary input label
  and continuation). At a bind, introduce a fresh variable over its domain. We split labels
  by their sum and product structure (including splitting a bind domain into summands).
* This gives a list of signed monomials — bind chains ending in a leaf. Cancel these in pairs,
  modulo commuting independent binds.

This file is internal to the tactic.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C02.RowCalc

/-! ## Scalars -/

inductive Tree (K : Type) where
  | done (x : K)
  | zero
  | add (s t : Tree K)
  | neg (s : Tree K)
  | bind (A : Type) [Finite A] (w : A → K) (k : A → Tree K)

namespace Tree

variable {K : Type} [Field K]

def eval : Tree K → K
  | done x => x
  | zero => 0
  | add s t => eval s + eval t
  | neg s => -eval s
  | bind A w k =>
    letI := Fintype.ofFinite A
    ∑ x, w x * eval (k x)

theorem eval_done (x : K) : (done x).eval = x := by rw [eval]
theorem eval_zero : (zero : Tree K).eval = 0 := by rw [eval]
theorem eval_add (s t : Tree K) : (add s t).eval = s.eval + t.eval := by rw [eval]
theorem eval_neg (s : Tree K) : (neg s).eval = -s.eval := by rw [eval]
theorem eval_bind (A : Type) [f : Fintype A] (w : A → K) (k : A → Tree K) :
    (bind A w k).eval = ∑ x, w x * (k x).eval := by
  rw [eval]
  congr
  exact Subsingleton.elim ..

end Tree

/-! ## Certificate steps

A walk through the trees is also a walk through a sequence of accumulator states. The net
change is the value of the subtree we've walked, plugged in the surrounding frame.
-/

section
variable {K : Type} [Field K]

structure Eqv (s t : Tree K) : Prop where
  out : s.eval = t.eval

structure Step (s a b : Tree K) : Prop where
  out : a.eval + s.eval = b.eval

theorem Eqv.refl (s : Tree K) : Eqv s s := ⟨rfl⟩

theorem Eqv.trans (s t u : Tree K) (h : Eqv s t) (h' : Eqv t u) : Eqv s u :=
  ⟨h.out.trans h'.out⟩

theorem Eqv.bind (A : Type) [Finite A] (w : A → K) (k l : A → Tree K)
    (h : ∀ x, Eqv (k x) (l x)) :
    Eqv (.bind A w k) (.bind A w l) := by
  let := Fintype.ofFinite A
  exact ⟨by simp only [Tree.eval_bind, (h _).out]⟩

theorem Eqv.pull (A : Type) [Finite A] (w : A → K) (k : A → Tree K)
    (B : Type) [Finite B] (v : B → K) (l : A → B → Tree K)
    (h : ∀ x, Eqv (.bind B v (l x)) (k x)) :
    Eqv (.bind B v (fun y => .bind A w (fun x => l x y))) (.bind A w k) := by
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  constructor
  simp only [Tree.eval_bind, ← (h _).out, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm ..

theorem Step.start (s t : Tree K) (h : Eqv s t) : Step s .zero t :=
  ⟨by rw [Tree.eval_zero, zero_add, h.out]⟩
theorem Step.left (s x y z : Tree K) (h : Step s x y) :
    Step s (.add x z) (.add y z) :=
  ⟨by rw [Tree.eval_add, Tree.eval_add, add_right_comm, h.out]⟩
theorem Step.right (s x y z : Tree K) (h : Step s x y) :
    Step s (.add z x) (.add z y) :=
  ⟨by rw [Tree.eval_add, Tree.eval_add, add_assoc, h.out]⟩
end

structure Split (A L R : Type) where
  left : L → A
  right : R → A
  equiv : L ⊕ R ≃ A
  inl : ∀ x, equiv (.inl x) = left x
  inr : ∀ x, equiv (.inr x) = right x

namespace Split

def base (L R : Type) : Split (L ⊕ R) L R :=
  ⟨Sum.inl, Sum.inr, .refl _, fun _ => rfl, fun _ => rfl⟩

variable {A L R : Type} (s : Split A L R)

def prod (B : Type) : Split (A × B) (L × B) (R × B) where
  left x := (s.left x.1, x.2)
  right x := (s.right x.1, x.2)
  equiv := (Equiv.sumProdDistrib ..).symm.trans (s.equiv.prodCongr (.refl _))
  inl x := Prod.ext (s.inl x.1) rfl
  inr x := Prod.ext (s.inr x.1) rfl

def prod' (B : Type) : Split (B × A) (B × L) (B × R) where
  left x := (x.1, s.left x.2)
  right x := (x.1, s.right x.2)
  equiv := (Equiv.prodSumDistrib ..).symm.trans (Equiv.prodCongr (.refl _) s.equiv)
  inl x := Prod.ext rfl (s.inl x.2)
  inr x := Prod.ext rfl (s.inr x.2)

include s in
theorem finL [Finite A] : Finite L :=
  Finite.of_injective _ (s.equiv.injective.comp Sum.inl_injective)

include s in
theorem finR [Finite A] : Finite R :=
  Finite.of_injective _ (s.equiv.injective.comp Sum.inr_injective)

theorem cover (P : A → Prop)
    (hl : ∀ x, P (s.left x)) (hr : ∀ x, P (s.right x)) :
    ∀ x, P x := by
  intro x
  obtain ⟨x,rfl⟩ := s.equiv.surjective x
  cases x
  · rw [s.inl]; exact hl _
  · rw [s.inr]; exact hr _

end Split

structure Frame (K : Type) [Field K] (Γ : Type) where
  plug : (Γ → Tree K) → Tree K
  linear : ∀ p q r, (∀ z, (r z).eval = (p z).eval + (q z).eval) →
    (plug r).eval = (plug p).eval + (plug q).eval

section

def Frame.empty (K : Type) [Field K] : Frame K Unit where
  plug p := p ()
  linear _ _ _ h := h ()

variable {K : Type} [Field K] {Γ : Type} (F : Frame K Γ)

def Frame.grow (A : Type) [Finite A] (w : Γ → A → K) : Frame K (Γ × A) where
  plug p := F.plug fun z => .bind A (w z) (fun x => p (z, x))
  linear p q r h := F.linear _ _ _ fun z => by
    let := Fintype.ofFinite A
    simp only [Tree.eval_bind, h, mul_add, Finset.sum_add_distrib]

theorem Frame.zero : (F.plug fun _ => .zero).eval = 0 := by
  let p : Γ → Tree K := fun _ => .zero
  have := F.linear p p p (by simp [p, Tree.eval_zero])
  exact (add_left_cancel ((add_zero _).trans this)).symm

structure Walk (F : Frame K Γ) (p : Γ → Tree K) (a b : Tree K) : Prop where
  step : Step (F.plug p) a b

namespace Walk

theorem zero (a : Tree K) : Walk F (fun _ => .zero) a a :=
  ⟨⟨by rw [Frame.zero, add_zero]⟩⟩

theorem done (x : Γ → K) (a b : Tree K)
    (h : Step (F.plug fun z => .done (x z)) a b) :
    Walk F (fun z => .done (x z)) a b := ⟨h⟩

theorem addOf (p q r : Γ → Tree K) (a b c : Tree K)
    (hp : Walk F p a b) (hq : Walk F q b c)
    (h : ∀ z, (r z).eval = (p z).eval + (q z).eval) :
    Walk F r a c :=
  ⟨⟨by rw [F.linear p q r h, ← add_assoc, hp.step.out, hq.step.out]⟩⟩

theorem add (p q : Γ → Tree K) (a b c : Tree K)
    (hp : Walk F p a b) (hq : Walk F q b c) :
    Walk F (fun z => .add (p z) (q z)) a c :=
  addOf _ _ _ _ _ _ _ hp hq (fun _ => Tree.eval_add ..)

theorem neg (p : Γ → Tree K) (a b : Tree K) (hp : Walk F p b a) :
    Walk F (fun z => .neg (p z)) a b := by
  have h := F.linear p (fun z => .neg (p z)) (fun _ => .zero)
    (by simp [Tree.eval_zero, Tree.eval_neg])
  exact ⟨⟨by rw [← hp.step.out, add_assoc, ← h, Frame.zero, add_zero]⟩⟩

theorem bind (A : Type) [Finite A] (w : Γ → A → K) (k : Γ → A → Tree K)
    (a b : Tree K)
    (h : Walk (F.grow A w) (fun z => k z.1 z.2) a b) :
    Walk F (fun z => .bind A (w z) (k z)) a b := ⟨h.step⟩

theorem split (A : Type) [Finite A] (w : Γ → A → K) (k : Γ → A → Tree K)
    (L R : Type) (s : Split A L R) (a b c : Tree K)
    (hl : Walk F (fun z => @Tree.bind K L s.finL (fun x => w z (s.left x))
      (fun x => k z (s.left x))) a b)
    (hr : Walk F (fun z => @Tree.bind K R s.finR (fun x => w z (s.right x))
      (fun x => k z (s.right x))) b c) :
    Walk F (fun z => .bind A (w z) (k z)) a c := by
  have := s.finL
  have := s.finR
  let := Fintype.ofFinite A
  let := Fintype.ofFinite L
  let := Fintype.ofFinite R
  apply addOf _ _ _ _ _ _ _ hl hr
  intro z
  simp only [Tree.eval_bind]
  rw [← Equiv.sum_comp s.equiv, Fintype.sum_sum_type]
  simp only [s.inl, s.inr]

theorem finish (s t a b : Tree K)
    (h : Walk (Frame.empty K) (fun _ => s) a b)
    (h' : Walk (Frame.empty K) (fun _ => t) a b) :
    Eqv s t := ⟨add_left_cancel (h.step.out.trans h'.step.out.symm)⟩

end Walk
end

/-! ## Matrix programs -/

open scoped Classical Kronecker

universe u

variable {I : Type u} {K : Type} [Field K] {a : Atmos I K} {A B C D : Row I}

structure Program (m : Mat a B A) where
  run : (i : I) → A i → (B i → Tree K) → Tree K
  spec : ∀ i x k, (run i x k).eval = ∑ y, m i y x * (k y).eval

namespace Program

def test {m : Mat a B A} (p : Program m)
    (i : I) (k : B i → K) (x : A i) : Tree K :=
  p.run i x fun y => .done (k y)

theorem sound (m n : Mat a B A) (p : Program m) (q : Program n)
    (h : ∀ i k x, Eqv (p.test i k x) (q.test i k x)) :
    m = n := by
  ext i y x
  have := (h i (fun z => if z = y then 1 else 0) x).out
  simpa [test, spec, Tree.eval_done] using this

def via {m n : Mat a B A} (p : Program m) (h : n = m) : Program n where
  run := p.run
  spec := h.symm ▸ p.spec

def entry (m : Mat a B A) (i : I) (x : A i) (y : B i) : K := m i y x

def atom (m : Mat a B A) : Program m where
  run i x k := .bind (B i) (entry m i x) k
  spec _ _ _ := Tree.eval_bind ..

attribute [irreducible] entry

def zero : Program (0 : Mat a B A) where
  run _ _ _ := .zero
  spec := by simp [Tree.eval_zero]

def one : Program (1 : Mat a A A) where
  run _ x k := k x
  spec := by simp [Matrix.one_apply]

def add {m n : Mat a B A} (p : Program m) (q : Program n) : Program (m+n) where
  run i x k := .add (p.run i x k) (q.run i x k)
  spec := by simp [Tree.eval_add, spec, add_mul, Finset.sum_add_distrib]

def neg {m : Mat a B A} (p : Program m) : Program (-m) where
  run i x k := .neg (p.run i x k)
  spec := by simp [Tree.eval_neg, spec]

def mul {m : Mat a C B} {n : Mat a B A} (p : Program m) (q : Program n) :
    Program (m*n) where
  run i x k := q.run i x (fun y => p.run i y k)
  spec i x k := by
    simp only [spec, Mat.mul_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ =>
      (mul_left_comm ..).trans (mul_assoc ..).symm

def perm (e : Row.Iso A B) : Program (Mat.perm a e) where
  run i x k := k (e i x)
  spec := by simp [Mat.perm, Matrix.one_apply, Equiv.symm_apply_eq]

def kron {m : Mat a B A} {n : Mat a D C} (p : Program m) (q : Program n) :
    Program (m.kron n) where
  run i x k := p.run i x.1 fun y => q.run i x.2 fun z => k (y,z)
  spec i x k := by
    simp only [spec, Finset.mul_sum]
    refine Eq.trans ?_ (Fintype.sum_prod_type
      (fun y : B i × D i => m.kron n i y x * (k y).eval)).symm
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ =>
      (mul_assoc ..).symm

def pair {m : Mat a B A} {n : Mat a C A} (p : Program m) (q : Program n) :
    Program (m.pair n) where
  run i x k := .add
    (p.run i x fun y => k (.inl y))
    (q.run i x fun y => k (.inr y))
  spec i x k := by
    simp only [Tree.eval_add, spec]
    exact (Fintype.sum_sum_type (fun y : B i ⊕ C i => m.pair n i y x * (k y).eval)).symm

def copair {m : Mat a C A} {n : Mat a C B} (p : Program m) (q : Program n) :
    Program (m.copair n) where
  run i x k := Sum.elim (fun y => p.run i y k) (fun y => q.run i y k) x
  spec i x k := by
    cases x with
    | inl x => exact p.spec i x k
    | inr x => exact q.spec i x k

def block {m : Mat a B A} {n : Mat a D C} (p : Program m) (q : Program n) :
    Program (m.block n) where
  run i x k := Sum.elim
    (fun y => p.run i y (fun z => k (.inl z)))
    (fun y => q.run i y (fun z => k (.inr z))) x
  spec i x k := by
    refine Eq.trans ?_ (Fintype.sum_sum_type
      (fun z : B i ⊕ D i => m.block n i z x * (k z).eval)).symm
    cases x with
    | inl x =>
      change (p.run i x (fun z => k (.inl z))).eval =
        (∑ z, m i z x * (k (.inl z)).eval) + ∑ z, 0 * (k (.inr z)).eval
      simp [spec]
    | inr x =>
      change (q.run i x (fun z => k (.inr z))).eval =
        (∑ z, 0 * (k (.inl z)).eval) + ∑ z, n i z x * (k (.inr z)).eval
      simp [spec]

def inl : Program (Mat.inl a A B) where
  run _ x k := k (.inl x)
  spec i x k := by
    refine Eq.trans ?_ (Fintype.sum_sum_type
      (fun z : A i ⊕ B i => Mat.inl a A B i z x * (k z).eval)).symm
    change _ = (∑ z, (1 : Matrix (A i) (A i) K) z x * (k (.inl z)).eval) +
      ∑ z, 0 * (k (.inr z)).eval
    simp [Matrix.one_apply]

def inr : Program (Mat.inr a A B) where
  run _ x k := k (.inr x)
  spec i x k := by
    refine Eq.trans ?_ (Fintype.sum_sum_type
      (fun z : A i ⊕ B i => Mat.inr a A B i z x * (k z).eval)).symm
    change _ = (∑ z, 0 * (k (.inl z)).eval) +
      ∑ z, (1 : Matrix (B i) (B i) K) z x * (k (.inr z)).eval
    simp [Matrix.one_apply]

def fst : Program (Mat.fst a A B) where
  run _ x k := Sum.elim k (fun _ => .zero) x
  spec i x k := by
    cases x with
    | inl x => exact one.spec (A := A) (a := a) i x k
    | inr x => exact zero.spec (A := B) (B := A) (a := a) i x k

def snd : Program (Mat.snd a A B) where
  run _ x k := Sum.elim (fun _ => .zero) k x
  spec i x k := by
    cases x with
    | inl x => exact zero.spec (A := A) (B := B) (a := a) i x k
    | inr x => exact one.spec (A := B) (a := a) i x k

def coeff {K : Type} (s : K) (_ : Unit) := s

def scalar {c : ℝ} {z : I → K} (h : a.Weigh z c) : Program (Mat.scalar A h) where
  run i x k := .bind Unit (coeff (z i)) (fun _ => k x)
  spec := by simp [Tree.eval_bind, coeff, Mat.scalar, Matrix.one_apply]

def smul [CharZero K] [a.Air] {m : Mat a B A} (s : ℚ) (p : Program m) : Program (s • m) where
  run i x k := .bind Unit (coeff (s : K)) (fun _ => p.run i x k)
  spec := by
    simp only [Tree.eval_bind, coeff, spec, Fintype.sum_unique, Finset.mul_sum,
      Mat.smul_apply, Matrix.smul_apply]
    simp [Rat.smul_def, mul_assoc]

attribute [irreducible] coeff

end Program

/-- A program and its transpose. -/
structure Duo (m : Mat a B A) where
  fwd : Program m
  bwd : Program m.transpose

namespace Duo

def atom (m : Mat a B A) : Duo m := ⟨.atom _, .atom _⟩

def zero : Duo (0 : Mat a B A) := ⟨.zero, Program.zero.via Mat.transpose_zero⟩

def one : Duo (1 : Mat a A A) := ⟨.one, Program.one.via Mat.transpose_one⟩

def add (m n : Mat a B A) (p : Duo m) (q : Duo n) : Duo (m+n) :=
  ⟨.add p.fwd q.fwd, (p.bwd.add q.bwd).via (Mat.transpose_add ..)⟩

def neg (m : Mat a B A) (p : Duo m) : Duo (-m) :=
  ⟨.neg p.fwd, p.bwd.neg.via (Mat.transpose_neg ..)⟩

def sub (m n : Mat a B A) (p : Duo m) (q : Duo n) : Duo (m-n) :=
  add _ _ p (neg _ q)

def mul (m : Mat a C B) (n : Mat a B A) (p : Duo m) (q : Duo n) : Duo (m*n) :=
  ⟨.mul p.fwd q.fwd, (q.bwd.mul p.bwd).via (Mat.transpose_mul ..)⟩

def perm (e : Row.Iso A B) : Duo (Mat.perm a e) :=
  ⟨.perm _, (Program.perm e.symm).via (Mat.transpose_perm ..)⟩

def transpose (m : Mat a B A) (p : Duo m) : Duo m.transpose :=
  ⟨p.bwd, p.fwd.via (Mat.transpose_transpose ..)⟩

def kron (m : Mat a B A) (n : Mat a D C) (p : Duo m) (q : Duo n) : Duo (m.kron n) :=
  ⟨.kron p.fwd q.fwd, (p.bwd.kron q.bwd).via (Mat.transpose_kron ..)⟩

def pair (m : Mat a B A) (n : Mat a C A) (p : Duo m) (q : Duo n) : Duo (m.pair n) :=
  ⟨.pair p.fwd q.fwd, (p.bwd.copair q.bwd).via (Mat.transpose_pair ..)⟩

def copair (m : Mat a C A) (n : Mat a C B) (p : Duo m) (q : Duo n) : Duo (m.copair n) :=
  ⟨.copair p.fwd q.fwd, (p.bwd.pair q.bwd).via (Mat.transpose_copair ..)⟩

def block (m : Mat a B A) (n : Mat a D C) (p : Duo m) (q : Duo n) : Duo (m.block n) :=
  ⟨.block p.fwd q.fwd, (p.bwd.block q.bwd).via (Mat.transpose_block ..)⟩

def inl : Duo (Mat.inl a A B) := ⟨.inl, Program.fst.via (Mat.transpose_inl ..)⟩
def inr : Duo (Mat.inr a A B) := ⟨.inr, Program.snd.via (Mat.transpose_inr ..)⟩
def fst : Duo (Mat.fst a A B) := ⟨.fst, Program.inl.via (Mat.transpose_fst ..)⟩
def snd : Duo (Mat.snd a A B) := ⟨.snd, Program.inr.via (Mat.transpose_snd ..)⟩

def scalar {c : ℝ} {z : I → K} (h : a.Weigh z c) : Duo (Mat.scalar A h) :=
  ⟨.scalar h, (Program.scalar h).via (Mat.transpose_scalar ..)⟩

def smul [CharZero K] [a.Air] (s : ℚ) (m : Mat a B A) (p : Duo m) : Duo (s • m) :=
  ⟨.smul s p.fwd, (Program.smul s p.bwd).via (Mat.transpose_smul ..)⟩

end Duo
end OAI.NumberTheory.BSD.C02.RowCalc
