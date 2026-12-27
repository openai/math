module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Algebraic.Interface
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Algebraic.Impl.Integral

/-!
# Vector computations

With respect to an arbitrary finite ordered basis `b`, `decode b` interprets
lists of rationals, ignoring extra entries and padding with zeros. The R
operations here only require the dimension; e.g. equality is checked by
`EqV`. Also `boxV`: enumerate all vectors with coordinates in a given
finite grid (to quantify over them use `box_iff`).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Algebraic.Impl
open FP Module

def atE (x : Element) (i : ℕ) : ℚ := x.getD i 0
def tab (n : ℕ) (f : ℕ → ℚ) : Element := (List.range n).map f

def EqV (n : ℕ) (x y : Element) : Prop :=
  AllLt n (fun i => atE x i = atE y i)
def std (n i : ℕ) : Element :=
  tab n (fun j => if i = j then 1 else 0)
def addV (n : ℕ) (x y : Element) : Element :=
  tab n (fun i => atE x i + atE y i)
def subV (n : ℕ) (x y : Element) : Element :=
  tab n (fun i => atE x i - atE y i)
def scale (n : ℕ) (q : ℚ) (x : Element) : Element :=
  tab n (fun i => q * atE x i)
def sumV (n : ℕ) (f : ℕ → Element) : Element :=
  tab n (fun i => ∑ j ∈ Finset.range n, atE (f j) i)

def testLattice (n : ℕ) (x : Element) : Prop :=
  AllLt n (fun i => Whole (atE x i))

def testScaled (n D : ℕ) (x : Element) : Prop :=
  AllLt n (fun i => Whole (D * atE x i))

lemma lt_fin (n : ℕ) (P : ℕ → Prop) : AllLt n P ↔ ∀ i : Fin n, P i :=
  ⟨fun h i => h i i.isLt, fun h i hi => h ⟨i, hi⟩⟩

variable {n : ℕ}

lemma atE_tab (f : ℕ → ℚ) (i : Fin n) : atE (tab n f) i = f i := by
  simp [atE, tab]

variable {M : Type} [AddCommGroup M] [Module ℚ M] (b : Basis (Fin n) ℚ M)

def encode (z : M) : Element := List.ofFn (fun i => b.repr z i)

def decode (x : Element) : M := ∑ i : Fin n, atE x i • b i

lemma atE_decode (x : Element) (i : Fin n) : atE x i = b.repr (decode b x) i :=
  (congrFun (b.repr_sum_self (fun j => atE x j)) i).symm

lemma decode_ext (x : Element) (z : M)
    (h : ∀ i : Fin n, atE x i = b.repr z i) : decode b x = z := by
  apply b.repr.injective
  ext i
  rw [← atE_decode, h]

@[simp] lemma decode_encode (z : M) : decode b (encode b z) = z := by
  apply decode_ext
  intro i
  simp [atE, encode]

lemma eqV_iff (x y : Element) : EqV n x y ↔ decode b x = decode b y := by
  simp_rw [EqV, lt_fin, atE_decode b]
  exact ⟨fun h => b.repr.injective (Finsupp.ext h), fun h _ => by rw [h]⟩

@[simp] lemma decode_nil : decode b [] = 0 := by
  apply decode_ext
  simp [atE]

@[simp] lemma decode_std (i : Fin n) : decode b (std n i) = b i := by
  apply decode_ext
  intro j
  rw [std, atE_tab, Basis.repr_self_apply]
  simp only [Fin.val_inj]

@[simp] lemma decode_addV (x y : Element) : decode b (addV n x y) = decode b x + decode b y := by
  apply decode_ext
  simp [addV, atE_tab, ← atE_decode]

@[simp] lemma decode_subV (x y : Element) : decode b (subV n x y) = decode b x - decode b y := by
  apply decode_ext
  simp [subV, atE_tab, ← atE_decode]

@[simp] lemma decode_scale (q : ℚ) (x : Element) :
    decode b (scale n q x) = q • decode b x := by
  apply decode_ext
  simp [scale, atE_tab, ← atE_decode]

@[simp] lemma decode_sumV (f : ℕ → Element) :
    decode b (sumV n f) = ∑ i : Fin n, decode b (f i) := by
  apply decode_ext
  simp [sumV, atE_tab, ← atE_decode, ← Fin.sum_univ_eq_sum_range]

variable {B : Type} [CommRing B] [Algebra ℚ B]

lemma testLattice_iff (b : Basis (Fin n) ℚ B) (x : Element) :
    testLattice n x ↔ InLattice b (decode b x) := by
  simp_rw [testLattice, lt_fin, atE_decode b]
  rfl

lemma testScaled_iff (b : Basis (Fin n) ℚ B) (D) (x : Element) :
    testScaled n D x ↔ Scaled b D (decode b x) := by
  simp_rw [testScaled, lt_fin, atE_decode b]
  rfl

/-! ### Scanning a box -/

def wordsStep (digits : List ℚ) (pre : List Element) : List Element :=
  pre.flatMap fun x => digits.map fun d => d :: x

def words (n : ℕ) (digits : List ℚ) : List Element :=
  (wordsStep digits)^[n] [[]]

lemma mem_words (digits : List ℚ) (x : Element) :
    x ∈ words n digits ↔ x.length = n ∧ ∀ q ∈ x, q ∈ digits := by
  induction n generalizing x with
  | zero => cases x <;> simp [words]
  | succ n ih =>
    have e : words (n + 1) digits = wordsStep digits (words n digits) :=
      Function.iterate_succ_apply' ..
    rw [e]
    cases x <;> simp [wordsStep, ih]
    tauto

def digitsV (D K : ℕ) : List ℚ :=
  (List.range (K + K + 1)).map (fun j : ℕ => ((j : ℚ) - K) / D)

def boxV (n D K : ℕ) : List Element :=
  words n (digitsV D K)

lemma mem_digits {D : ℕ} (hd : 0 < D) (K : ℕ) (q : ℚ) :
    q ∈ digitsV D K ↔ Whole (D * q) ∧ |D * q| ≤ K := by
  have dn : (D : ℚ) ≠ 0 := by positivity
  simp only [digitsV, List.mem_map, List.mem_range, div_eq_iff dn, mul_comm q]
  constructor
  · rintro ⟨j, hj, e⟩
    rw [← e]
    have : -(K : ℤ) ≤ j - (K : ℤ) ∧ (j : ℤ) - K ≤ K := by omega
    exact ⟨by exact_mod_cast whole_cast ((j : ℤ) - K), abs_le.mpr (by exact_mod_cast this)⟩
  · rintro ⟨h, g⟩
    rw [← h] at g ⊢
    generalize ⌊(D : ℚ) * q⌋ = z at g ⊢
    rw [abs_le] at g
    norm_cast at g
    have : ((z + K).toNat : ℤ) - K = z := by omega
    exact ⟨(z + K).toNat, by omega, by exact_mod_cast this⟩

lemma mem_encode_box (b : Basis (Fin n) ℚ B) {D : ℕ} (hd : 0 < D) (K : ℕ) (x : B) :
    encode b x ∈ boxV n D K ↔ InBox b D K x := by
  simp [boxV, mem_words, encode, mem_digits hd, forall_and, InBox, Scaled]

lemma box_iff (b : Basis (Fin n) ℚ B) {D : ℕ} (hd : 0 < D) (K : ℕ) (P : Element → Prop) :
    AllIn (boxV n D K) P ↔ ∀ x, InBox b D K x → P (encode b x) := by
  simp_rw [← mem_encode_box b hd]
  refine ⟨fun h _ => h _, fun h y hy => ?_⟩
  have hl := ((mem_words _ _).mp hy).1
  have he : encode b (decode b y) = y := by
    apply List.ext_getElem
    · simp [encode, hl]
    · intro i _ hi
      simp [encode, ← atE_decode, atE, hi]
  rw [← he] at hy ⊢
  exact h _ hy

/-! ### Computability -/

variable {α : Type} [Code α]

@[fun_prop] theorem r_tab {n : α → ℕ} {f : α → ℕ → ℚ} (hn : R n)
    (hf : R (fun s : α × ℕ => f s.1 s.2)) : R (fun s => tab (n s) (f s)) := by
  unfold tab; with_reducible_and_instances fun_prop

@[fun_prop] theorem r_Whole {q : α → ℚ}
    (hq : R q) : R (fun s => Whole (q s)) := by
  unfold Whole; with_reducible_and_instances fun_prop

@[fun_prop] theorem r_atE {x : α → Element} {i : α → ℕ}
    (hx : R x) (hi : R i) : R (fun s => atE (x s) (i s)) := by
  unfold atE; with_reducible_and_instances fun_prop

@[fun_prop] theorem r_EqV {n : α → ℕ} {x y : α → Element}
    (hn : R n) (hx : R x) (hy : R y) : R (fun s => EqV (n s) (x s) (y s)) := by
  unfold EqV; with_reducible_and_instances fun_prop

@[fun_prop] theorem r_std {n i : α → ℕ}
    (hn : R n) (hi : R i) : R (fun s => std (n s) (i s)) := by
  unfold std; with_reducible_and_instances fun_prop

@[fun_prop] theorem r_addV {n : α → ℕ} {x y : α → Element}
    (hn : R n) (hx : R x) (hy : R y) : R (fun s => addV (n s) (x s) (y s)) := by
  unfold addV; with_reducible_and_instances fun_prop

@[fun_prop] theorem r_subV {n : α → ℕ} {x y : α → Element}
    (hn : R n) (hx : R x) (hy : R y) : R (fun s => subV (n s) (x s) (y s)) := by
  unfold subV; with_reducible_and_instances fun_prop

@[fun_prop] theorem r_scale {n : α → ℕ} {q : α → ℚ} {x : α → Element}
    (hn : R n) (hq : R q) (hx : R x) : R (fun s => scale (n s) (q s) (x s)) := by
  unfold scale; with_reducible_and_instances fun_prop

@[fun_prop] theorem r_testLattice {n : α → ℕ} {x : α → Element}
    (hn : R n) (hx : R x) : R (fun s => testLattice (n s) (x s)) := by
  unfold testLattice; with_reducible_and_instances fun_prop

@[fun_prop] theorem r_testScaled {n D : α → ℕ} {x : α → Element}
    (hn : R n) (hD : R D) (hx : R x) : R (fun s => testScaled (n s) (D s) (x s)) := by
  unfold testScaled; with_reducible_and_instances fun_prop

@[fun_prop] theorem r_wordsStep {x : α → Element} {ys : α → List Element}
    (hx : R x) (hys : R ys) : R (fun s => wordsStep (x s) (ys s)) := by
  unfold wordsStep; with_reducible_and_instances fun_prop

@[fun_prop] theorem r_words {n : α → ℕ} {x : α → Element}
    (hn : R n) (hx : R x) : R (fun s => words (n s) (x s)) := by
  unfold words; with_reducible_and_instances fun_prop

@[fun_prop] theorem r_digitsV {D K : α → ℕ}
    (hD : R D) (hK : R K) : R (fun s => digitsV (D s) (K s)) := by
  unfold digitsV; with_reducible_and_instances fun_prop

@[fun_prop] theorem r_boxV {n D K : α → ℕ}
    (hn : R n) (hD : R D) (hK : R K) : R (fun s => boxV (n s) (D s) (K s)) := by
  unfold boxV; with_reducible_and_instances fun_prop

@[fun_prop] theorem r_sumV {n : α → ℕ} {f : α → ℕ → Element} (hn : R n)
    (hf : R (fun s : α × ℕ => f s.1 s.2)) : R (fun s => sumV (n s) (f s)) := by
  unfold sumV; with_reducible_and_instances fun_prop

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Algebraic.Impl
