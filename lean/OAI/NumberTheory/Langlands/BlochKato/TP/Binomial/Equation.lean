module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Binomial.Letter
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Word

/-!
# Equations for the marker letters

Part of the spectral script. Per-axis, canonical syntax independent of
the size. At size n, allows the first n markers.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Binomial

open MPoly MvPolynomial Spec Word

/-- Interface to binomial equations over the script alphabet. The last
two components pick existing translation letters. -/
structure Contact (T : Type) where
  letter : Letter → T
  scalar : K → ℚ → T
  marker : ℕ → ℚ → T

/-- Edits requiring corrections. -/
def Edit.Valid : Edit → Prop
  | .one r => 0 ≤ r
  | .product f g r => Integral f ∧ Integral g ∧ 0 ≤ r
  | .both f r s => Integral f ∧ 0 ≤ r ∧ 0 ≤ s
  | .scalar a r => IsIntegral ℤ a ∧ a ≠ 0 ∧ 0 ≤ r
  | .marker _ r => 0 ≤ r

namespace Contact

variable {T : Type} (c : Contact T)

def written (f : Film) (r : ℚ) : Word T :=
  atom (c.letter (.code f r))

def corr (e : Edit) (inv : Bool) : Word T :=
  atom (c.letter (.correction e inv))

/-- Edit equation data: left side vs right side before unit correction. -/
def sides : Edit → Word T × Word T
  | .one r => (c.written 1 r, int 1)
  | .product f g r => (c.written (f*g) r, mul (c.written f r) (c.written g r))
  | .both f r s => (c.written f (r+s), mul (c.written f r) (c.written f s))
  | .scalar a r => (c.written (C a) r, atom (c.scalar a r))
  | .marker i r => (c.written (X i) r, atom (c.marker i r))

def splitting (f g : Film) (r : ℚ) (d : ℕ) : Word T :=
  diff (c.written (f+g) r)
    (termsSum (List.ofFn fun i : Fin (d+1) =>
      mul (mul (c.written f (r * front i)) (c.written g (r * back i)))
        (atom (c.letter (.tail f g r d i)))))

/-- The prescribed equations. -/
inductive Eqn (n : ℕ) : Word T → Prop
  | at_zero (f : Film) (hf : Integral f) (hn : need f ≤ n) :
      Eqn n (diff (c.written f 0) (int 1))
  | zero (r : ℚ) (hr : 0 < r) : Eqn n (c.written 0 r)
  | correction (e : Edit) (he : e.Valid) (hn : e.support ≤ n) :
      Eqn n (diff (c.sides e).1 (mul (c.sides e).2 (c.corr e false)))
  | inv (e : Edit) (he : e.Valid) (hn : e.support ≤ n) :
      Eqn n (diff (mul (c.corr e false) (c.corr e true)) (int 1))
  | split (f g : Film) (r : ℚ) (d : ℕ)
      (hf : Integral f) (hg : Integral g) (hr : 0 < r) (hd : 1 ≤ d)
      (hnf : need f ≤ n) (hng : need g ≤ n) :
      Eqn n (c.splitting f g r d)

variable {c} {m n : ℕ} {q : Word T}

lemma Eqn.mono (h : c.Eqn m q) (hm : m ≤ n) : c.Eqn n q := by
  cases h <;> constructor <;> first | assumption | exact le_trans (by assumption) hm

section vars

variable {P : T → Prop}
    (hletter : ∀ l : Letter, l.support ≤ n → P (c.letter l))
    (hscalar : ∀ a : K, IsIntegral ℤ a → a ≠ 0 → ∀ r : ℚ, 0 ≤ r → P (c.scalar a r))
    (hmarker : ∀ i, i < n → ∀ r : ℚ, 0 ≤ r → P (c.marker i r))

include hletter hscalar hmarker

lemma sides_vars (e : Edit) (he : e.Valid) (hn : e.support ≤ n) :
    (∀ t ∈ (c.sides e).1.vars, P t) ∧ (∀ t ∈ (c.sides e).2.vars, P t) := by
  cases e <;> simp [sides, written]
  case one => exact hletter _ (need_one.trans_le hn)
  case product =>
    exact ⟨hletter _ ((need_mul ..).trans hn),
      hletter _ ((le_max_left ..).trans hn), hletter _ ((le_max_right ..).trans hn)⟩
  case both => exact ⟨hletter _ hn, hletter _ hn, hletter _ hn⟩
  case scalar => exact ⟨hletter _ ((need_C _).trans_le hn), hscalar _ he.1 he.2.1 _ he.2.2⟩
  case marker => exact ⟨hletter _ ((need_X _).trans_le hn), hmarker _ hn _ he⟩

lemma Eqn.vars (hq : c.Eqn n q) : ∀ t ∈ q.vars, P t := by
  cases hq with
  | at_zero f _ hn =>
    simpa [written, vars_diff] using hletter (.code f 0) hn
  | zero r =>
    simpa [written] using hletter (.code 0 r) (need_zero.trans_le n.zero_le)
  | correction e he hn =>
    simp only [vars_diff, Word.vars, List.forall_mem_append]
    obtain ⟨h₁, h₂⟩ := sides_vars hletter hscalar hmarker e he hn
    exact ⟨h₁, h₂, by simpa [corr] using hletter (.correction e false) hn⟩
  | inv e he hn =>
    simpa [vars_diff, corr] using And.intro
      (hletter (.correction e false) hn) (hletter (.correction e true) hn)
  | split f g r d _ _ _ _ hf hg =>
    simp only [splitting, vars_diff, List.forall_mem_append]
    refine ⟨?_, ?_⟩
    · simpa [written] using hletter (.code (f+g) r) ((need_add ..).trans (max_le hf hg))
    intro t ht
    obtain ⟨p,hp,ht'⟩ := mem_vars_termsSum.mp ht
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    simp [written] at ht'
    rcases ht' with rfl | rfl | rfl
    · exact hletter _ hf
    · exact hletter _ hg
    · exact hletter _ (max_le hf hg)

end vars

lemma splitting_tail (f g : Film) (r : ℚ) (d : ℕ) (i : Fin (d+1)) :
    c.letter (.tail f g r d i) ∈ (c.splitting f g r d).vars := by
  rw [splitting, vars_diff]
  exact List.mem_append_right _ (mem_vars_termsSum.mpr
    ⟨_, List.mem_ofFn.mpr ⟨i,rfl⟩, List.mem_append_right _ (List.mem_singleton_self _)⟩)

section eval

variable {R : Type*} [Ring R] {v : T → R}

lemma eval_splitting_zero (f g : Film) (r : ℚ) (d : ℕ) :
    (c.splitting f g r d).eval v = 0 ↔
      v (c.letter (.code (f+g) r)) =
        ∑ i : Fin (d+1),
          v (c.letter (.code f (r * front i))) *
          v (c.letter (.code g (r * back i))) *
          v (c.letter (.tail f g r d i)) := by
  simp only [splitting, written, eval_diff_zero, eval_termsSum,
    List.map_ofFn, Function.comp_def, Word.eval, Fin.sum_ofFn]

/-- Solution at one finite stage. -/
def Solution (c : Contact T) (n : ℕ) (v : T → R) : Prop :=
  ∀ q : Word T, c.Eqn n q → q.eval v = 0

lemma Solution.at_zero (h : c.Solution n v)
    (f : Film) (hf : Integral f) (hn : need f ≤ n) :
    v (c.letter (.code f 0)) = 1 := by
  simpa only [eval_diff_zero, written, Word.eval, Int.cast_one] using h _ (.at_zero _ hf hn)

lemma Solution.zero (h : c.Solution n v)
    (r : ℚ) (hr : 0 < r) :
    v (c.letter (.code 0 r)) = 0 :=
  h _ (.zero _ hr)

lemma Solution.correction (h : c.Solution n v)
    (e : Edit) (he : e.Valid) (hn : e.support ≤ n) :
    (c.sides e).1.eval v =
      (c.sides e).2.eval v * v (c.letter (.correction e false)) :=
  (eval_diff_zero ..).mp (h _ (.correction _ he hn))

lemma Solution.inv (h : c.Solution n v)
    (e : Edit) (he : e.Valid) (hn : e.support ≤ n) :
    v (c.letter (.correction e false)) * v (c.letter (.correction e true)) = 1 := by
  simpa only [eval_diff_zero, corr, Word.eval, Int.cast_one] using h _ (.inv _ he hn)

lemma Solution.split (h : c.Solution n v) (f g : Film) (r : ℚ) (d : ℕ)
    (hf : Integral f) (hg : Integral g) (hr : 0 < r) (hd : 1 ≤ d)
    (hnf : need f ≤ n) (hng : need g ≤ n) :
    v (c.letter (.code (f+g) r)) =
      ∑ i : Fin (d+1),
        v (c.letter (.code f (r * front i))) *
        v (c.letter (.code g (r * back i))) *
        v (c.letter (.tail f g r d i)) :=
  (eval_splitting_zero ..).mp (h _ (.split _ _ _ _ hf hg hr hd hnf hng))

end eval
end Contact

end OAI.NumberTheory.Langlands.BlochKato.TP.Binomial
