module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Params

/-!
# Uniform bounds on rows, checking by selectors

An array indexed by `I n` is uniformly QP iff it tests as QP at every selector,
i.e. on any single choice of a column for (almost) each row. This also works when
some row index sets are empty.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Scale

open Filter

structure Selector (I : ℕ → Type) where
  s : Set ℕ
  large : ∀ᶠ n in uf.f, n ∈ s
  pick (n : ℕ) : n ∈ s → I n

variable {I : ℕ → Type}

namespace Selector

variable (a : Selector I) {K : Type} [Ring K]

open Classical in
def fn (x : ∀ n, I n → K) (n : ℕ) : K :=
  if h : n ∈ a.s then x n (a.pick n h) else 0

theorem fn_eq {n : ℕ} (hn : n ∈ a.s) (x : ∀ n, I n → K) :
    a.fn x n = x n (a.pick n hn) := dite_eq_left hn

def eval : (∀ n, I n → K) →+* uf.H K where
  toFun x := uf.cls (a.fn x)
  map_zero' := by ultra [a.large] with n hn; rw [fn_eq _ hn]; rfl
  map_one' := by ultra [a.large] with n hn; rw [fn_eq _ hn]; rfl
  map_add' x y := by ultra [a.large] with n hn; rw [fn_eq _ hn, fn_eq _ hn, fn_eq _ hn]; rfl
  map_mul' x y := by ultra [a.large] with n hn; rw [fn_eq _ hn, fn_eq _ hn, fn_eq _ hn]; rfl

theorem eval_def (x : ∀ n, I n → K) : a.eval x = uf.cls (a.fn x) := rfl

theorem eval_eq (x : ∀ n, I n → K) :
    ∀ᶠ n in uf.f, ∀ hn : n ∈ a.s, (a.eval x).rep n = x n (a.pick n hn) := by
  rw [eval_def]
  exact (UFrame.Germ.rep_cls _).mono fun _ h hn => h.trans (a.fn_eq hn _)

theorem eval_uniform (x : ℕ → K) : a.eval (fun n _ => x n) = uf.cls x := by
  rw [eval_def]
  ultra [a.large] with n hn
  exact a.fn_eq hn _

theorem eval_repeat (x : uf.H K) : a.eval (fun n _ => x.rep n) = x := by
  rw [eval_uniform]
  exact x.cls_rep

theorem test_qp (x : ∀ n, I n → ℝ) :
    (∀ b : Selector I, QP (b.eval x)) ↔
    ∃ c : HR, QP c ∧ ∀ᶠ n in uf.f, ∀ i, |x n i| ≤ c.rep n := by
  constructor
  · intro h
    let s := {n | Nonempty (I n)}
    by_cases hs : ∀ᶠ n in uf.f, n ∈ s
    · have ex (n : ℕ) (hn : n ∈ s) :
          ∃ j, ∀ i, min (Q.intReal.rep n) |x n i| ≤ |x n j| + 1 := by
        let f i := min (Q.intReal.rep n) |x n i|
        have : Nonempty (I n) := hn
        have hb : BddAbove (Set.range f) := ⟨_,Set.forall_mem_range.mpr fun i => min_le_left _ _⟩
        obtain ⟨j,hj⟩ := exists_lt_of_lt_ciSup (sub_lt_self (⨆ i, f i) zero_lt_one)
        exact ⟨j,fun i => (le_ciSup hb i).trans
          (sub_le_iff_le_add.mp ((hj.trans_le (min_le_right ..)).le))⟩
      choose j hj using ex
      let b : Selector I := ⟨s, hs, j⟩
      let c := |b.eval x| + 1
      have hc : QP c := by growth [h b, huge_N]
      refine ⟨c,hc,?_⟩
      have ht : c < Q.intReal := by growth +allPairs [hc, huge_N, Q_log, Q_pos, Real.log_pos (show (1:ℝ)<2 by norm_num)]
      ultra [hs, show uf.cls c.rep = |b.eval x| + 1 from c.cls_rep,
        show uf.cls c.rep < uf.cls Q.intReal.rep by simpa using ht,
        b.eval_eq x] with n hn hc ht he
      intro i
      apply (min_le_iff.mp ((hj n hn i).trans_eq (by rw [hc,he hn]))).resolve_left ht.not_ge
    · refine ⟨0,qp_zero,?_⟩
      ultra [hs] with n hn
      intro i
      exact (hn ⟨i⟩).elim
  · rintro ⟨c,hc,he⟩ b
    refine hc.of_abs_le ?_
    ultra [b.large,b.eval_eq x,he] with n hn hb he
    rw [hb hn]
    exact he _

end Selector

/-- Quasipolynomial batch scalar arrays. -/
def Aqp (I : ℕ → Type) : Subring (∀ n, I n → ℝ) where
  carrier := {x | ∀ a : Selector I, QP (a.eval x)}
  zero_mem' a := by rw [map_zero]; exact qp_zero
  one_mem' a := by rw [map_one]; exact qp_one
  add_mem' hx hy a := by rw [map_add]; exact QP.add (hx a) (hy a)
  mul_mem' hx hy a := by rw [map_mul]; exact QP.mul (hx a) (hy a)
  neg_mem' hx a := by rw [map_neg]; exact QP.neg (hx a)

theorem mem_Aqp {x} : x ∈ Aqp I ↔ ∀ a : Selector I, QP (a.eval x) := Iff.rfl

def Aqp.const (I : ℕ → Type) : ℝ →+* Aqp I where
  toFun r := ⟨fun _ _ => r, mem_Aqp.mpr fun a => by rw [a.eval_uniform (fun _ => r)]; exact qp_std r⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

end OAI.NumberTheory.Langlands.BlochKato.TP.Scale
