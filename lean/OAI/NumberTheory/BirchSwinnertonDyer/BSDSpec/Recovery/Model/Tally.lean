module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Coordinator
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Count.Arithmetic

/-!
# Exhaustive tallies for model-count prediction

Polynomial time at padded, unary inputs (including the model index and
an explicit budget for the full searches). With model index fixed and
limited extension degree, the required budget is a power of the prime.
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model
open FP
open scoped Classical

namespace Count

/-! ### Testing one tuple -/

variable {α : Type} [Code α]

def Table.evaluate (t : Table) (n x : ℕ) (e : Equation) : ℕ :=
  t.sum ((ofDegree e.1 e.2).map fun term =>
    t.mul (t.castInt term.1) (t.prod (term.2.map fun i => digit t.q x (min i n))))

def Table.check (t : Table) (n : ℕ) (eqns : List Equation) (x : ℕ) : Prop :=
  x ≠ 0 ∧ AllIn eqns (fun e => t.evaluate n x e = 0)

@[local fun_prop] theorem Table.check_f {t : α → Table} {n x : α → ℕ}
    {e : α → List Equation} (ht : F t) (hn : F n) (he : F e) (hx : F x) :
    F (fun a => (t a).check (n a) (e a) (x a)) := by
  unfold check evaluate ofDegree
  fun_prop

namespace Atlas
variable {t : Table} {K : Type} [Field K] (v : Atlas t K) (M : Data)

def tuple : M.Tuple K ≃ Fin (t.q ^ (M.n + 1)) :=
  (Equiv.piCongrRight fun _ => v.code).trans finFunctionFinEquiv

lemma tuple_zero : (v.tuple M 0).val = 0 := by
  change ∑ i : M.Ix, (v.code 0).val * t.q ^ (i : ℕ) = 0
  simp [v.zero]

lemma evaluate (x : M.Tuple K) (e : Equation) :
    t.evaluate M.n (v.tuple M x) e = (v.code (M.eval e x)).val := by
  have hd (i : ℕ) : digit t.q (v.tuple M x) (min i M.n) =
      (v.code (x (M.idx i))).val :=
    digit_code (fun j => v.code (x j)) (M.idx i)
  unfold Data.eval evalTerms Table.evaluate
  rw [← v.sum]
  congr 1
  rw [List.map_map]
  apply List.map_congr_left
  rintro ⟨a, l⟩ _
  dsimp only [Function.comp_apply]
  rw [← v.mul, ← v.prod, List.map_map, v.castInt]
  simp [hd, Function.comp_def]

lemma check (x : M.Tuple K) :
    t.check M.n M.eqns (v.tuple M x) ↔ x ≠ 0 ∧ M.Lies x := by
  have ha : (v.tuple M x).val = 0 ↔ x = 0 := by
    rw [← v.tuple_zero M, ← Fin.ext_iff, Equiv.apply_eq_iff_eq]
  have hb (y : K) : (v.code y).val = 0 ↔ y = 0 := by
    rw [← v.zero, ← Fin.ext_iff, Equiv.apply_eq_iff_eq]
  simp only [Table.check, Data.Lies, AllIn, v.evaluate, hb, ne_eq, ha]

end Atlas

/-! ### Reindexing cardinalities -/

lemma sum_range_card {X : Type} {d : ℕ} (e : X ≃ Fin d) (test : ℕ → Prop) (P : X → Prop)
    (h : ∀ x, test (e x) ↔ P x) :
    ∑ i ∈ Finset.range d, (if test i then 1 else 0) = Nat.card {x // P x} := by
  let : Fintype X := Fintype.ofEquiv _ e.symm
  rw [← Fin.sum_univ_eq_sum_range, ← Equiv.sum_comp e, Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  simp [h]

/-! ### Budgets and tally -/

/-- Recall all four inputs are in unary, including the model index.
order chosen generously. -/
def order (a : ℕ) : ℕ :=
  let k := 48 * ((modelAt a).g + 1)
  a + k^3 + k*((modelAt a).n+1)

/-- Loop length: we only need the tally with the full budget in place. -/
def stop (a p k b : ℕ) : ℕ :=
  if p.Prime ∧ 0 < k ∧ k ≤ 48 * ((modelAt a).g + 1) ∧ (b : ℤ) = (p : ℤ) ^ order a
  then capPow b (capPow b p k) ((modelAt a).n+1)
  else 0

def check (a p k b x : ℕ) : Prop :=
  (search p k (capPow b p k) b).check (modelAt a).n (modelAt a).eqns x

/-- Normalized tally: divide number of nonzero solution tuples by q-1. -/
def run (a p k b : ℕ) : ℚ :=
  ((∑ x ∈ Finset.range (stop a p k b), (if check a p k b x then 1 else 0) : ℕ) : ℚ) /
    ((capPow b p k : ℚ) - 1)

@[local fun_prop] theorem order_f {a : α → ℕ} (ha : F a) :
    F (fun x => order (a x)) := by unfold order; fun_prop

theorem run_f : F (fun x : ℕ × ℕ × ℕ × ℕ => run x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold run stop check
  fun_prop

theorem correct (a p k : ℕ) (hp : p.Prime) (hk : 0 < k) (hg : k ≤ 48 * ((modelAt a).g + 1)) :
    ∃ (K : Type) (_ : Field K), Nat.card K = p ^ k ∧
      run a p k (p ^ order a) = (modelAt a).count K := by
  let M := modelAt a
  let b := p ^ order a
  have h₁ : k*k*k ≤ order a :=
    calc k*k*k ≤ (48*(M.g+1))^3 := by rw [pow_succ, sq]; gcongr
         _ ≤ _ := by dsimp only [order, M]; omega
  have h₂ : k*(M.n+1) ≤ order a :=
    (Nat.mul_le_mul_right _ hg).trans (Nat.le_add_left ..)
  have h₃ : k ≤ order a :=
    calc k ≤ k*(M.n+1) := by rw [Nat.mul_succ]; omega
         _ ≤ _ := h₂
  have hs : capPow b p k = p^k :=
    min_eq_right (Nat.pow_le_pow_right hp.pos h₃)
  let t := search p k (p^k) b
  obtain ⟨(hq : t.q = _), K, _, ⟨(v : Atlas t K)⟩⟩ :=
    search_spec hp hk (Nat.pow_le_pow_right hp.pos h₁)
  have hstop : stop a p k b = t.q ^ (M.n+1) := by
    have hb : (b : ℤ) = (p : ℤ) ^ order a := by simp [b]
    rw [stop, _root_.ite_eq_left ⟨hp,hk,hg,hb⟩, hs, capPow, hq]
    exact min_eq_right (by rw [← pow_mul]; exact Nat.pow_le_pow_right hp.pos h₂)
  have hcard : Nat.card K = p^k := by rw [Nat.card_congr v.code, Nat.card_fin, hq]
  refine ⟨K, inferInstance, hcard, ?_⟩
  change run _ _ _ b = M.count K
  rw [run, hstop, hs, Data.count, hcard]
  rw [sum_range_card (v.tuple M) _ (fun x => M.Lies x ∧ x ≠ 0)]
  intro x
  rw [check, hs]
  exact (v.check M x).trans and_comm

end Count

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Count in
public theorem nonempty_tally : Nonempty Tally :=
  ⟨{
    order := order
    run x := run x.1 x.2.1 x.2.2.1 x.2.2.2
    fast_order := order_f .ident
    fast_run := run_f
    correct := correct
  }⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model
