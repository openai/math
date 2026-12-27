module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.StatementsRecoveryTarget
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP.Total
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Hankel.Hankel
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.P5RecoveryTarget

/-!
# Hankel extrapolation of traces
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Box

open Real Set FP
open Complex (I)

namespace Fill

open Hankel
open scoped Classical

def row (samples : ℕ → ℤ) (shift i j : ℕ) : ℂ := samples (shift + (i+j))

def detect (d : ℕ) (samples : ℕ → ℤ) : ℕ :=
  Nat.findGreatest (fun b => detN b (row samples 0) ≠ 0) d

/-- Targeting trace j given samples from a onwards (only uses first 2d).
Use largest nonzero Hankel determinant through d. -/
def trace (d a j : ℕ) (samples : ℕ → ℤ) : ℤ :=
  let b := detect d samples
  round (entryN (move a j (matN b (row samples 0)) (matN b (row samples 1))) 0 0).re

/-- Extrapolation lemma for pure power sums. -/
theorem correct {d b a : ℕ} (m l : Fin b → ℂ)
    (hm : ∀ i, m i ≠ 0) (hl : Function.Injective l) (hz : ∀ i, l i ≠ 0) (hb : b ≤ d)
    (samples : ℕ → ℤ)
    (h : ∀ k, k < 2*d → (samples k : ℂ) = seq m l (a+k))
    (j : ℕ) :
    trace d a j samples = round (seq m l j).re := by
  have block_eq (t n : ℕ) (ht : t ≤ 1) (hn : n ≤ d) :
      matN n (row samples t) = block (seq m l) (a+t) n := by
    ext i r : 2
    rw [matN_apply,row,h _ (by omega),block,Matrix.of_apply,add_assoc]
  have size : detect d samples = b := by
    refine Nat.findGreatest_eq_iff.mpr ⟨hb, fun _ => ?_, ?_⟩
    · rw [detN, block_eq _ _ (by decide) hb]
      exact det_ne m l hl _ fun i => mul_ne_zero (hm i) (pow_ne_zero _ (hz i))
    · intro n high hn
      rw [detN, block_eq _ _ (by decide) hn, not_ne_iff]
      exact det_zero m l _ _ high
  simp only [trace]
  rw [size, block_eq 0 _ (by decide) hb, block_eq 1 _ le_rfl hb, add_zero,
    move_eq m l hl hm hz]
  rcases b with (_|b)
  · simp [Hankel.seq,entryN]
  · simp [entryN,block]

theorem trace_zero (d a j : ℕ) : trace d a j (fun _ => 0) = 0 := by
  simpa [Hankel.seq] using correct (a:=a) (0 : Fin 0 → ℂ) 0
    (fun i => i.elim0) (fun {i} => i.elim0) (fun i => i.elim0)
    (Nat.zero_le d) (fun _ => 0) (by simp [Hankel.seq]) j

theorem trace_t {T : Target} {g p a j : ℕ} (hg : T.g ≤ g)
    (samples : ℕ → ℤ) (h : ∀ i < 4*g, samples i = T.t p (a+i)) :
    trace (2*g) a j samples = T.t p j := by
  let E := eigen (T.P p)
  let s := E.toFinset
  let m z : ℂ := E.count z
  have eq k : seq (values s m) (values s id) k = T.t p k := by
    rw [seq_values,T.t_cast,powers,Finset.sum_multiset_map_count]
    simp only [nsmul_eq_mul]
    rfl
  have r : s.card ≤ 2*g := by
    apply E.toFinset_card_le.trans
    unfold E
    rw [card_eigen (T.constant p)]
    exact (T.degree p).trans (Nat.mul_le_mul_left 2 hg)
  have hm z (hz : z ∈ s) : m z ≠ 0 :=
    Nat.cast_ne_zero.mpr (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hz)).ne'
  have hz z (hz : z ∈ s) : id z ≠ 0 := by
    change z ≠ 0
    rintro rfl
    have h₀ : 0 ∈ eigen (T.P p) := Multiset.mem_toFinset.mp hz
    have h₁ := Polynomial.isRoot_of_mem_roots h₀
    rw [Polynomial.IsRoot, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_reverse,
      Polynomial.leadingCoeff_eq_zero] at h₁
    have e := coeff_toC (T.P p) 0
    rw [h₁,T.constant] at e
    simp at e
  rw [correct (a:=a) _ _ (values_ne s hm) (values_injective s (f := id) (injOn_id _))
    (values_ne s hz) r samples (fun k hk => by rw [eq,h k (by omega)]), eq]
  simp

variable {α : Type} [Code α] {n : α → ℕ}

abbrev Family (n : α → ℕ) := ∀ x, Matrix (Fin (n x)) (Fin (n x)) ℂ

/-- Exact FP entries without bounds checks. -/
def Fast (A : Family n) : Prop :=
  ∃ a : α → ℕ → ℕ → ℂ, FC (fun x : α × ℕ × ℕ => a x.1 x.2.1 x.2.2) ∧ ∀ x, matN (n x) (a x) = A x

namespace Fast

variable {A B : Family n}

theorem inv (h : Fast A) (hn : F n) : Fast (fun x => (A x)⁻¹) := by
  obtain ⟨a,ha,eq⟩ := h
  refine ⟨fun x => invN (n x) (a x), ?_, fun x => by rw [matN_invN,eq]⟩
  fun_prop

theorem pow {j : α → ℕ} (h : Fast A) (hj : F j) (hn : F n) : Fast (fun x => A x ^ j x) := by
  obtain ⟨a,ha,eq⟩ := h
  refine ⟨fun x => powN (n x) (a x) (j x), ?_, fun x => by rw [matN_powN,eq]⟩
  fun_prop

theorem mul (h : Fast A) (g : Fast B) (hn : F n) : Fast (fun x => A x * B x) := by
  obtain ⟨a,ha,ea⟩ := h
  obtain ⟨b,hb,eb⟩ := g
  refine ⟨fun x i j => ∑ k ∈ Finset.range (n x), a x i k * b x k j, by fun_prop, fun x => ?_⟩
  dsimp only
  ext i j : 2
  rw [← ea,← eb,matN_apply, Matrix.mul_apply, ← Fin.sum_univ_eq_sum_range]
  rfl

theorem first (h : Fast A) (hn : F n) : FC (fun x => entryN (A x) 0 0) := by
  obtain ⟨a,ha,ea⟩ := h
  have : FC (fun x => if 0 < n x then a x 0 0 else 0) := by fun_prop
  refine this.congr fun x => ?_
  rw [← ea, entryN]
  split_ifs <;> rfl

end Fast

@[fun_prop] theorem f_trace {d a j : α → ℕ} {samples : α → ℕ → ℤ}
    (hd : F d) (ha : F a) (hj : F j) (hs : F (fun x : α × ℕ => samples x.1 x.2)) :
    F (fun x => trace (d x) (a x) (j x) (samples x)) := by
  let b x := detect (d x) (samples x)
  have hb : F b := by unfold b detect row; fun_prop
  let M (s : ℕ) : Family b := fun x => matN (b x) (row (samples x) s)
  have h s : Fast (M s) :=
    ⟨_, by unfold row; fun_prop, fun _ => rfl⟩
  have c := ((h 0).inv hb).mul (h 1) hb
  have r := ((h 0).mul (c.pow hj hb) hb).mul ((c.pow ha hb).inv hb) hb
  exact (r.first hb).re.roundR

end Fill

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Box
