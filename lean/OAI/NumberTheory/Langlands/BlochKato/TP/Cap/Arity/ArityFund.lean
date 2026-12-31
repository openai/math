module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Cap.Arity.ArityTree

/-!
# Row witnesses for capping
A semiring bookkeeping device wraps the elementary row pairing trick.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Cap

open ED ED.Torsion

namespace Arity

variable {X I : Type}

def allowance (s : Set (X → K0)) (d : ℕ) : Space X where
  carrier := { f | Built s d f }
  zero_mem' := Built.zero
  add_mem' := Built.add
  smul_mem' := fun _ _ => Built.smul _

/-- A dual space to `U` in the weak sense that some pairing gives 1 and all pairings are
in our allowance. No independence or rank bound needed. -/
def Funded (s : Set (X → K0)) (d : ℕ) (U : Space X) : Prop :=
  ∃ V : Space X, 1 ≤ U * V ∧ U * V ≤ allowance s d

namespace Funded

variable {s : Set (X → K0)} {d e : ℕ} {U U' : Space X}

lemma one : Funded s 0 1 := by
  refine ⟨1, ?_⟩
  rw [mul_one]
  exact ⟨le_rfl, Submodule.one_le.mpr Built.one⟩

lemma of_dvd (h : Funded s d U) (dvd : U' ∣ U) : Funded s d U' := by
  obtain ⟨W, rfl⟩ := dvd
  obtain ⟨V, h⟩ := h
  exact ⟨W * V, by rwa [← mul_assoc]⟩

lemma mul (h : Funded s d U) (h' : Funded s e U') : Funded s (d + e) (U * U') := by
  obtain ⟨V, lo, hi⟩ := h
  obtain ⟨V', lo', hi'⟩ := h'
  refine ⟨V * V', ?_⟩
  rw [mul_mul_mul_comm]
  exact ⟨one_le_mul lo lo', Submodule.mul_le.mpr fun _ hf _ hg => Built.mul (hi hf) (hi' hg)⟩

lemma pow (h : Funded s d U) (n : ℕ) : Funded s (d * n) (U ^ n) := by
  induction n with
  | zero => rw [mul_zero, pow_zero]; exact one
  | succ n ih => rw [Nat.mul_succ, pow_succ]; exact ih.mul h

lemma prod {u : I → Space X} (h : ∀ i, Funded s 1 (u i)) (t : Finset I) :
    Funded s t.card (∏ i ∈ t, u i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.card_empty, Finset.prod_empty]; exact one
  | @insert i t hi ih =>
    rw [Finset.card_insert_of_notMem hi, Finset.prod_insert hi, mul_comm]
    exact ih.mul (h i)

variable [Quartic] {x : X → P}

lemma total (exch : Exchange X) [Fintype I] {x : I → X → P} (h : ∀ i, Funded s 1 (C (x i))) :
    Funded s (6 * Fintype.card I ^ 2) (C (∑ i, x i)) := by
  have h' := prod h .univ
  rw [Finset.card_univ] at h'
  rw [show 6 * Fintype.card I ^ 2 = Fintype.card I * (6 * Fintype.card I) by ring]
  exact (h'.pow _).of_dvd (exch.total_dvd x)

lemma of_ref {q : X → Mat K0} (hq : ∀ t, IsRef (x t) (q t))
    (b : ∀ i j, Built s d (fun t => q t i j)) :
    Funded s d (C x) := by
  choose r hr eq using hq
  let f (j : Vec) (t : X) := r t j
  refine ⟨Submodule.span K0 (Set.range f), Submodule.one_le.mpr ?_, ?_⟩
  · rw [← show ∑ i, col x i * f i = 1 from funext fun t => by rw [Finset.sum_apply]; exact hr t]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.mul_mem_mul (col_mem x i) (Submodule.subset_span ⟨i, rfl⟩)
  · rw [C, Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    simp_rw [eq] at b
    exact b i j

lemma extract {g} {V : Space X} (h : g ∈ C x * V) :
    ∃ r : Vec → X → K0, (∀ i, r i ∈ V) ∧ ∑ i, col x i * r i = g := by
  refine Submodule.mul_induction_on h ?_ ?_
  · intro u hu v hv
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hu
    exact ⟨fun i => c i • v, fun _ => V.smul_mem _ hv,
      by simp [Finset.sum_mul]⟩
  · rintro _ _ ⟨r, hr, rfl⟩ ⟨t, ht, rfl⟩
    exact ⟨r + t, fun i => add_mem (hr i) (ht i), by simp [mul_add, Finset.sum_add_distrib]⟩

lemma ref_cap (h : Funded s d (C x)) :
    ∃ q : X → Mat K0, (∀ t, IsRef (x t) (q t)) ∧ ∀ i j, Built s d (fun t => q t i j) := by
  obtain ⟨V, lo, hi⟩ := h
  obtain ⟨r, hr, e⟩ := extract (Submodule.one_le.mp lo)
  refine ⟨fun t => Matrix.vecMulVec (coords (x t)) (fun i => r i t),
    fun t => ⟨_, ?_, rfl⟩, fun i j => hi (Submodule.mul_mem_mul (col_mem x i) (hr j))⟩
  simpa only [Finset.sum_apply] using! congrFun e t

end Funded

end Arity

end OAI.NumberTheory.Langlands.BlochKato.TP.Cap
