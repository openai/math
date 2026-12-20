module
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.BigOperators.Fin
public import OAI.NumberTheory.RankCircuits.Cash

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

namespace Burke

/-- One usable route. Nodes y select one Y entry in
each column i of some prefix, row increasing. Marks x additionally
select an X entry for some such i's, lane decreasing (all orders strict). -/
structure Route (l m n : ℕ) where
  x : Fin l → Fin n → Prop
  y : Fin l → Fin m → Prop
  xchain {i j i' j'} : x i j → x i' j' → i ≤ i' → j ≤ j' → i=i' ∧ j=j'
  ychain {i k i' k'} : y i k → y i' k' → i ≤ i' → k' ≤ k → i=i' ∧ k=k'
  closed {i k i'} : y i k → i' ≤ i → ∃ k', y i' k'
  link {i j} : x i j → ∃ k, y i k

variable {l m n : ℕ}
variable {x : Fin l → Fin n → ℕ} {y : Fin l → Fin m → ℕ}

def Route.marks (r : Route l m n) :=
  ∑ i, ∑ j, if r.x i j then (1:ℕ) else 0

/-- Pack routes totaling a marks within given capacities. -/
def Packs (x : Fin l → Fin n → ℕ) (y : Fin l → Fin m → ℕ) (a : ℕ) : Prop :=
  ∃ (U : Type) (_ : Fintype U) (r : U → Route l m n),
    (∀ i j, (∑ u, if (r u).x i j then 1 else 0) ≤ x i j) ∧
    (∀ i k, (∑ u, if (r u).y i k then 1 else 0) ≤ y i k) ∧
    a = ∑ u, (r u).marks

/-- Maximum total marks. -/
def bonus (x : Fin l → Fin n → ℕ) (y : Fin l → Fin m → ℕ) : ℕ :=
  sSup {a | Packs x y a}

theorem Packs.le {a} (h : Packs x y a) : a ≤ ∑ i, ∑ j, x i j := by
  obtain ⟨U,_,r,hx,_,rfl⟩ := h
  simp only [Route.marks]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun j _ => hx i j

theorem packs_bdd : BddAbove {a | Packs x y a} :=
  ⟨_,fun _ h => Packs.le h⟩

theorem Packs.wins {a} (h : Packs x y a) : a ≤ bonus x y :=
  le_csSup packs_bdd h

theorem win (x : Fin l → Fin n → ℕ) (y : Fin l → Fin m → ℕ) : Packs x y (bonus x y) :=
  Nat.sSup_mem (show {a | Packs x y a}.Nonempty from
    ⟨0,Empty,inferInstance,Empty.elim,by simp⟩) packs_bdd

theorem bonus_mono {x' y'} (hx : x ≤ x') (hy : y ≤ y') :
    bonus x y ≤ bonus x' y' := by
  obtain ⟨U,_,r,rx,ry,e⟩ := win x y
  exact Packs.wins ⟨U,_,r,fun i j => (rx i j).trans (hx i j),
    fun i k => (ry i k).trans (hy i k),e⟩

def unit (j : Fin n) : Route 1 1 n where
  x _ j' := j=j'
  y _ _ := True
  xchain h h' _ _ := ⟨Subsingleton.elim ..,h.symm.trans h'⟩
  ychain _ _ _ _ := ⟨Subsingleton.elim ..,Subsingleton.elim ..⟩
  closed _ _ := ⟨0,trivial⟩
  link _ := ⟨0,trivial⟩

/-- Scalar case: mark all X-capacity if Y-capacity suffices. -/
theorem bonus_unit (x : Fin 1 → Fin n → ℕ) (y : Fin 1 → Fin 1 → ℕ)
    (h : ∑ j, x 0 j ≤ y 0 0) : ∑ j, x 0 j ≤ bonus x y := by
  refine Packs.wins ⟨(j : Fin n) × Fin (x 0 j), inferInstance,
    fun u => unit u.1, ?_, ?_, ?_⟩
  · intro i j; rw [Subsingleton.elim i 0,Fintype.sum_sigma]
    rw [Finset.sum_eq_single j]
    · simp [unit]
    · intro _ _ e; simp [unit,e]
    · simp
  · intro i k; rw [Subsingleton.elim i 0,Subsingleton.elim k 0]
    simpa [unit,Fintype.sum_sigma]
  · rw [Fintype.sum_sigma]
    have step (j : Fin n) : (unit j).marks = 1 := by
      unfold Route.marks
      rw [Fin.sum_univ_one, Finset.sum_eq_single j]
      · simp [unit]
      · intro _ _ e; simp [unit,e.symm]
      · simp
    simp [step]

end Burke
end OAI.NumberTheory.EllipticRank.Apex
