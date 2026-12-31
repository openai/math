module

public import OAI.ArithmeticGeometry.Langlands.LAND.Geometry.Lens
import OAI.ArithmeticGeometry.Langlands.LAND.Geometry.Lens.Quad
import OAI.ArithmeticGeometry.Langlands.LAND.Geometry.Pack

/-!
# Exchangeable cloud step
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.LAND.Geometry

namespace Lens

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E → ℝ} (l : Lens f)

open Finset

private theorem map_total {ι α β : Type} (s : Finset ι) (v : ι → Multiset α) (f : α → β) :
    (∑ i ∈ s, v i).map f = ∑ i ∈ s, (v i).map f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [sum_insert hi, sum_insert hi, Multiset.map_add, ih]

private theorem erase {ι : Type} {v : ι → Profile E} {s : Finset ι}
    (hv : ∀ i ∈ s, energy (v i) = 0) (t : Profile E) :
    l.d (t + ∑ i ∈ s, v i) = l.d t := by
  apply l.idle
  classical
  induction s using Finset.induction_on with
  | empty => simp [energy]
  | @insert i s hi ih =>
    rw [sum_insert hi, energy, mass_add]
    exact (congrArg₂ (·+·) (hv i (mem_insert_self ..))
      (ih (fun j hj => hv j (mem_insert_of_mem hj)))).trans (add_zero _)

/-- Use any intermediate colors b to split simultaneous transitions. -/
theorem step {α : Type} (m : Multiset α) (a b c : α → E) (t : Profile E) :
    l.d (m.map (fun i => (a i, c i)) + t) ≤
      √(mass f (m.map fun i => (a i, b i))) +
      l.d (m.map (fun i => (b i, c i)) + (t + m.map (fun i => (a i, b i)))) := by
  refine pack (l.nn _) fun n => ?_
  let I := Fin (n+1)
  let z (v : Bool) := if v then c else a
  let col (k : I) (x : α) (e : Bool × I) := if k = e.2 then z e.1 x else b x
  let tail (x : E × E) (v : Bool) := if v then x.2 else x.1
  let M := t.map (fun x (e : Bool × I) => tail x e.1) + ∑ k, m.map (col k)
  obtain ⟨X, _, _, _, p, hp⟩ := l.cloud M
  let last (v : Bool) := t.map (fun x => (x.1, tail x v))
  let cols (v : Bool) (i j k : I) := m.map (fun x => (col k x (false,i), col k x (v,j)))
  have core i v j : dist (p (false,i)) (p (v,j)) =
      l.d (last v + ∑ k, cols v i j k) := by
    rw [hp]
    simp only [M, Multiset.map_add, map_total, Multiset.map_map]
    rfl
  have blank v i j k (hi : k ≠ i) (hj : k ≠ j) : energy (cols v i j k) = 0 := by
    simp only [cols, col, ite_eq_right hi, ite_eq_right hj, energy_diagonal]
  have last_eq : last true = t := by simp [last, tail]
  let A := m.map fun x => (a x, b x)
  let B v := m.map fun x => (b x, z v x)
  have off i v j (h : i ≠ j) : dist (p (false,i)) (p (v,j)) = l.d (last v + (A + B v)) := by
    rw [core, ← add_sum_erase _ _ (mem_univ i),
      ← add_sum_erase _ _ (mem_erase.mpr ⟨h.symm, mem_univ j⟩)]
    rw [show cols v i j i = A by simp [cols, col, z, A, h],
      show cols v i j j = B v by simp [cols, col, B, h.symm],
      ← add_assoc A, ← add_assoc, l.erase]
    intro k hk
    exact blank _ _ _ _ (mem_erase.mp (mem_erase.mp hk).2).1 (mem_erase.mp hk).1
  refine ⟨X, inferInstance, inferInstance, inferInstance,
    fun i => p (false,i), fun i => p (true,i), ?_, ?_, ?_⟩
  · intro i j
    rcases eq_or_ne i j with rfl | h
    · rw [dist_self, zero_pow (by decide)]
      exact mul_nonneg (by norm_num) (mass_nonneg l.positive _)
    have e : B false = turn A := by
      rw [turn, Multiset.map_map]
      rfl
    rw [off i false j h, e, l.idle_first _ _ (by simp [last, tail])]
    exact l.mirrored _
  · intro i
    rw [core, last_eq, ← add_sum_erase _ _ (mem_univ i), ← add_assoc, l.erase, add_comm]
    · simp [cols, col, z]
    · intro k hk
      exact blank _ _ _ _ (mem_erase.mp hk).1 (mem_erase.mp hk).1
  · intro i j h
    rw [off i true j h, last_eq, ← add_assoc, add_comm]
    rfl

end Lens
end OAI.ArithmeticGeometry.Langlands.LAND.Geometry
