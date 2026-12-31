module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.JEq
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcX
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySlice

/-!
# Jet agreement across a seam

Tangential differentiation and induction on
order; user supplies agreement for the evolution law (time acceleration in
terms of the first and mixed jets). To use at translated times, precompose
one field with a translation.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave

set_option autoImplicit false
open scoped Accelerate FastAdditive

open Set

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {D : Set (X 3)} {t : ℝ} {u v : X 4 → E}

/-- Tangential differentiation, with no loss of agreement order. -/
theorem jEq_space {n : ℕ∞} (h : ∀ x ∈ D, JEq (X.cons t x) n u v)
    (s : Fin 3) {x} (hx : x ∈ closure (interior D))
    (hu : CAt (n+1) u (X.cons t x)) (hv : CAt (n+1) v (X.cons t x)) :
    JEq (X.cons t x) n (pd s.succ u) (pd s.succ v) := by
  refine ⟨hu.pd _ le_rfl, hv.pd _ le_rfl, fun w hw => ?_⟩
  change pds w (pds [s.succ] u) _ = pds w (pds [s.succ] v) _
  rw [← pds_append, ← pds_append]
  have π := List.perm_append_singleton s.succ w
  have len : ↑(w ++ [s.succ]).length ≤ n+1 := by
    simp [hw]
  rw [pds_perm π (hu.lower len), pds_perm π (hv.lower len), pds_cons, pds_cons]
  have le : 1 + (w.length : ℕ∞) ≤ n+1 := by rw [add_comm]; gcongr
  have uc := hu.pds w le
  have vc := hv.pds w le
  rw [← pd_slice s uc.diff1, ← pd_slice s vc.diff1]
  refine (JEq.of_closure (cAt_slice uc) (cAt_slice vc) ?_).jets [s] le_rfl
  exact closure_mono (interior_mono (fun y hy => (h y hy).jets w hw)) hx

private theorem zeroStep {z} (hu : CAt 0 u z) (hv : CAt 0 v z)
    (h : u z = v z) : JEq z 0 u v :=
  ⟨hu, hv, by simpa using h⟩

private theorem succStep {z} {n : ℕ∞} (hu : CAt (n+1) u z) (hv : CAt (n+1) v z)
    (h : u z = v z) (hd : ∀ i, JEq z n (pd i u) (pd i v)) : JEq z (n+1) u v := by
  refine ⟨hu, hv, fun w => ?_⟩
  induction w using List.reverseRecOn with
  | nil => exact fun _ => h
  | append_singleton w i _ =>
    simp only [List.length_append, List.length_singleton, pds_append]
    exact fun len => (hd i).jets w (by simpa using len)

/-- Cauchy jet recursion at a noncharacteristic seam. -/
theorem jEq_seam {k : ℕ∞} (hd : D ⊆ closure (interior D))
    (hu : ∀ x ∈ D, CAt k u (X.cons t x))
    (hv : ∀ x ∈ D, CAt k v (X.cons t x))
    (h : ∀ x ∈ D, u (X.cons t x) = v (X.cons t x) ∧
      pd 0 u (X.cons t x) = pd 0 v (X.cons t x))
    (step : ∀ (j : ℕ), j + 2 ≤ k → ∀ x ∈ D,
      JEq (X.cons t x) j u v →
      (∀ i, JEq (X.cons t x) j (pd i u) (pd i v)) →
      (∀ (s : Fin 3) i, JEq (X.cons t x) j (pds [s.succ, i] u) (pds [s.succ, i] v)) →
      JEq (X.cons t x) j (pds [0, 0] u) (pds [0, 0] v)) :
    ∀ x ∈ D, JEq (X.cons t x) k u v := by
  suffices fin : ∀ n : ℕ, n ≤ k → ∀ x ∈ D, JEq (X.cons t x) n u v from
    fun x hx => ⟨hu x hx, hv x hx, fun w hw => (fin _ hw x hx).jets w le_rfl⟩
  intro n
  induction n with
  | zero =>
    intro hk x hx
    exact zeroStep ((hu x hx).lower hk) ((hv x hx).lower hk) (h x hx).1
  | succ n ih =>
    rw [Nat.cast_succ]
    intro hk x hx
    have low := ih (le_self_add.trans hk)
    have cu := (hu x hx).lower hk
    have cv := (hv x hx).lower hk
    refine succStep cu cv (h x hx).1
      (Fin.cases ?_ fun s => jEq_space low s (hd hx) cu cv)
    -- Left to show agreement through order n for velocity.
    have pu i := cu.pd (l := n) i le_rfl
    have pv i := cv.pd (l := n) i le_rfl
    cases n with
    | zero => exact zeroStep (pu _) (pv _) (h x hx).2
    | succ j =>
      rw [Nat.cast_succ] at low pu pv ⊢
      -- Agreement through order j: first and mixed jets, so acceleration too.
      have h₁ i y (hy : y ∈ D) := (low y hy).pd (m := j) i le_rfl
      have h₂ s i := jEq_space (h₁ i) s (hd hx) (pu i) (pv i)
      have lk : (j : ℕ∞) + 2 ≤ k := by simpa [add_assoc, one_add_one_eq_two] using hk
      have acc := step j lk x hx ((low x hx).lower le_self_add) (fun i => h₁ i x hx) h₂
      exact succStep (pu _) (pv _) (h x hx).2 (Fin.cases acc (fun s => h₂ s _))

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave
