module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream.Gimbal
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream.Arena.Backwind
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Context

/-!
# Beacon criterion

Compute a layer assay using alternative lifts matching only modulo
a negligible-at-low ideal.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream

open LatticeModifications PIT Supply Cube Filter
open scoped Ac Topology

variable {I D ι : Type} {M : Machine I} {n : ℕ} {i : I}

variable {C : I → Ac.{0}} [∀ i, Abel (C i)]
namespace Gimbal
variable (p : Gimbal M D C)


variable [∀ i, Measured (C i)]

/-- Negligible with year multipliers `factor/unit`. -/
def Tiny (s : Station I) (factor : I → ℝ) (m : I → Marker)
    (x : I → ℝ) :=
  Tendsto (fun i => (factor i * x i) / s.unit m i) s.U.f (𝓝 0)

variable {s : Station I} {factor : I → ℝ} {m : I → Marker} {x y : I → ℝ}

lemma Tiny.add (h : Tiny s factor m x) (h' : Tiny s factor m y) :
    Tiny s factor m (fun i => x i + y i) := by
  simpa only [add_zero,mul_add,add_div,Tiny] using Tendsto.add h h'

lemma Tiny.sum {ι : Type} [Fintype ι] {z : ι → I → ℝ}
    (h : ∀ j, Tiny s factor m (z j)) :
    Tiny s factor m (fun i => ∑ j, z j i) := by
  simpa [Tiny, Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul] using
    tendsto_finsetSum Finset.univ (fun j _ => h j)

lemma Tiny.smaller (h : Tiny s factor m y) (nn : ∀ i, 0 ≤ factor i)
    (hx : ∀ i, 0 ≤ x i) (le : ∀ᶠ i in s.U.f, x i ≤ y i) :
    Tiny s factor m x := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h

  · exact Eventually.of_forall fun i =>
      div_nonneg (mul_nonneg (nn i) (hx i)) (s.unit_pos m i).le
  · exact le.mono fun i hi => div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hi (nn i)) (s.unit_pos m i).le

variable (s factor m)

def Sure (q : Motion M n) (base : I → Grade) (yaw : Vtx n → D) (k : ℕ) :=
  Tendsto (fun i => (p.dose factor).score i (q i) (base i) yaw k / s.unit m i) s.U.f (𝓝 0)

variable {s factor m}

theorem beacon (nn : ∀ i, 0 ≤ factor i)
    {q : Motion M n} {base : I → Grade} {yaw : Vtx n → D} {k : ℕ}
    (ok : ∀ᶠ i in s.U.f, p.Ok (q i))
    (J : ∀ i v, Sb (p.room (seat (q i) (base i) v)))
    (small : ∀ v, level v = k ∨ level v = k+1 →
      Tiny s factor m (fun i => len _ ((J i v).defect (p.low (yaw v) _))))
    (e : ∀ i, p.Arrow (p.arc (q i) (base i)))
    (agree : ∀ᶠ i in s.U.f, ∀ v w g f, p.takes ((p.arc (q i) (base i)).step v w g) f →
      ∀ z, e i v w g z - f z ∈ J i w)
    (tiny : Tiny s factor m (fun i => (p.assay _ yaw (e i)).cost (len _) k)) :
    p.Sure s factor m q base yaw k := by
  let err (l) (i) := ∑ v : Layer n l, len _ ((J i v).defect (p.low (yaw v) _))

  have hk : Tiny s factor m (err k) := Tiny.sum fun v => small v (.inl v.property)
  have hn : Tiny s factor m (err (k+1)) := Tiny.sum fun v => small v (.inr v.property)
  refine ((tiny.add hk).add hn).smaller nn (fun i => Arena.cost_nonneg ..) ?_
  filter_upwards [ok,agree] with i hi he
  exact Arena.backwind (len _) (p.panel (q i) (base i) yaw)
    (e i) (J i) (fun v w g => he v w g _ (p.choose_flies hi (base i) v w g)) k

end Gimbal
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream
