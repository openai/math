module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Transfer.Ultra
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Force
public import Mathlib.Algebra.BigOperators.Finprod

/-!
# Imposing small-cost constraints on representatives

For the transfer of estimates priced in entropy: conditions of negligible total
cost can be imposed. This works locally on representatives of a particular
element, with no ambient Stone/compactness requirements.

We also give versions for batches of constraints.
-/

public section

open Filter
open scoped ENNReal Topology

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Point.Transfer

variable {I : Type} {src : I → Point} {u : Ultrafilter I} {s : I → ℝ≥0∞}
variable {κ : I → Cardinal.{0}} (T : Transfer src u s κ)

section

variable {X Y : I → Type}
variable [∀ i, MulAction (src i).M (X i)] [∀ i, Nonempty (X i)]
variable [∀ i, MulAction (src i).M (Y i)] [∀ i, Nonempty (Y i)]

/-- Stable constraint of negligible price on representatives of `x`. -/
theorem mem_tiny {c : I → ℝ} (hc : Tendsto (fun i => s i * ENNReal.ofReal (c i)) u (𝓝 0))
    {P : ∀ i, X i → Prop} (h : ∀ᶠ i in u, ∀ x, P i x → ∀ g : (src i).M, P i (g • x))
    {x : T.Obj X}
    (k : ∀ᶠ ω in T.env, (src (T.idx ω)).Force (c (T.idx ω))
      (fun g => P (T.idx ω) (g • T.rep x ω))) :
    ∀ᶠ ω in T.env, P (T.idx ω) (T.rep x ω) := by
  let A (i) := {y : X i | (src i).Force (c i) (fun g => P i (g • y))}
  have sa : ∀ᶠ i in u, (src i).Stable (A i) := Eventually.of_forall fun i g y hy =>
    (Force.residual hy g).imp fun t ht => by rw [← mul_smul]; exact ht
  let B (i) := {y : X i | P i y}
  have sb : ∀ᶠ i in u, (src i).Stable (B i) :=
    h.mono fun _ hp g y hy => hp y hy g
  suffices T.set A ⊆ T.set B from @this x k
  rw [T.set_subset_iff_tendsto sa sb]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc
  · exact fun _ => bot_le
  · intro i
    exact mul_le_mul_right (Force.h_le fun _ hy => hy) _

theorem solve_tiny {c : I → ℝ}
    (hc : Tendsto (fun i => s i * ENNReal.ofReal (c i)) u (𝓝 0))
    (P : ∀ i, X i → Y i → Prop)
    (h : ∀ᶠ i in u, ∀ a b, P i a b → ∀ g : (src i).M, P i (g • a) (g • b))
    {x : T.Obj X}
    (k : ∀ᶠ ω in T.env, (src (T.idx ω)).Force (c (T.idx ω))
      (fun g => ∃ b, P (T.idx ω) (g • T.rep x ω) b)) :
    ∃ y : T.Obj Y, ∀ᶠ ω in T.env, P (T.idx ω) (T.rep x ω) (T.rep y ω) := by
  apply T.solve (fun i => {p | P i p.1 p.2}) (h.mono fun _ hp g _ hh => hp _ _ hh g)
  exact T.mem_tiny hc (P := fun i a => ∃ b, P i a b)
    (h.mono fun _ hp _ ⟨_,t⟩ g => ⟨_,hp _ _ t g⟩) k

variable {J : I → Type} [∀ i, Finite (J i)] {c : ∀ i, J i → ℝ}

private theorem many {E : Point} {ι : Type} [Finite ι]
    {f : ι → ℝ} {P : ι → E.M → Prop} (h : ∀ j, E.Force (f j) (P j)) :
    E.Force (∑ᶠ j, f j) (fun g => ∀ j, P j g) := by
  let := Fintype.ofFinite ι
  rw [finsum_eq_sum_of_fintype]
  exact Force.pi h

theorem mem_many
    (hc : Tendsto (fun i => s i * ENNReal.ofReal (∑ᶠ j, c i j)) u (𝓝 0))
    (P : ∀ i, J i → X i → Prop)
    (h : ∀ᶠ i in u, ∀ j a, P i j a → ∀ g : (src i).M, P i j (g • a))
    {x : T.Obj X}
    (k : ∀ᶠ ω in T.env, ∀ j, (src (T.idx ω)).Force (c (T.idx ω) j)
      (fun g => P (T.idx ω) j (g • T.rep x ω))) :
    ∀ᶠ ω in T.env, ∀ j, P (T.idx ω) j (T.rep x ω) :=
  T.mem_tiny hc (P := fun i a => ∀ j, P i j a)
    (h.mono fun _ f a t g j => f j a (t j) g) (k.mono fun _ f => many f)

variable {Z : ∀ i, J i → Type}
variable [∀ i j, MulAction (src i).M (Z i j)] [∀ i j, Nonempty (Z i j)]

theorem solve_many
    (hc : Tendsto (fun i => s i * ENNReal.ofReal (∑ᶠ j, c i j)) u (𝓝 0))
    (P : ∀ i j, X i → Z i j → Prop)
    (h : ∀ᶠ i in u, ∀ j a b, P i j a b → ∀ g : (src i).M, P i j (g • a) (g • b))
    (x : T.Obj X)
    (k : ∀ᶠ ω in T.env, ∀ j, (src (T.idx ω)).Force (c (T.idx ω) j)
      (fun g => ∃ b, P (T.idx ω) j (g • T.rep x ω) b)) :
    ∃ y : T.Obj (fun i => ∀ j, Z i j), ∀ᶠ ω in T.env, ∀ j,
      P (T.idx ω) j (T.rep x ω) (T.rep y ω j) :=
  T.solve_tiny hc (Y := fun i => ∀ j, Z i j) (fun i a b => ∀ j, P i j a (b j))
    (h.mono fun _ f _ _ t g j => f j _ _ (t j) g)
    (k.mono fun _ f => (many f).imp fun _ t => Classical.axiomOfChoice t)

theorem mem_many₂
    (hc : Tendsto (fun i => s i * ENNReal.ofReal (∑ᶠ j, c i j)) u (𝓝 0))
    (P : ∀ i, J i → X i → Y i → Prop)
    (h : ∀ᶠ i in u, ∀ j a b, P i j a b → ∀ g : (src i).M, P i j (g • a) (g • b))
    (x : T.Obj X) (y : T.Obj Y)
    (k : ∀ᶠ ω in T.env, ∀ j, (src (T.idx ω)).Force (c (T.idx ω) j)
      (fun g => P (T.idx ω) j (g • T.rep x ω) (g • T.rep y ω))) :
    ∀ᶠ ω in T.env, ∀ j, P (T.idx ω) j (T.rep x ω) (T.rep y ω) := by
  have q := T.mem_many hc (x := T.pair x y) (fun i j a => P i j a.1 a.2)
    (h.mono fun _ f _ _ t g => f _ _ _ t g)
  apply q ?_ |>.mp
  · filter_upwards [T.rep_pair x y] with ω eq
    rw [eq]; exact id
  · filter_upwards [T.rep_pair x y,k] with ω eq t
    rw [eq]; exact t

theorem solve_many₂
    (hc : Tendsto (fun i => s i * ENNReal.ofReal (∑ᶠ j, c i j)) u (𝓝 0))
    (P : ∀ i j, X i → Y i → Z i j → Prop)
    (h : ∀ᶠ i in u, ∀ j a b z, P i j a b z → ∀ g : (src i).M, P i j (g • a) (g • b) (g • z))
    (x : T.Obj X) (y : T.Obj Y)
    (k : ∀ᶠ ω in T.env, ∀ j, (src (T.idx ω)).Force (c (T.idx ω) j)
      (fun g => ∃ z, P (T.idx ω) j (g • T.rep x ω) (g • T.rep y ω) z)) :
    ∃ z : T.Obj (fun i => ∀ j, Z i j), ∀ᶠ ω in T.env, ∀ j,
      P (T.idx ω) j (T.rep x ω) (T.rep y ω) (T.rep z ω j) := by
  obtain ⟨z,q⟩ := T.solve_many hc (X := fun i => X i × Y i) (fun i j a => P i j a.1 a.2)
    (h.mono fun _ f _ _ _ t g => f _ _ _ _ t g) (T.pair x y) (by
      filter_upwards [T.rep_pair x y,k] with ω eq t
      rw [eq]; exact t)
  refine ⟨z,?_⟩
  filter_upwards [T.rep_pair x y,q] with ω eq w
  rw [eq] at w; exact w

end
end OAI.NumberTheory.Langlands.BlochKato.TP.Point.Transfer
