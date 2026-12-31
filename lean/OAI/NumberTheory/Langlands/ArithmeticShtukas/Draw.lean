module

public import OAI.NumberTheory.Langlands.UFrame.Branch
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Width policy

For each salary calculation after specialization, we take the
evaluation width last, before final acceleration to payment.
We allow this width to be an arbitrary positive multiple
(chosen earlier) of the standard scale.

This is **not** proving width independence. Rather we
match widths in comparisons.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open Filter

/-- Width multiplier. -/
abbrev Multiplier := {x : ℝ // 0 < x}

namespace Draw

variable {I J : Type} {U : UFrame I} {V : UFrame J}

/-- Standard width scale. -/
def q (n : ℕ) : ℝ := (n+1 : ℕ)

@[simp] lemma q_pos (n : ℕ) : 0 < q n :=
  Nat.cast_pos.mpr (Nat.succ_pos n)

lemma tends : Tendsto q UFrame.omega.f atTop := by
  refine tendsto_atTop.mpr fun x => ?_
  obtain ⟨N, h⟩ := exists_nat_ge x
  have hN : ∀ᶠ n in UFrame.omega.f, N ≤ n :=
    UFrame.omega_le_atTop (eventually_ge_atTop _)
  exact hN.mono fun _ hn => h.trans (Nat.cast_le.mpr (Nat.le_succ_of_le hn))

abbrev Ix (I : Type) := Sigma fun _ : I => ℕ
abbrev frame (U : UFrame I) : UFrame (Ix I) :=
  U.bind fun _ => UFrame.omega

abbrev after (U : UFrame I) : U.Branch (frame U) :=
  .left _ _

@[instance_reducible] def map (f : J → I) (x : Ix J) : Ix I :=
  ⟨f x.1, x.2⟩

lemma bridges (U : UFrame I) (V : UFrame J) (f : J → I) :
    (after U).Bridges (after V) f (map f) :=
  .left (fun _ => UFrame.omega) (fun _ => UFrame.omega) f
    (g := fun _ => id) (fun _ => tendsto_id)

def width (c : I → Multiplier) (x : Ix I) : ℝ :=
  (c x.1).val * q x.2

lemma width_pos (c : I → Multiplier) (x : Ix I) :
    0 < width c x :=
  mul_pos (c x.1).2 (q_pos _)

lemma tendsto (U : UFrame I) (c : I → Multiplier) (i : I) :
    Tendsto (width c) ((after U).over i).f atTop := by
  refine tendsto_atTop.mpr fun b =>
    (UFrame.Branch.eventually_left_iff _).mpr ?_
  exact (tendsto_atTop.mp tends (b / (c i).1)).mono
    fun _ hn => (div_le_iff₀' (c i).2).mp hn

lemma wide (U : UFrame I) (c : I → Multiplier) :
    ∀ᶠ x in (frame U).f, 1 ≤ width c x :=
  tendsto_atTop.mp ((after U).limits (.of_forall (tendsto U c))) _

end Draw
end OAI.NumberTheory.Langlands.ArithmeticShtukas
