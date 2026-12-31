module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Reader
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wind
public import OAI.NumberTheory.Langlands.UFrame.Branch.Far
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Timed readings gain width
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Vice

variable {n : ℕ} {s : Stage n} {Ang : Type} {P : Nat.Primes}
variable {I J K : Type} {U : UFrame I} {V : UFrame J} {Z : UFrame K}

open Filter

variable {B : Book s Ang P J} {b : U.Branch V}
variable {x : s.Packet} {Ω : UFrame Ang}
variable {d : I → Multiplier} {W : J → Multiplier}

namespace Book.Time

variable (t : B.Time x Ω b d W)
include t

lemma paces :
    VTraj.Pace V x B.k (wide B.t) B.z :=
  .of_branch b (.of_forall fun i => (t.pace i).pace)

lemma sound (y : s.Packet) :
    Nub.SoundOver b y B.k B.z :=
  .of_forall fun i => (t.pace i).pace.sound y

lemma far : b.Far (wide W) := by
  refine .of_forall fun i => ?_
  refine ((t.pace i).pace.tendsto_Q.atTop_mul_const (d i).2).congr' ?_
  filter_upwards [b.back i] with j he
  exact ((t.width j).trans (by rw [he])).symm

lemma ci : V.CI :=
  ⟨⟨_,tendsto_nat_ceil_atTop.comp t.far.lim⟩⟩

lemma thick :
    ∀ᶠ j in V.f, 1 ≤ wide W j :=
  t.far.lim.eventually (eventually_ge_atTop _)

end Book.Time

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Vice
