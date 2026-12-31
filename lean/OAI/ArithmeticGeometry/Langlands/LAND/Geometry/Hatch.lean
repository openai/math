module

public import OAI.NumberTheory.Langlands.RepeatBasic
import OAI.NumberTheory.Langlands.BTIntervalCompleteness
import OAI.NumberTheory.Langlands.LMS.Basic

/-!
# Opening a pair of rows; gate descent
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.LAND.Geometry

open NumberTheory.Langlands

variable {I J K : Type} [Finite I] [Finite J] [Finite K]

def doubleGate (e : I × J ≃ K) (f : MatIso I I) (g : MatIso J J) : MatIso K K :=
  (f.kronecker g).pull e.symm e.symm

variable [Nonempty I] [Nonempty J] [Nonempty K]
variable {C : Ac.{0}} [Tensor C] [Rows C] [QLinear C] (S : LMS C) {A : Row C}

theorem unrep [RepDescent.{0}] (x : S (A.reps I)) (h : ∀ g, S.gate g x = x) :
    ∃ y, S.rep I y = x := by
  apply (S.isometry_rep I).isClosedEmbedding.isClosed_range.mem_of_tendsto (tendsto_chop 0 x)
  exact Filter.Eventually.of_forall fun _ =>
    RepDescent.fixed (isScalarBound_chop ..) (fun g => by
      simp [chop, LMS.gate_sup, LMS.gate_inf, LMS.gate_shift, h])

def hatch (A : Row C) (e : I × J ≃ K) : ((A.reps J).reps I).Iso (A.reps K) :=
  (A.repsFlat I J).trans (A.gate (.ofEquiv e))

theorem doubleGate_enter (e : I × J ≃ K) (f : MatIso I I) (g : MatIso J J)
    (x : S (A.reps (I × J))) :
    S.gate (doubleGate e f g) (S.gate (.ofEquiv e) x) =
    S.gate (.ofEquiv e) (S.gate (f.kronecker g) x) := by
  rw [doubleGate, MatIso.pull_eq, MatIso.ofEquiv_symm, Equiv.symm_symm,
    S.gate_trans, S.gate_symm_gate, S.gate_trans]

open Row in
private theorem flat (A : Row C) (f : MatIso I I) :
    (A.repsFlat I J).trans
      ((A.gate (f.kronecker (.refl J))).trans (A.repsFlat I J).symm) =
    (A.reps J).gate f := by
  apply Iso.ext
  apply inc_ext
  intro i
  rw [inc_gate]
  simpa [Row.gate_refl] using LMS.inc_tile_gate A f (.refl J) i

theorem gate_hatch (e : I × J ≃ K) (f : MatIso I I)
    (x : S ((A.reps J).reps I)) :
    S.gate (doubleGate e f (.refl J)) (S.act (hatch A e) x) =
      S.act (hatch A e) (S.gate f x) := by
  rw [hatch,S.act_trans,S.act_trans]
  rw [← LMS.gate,doubleGate_enter]
  congr 1
  unfold LMS.gate
  rw [← flat,S.act_trans,S.act_trans,S.act_act_symm]

end OAI.ArithmeticGeometry.Langlands.LAND.Geometry
