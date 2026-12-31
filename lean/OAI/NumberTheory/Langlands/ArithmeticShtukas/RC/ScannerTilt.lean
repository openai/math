module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Scanner
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SlopesBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TiltLaw
public import OAI.NumberTheory.Langlands.LawModel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TiltConsequences
import OAI.NumberTheory.Langlands.LawObservations
import OAI.NumberTheory.Langlands.Law.Closed
import OAI.NumberTheory.Langlands.BiATBasic

/-! Scanner construction by positive twisting and tilt. -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open scoped Ac
open ArithmeticIntersections Arith Law Filter Topology

variable {R : Arith}

@[expose] def HasBeam (R : Arith) : Prop :=
  ∃ L : ℕ → R.Bundle, ∀ X : R.C,
    Tendsto (fun n => R.call 0 ((L n).obj ⊗ₒ X) - n * R.rk X) atTop (𝓝 (R.deg X))

variable [R.NeutralTensor]

private theorem observe_twist {D : Ac.{0}} [Abel D] [Measured D]
    (F : AF R.C D) (L : R.C) :
    observeBi (rack ((tLeft L).seq F)) = (observeBi (rack F)).pull (tLeft L) := by
  let K := R.nAction.toBiAF
  let i : BiAI (K.pre (tLeft L) (.id _)) (K.post (tLeft L)) :=
    ⟨fun X U => tAssoc L X (R.nObj U),fun f g => tAssoc_nat _ f (R.nObj.map g)⟩
  have h := observeBi_iso (i.post F)
  exact h.symm


theorem HasBeam.scanner [ModelAPI] [Truncates R]
    (beam : HasBeam R) (tilt : R.TiltComparison) : Nonempty (Scanner R) := by
  obtain ⟨L,hL⟩ := beam
  obtain ⟨D,_,_,_,_,_,j,F,_,_,e⟩ := tilt.compatible.realizable.model
  have h := tilt.isTheta F j e.symm
  have ho : observeBi (rack F) = R.tiltLaw := by
    funext t
    change (len D).rk (Fmt.pair (R.nAction.toBiAF.post F) t.left t.right) = _
    rw [← Fmt.map_pair,h]
    rfl
  exact ⟨{
    D := D
    q n := (tLeft (L n).obj).seq F
    real n := by
      rw [observe_twist,ho]
      exact tilt.compatible.realizable.pull _
    left n := (R.exact_left (L n).obj).leftExact.seq h.leftExact
    mass X := by
      change Tendsto (fun n => len D (F ((L n).obj ⊗ₒ X)) - _) _ _
      simpa only [h.length] using hL X
  }⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
