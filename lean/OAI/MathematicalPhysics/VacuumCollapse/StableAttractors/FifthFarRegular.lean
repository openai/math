module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFarTemplates

/-! # Subpower regularity hypotheses for kinematic data -/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

structure Label.Reg (K : Scale) (L : ℋ Label) : Prop where
  ok : Ev L.Ok
  freq : K.Mag 0 L.freq

structure Tx.Reg (K : Scale) (m : ℋ Tx) : Prop where
  ok : Ev m.Ok
  linear : K.Bd 0 m.A
  inverse : K.Bd 0 m.A.inv
  offset : K.Bd 0 m.d

structure Collision.Reg (K : Scale) {n : ℕ} (P : ℋ (Collision n)) : Prop where
  ok : Ev P.Ok
  freq : ∀ i, K.Mag 0 (P.atLeg i).freq
  sep : ∀ i j, i ≠ j → K.Lo 0 ((P.atLeg i).dir - (P.atLeg j).dir)

namespace Far

structure Step.Reg (K : Scale) (s : ℋ Step) : Prop where
  minus : Label.Reg K s.minus
  plus : Label.Reg K s.plus
  sep : K.Lo 0 (s.minus.dir - s.plus.dir)

structure Triple.Reg (K : Scale) (T : ℋ Triple) : Prop where
  p : Step.Reg K T.p
  q : Step.Reg K T.q
  r : Step.Reg K T.r
  pq : Tx.Reg K T.pq
  qr : Tx.Reg K T.qr
  det : K.Lo 0 T.det

end Far

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
