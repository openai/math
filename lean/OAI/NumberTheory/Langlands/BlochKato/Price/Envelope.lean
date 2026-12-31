module

public import OAI.NumberTheory.Langlands.OpLength
public import OAI.NumberTheory.Langlands.ATBasic
public import OAI.NumberTheory.Langlands.RepresentSylv
import OAI.NumberTheory.Langlands.GenerationSylv
import OAI.NumberTheory.Langlands.AbelOp
import OAI.Logic.Langlands.Deliver
import OAI.NumberTheory.Langlands.IsSylv.SylvProof
import OAI.Logic.Langlands.RealizationClosure

/-!
# Abelian realization of Sylvester ranks

P9, prices (`price:envelopes:abelian`). A wrapper on the shared
Represent and Generation theory, including the assertion on
central scalars.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.Price.Envelope

variable {C D : Ac.{0}}

/-- Central scalars. -/
abbrev Scalars (C : Ac.{0}) := AT (AF.id C) (AF.id C)

structure Action (i : AF C D) where
  lift : Scalars C → Scalars D
  agrees (a : Scalars C) (X : C) : (lift a).app (i X) = i.map (a.app X)
  zero : lift 0 = 0
  add (a b) : lift (a + b) = lift a + lift b
  id : lift (.id _) = .id _
  seq (a b) : lift (a.seq b) = (lift a).seq (lift b)

structure Realizes [Abel D] [Measured D]
    (r : {X Y : C} → Mor X Y → ℝ) (i : AF C D) : Prop where
  image {X Y : C} (f : Mor X Y) : (len D).rk (i.map f) = r f
  acts : Nonempty (Action i)

theorem exists_realization
    {r : {X Y : C} → Mor X Y → ℝ} (hr : IsSylv r) :
    ∃ (D : Ac.{0}) (_ : Abel D) (_ : Measured D) (i : AF C D), Realizes r i := by
  obtain ⟨D, ab, m, i, hi, g⟩ := hr.exists_abel
  refine ⟨D, ab, m, i, fun f => g f, ?_⟩
  have ex := AF.Exact.id D
  have lift (a : Scalars C) :
      ∃ t : Scalars D, ∀ X, t.app (i X) = i.map (a.app X) :=
    (hi.naturals D).lift ex ex (a.post i)
  choose t ht using lift
  refine ⟨t, ht, ?_, ?_, ?_, ?_⟩
  all_goals
    intros
    exact (hi.naturals D).ext ex ex _ _ (fun X => by simp [ht])

def Action.op {i : AF C D} (T : Action i) : Action i.op where
  lift a := (T.lift a.op).op
  agrees a X := T.agrees a.op X.unop
  zero := congrArg AT.op T.zero
  add a b := congrArg AT.op (T.add a.op b.op)
  id := congrArg AT.op T.id
  seq a b := congrArg AT.op (T.seq b.op a.op)

theorem Realizes.op [Abel D] [Measured D] [Abel D.op]
    {r : {X Y : C} → Mor X Y → ℝ} {i : AF C D} (h : Realizes r i) :
    Realizes (fun f => r f.unop) i.op where
  image f := (len_rk_op (i.map f.unop)).trans (h.image f.unop)
  acts := h.acts.map Action.op

/-- Abelianness of the target and its opposite is witnessed with
exact faithful coordinates (`Abel`). Length on the opposite is
the same on objects. -/
theorem joint_realization
    {r : {X Y : C} → Mor X Y → ℝ} (hr : IsSylv r) :
    ∃ (D : Ac.{0}) (_ : Abel D) (_ : Measured D)
      (_ : Abel D.op) (i : AF C D),
      Realizes r i ∧ Realizes (fun f => r f.unop) i.op := by
  obtain ⟨D, ab, m, i, h⟩ := exists_realization hr
  exact ⟨D, ab, m, inferInstance, i, h, h.op⟩

end OAI.NumberTheory.Langlands.BlochKato.Price.Envelope
