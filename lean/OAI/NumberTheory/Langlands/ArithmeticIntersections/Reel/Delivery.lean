module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.TicketBooth
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Aggregate
public import OAI.NumberTheory.Langlands.Expanded
public import OAI.NumberTheory.Langlands.FBLMSConv

/-!
# Literal delivery

Formal-bundle tests with the literals at their designated centers.
Also the underlying tests without assuming a literal archive.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

open CategoryTheory.Langlands


open Jensen Arith

section

variable [LMS.RevalueAPI.{0}] [LMS.CompletionTheory.{0}] [LMS.HaveSections.{0,0}]
  {B : Base} [SlopeTensor B.R] (m : Marking B) (p : Nat.Primes)

/-- Full delivery of a marking to FB systems. -/
structure Tested [(B.prime p).Central] : Prop where
  expanded : Marking.JointAt m.expanded p
  exists_sample (e : (B.prime p).Eval) : Nonempty e.asLocal.Sample
  sampled (e : (B.prime p).Eval) (s : e.asLocal.Sample)
      {S : StudyOf p} {U} (d : S.Domain U) :
    On (FB.system s.D) U (graphed (s.good.emb e s.len_eq) U (m.expanded p e S U))
  ordinary {S : StudyOf p} {U} (d : S.Domain U) :
    On (FB.system (B.prime p).Tors) U
      (graphed (B.prime p).formalEmbedding U (m.ordinary p S U))

/-- Fiber readout for `:interior`. In every sample the actual shelf
provides the theater and includes all samples of the expanded marking;
for leaning on it see `TicketBooth`. -/
structure Delivered (A : Archive B) : Prop where
  valid : A.Valid
  literals : A.marking p ≤ m p
  tested : letI := (A p).central; Tested m p
  literal_ordinary {S : StudyOf p} {U} (d : S.Domain U) :
    (A p).gens S U (B.prime p).system (fun _ x => x.pt) ≤ m.ordinary p S U
  booth : letI := (A p).central
          ∀ (e : (B.prime p).Eval) (s : e.asLocal.Sample),
            TicketBooth m.expanded s.good e s.len_eq ((A p).shelf.sample s.good)

end

/-- Tests ready in any of the claimed realizations. -/
def FiberTheorem : Prop :=
  ∀ [LMS.RevalueAPI.{0}] [LMS.CompletionTheory.{0}] [LMS.HaveSections.{0,0}]
    (B : Base) [SlopeTensor B.R] (p : Nat.Primes) (m : Marking B),
    m.JointAt p → m.SoundAt p →
      (∀ [(B.prime p).Central], Tested m p) ∧
      (∀ [B.R.Complete] (A : Archive B), A.Valid → A.marking p ≤ m p → Delivered m p A)

/-- Includes the witness classes for `FiberTheorem`; also ground
closedness so the other laws apply. -/
def Delivery : Prop :=
  LMS.RevalueAPI.{0} ∧ LMS.CompletionTheory.{0} ∧ LMS.HaveSections.{0,0} ∧
  (∀ R : Arith, SlopeTensor R) ∧ (∀ p : Nat.Primes, IsAlgClosed (Ground p)) ∧ FiberTheorem

theorem fiberTheorem_of [GraphedAPI] [PaintAPI] [EvalSampleKit.{0}]
    [h : ∀ (C : Ac.{0}) [Abel C] [TauDepth C] [Measured C] [LocalCore C]
      [SemTensor C] [TailTensor C], BFSingAPI C]
    (closed : ∀ p : Nat.Primes, IsAlgClosed (Ground p)) : FiberTheorem := by
  intro _ _ _ B _ p m hj hs
  have := closed p
  have t [(B.prime p).Central] : Tested m p :=
    { expanded := hj.expanded
      exists_sample := fun e => EvalSampleKit.exists_sample _
      sampled := fun e s => hj.expanded.sampled hs.expanded s.good e s.len_eq (FB.convolution _)
      ordinary := fun d => hj.formal hs (fun e => e.sample) (fun _ => FB.convolution _) d }
  refine ⟨@t, ?_⟩
  intro _ A ha l
  let := (A p).central
  have hj' : Marking.JointAt (A.marking ⊔ m.expanded) p :=
    hj.expanded.mono (sup_le (l.trans (m.le_expanded _)) le_rfl)
  exact
    { valid := ha
      literals := l
      tested := t
      literal_ordinary := fun d => (ha.gens_le_ordinary d.isOpen).trans
        (Marking.ordinary_mono_at l _ _)
      booth := fun e s =>
        Shelf.ticket_booth m.expanded s.good e s.len_eq (ha p)
          (FB.convolution _) hs.expanded hj' rfl }


end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel
