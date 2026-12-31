module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Shelf.Sample
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Carrying
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking.Sound

/-!
# From archive to theater

When an arithmetic archive is Joint with a given marking, its literal diagrams
sample to any evaluation and make available all the snapshot rules together
with that marking. Even with another choice of central structures one gets
snapshot capability (`TicketBooth`), via recentering.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

open CategoryTheory.Langlands

open Arith Jensen

variable [LMS.RevalueAPI.{0}] {B : Base} {A : Archive B}

theorem Archive.Valid.sound [B.R.Complete] [PaintAPI] (ha : A.Valid) :
    Marking.Sound A.marking := by
  intro p
  constructor
  · intro e S U dom X x hx
    obtain ⟨_, hx, rfl⟩ := hx
    cases hx with
    | of_request good pos => exact (ha p).trace_tame good pos e dom.isOpen
  · intro _ _ _ _ _ _ i
    exact ReelCase.gens_anti i

variable {p : Nat.Primes} [(B.prime p).Central] [SlopeTensor B.R]
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
  [SemTensor C] [TailTensor C] [Subsingleton (Eval C)] [LMS.CompletionTheory.{0}]
  (m : Marking B)
  {F : STFun (B.prime p).Tors C} (h : F.LocalTensor)
  (e : (B.prime p).Eval) (k : ∀ X, len C (F X) = e.length X)

/-- A shelf hosting a snapshot theater for a sampled marking. -/
structure TicketBooth (d : Shelf p (BF C)) : Prop where
  conv : (FB.system C).Convolution
  ready : d.Ready
  tie {S U} : Study.Domain S U →
    d.Tie S U (graphed (h.emb e k) U (m p e S U))


abbrev Shelf.screen (d : Shelf p (BF C)) (S : StudyOf p) (U : Region p) :
    Theater (Ground p) (FB.system C) :=
  d.theater S U (graphed (h.emb e k) U (m p e S U))

lemma Shelf.screen_mem (d : Shelf p (BF C)) {S U} {X x} (hx : x ∈ m p e S U X) :
    (fun z => h.emb e k (x z)) ∈
      (d.screen m h e k S U).gens U ((h.rows e k).row X) :=
  Or.inr (mem_graphed _ hx)

namespace TicketBooth

variable {m h e k} {d : Shelf p (BF C)} {S : StudyOf p} {U : Region p}
    (b : TicketBooth m h e k d)
include b

lemma valid (dom : S.Domain U) : (d.screen m h e k S U).Valid :=
  (b.tie dom).valid b.conv dom.adm dom.isOpen dom.sub

lemma filmed [IsAlgClosed (Ground p)] [LengthComplete C] [LoomAPI] (dom : S.Domain U) :
    (d.screen m h e k S U).Filmed :=
  LoomAPI.filmed b.ready (b.valid dom)

end TicketBooth

variable [PaintAPI] [IsAlgClosed (Ground p)] [GraphedAPI]

/-- Use the actual shelf in the archive (`d := (A p).shelf`, taking
the designated center). More generally any shelf with the same generators. -/
theorem Shelf.ticket_booth [B.R.Complete] {d : Shelf p (B.prime p).L} (hd : d.reel.Valid)
    (conv : (FB.system C).Convolution) (hm : m.SoundAt p)
    (hj : Marking.JointAt (A.marking ⊔ m) p)
    (eqn : d.reel.generators = (A p).generators) :
    TicketBooth m h e k (d.sample h) where
  conv := conv
  ready := sample_ready h e k hd
  tie dom := by
    rename_i S U
    apply sample_tie h e k hd conv _ (hm.tame e dom)
    intro V o i
    rw [eqn]
    have dom' := dom.mono o i
    have j := hj e dom'
    have g : ((A p).generators e S V ⊔ m p e S U) ≤ (A.marking ⊔ m) p e S V :=
      sup_le_sup le_rfl (hm.anti e dom dom' i)
    exact {
      reg hx := j.reg (g _ hx)
      rank hx := j.rank (g _ hx)
      test hp _ _ hx := j.test hp (hx.subst (fun hy => .var (g _ hy))) }

/-- Regardless of the choice of center. -/
theorem Archive.Valid.admission [B.R.Full] [CarryingAPI] (ha : A.Valid)
    (conv : (FB.system C).Convolution) (hm : m.SoundAt p)
    (hj : Marking.JointAt (A.marking ⊔ m) p) :
    ∃ d, TicketBooth m h e k d := by
  obtain ⟨d, hd, eqn⟩ := CarryingAPI.center (ha p)
  exact ⟨_, Shelf.ticket_booth m h e k hd conv hm hj eqn⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel
