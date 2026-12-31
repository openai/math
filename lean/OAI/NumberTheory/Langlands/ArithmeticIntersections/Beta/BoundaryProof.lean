module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Festival
public import OAI.NumberTheory.Langlands.Jensen.Graphed
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.TicketBooth
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.SampleJoint

/-! # Wings via the ticket booth -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta

open CategoryTheory.Langlands

open Arith Mixed Reel

section

variable [GenericKit.{0}] [LMS.RevalueAPI.{0}] [LMS.CompletionTheory.{0}]
  {B : Base} [SlopeTensor B.R]
  {p : Nat.Primes} [IsAlgClosed (C p)] [(B.prime p).Central]
  {n : Marking B} (e : (B.prime p).Eval)
  {N : Ac.{0}} [Abel N] [TauDepth N] [Measured N] [LocalCore N]
  [SemTensor N] [TailTensor N] [Subsingleton (Eval N)] [LengthComplete N]
  {F : STFun (B.prime p).Tors N} (h : F.LocalTensor) (k : ∀ X, len N (F X) = e.length X)

/-- A ticket booth seals boundary comparisons jointly across all hosted spindles. -/
public lemma seal_booth (adm : (Study.line (C p)).Admissible) {q} (b : TicketBooth n h e k q) :
    ∃ G : Festival q,
      (∀ V, G.gens V = (q.screen n h e k (Study.line _) V).gens V) ∧
      ∀ {s}, Hosts p n s → ∀ {m}, m ≤ n → G.OpenFor s m e (h.emb e k) := by
  let S := Study.line (C p)
  let g := fun V => (q.screen n h e k S V).gens V
  have lit (V) : q.literals S V ≤ g V := le_sup_left
  have joint {V} (o : IsOpen V) : Jensen.On (FB.system N) V (g V) := by
    have dom : S.Domain V := ⟨adm, o, Set.subset_univ _⟩
    exact (b.valid dom).joint _ o Set.Subset.rfl
  refine ⟨⟨g,lit,joint⟩, fun _ => rfl, ?_⟩
  rintro s ⟨_,_,w,r⟩ m l
  refine ⟨?_, fun hx => Shelf.screen_mem _ h e k q (l _ _ _ _ _ hx)⟩
  intro a D U mu ou L hl hpick hx
  obtain ⟨ι,hi⟩ := w.allows hl hpick
  have mem := Shelf.screen_mem n h e k q (r _ _ _ _ _ (w.trunk_mem hi D hx))
  refine Wings.iced_of_link mem ?_
  exact ((w.returns hi D hx).link (w.continuous hl e hx)).map
    ((h.emb e k).isometry _).uniformContinuous

end

public theorem festivalOf (groups : ∀ R : Arith, GroupingKit R)
    [PaintAPI] [Jensen.GraphedAPI] [RampAPI] : FestivalPrinciple := by
  intro _ _ _ B _ _ _ T s d A m p _ hs hd ha hm j
  let := (A p).central
  intro e N _ _ _ _ _ _ _ _ F h k conv
  let := groups B.R
  have w := RampAPI.works hs hd (j.mono le_sup_left)
  have hj := w.has _ j
  rw [sup_left_comm] at hj
  obtain ⟨_,_,g⟩ := seal_booth e h k w.admissible
    (Shelf.ticket_booth _ h e k (ha p) conv (w.sound.sup hm) hj rfl)
  exact ⟨_, g ⟨_,_,w,le_sup_left⟩ le_sup_right⟩

public theorem boundaryOf (groups : ∀ R : Arith, GroupingKit R)
    [PaintAPI] [Jensen.GraphedAPI] [RampAPI] : BoundaryPrinciple := by
  intro _ _ _ B _ _ _ T s d A p _ hs hd ha j
  let := (A p).central
  intro a D e N _ _ _ _ _ _ _ _ F h k conv
  obtain ⟨_,g⟩ := festivalOf groups hs hd ha (ha.sound p)
    (by simpa using j) e h k conv
  exact g.boundary D

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta
