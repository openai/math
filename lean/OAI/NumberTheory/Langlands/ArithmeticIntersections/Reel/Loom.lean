module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Shelf.Album
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Image

/-!
# Literal tensor theorem interface

On a shelf in a complete scalar local system. The literal generators are
the continuations of frames of good requests. If some family of generators
is joint with literals on each subdomain, then this combined theater is
`Filmed`: all the charged tickets exist. This makes `SnapshotAPI` applicable
with the strict tensor bills. Also the literal arrows play as needed in
`ImageAPI`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

open CategoryTheory.Langlands

open BLine Rack Set BF

variable {p : ℕ} [Fact p.Prime]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
  [SemTensor C] [TailTensor C] [LMS.CompletionTheory.{0}]

namespace Shelf

variable (d : Shelf p (BF C))

/-- Continuation of a generator. Indifferent to values off the domain. -/
def continuation (r : Request p) (U : Region p) (h : FB.Active (d.carrier r))
    (x : Ground p → FB.system C h.row) : Prop :=
  ∀ z, pt z ∈ U → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ r.f.blue,
    r.f.sep y (r.f.obs z) < δ → dist (h.row.point (d.dry r y)) (x z) < ε

inductive Literal (S : StudyOf p) (U : Region p) :
    (A : Row (FB C)) → (Ground p → FB.system C A) → Prop where
  | request (r : Request p) (good : r.Good S U) (h : FB.Active (d.carrier r))
    {x : Ground p → FB.system C h.row} :
    d.continuation r U h x → Literal S U h.row x

def literals (S : StudyOf p) (U : Region p) : Gens (FB.system C) (Ground p) :=
  fun A => {x | d.Literal S U A x}

theorem literals_anti (S : StudyOf p) : Antitone (d.literals S) := by
  intro U V i A x hx
  cases hx with
  | request r g h k => exact Literal.request r (g.mono i) h (fun z hz => k z (i hz))

variable (S : StudyOf p) (U : Region p) (g : Gens (FB.system C) (Ground p))

def theater : Theater (Ground p) (FB.system C) :=
  ⟨S, U, fun V => d.literals S V ⊔ g⟩

def Tie : Prop :=
  ∀ V, IsOpen V → V ⊆ U → Jensen.On (FB.system C) V (d.literals S V ⊔ g)

variable {d S U g}

theorem Tie.valid (h : d.Tie S U g)
    (conv : (FB.system C).Convolution) (adm : S.Admissible)
    (o : IsOpen U) (sub : U ⊆ S.region) :
    (d.theater S U g).Valid where
  conv := conv
  adm := adm
  isOpen := o
  sub := sub
  anti _ _ i := sup_le_sup (d.literals_anti S i) le_rfl
  joint := h

omit [SemTensor C] [TailTensor C] [LMS.CompletionTheory.{0}] in
theorem active [Subsingleton (Eval C)] (h : d.Ready) (a : PosReal)
    {X : Block} (pos : 0 < X.rank) :
    FB.Active (d.obj a X) :=
  FB.active_of_pos ((h.rank_eq a X).symm ▸ pos)

variable (d S U)

/-- Continuation as an actual bounded arrow. It is enough that the family
agrees at blue samples, is bounded in cost and has the right graphs.
Graph witness exact as a literal generator up to row isomorphism. -/
structure Projects {X Y : Block} (a : PosReal) (F : Fountain p X Y)
    (h : FB.Active (d.obj a X)) (k : FB.Active (d.obj a Y))
    (f : Ground p → Wire h.row k.row) : Prop where
  bound (z) : Bound (f z) (a * F.cost)
  blue {z} : pt z ∈ U → F.obs z ∈ F.blue → f z = d.arrow a (F.entry (F.obs z)).pull
  graph (n) : ∃ A, ∃ x ∈ d.literals S U A, ∃ i : A.Iso (fbSame h.row k.row).sum,
    ∀ z, plume (f z) n = (FB.system C).act i (x z)

end Shelf

class LoomAPI : Prop where
  filmed {p : ℕ} [Fact p.Prime]
      {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
      [SemTensor C] [TailTensor C] [LMS.CompletionTheory.{0}]
      [Subsingleton (Eval C)] [LengthComplete C]
      {d : Shelf p (BF C)} {S : StudyOf p} {U : Region p}
      [IsAlgClosed (Ground p)] {g : Gens (FB.system C) (Ground p)} :
    d.Ready → (d.theater S U g).Valid → (d.theater S U g).Filmed
  exists_projection {p : ℕ} [Fact p.Prime]
      {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
      [SemTensor C] [TailTensor C] [LMS.CompletionTheory.{0}]
      [Subsingleton (Eval C)] [LengthComplete C]
      {d : Shelf p (BF C)} {S : StudyOf p} {U : Region p}
      {X Y : Block} (a : PosReal) (F : Fountain p X Y)
      (h : FB.Active (d.obj a X)) (k : FB.Active (d.obj a Y)) :
    d.Ready → F.Good S U → ∃ f, d.Projects S U a F h k f
  plays {p : ℕ} [Fact p.Prime]
      {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
      [SemTensor C] [TailTensor C] [LMS.CompletionTheory.{0}]
      [Subsingleton (Eval C)] [LengthComplete C]
      {d : Shelf p (BF C)} {S : StudyOf p} {U : Region p}
      [IsAlgClosed (Ground p)] {g : Gens (FB.system C) (Ground p)}
      {X Y : Block} {a : PosReal} {F : Fountain p X Y}
      {h : FB.Active (d.obj a X)} {k : FB.Active (d.obj a Y)} {f} :
    (d.theater S U g).Valid → d.Projects S U a F h k f → (d.theater S U g).Plays f

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel
