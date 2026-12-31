module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Boundary
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking.Sound

/-!
# Comparison on a common chamber

Variation of the height factor per ramp. In fact we provide wings pinned
only to box and collar neighborhoods. Also includes physical data (if
desired), via any joint sound marking.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta

open CategoryTheory.Langlands
open Arith Mixed Reel BLine

section
variable {N : Ac.{0}} [Abel N] [TauDepth N] [Measured N] [LocalCore N]
  [SemTensor N] [TailTensor N]
  [LMS.CompletionTheory.{0}] {p : Nat.Primes} [IsAlgClosed (C p)]

structure Festival (q : Shelf p (BF N)) where
  gens : ∀ _ : Set (BLine (C p)), Rack.Gens (FB.system N) (C p)
  literals (V) : q.literals (Study.line (C p)) V ≤ gens V
  joint {V} : IsOpen V → Jensen.On (FB.system N) V (gens V)

namespace Festival

variable {q : Shelf p (BF N)} (G : Festival q) {b : BLine.Box (C p)}
  {U : BLine (C p) → Set (BLine (C p))}
  (mU : ∀ v ∈ b.bd, v ∈ U v) (oU : ∀ v ∈ b.bd, IsOpen (U v))

def wings : Wings b (FB.system N) :=
  ⟨U,mU,oU,G.gens _,_,G.joint b.isOpen_trunk,fun v hv => G.joint (oU v hv)⟩

lemma hasLiterals :
    (G.wings mU oU).HasLiterals q (Study.line (C p)) :=
  ⟨G.literals _,fun _ _ => G.literals _⟩

variable [Subsingleton (Eval N)] [LengthComplete N] [GenericKit.{0}] [LMS.RevalueAPI.{0}]
  {B : Base} {r : RowFun B.R.B (FB N)}

structure OpenFor (s : Spindle B.R) (m : Marking B) (e : (B.prime p).Eval)
    (f : e.system.Embedding ((FB.system N).pull r)) : Prop where
  ramp {a : Params p} (D : Chamber a) {U : BLine (C p) → Set (BLine (C p))}
      (mU : ∀ v ∈ D.box.bd, v ∈ U v) (oU : ∀ v ∈ D.box.bd, IsOpen (U v))
      (L : Belt p s) : L.Fits a → e.Picks (B.place L.b.F (.finite L.b.v)) → ∀ hx,
    (G.wings mU oU).Iced D.center_mem (fun i =>
      (r.row (L.X.row hx)).asCell (f (D.frozen (L.static e hx) i)))
  embed {V A x} : x ∈ m p e (Study.line _) V A → (fun z => f (x z)) ∈ G.gens V (r.row A)

variable {G}

lemma OpenFor.boundary {s : Spindle B.R} {m} {e : (B.prime p).Eval}
    {f : e.system.Embedding ((FB.system N).pull r)}
    (h : G.OpenFor s m e f) {a} (D : Chamber a) :
    Boundary s D e f q :=
  fun _ mem isOpen => ⟨_, rfl, G.hasLiterals mem isOpen, h.ramp D mem isOpen⟩

end Festival

end

def FestivalPrinciple : Prop :=
  ∀ [GenericKit.{0}] [LMS.RevalueAPI.{0}] [LMS.CompletionTheory.{0}]
    {B : Base} [Full B.R] [B.Regular] [SlopeTensor B.R]
    {T : PlaceTower} {s : Spindle B.R} {d : Flow B s} {A : Archive B} {m : Marking B}
    {p : Nat.Primes} [IsAlgClosed (C p)],
    s.Valid B.pal Set.univ 1 → d.Good T → A.Valid → m.SoundAt p →
    Marking.JointAt (d.marking T ⊔ (A.marking ⊔ m)) p →
    letI := (A p).central
    ∀ (e : (B.prime p).Eval)
      {N : Ac.{0}} [Abel N] [TauDepth N] [Measured N] [LocalCore N]
      [SemTensor N] [TailTensor N] [Subsingleton (Eval N)] [LengthComplete N]
      {F : STFun (B.prime p).Tors N} (h : F.LocalTensor) (k : ∀ X, len N (F X) = e.length X),
    (FB.system N).Convolution →
      ∃ G : Festival ((A p).shelf.sample h), G.OpenFor s m e (h.emb e k)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta
