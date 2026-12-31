module

public import OAI.NumberTheory.Langlands.Jensen.Graphed
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking.Ordinary
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking.Sound
public import OAI.CategoryTheory.Langlands.FormalSections
import OAI.NumberTheory.Langlands.Jensen.Integrate
import OAI.NumberTheory.Langlands.JensenMarks

/-!
# Formal-bundle tests induced by a marking

Given an arithmetic marking passing joint Jensen tests on the systems at
all evaluations, we pass to samples (local realizations of each evaluation)
and thus to ordinary (unevaluated) tests on the formal-bundle system.
The systems here use rows of constant evaluated dimension.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

namespace Jensen

open Rack

variable {C D : Ac} [Tensor C] [Rows C] [Tensor D] [Rows D] {S : LMS C} {T : LMS D}
  {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {U : Set (BLine K)}

theorem On.pull_rows (F : RowFun C D) {g : Gens T K} (h : On T U g) :
    On (T.pull F) U (fun A => g (F.row A)) where
  reg hx := h.reg hx
  rank hx := h.rank hx
  test hp _ _ hx := h.test hp (by
    induction hx with
    | var h => exact .var h
    | const _ => exact .const _
    | act j _ ih => exact .act (F.rowIso j) ih
    | sum a _ _ ih ik => exact .act (F.sumIso a) (.sum (F.same a) ih ik)
    | mul _ _ ih ik => exact .act (F.mulIso _ _) (.mul ih ik)
    | shift k _ ih => exact .shift k ih)

variable {F : RowFun C D}

inductive printedGens (i : S.Embedding (T.pull F)) (g : Gens S K) :
    ∀ B, (K → T B) → Prop
  | put {A x} (hx : x ∈ g A) : printedGens i g (F.row A) (fun z => i (x z))

theorem On.of_printedGens [IsAlgClosed K] [CompleteSpace K]
    (i : S.Embedding (T.pull F)) {g : Gens S K} (o : IsOpen U)
    (h : On T U (printedGens i g)) : On T U (graphed i U g) := by
  refine h.of_markOn o ?_
  rintro _ _ ⟨_, _, hx, j, k⟩
  exact ((h.markOn (printedGens.put hx)).act j).congr o k

end Jensen

namespace ArithmeticIntersections.Marking

open CategoryTheory.Langlands

open Jensen Arith

variable [LMS.RevalueAPI.{0}] [LMS.CompletionTheory.{0}]
  [LMS.HaveSections.{0,0}] {B : Base}

/-- Enlarge, including evaluations of ordinary generators. -/
def expanded (m : Marking B) : Marking B := fun p e S U A =>
  m p e S U A ∪
    (fun x z => (B.prime p).sections.rep (x z) e) '' m.ordinary p S U A

theorem le_expanded (m : Marking B) : m ≤ m.expanded :=
  fun _ _ _ _ _ _ => Or.inl

variable {m : Marking B} {p : Nat.Primes}

theorem SoundAt.expanded (h : m.SoundAt p) : m.expanded.SoundAt p where
  tame e _ _ d _ _ hx := by
    rcases hx with hx | ⟨x, ⟨t, _⟩, rfl⟩
    · exact h.tame e d hx
    · refine ⟨?_, fun z hz c hc M hM => (t.small z hz c hc M hM).mono (fun _ a => a e)⟩
      intro q hq
      obtain ⟨c, hc, M, k⟩ := t.tail q hq
      exact ⟨c, hc, M, k.mono (fun _ a => a e)⟩
  anti e _ _ _ d d' i _ _ hx := by
    have a := fun e => h.anti e d d' i
    rcases hx with hx | ⟨_, ⟨t, f⟩, rfl⟩
    · exact .inl (a _ _ hx)
    · exact .inr ⟨_, ⟨⟨fun q hq => t.tail q (i hq), fun z hz => t.small z (i hz)⟩,
        fun e => (f e).imp (fun k => a e _ k) (fun k => (k.mono i).of_le (a e))⟩, rfl⟩

variable [IsAlgClosed (Tilt p (Cp p))]

theorem JointAt.expanded (h : m.JointAt p) : m.expanded.JointAt p := by
  intro e _ _ d
  refine (h e d).of_markOn d.isOpen ?_
  rintro _ _ (hx | ⟨_, hx, rfl⟩)
  · exact (h e d).markOn hx
  · exact marked_of_mem h d hx e

variable [SlopeTensor B.R] [(B.prime p).Central] [GraphedAPI]
  {S : Study (Tilt p (Cp p))} {U : Set (BLine (Tilt p (Cp p)))}

omit [LMS.HaveSections.{0,0}] in
/-- Evaluated tests after sampling. -/
theorem JointAt.sampled (h : m.JointAt p) (a : m.SoundAt p)
    {D : Ac.{0}} [Abel D] [TauDepth D] [Measured D] [LocalCore D]
    [SemTensor D] [TailTensor D] [Subsingleton (Eval D)]
    {F : STFun (B.prime p).Tors D} (t : F.LocalTensor)
    (e : (B.prime p).Eval) (k : ∀ X, len D (F X) = e.length X)
    (c : (FB.system D).Convolution) (d : S.Domain U) :
    On (FB.system D) U (graphed (t.emb e k) U (m p e S U)) :=
  GraphedAPI.preserve _ c d.isOpen (h e d) (a.tame e d)

/-- Ordinary tests on formal bundles. -/
theorem JointAt.formal (h : m.JointAt p) (a : m.SoundAt p)
    (s : SampleArray (B.prime p).Tors)
    (c : ∀ e, (FB.system (s e).D).Convolution) (d : S.Domain U) :
    On (FB.system (B.prime p).Tors) U
      (graphed (B.prime p).formalEmbedding U (m.ordinary p S U)) := by
  let g (e) : Rack.Gens (s.system e) (Tilt p (Cp p)) :=
    fun A => graphed (s.emb e) U (m.expanded p e S U) ((s.rows e).row A)
  have hg (e) : On (s.system e) U (g e) :=
    (h.expanded.sampled a.expanded (s e).good e (s e).len_eq (c e) d).pull_rows (s.rows e)
  apply On.of_printedGens _ d.isOpen
  apply On.of_disintegrated d.isOpen s.sections.toDisintegration hg
  intro _ _ hy
  cases hy with
  | put hx =>
    refine ⟨_, hx.1.spread.of_le (fun e _ _ => ((s.emb e).dist_map ..).le),
      fun e => (hg e).markOn ?_, fun z => s.rel_formal _⟩
    exact mem_graphed (s.emb e) (g := m.expanded p e S U) (.inr ⟨_, hx, rfl⟩)

end ArithmeticIntersections.Marking
end OAI.NumberTheory.Langlands
