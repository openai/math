module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Defs
public import Mathlib.Data.Finset.Union

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
variable {C : Sheet} {ι κ : Type*}

/-- The middle-four interchange, from `(a * b) * (c * d)` to `(a * c) * (b * d)`. -/
def Ob.interchange [C.Tensor] (a b c d : C.Ob) : C.Arr :=
  a.id * b.swap c * d.id

/-- A family of tensor products in a Sheet, one for every finite subset of
labels, with assembly arrows for disjoint unions. Raw structure; see
`Weave.Good` for laws. -/
@[ext] structure Weave (C : Sheet) (ι : Type*) where
  obj (s : Finset ι) : C.Ob
  unit : C.Arr
  mul (s t : Finset ι) : C.Arr

namespace Weave
open scoped Classical

/-- Grouping of slots into disjoint blocks. This subsumes relabeling.
Good for `Pairwise (Disjoint on f)`. -/
def group (S : C.Weave ι) (f : κ → Finset ι) : C.Weave κ where
  obj s := S.obj (s.biUnion f)
  unit := S.unit
  mul s t := S.mul (s.biUnion f) (t.biUnion f)

variable [C.Tensor]

/-- Laws of a Weave. Only typing is required of multiplication on
non-disjoint sets, to ease strict coherence of raw data structures. -/
structure Good (S : C.Weave ι) : Prop where
  unit_on : S.unit :ₒ 1 ⟶ S.obj ∅
  mul_on [DecidableEq ι] (s t) : S.mul s t :ₒ S.obj s * S.obj t ⟶ S.obj (s ∪ t)
  unit_iso : S.unit.Iso
  mul_iso {s t} : Disjoint s t → (S.mul s t).Iso
  comm {s t} :
    Disjoint s t → S.mul t s ⊚ (S.obj s).swap (S.obj t) = S.mul s t
  unit_mul (s) : S.mul ∅ s ⊚ S.unit * (S.obj s).id = (S.obj s).id
  assoc [DecidableEq ι] {s t u} :
    Disjoint s t → Disjoint s u → Disjoint t u →
    S.mul (s ∪ t) u ⊚ S.mul s t * (S.obj u).id =
    S.mul s (t ∪ u) ⊚ (S.obj s).id * S.mul t u

instance : One (C.Weave ι) :=
  ⟨⟨fun _ => 1, 1, fun _ _ => 1⟩⟩

/-- Tensoring two Weaves, defined objectwise. -/
instance : Mul (C.Weave ι) where
  mul S T :=
    { obj := fun s => S.obj s * T.obj s
      unit := S.unit * T.unit
      mul := fun s t => S.mul s t * T.mul s t ⊚
        (S.obj s).interchange (T.obj s) (S.obj t) (T.obj t) }

/-- A compatible family of arrows between Weaves; determined on singletons. -/
structure Hom (S T : C.Weave ι) (F : Finset ι → C.Arr) : Prop where
  typed (s) : F s :ₒ S.obj s ⟶ T.obj s
  unit : F ∅ ⊚ S.unit = T.unit
  mul [DecidableEq ι] {s t} : Disjoint s t →
    F (s ∪ t) ⊚ S.mul s t = T.mul s t ⊚ F s * F t

/-- Assemble arrows on singly-labeled slots into arrows on sets of slots.
For good Weaves, a `Hom`; agrees with given arrows wherever well typed. -/
def zip (S T : C.Weave ι) (f : ι → C.Arr) : Finset ι → C.Arr :=
  if h : ∃ F, S.Hom T F ∧
       ∀ i, (f i :ₒ S.obj {i} ⟶ T.obj {i}) → F {i} = f i then
    h.choose else fun s => (S.obj s).zero (T.obj s)

variable [C.Rectangle]

/-- A compatible family of rectangles in a Weave; determined on singletons. -/
structure IsRect (S : C.Weave ι) (G : Finset ι → C.Cut) : Prop where
  le (s) : G s ≤ (S.obj s).full
  empty : G ∅ = (S.obj ∅).full
  mul [DecidableEq ι] {s t} : Disjoint s t →
    G (s ∪ t) = (S.mul s t).map (G s * G t)

/-- Assemble cuts on singly-labeled slots into rectangles on sets of slots.
For a good Weave, an `IsRect`; agrees with given cuts wherever well typed. -/
def rect (S : C.Weave ι) (g : ι → C.Cut) : Finset ι → C.Cut :=
  if h : ∃ G, S.IsRect G ∧
       ∀ i, g i ≤ (S.obj {i}).full → G {i} = g i then
    h.choose else fun _ => ⊥

end Weave
end OAI.NumberTheory.BSD.RADCOM.Sheet
