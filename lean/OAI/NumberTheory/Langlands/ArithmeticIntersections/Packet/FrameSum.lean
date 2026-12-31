module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutIvl

/-!
# Finite biproduct frames
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

/-- Untyped datum displaying one subquotient as a finite direct sum of others.
See `FrameSum.Good`. Use nonempty index types with a `Fintype` instance. -/
@[ext]
structure FrameSum (S : PP Mat) (κ : Type) where
  inc : κ → Cut S
  proj : κ → Cut S

namespace FrameSum

variable {S : PP Mat} {κ : Type}

instance : Inhabited (FrameSum S κ) := ⟨⟨fun _ => ⊥, fun _ => ⊥⟩⟩

variable [Fintype κ] (F : FrameSum S κ)

/-- F is a biproduct frame (`κ` should be nonempty).
The total object I is exhibited as the direct sum of components `J i`. -/
structure Good (I : Ivl S) (J : κ → Ivl S) : Prop where
  inc_hom (i) : (F.inc i).Hom (J i) I
  proj_hom (i) : (F.proj i).Hom I (J i)
  inc_proj (i) : (F.inc i).seq (F.proj i) = (J i).ident
  inc_proj_ne {i j} : i ≠ j → (F.inc i).seq (F.proj j) = (J i).zero (J j)
  full : Finset.univ.sup (fun i => (F.inc i).ran) = I.hi

/-- Combine component subobjects into their direct sum in the total object. -/
def zip (X : κ → Cut S) : Cut S :=
  Finset.univ.sup fun i => (F.inc i).image (X i)

/-- Combine relations between components to a block diagonal relation
between total objects. -/
def zipRel (F' : FrameSum S κ) (R : κ → Cut S) : Cut S :=
  Finset.univ.sup fun i => ((F.inc i).rev.seq (R i)).seq (F'.inc i)

end FrameSum

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
