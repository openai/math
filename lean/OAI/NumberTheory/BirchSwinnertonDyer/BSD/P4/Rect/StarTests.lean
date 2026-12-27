module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Valid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Post
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Fixed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Acyclic

/-!
# Localized cube and regularity tests

This file handles packaging on blocks (useful e.g. for stability). For
the underlying reduction to the finite tests for meromorphic, Laurent
and step systems see `StarBounds`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
open _root_.CategoryTheory CategoryTheory Limits
open P3.Stars

variable {p : Cfg}

def subbase (A : Set ℝ) : Base ℝ Unit := { base with axes := A }

lemma subbase_le (A : Set ℝ) : (subbase A).Valid ≤ base.Valid :=
  fun s _ ↦ base_valid s

namespace Cfg
variable (p : Cfg) (A : Set ℝ)

def patch := (subbase A).Short p.span

lemma patch_ok : p.patch A ≤ p.Ok :=
  fun s h ↦ ⟨base_valid s,h.2⟩

lemma patch_axes {s} (h : p.patch A s) : ↑s.face ⊆ A := h.1.1

lemma span_pos : 0 < p.span := mul_pos (by norm_num) p.T_pos

lemma stage : Stage base p.span p.Ok := Stage.short _ p.span_pos

lemma patch_stage : Stage (subbase A) p.span (p.patch A) :=
  Stage.short _ p.span_pos

variable {D : Type*} [Category* D]

/-- Restrict a star system to a block. -/
@[instance_reducible]
def block (S : p.Plays ⥤ D) : Subtype (p.patch A) ⥤ D :=
  (restrict (p.patch_ok A)).obj S

/-- Spot for all plays at one root. -/
def fixed (i : ℝ) : Spot p where
  locus := Fixed p.Ok i
  ok := fixed_le _ i
  fix h k := h.2.trans k.2.symm

def patchFixed (i : ℝ) : Spot p where
  locus := Fixed (p.patch A) i
  ok := (fixed_le _ i).trans (p.patch_ok A)
  fix h k := h.2.trans k.2.symm


lemma patch_inside (i) : (p.patchFixed A i).inside A :=
  fun s ↦ p.patch_axes A s.property.1

end Cfg

variable {C D D' : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]
  [Category* D'] [Abelian D']

/-- Star cube tests, with insertion localized against a raw frame. -/
structure StarTests (X : Raw p C) {p' : Scene → Prop} (S : Subtype p' ⥤ D) : Prop
    extends Subdivision S where
  shrink : AcyclicShrink S
  insert {r A} (h : StableOn X r A) {q : Scene → Prop}
    (l : q ≤ p') (a : ∀ s, q s → ↑s.face ⊆ A) :
    AcyclicInsert ((restrict l).obj S) p.span p.bw

namespace StarTests

variable {X : Raw p C} {p' : Scene → Prop} {S : Subtype p' ⥤ D}

lemma localize (h : StarTests X S) {q} (le : q ≤ p') :
    StarTests X ((restrict le).obj S) where
  toSubdivision := h.toSubdivision.restrict le
  shrink := h.shrink.restrict le
  insert k _ l a := h.insert k (l.trans le) a

lemma of_fixed (h : ∀ i, StarTests X (atRoot S i)) :
    StarTests X S where
  toSubdivision := .of_fixed fun i ↦ (h i).toSubdivision
  shrink := .of_fixed fun i ↦ (h i).shrink
  insert k _ l a := .of_fixed fun i ↦
    (h i).insert k (Fixed.mono l i) (fun s hs ↦ a s hs.1)


lemma post (h : StarTests X S)
    (F : D ⥤ D') [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    StarTests X (S ⋙ F) where
  toSubdivision := h.toSubdivision.post F
  shrink := h.shrink.post F
  insert k _ l a := (h.insert k l a).post F

lemma iso {T} (h : StarTests X S) (e : S ≅ T) : StarTests X T where
  toSubdivision := h.toSubdivision.transport e
  shrink := h.shrink.transport e
  insert k _ l a := (h.insert k l a).transport ((restrict l).mapIso e)



variable {S : p.Plays ⥤ D}

lemma regular (h : StarTests X S) : Regular S base :=
  h.shrink.regular p.stage.domain h.toSubdivision

lemma blockInsert (h : StarTests X S) {r A} (k : StableOn X r A) :
    AcyclicInsert (p.block A S) p.span p.bw :=
  h.insert k _ (fun _ ↦ p.patch_axes A)

lemma stable (h : StarTests X S) {r A} (k : StableOn X r A) :
    Stable (p.block A S) (subbase A) p.span p.bw where
  stage := p.patch_stage A
  regular := h.regular.restrict (p.patch_stage A).domain _ (subbase_le A)
  insert := h.blockInsert k

lemma mkBlock (d : Subdivision S) (s : AcyclicShrink S)
    (f : ∀ {r A}, StableOn X r A → AcyclicInsert (p.block A S) p.span p.bw) :
    StarTests X S where
  toSubdivision := d
  shrink := s
  insert {_ A} k q l a := (f k).restrict (show q ≤ p.patch A from
    fun _ h ↦ ⟨⟨a _ h, (l _ h).1.2⟩,(l _ h).2⟩)

end StarTests
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
