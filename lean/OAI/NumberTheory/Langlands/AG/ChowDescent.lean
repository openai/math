module

public import OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.PointPullback
public import OAI.NumberTheory.Langlands.AG.Limits
public import OAI.NumberTheory.Langlands.AG.OpGlueSquare

/-!
# Proper descent of Chow classes (Kimura principle): API
-/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG

open Langlands
open Space

variable {k : Type} [CommRing k] [BM (Space k)] [Biv (Space k)]
variable {X R C D : Space k} {f : R ⟶ X} {i : C ⟶ X}

/-- Abstract blowup condition: outside the image of `i`, the map `f` is
universally bijective on points. -/
structure DescentPair (f : R ⟶ X) (i : C ⟶ X) : Prop where
  properLeft : BProper f
  properRight : BProper i
  mono : Mono i
  cover : ∀ x, x ∈ Set.range (ptMap f) ∨ x ∈ Set.range (ptMap i)
  overlaps : ∀ x, x ∈ Set.range (ptMap (pb.lift (𝟙 R) (𝟙 R) (f := f) (g := f) (by simp))) ∨
    ptMap (pb.fst f f ≫ f) x ∈ Set.range (ptMap i)

variable (k) in
class DescentAPI : Prop where
  /-- A proper surjection is a coequalizer on cycles, even taken
  grade-by-grade. -/
  surj {X R : Space k} [Good X] {f : R ⟶ X} (hf : BProper f)
    (hs : Function.Surjective (ptMap f)) : Function.Surjective (push f)
  kernel {X R : Space k} [Good X] {f : R ⟶ X} (hf : BProper f)
    (hs : Function.Surjective (ptMap f)) {x} :
    push f x = 0 → ∃ y, x = push (pb.fst f f) y - push (pb.snd ..) y
  glue {X R C D : Space k} {f : R ⟶ X} {i : C ⟶ X} {j : D ⟶ R} {p : D ⟶ C}
    (h : DescentPair f i) (sq : IsPullback j p f i) : OpGlueSquare j p f i
  lift {X R C : Space k} [Good X] {f : R ⟶ X} {i : C ⟶ X} (h : DescentPair f i)
    (x : CH X) : ∃ y z, x = push f y + push i z

variable [DescentAPI k] [BMLaws (Space k)]

/-- Operations are detected by any proper surjective base change. -/
lemma op_injective_proper {Z W : Space k} {g : Z ⟶ X} {j : W ⟶ Z} {p : W ⟶ R}
    (hf : BProper f) (hs : Function.Surjective (ptMap f)) (sq : IsPullback j p g f)
    {α β : Op g} (eq : α.base sq = β.base sq) : α = β := by
  apply Op.ext
  intro T U _ a b c s x
  let d := pb.fst f a; let e := pb.snd f a; have t : IsPullback d e f a := pb.isPullback ..
  have he := hf.base t
  have surj : Function.Surjective (ptMap e) := by
    apply Set.range_eq_univ.mp
    rw [t.flip.range_ptMap, Set.range_eq_univ.mpr hs, Set.preimage_univ]
  obtain ⟨y,rfl⟩ := DescentAPI.surj he surj x
  have := he.rep.source
  have r := pb.isPullback p d
  have v := r.paste_horiz sq
  obtain ⟨u,h,eqn⟩ := map_pb v s t.w.symm
  rw [α.natural v s he t.w.symm eqn h.w, β.natural v s he t.w.symm eqn h.w,
      ← Op.base_act _ sq r, ← Op.base_act _ sq r, eq]

end OAI.NumberTheory.Langlands.AG


