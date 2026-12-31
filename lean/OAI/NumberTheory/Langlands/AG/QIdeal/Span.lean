module

public import OAI.NumberTheory.Langlands.AG.QC.Image
public import OAI.NumberTheory.Langlands.AG.QC.Free

/-! # Ideals given by global equations -/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG
open Space

variable {k : Type} [CommRing k] {X Y Z : Space k} {A B : CommAlgCat.{0} k}

namespace QIdeal
open QC

variable {ι : Type}

def span (s : ι → (unit X).Sec) : QIdeal X := imageIdeal (freeLift s)

@[simp] lemma pull_span (s : ι → (unit X).Sec) (f : Y ⟶ X) :
    (span s).pull f = span (fun i => (s i).pull f) := rfl

lemma mem_span (s : ι → (unit X).Sec) (x : X A) (i : ι) :
    ((s i).eval x : A) ∈ (span s).val x :=
  ⟨_, freeLift_app s x i⟩

lemma val_span (s : ι → (unit X).Sec) (x : X A) :
    (span s).val x = Ideal.span (Set.range fun i => ((s i).eval x : A)) := by
  change ((freeLift s).appL x).range = _
  rw [← Submodule.map_top, ← (freeBasis ι x).span_eq, Submodule.map_span, ← Set.range_comp]
  exact congrArg (fun f : ι → A => Ideal.span (Set.range f)) (funext (freeLift_app s x))

lemma fg_span [Finite ι] (s : ι → (unit X).Sec) : (span s).FG := by
  intro A x
  rw [val_span]
  exact Submodule.fg_span (Set.finite_range _)

def spanOne (s : (unit X).Sec) : QIdeal X := span (fun _ : Unit => s)

lemma val_spanOne (s : (unit X).Sec) (x : X A) :
    (spanOne s).val x = Ideal.span ({s.eval x} : Set A) := by
  simp [spanOne, val_span]

@[simp] lemma pull_spanOne (s : (unit X).Sec) (f : Y ⟶ X) :
    (spanOne s).pull f = spanOne (s.pull f) := rfl

lemma principal_spanOne (s : (unit X).Sec) : (spanOne s).Principal := by
  intro _ _ x
  rw [val_spanOne]
  exact ⟨_,rfl⟩

lemma fg_spanOne (s : (unit X).Sec) : (spanOne s).FG := fg_span _

end QIdeal
end OAI.NumberTheory.Langlands.AG
