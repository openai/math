module

public import OAI.NumberTheory.Langlands.EN.Patchbay
public import OAI.NumberTheory.Langlands.ScaleReplica

/-!
# Macro horizontal arrows written by letter approximations

A graph relation between literal letter maps (e.g. tape digit
projections) and macro horizontal arrows. Useful for certifying
arithmetic actors and reading them (see Chart).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.EN.Patchbay

open Filter ALab
open scoped Ac

variable [Env] {I : Type} {F : LabelFamily I} {s : ULScale I}
variable (B : Patchbay F s) (X Y Z : B.C)

/-- The sequence of maps `g` writes a horizontal arrow `f`. Like
`boxDual`, contravariant in letter maps. -/
def Writes (g : ∀ i, Y.rep.seq i → X.rep.seq i)
    (f : Mor (B.tgt X) (B.tgt Y)) : Prop :=
  ∃ e : Approx B.S.plan.N Y.rep.obj X.rep.obj,
    Y.rep.Reps X.rep e g ∧ B.S.boxDual Y.tgt X.tgt e = f

namespace Writes

lemma zero : B.Writes X Y (fun _ _ => 0) 0 :=
  ⟨0, fun _ => X.rep.cls_zero.symm, map_zero _⟩

lemma id : B.Writes X X (fun _ x => x) (aid _) :=
  ⟨.id .., fun _ => rfl, B.S.boxDual_id _⟩

lemma one : B.Writes X X (fun _ x => x) 1 := id ..

lemma exact (g : ∀ i, Hom (Y.rep.seq i) (X.rep.seq i)) :
    B.Writes X Y (fun i => g i)
      (B.S.boxExact Y.tgt X.tgt (Y.rep.limitHom X.rep g)) :=
  ⟨.exact _ (Y.rep.limitHom X.rep g), Y.rep.limitHom_cls X.rep g, rfl⟩

lemma lift [PatchTheorem] (g : ∀ i, Hom (Y.rep.seq i) (X.rep.seq i)) :
    B.Writes X Y (fun i => g i) (B.lift X Y (fun i =>
      (B.Ss i).boxExact (Y.src i) (X.src i) (g i))) := by
  rw [lift_boxExact]
  exact exact ..

variable {B X Y Z} {g g' : ∀ i, Y.rep.seq i → X.rep.seq i}
variable {f f' : Mor (B.tgt X) (B.tgt Y)}

lemma unique (h : B.Writes X Y g f) (h' : B.Writes X Y g f') : f = f' := by
  obtain ⟨e, he, rfl⟩ := h
  obtain ⟨e', he', rfl⟩ := h'
  exact congrArg _ (Approx.ext (congrFun (he.unique he')))

lemma congr' (h : B.Writes X Y g f) (e : ∀ᶠ i in F.U.f, g i = g' i) :
    B.Writes X Y g' f := by
  obtain ⟨w, h, wf⟩ := h
  exact ⟨w, h.congr e, wf⟩

lemma congr (h : B.Writes X Y g f) (e : ∀ i x, g i x = g' i x) :
    B.Writes X Y g' f :=
  h.congr' (.of_forall fun i => funext (e i))

lemma eq (h : B.Writes X Y g f) (h' : B.Writes X Y g' f')
    (e : ∀ i x, g i x = g' i x) : f = f' :=
  (h.congr e).unique h'

lemma add (h : B.Writes X Y g f) (h' : B.Writes X Y g' f') :
    B.Writes X Y (fun i x => g i x + g' i x) (f + f') := by
  obtain ⟨e, he, rfl⟩ := h
  obtain ⟨e', he', rfl⟩ := h'
  exact ⟨e + e', fun x => (congrArg₂ (· + ·) (he x) (he' x)).trans (X.rep.cls_add ..).symm,
    map_add ..⟩

lemma sub (h : B.Writes X Y g f) (h' : B.Writes X Y g' f') :
    B.Writes X Y (fun i x => g i x - g' i x) (f - f') := by
  obtain ⟨e, he, rfl⟩ := h
  obtain ⟨e', he', rfl⟩ := h'
  exact ⟨e - e', he.sub he', map_sub ..⟩

lemma seq {g' f'} (h : B.Writes X Y g f) (h' : B.Writes Y Z g' f') :
    B.Writes X Z (fun i x => g i (g' i x)) (f ≫ₐ f') := by
  obtain ⟨e, he, rfl⟩ := h
  obtain ⟨e', he', rfl⟩ := h'
  exact ⟨e.comp e', he.comp he', B.S.boxDual_comp ..⟩

lemma sum {ι : Type*} {t : Finset ι}
    {g : ι → ∀ i, Y.rep.seq i → X.rep.seq i}
    {f : ι → Mor (B.tgt X) (B.tgt Y)}
    (h : ∀ j ∈ t, B.Writes X Y (g j) (f j)) :
    B.Writes X Y (fun i x => ∑ j ∈ t, g j i x) (∑ j ∈ t, f j) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using zero B X Y
  | insert j t hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (by simp)).add (ih fun k hk => h k (by simp [hk]))

lemma mul {g g' f f'} (h : B.Writes X X g f) (h' : B.Writes X X g' f') :
    B.Writes X X (fun i x => g' i (g i x)) (f * f') :=
  h'.seq h

lemma idem {g f} (h : B.Writes X X g f) (e : ∀ i x, g i (g i x) = g i x) :
    IsIdempotentElem f :=
  (h.mul h).eq h e

end Writes

variable {d : LabScale I} (B : Patchbay d.family s) (X Y : B.C)

lemma exists_writes (hn : B.S.plan.N = d.nulls)
    {g : ∀ i, Y.rep.seq i → X.rep.seq i} (hg : d.TinyDefect g) :
    ∃ f, B.Writes X Y g f := by
  have : ∃ e : Approx B.S.plan.N Y.rep.obj X.rep.obj, Y.rep.Reps X.rep e g := by
    rw [hn]
    exact ⟨_, Y.rep.reps_approx X.rep g hg⟩
  obtain ⟨e, he⟩ := this
  exact ⟨_, e, he, rfl⟩

end OAI.NumberTheory.Langlands.EN.Patchbay
