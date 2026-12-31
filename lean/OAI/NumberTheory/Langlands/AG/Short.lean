module

public import OAI.NumberTheory.Langlands.AG.Presentation
public import OAI.NumberTheory.Langlands.AG.MorphismsDefs
import OAI.NumberTheory.Langlands.AG.PushScheme

/-! # Short presentation from a finite atlas -/

public section

namespace OAI.NumberTheory.Langlands.AG
open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {X : Space k}

lemma ShortCover.presentation (C : ShortCover X)
    (hr : ∀ i, Representable (ofPoint (C.x i).pt))
    (hc : ∀ i, QuasiCompact (ofPoint (C.x i).pt)) :
    Nonempty (ShortPresentation X) := by
  have h (i j) : Nonempty (ShortCover (pb (ofPoint (C.x i).pt) (ofPoint (C.x j).pt))) := by
    have := (hr i).test (ofPoint (C.x j).pt)
    exact shortCover_of_qc (((hc i).pb_snd _).isQuasiCompact (isQuasiCompact _))
  exact ⟨.ofCover C (fun i j => (h i j).some)⟩

lemma FpqcJoint.presentation {ι : Type} [Finite ι] {U : ι → Space k}
    [∀ i, QcSepScheme (U i)] {f : ∀ i, U i ⟶ X}
    (h : FpqcJoint f) (hr : ∀ i, Representable (f i)) (hc : ∀ i, QuasiCompact (f i)) :
    Nonempty (ShortPresentation X) := by
  let C (i) : ShortCover (U i) := (shortCover_of_qc (isQuasiCompact _)).some
  let D : ShortCover X := {
    I := Σ i, (C i).I
    x s := ⟨_, (f s.1).app (((C s.1).x s.2).pt)⟩
    joint := by
      simp only [← ofPoint_comp]
      exact h.comp (fun i => (C i).joint)
  }
  apply D.presentation
  · intro s
    simp only [D, ← ofPoint_comp]
    exact (representable _).comp (hr _)
  · intro s
    simp only [D, ← ofPoint_comp]
    exact (quasiCompact _).comp (hc _)

lemma FpqcSurj.presentation_affine {Y : Space k} [QcSepScheme Y] {f : Y ⟶ X}
    (h : FpqcSurj f) (hf : Affine f) :
    Nonempty (ShortPresentation X) :=
  h.joint.presentation (fun _ => hf.representable) (fun _ => hf.quasiCompact)

end OAI.NumberTheory.Langlands.AG
