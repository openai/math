module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Arrives
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.ArrivesOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Mor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.UITail
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Coherent
import OAI.NumberTheory.Langlands.AFExact

/-! # Passing retracts -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge

open scoped Ac

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}
  {p : Passage U R S}
  {A B : ∀ i, (R i).Bundle} {X Y : S.Bundle}

theorem retract (a : Bridge p A X)
    (i : ∀ j, Mor (B j).inB (A j).inB) (q : ∀ j, Mor (A j).inB (B j).inB)
    (h : ∀ j, i j ≫ₐ q j = aid _)
    (i' : Mor Y.inB X.inB) (q' : Mor X.inB Y.inB)
    (h' : i' ≫ₐ q' = aid _)
    (arr : a.Arrives a (fun j => q j ≫ₐ i j) (q' ≫ₐ i')) :
    ∃ b : Bridge p B Y, b.Arrives a i i' ∧ a.Arrives b q q' := by
  have := p.coherent_src
  have u : UI U B := by
    refine a.ui.sandwich a.ui (.of_forall fun j => ?_)
    let f := (R j).obj.map (i j)
    let g := (R j).obj.map (q j)
    have e : f ≫ₐ g = aid _ := h j
    have iso : (f ≫ₐ g).IsIso := by rw [e]; exact (IsoA.refl _).hom_isIso
    exact ⟨g,f,(R j).exact.map_epic (Mor.Epic.of_seq iso.epic),Mor.Monic.of_seq iso.monic⟩
  let b := p.bridge u
  let f := b.morB a i
  let g := a.morB b q
  have fg : f ≫ₐ g = aid _ :=
    ((b.arrives a i).seq (a.arrives b q)).unique (b.arrives_aid.of_eq h)
  have gf : g ≫ₐ f = q' ≫ₐ i' :=
    ((a.arrives b q).seq (b.arrives a i)).unique arr
  let k : IsoA (p.lim u).inB Y.inB := {
    hom := f ≫ₐ q'
    inv := i' ≫ₐ g
    hom_inv := by rw [Mor.seq_assoc, ← Mor.seq_assoc q', ← gf, Mor.seq_assoc, fg,
      Mor.seq_aid, fg]
    inv_hom := by rw [Mor.seq_assoc, ← Mor.seq_assoc g, gf, Mor.seq_assoc, h',
      Mor.seq_aid, h'] }
  refine ⟨b.via (S.obj.iso k), ?_, ?_⟩
  · have ei : k.inv ≫ₐ f = i' := by
      show (i' ≫ₐ g) ≫ₐ f = _
      rw [Mor.seq_assoc,gf,← Mor.seq_assoc,h',Mor.aid_seq]
    rw [← ei]
    exact (((b.arrives_via k).inv (i := fun _ => IsoA.refl _)).seq (b.arrives a i)).of_eq
      (fun _ => (Mor.aid_seq _).symm)
  · have eq : g ≫ₐ k.hom = q' := by
      show g ≫ₐ f ≫ₐ q' = _
      rw [← Mor.seq_assoc,gf,Mor.seq_assoc,h',Mor.seq_aid]
    rw [← eq]
    exact ((a.arrives b q).seq (b.arrives_via k)).of_eq (fun _ => (Mor.seq_aid _).symm)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge
