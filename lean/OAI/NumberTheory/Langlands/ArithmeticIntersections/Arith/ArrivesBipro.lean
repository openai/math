module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.ArrivesCanonical
public import OAI.NumberTheory.Langlands.BiproDefs
import OAI.NumberTheory.Langlands.AbelBipro
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Coherent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.UITail

/-! # Finite biproducts of bridges -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith} {p : Passage U R S}
variable {J : Type*} [Finite J]
  {A : J → ∀ i, (R i).Bundle} {X : J → S.Bundle}

theorem UIClosed.bipro (c : UIClosed U R) [∀ i, (R i).Coherent]
    (h : ∀ j, UI U (A j)) :
    UI U (fun i => bipro fun j => (A j i).inB) := by
  let M (j : J) := UISeq.of c (h j)
  apply (UISeq.ui (Langlands.bipro M)).of_iso
  refine Filter.Eventually.of_forall fun i => ?_
  let F := c.sub.incl.seq (Ac.eval _ i)
  exact ⟨(R i).obj.iso (F.biproIso M)⟩

namespace Bridge

open bipro

variable (a : ∀ j, Bridge p (A j) (X j))

include a in
private theorem bipro_ui : UI U (fun i => bipro fun j => (A j i).inB) :=
  letI := p.coherent_src
  p.closed.bipro (fun j => (a j).ui)

section

variable {Y : S.Bundle}
  (b : Bridge p (fun i => bipro fun j => (A j i).inB) Y)

private noncomputable def projB (j : J) : Mor Y.inB (X j).inB :=
  b.morB (a j) (fun _ => proj _ j)

private noncomputable def inclB (j : J) : Mor (X j).inB Y.inB :=
  (a j).morB b (fun i => incl (fun k => (A k i).inB) j)

private theorem projB_ar (j : J) :
    b.Arrives (a j) (fun _ => proj _ j) (projB a b j) := rfl

private theorem inclB_ar (j : J) :
    (a j).Arrives b (fun i => incl (fun k => (A k i).inB) j) (inclB a b j) := rfl

private noncomputable def bd : BiproData (fun j => (X j).inB) where
  obj := Y.inB
  proj := projB a b
  incl := inclB a b
  diag j :=
    ((inclB_ar a b j).seq (projB_ar a b j)).unique
      ((a j).arrives_aid.of_eq (fun _ => incl_proj _ _))
  off {j k} h :=
    ((inclB_ar a b j).seq (projB_ar a b k)).unique
      (((a j).arrives_zero (a k)).of_eq (fun _ => incl_proj_ne _ h))
  ext_out {_ f g} hf := by
    let := Fintype.ofFinite J
    have hsum : ∑ j, projB a b j ≫ₐ inclB a b j = aid _ :=
      (Arrives.sum Finset.univ fun j _ => (projB_ar a b j).seq (inclB_ar a b j)).unique
        (b.arrives_aid.of_eq (fun _ => total _))
    rw [← Mor.aid_seq f, ← Mor.aid_seq g, ← hsum, Mor.sum_seq, Mor.sum_seq]
    exact Finset.sum_congr rfl fun j _ => by rw [Mor.seq_assoc, Mor.seq_assoc, hf]

end

/-- Bridge on biproducts characterized by inducing the given bridges on summands. -/
noncomputable def bipro :
    Bridge p (fun i => bipro fun j => (A j i).inB) (bipro fun j => (X j).inB) :=
  let b := p.bridge (bipro_ui a)
  b.via (S.obj.iso (bd a b).iso)

private theorem cmp_ar :
    (p.bridge (bipro_ui a)).Arrives (bipro a) (fun _ => aid _)
      (bd a (p.bridge (bipro_ui a))).iso.hom :=
  arrives_via _ (bd a (p.bridge (bipro_ui a))).iso

theorem arrives_incl (j : J) :
    (a j).Arrives (bipro a) (fun i => incl (fun k => (A k i).inB) j)
      (incl (fun k => (X k).inB) j) := by
  let b := p.bridge (bipro_ui a)
  rw [← (bd a b).incl_iso_hom j]
  exact ((inclB_ar a b j).seq (cmp_ar a)).of_eq (fun _ => (Mor.seq_aid _).symm)

theorem arrives_proj (j : J) :
    (bipro a).Arrives (a j) (fun _ => proj _ j) (proj _ j) := by
  let b := p.bridge (bipro_ui a)
  rw [← (bd a b).iso_inv_proj j]
  have cmp : (bipro a).Arrives b (fun _ => aid _) (bd a b).iso.inv :=
    Arrives.inv (i := fun _ => IsoA.refl _) (cmp_ar a)
  exact (cmp.seq (projB_ar a b j)).of_eq (fun _ => (Mor.aid_seq _).symm)

end Bridge

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
