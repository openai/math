module

public import OAI.NumberTheory.Langlands.Zoom
public import OAI.CategoryTheory.Langlands.ZoomProof.ZoomGate
import OAI.NumberTheory.Langlands.AFExact

/-! Tracking for an existing action. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Active.Zoom
open CategoryTheory.Langlands.ZoomProof Mor
open scoped Ac

variable {N C : Ac} [Tensor N] [Abel C] [Measured C] {F : AF N C}
  {A : Active F} {r : N → ℝ} (Z : A.Zoom r)
variable {i j : N} {X Y : C}

def gate (a : N) :
    Gate F (Z.act.right a) (· ⊗ₒ a) (fun f => A.wr f a) where
  rex := (Z.scales a).exact.rightExact
  e i := Z.zip.move i a
  law f := Z.wr f a

private theorem pt (p : Mor (F i) X) (a : N) :
    (Z.zip.move i a).hom ≫ₐ (Z.gate a).pt p = Z.act.map p (aid a) := by
  change _ ≫ₐ (Z.zip.move i a).inv ≫ₐ Z.act.map p (aid a) = _
  simp

theorem track {p : Mor (F i) X} {q : Mor (F j) Y} {f : Mor X Y} {t : Mor i j}
    (h : Track p q f t) {a b} (g : Mor a b) :
    Track ((Z.gate a).pt p) ((Z.gate b).pt q) (Z.act.map f g) (t ⊗ₐ g) := by
  have e : Z.act.map (F.map t) g ≫ₐ (Z.zip.move j b).hom =
      (Z.zip.move i a).hom ≫ₐ F.map (t ⊗ₐ g) :=
    Z.zip.natural t g
  rw [Track]
  apply (Z.zip.move i a).hom_epic.cancel.mp
  rw [← seq_assoc, pt, ← seq_assoc _ (F.map _), ← e, seq_assoc, pt,
    ← BiAF.map_seq, ← BiAF.map_seq, h, aid_seq, seq_aid]

theorem trackUnit (p : Mor (F i) X) :
    Track ((Z.gate (tUnit N)).pt p) p (Z.act.unit X).hom (tRUnit i).hom := by
  have e : (Z.zip.move i _).hom ≫ₐ F.map (tRUnit i).hom =
      (Z.act.unit (F i)).hom := Z.zip.unit i
  rw [Track]
  apply (Z.zip.move i _).hom_epic.cancel.mp
  rw [← seq_assoc, pt, ← seq_assoc _ (F.map _), e]
  exact Z.act.unit_nat p

theorem trackAssoc (p : Mor (F i) X) (a b : N) :
    Track ((Z.gate b).pt ((Z.gate a).pt p)) ((Z.gate (a ⊗ₒ b)).pt p)
      (Z.act.assoc X a b).hom (tAssoc i a b).hom := by
  let d := Z.act.map (Z.zip.move i a).hom (aid b) ≫ₐ (Z.zip.move (i ⊗ₒ a) b).hom
  have hd : d.Epic :=
    (((Z.act.right b).iso (Z.zip.move i a)).hom_epic).seq (Z.zip.move _ b).hom_epic
  have e : d ≫ₐ F.map (tAssoc i a b).hom =
      (Z.act.assoc (F i) a b).hom ≫ₐ (Z.zip.move i _).hom := by
    unfold d
    rw [seq_assoc]
    exact Z.zip.assoc i a b
  rw [Track]
  apply hd.cancel.mp
  rw [← seq_assoc _ (F.map _), e, seq_assoc (Z.act.assoc _ _ _).hom, pt, ← seq_assoc]
  unfold d
  erw [seq_assoc _ (Z.zip.move (i ⊗ₒ a) b).hom, pt, ← BiAF.map_seq, pt, aid_seq,
    Z.act.assoc_nat, tMap_aid]

end OAI.NumberTheory.Langlands.Active.Zoom
