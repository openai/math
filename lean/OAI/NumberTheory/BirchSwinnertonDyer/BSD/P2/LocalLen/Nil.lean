module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.LocalLen.Interpret
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.SlotExact

/-!
# Basic bridges for slot calculations

In particular, the empty-list case of the length formulas is just the
length for the original diagram.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat

namespace BSD.P2.LocalLen

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C]
  {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {R : ChDiagram T C} {L : LocalLen C}
variable {ps : List (Cut T)} {D : T} {k : ℤ}

attribute [local instance] Abelian.hasFiniteBiproducts

lemma betti_nil (L : LocalLen C) (R : ChDiagram T C) (D k) :
    (L.slotStat R).betti [] D k = L.len ((R.obj D).homology k) := by
  exact L.iso (HomologicalComplex.homologyMapIso ((Slot.nil.app R).app D) k)

lemma WorksOn.nil (hw : L.WorksOn R) (D k) : L.ok ((R.obj D).homology k) := by
  exact L.ok.prop_of_iso (HomologicalComplex.homologyMapIso ((Slot.nil.app R).app D) k) (hw [] D k)

lemma Faithful.betti_nil_zero (h : L.Faithful) (hw : L.WorksOn R)
    (hb : (L.slotStat R).betti [] D k = 0) : IsZero ((R.obj D).homology k) :=
  h (hw.nil D k) ((betti_nil ..).symm.trans hb)

lemma Faithful.vanishes (h : L.Faithful) (hw : L.WorksOn R)
    (hb : (L.slotStat R).Vanishes ps D) :
    (((slot ps).obj R).obj D).Acyclic := by
  intro k
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  exact h.betti_zero hw (hb k)

lemma Faithful.quasiIso (h : L.Faithful) (hw : L.WorksOn R)
    {A : Cut T} (hb : (L.slotStat R).Vanishes (A :: ps) D) :
    QuasiIso (((slot ps).obj R).map (homOfLE (show D - A.val ≤ D from sub_le_self _ A.2))) := by
  exact (Slot.acyclic_cons_iff A ps R D).mp (h.vanishes hw hb)

lemma Faithful.quasiIso_one (h : L.Faithful) (hw : L.WorksOn R)
    {A : Cut T} (hb : (L.slotStat R).Vanishes [A] D) :
    QuasiIso (R.map (homOfLE (show D - A.val ≤ D from sub_le_self _ A.2))) := by
  exact (Slot.acyclic_one_iff A R D).mp (h.vanishes hw hb)

end BSD.P2.LocalLen

end OAI.NumberTheory.BirchSwinnertonDyer
