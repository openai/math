module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Based
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured

/-!
# Lip: evaluation out of a based source
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {C : Ac} [Tensor C] {R S : Arith} {F : TFun C R.B} {G : TFun C S.B}
variable {X : C}

@[expose] public section

structure Lip (F : TFun C R.B) (X : C) where
  slot : R.B
  arrow : Mor (F X) slot

namespace Lip
variable (A A' : Lip F X)

abbrev ga := R.gen.map A.arrow
abbrev oa := R.obj.map A.arrow

/-- Generic kernel. -/
def teeth : (F.bundle X).Cut := A.ga.ker

def Epic : Prop := A.oa.Epic

def Thick : Prop :=
  ∀ r : ℝ, r < Bundle.rank A.slot → ∃ (Y : R.B) (f : Mor A.slot Y),
    r < Bundle.rank Y ∧ (A.oa ≫ₐ R.obj.map f).Epic

def Has : Prop := ∃ f : Mor A.slot A'.slot, A.arrow ≫ₐ f = A'.arrow

def Like : Prop := ∃ i : IsoA A.slot A'.slot, A.arrow ≫ₐ i.hom = A'.arrow

def pad (Z) : Lip F (X ⊗ₒ Z) where
  slot := A.slot ⊗ₒ F Z
  arrow := (F.mul _ _).inv ≫ₐ A.arrow ▷ₐ F Z

variable (m : BasedTMap F G)

def send : Lip G X where
  slot := m.bundle A.slot
  arrow := (m.iso.app X).inv ≫ₐ m.bundleAF.map A.arrow

lemma ga_send : (A.send m).ga =
    (m.giso X).inv ≫ₐ m.g.map A.ga := by
  refine (S.gen.map_seq (m.iso.app X).inv (m.bundleAF.map A.arrow)).trans ?_
  congr 1
  exact m.bundle_map (F X) _ A.arrow


lemma teeth_send : (A.send m).teeth = m.cut A.teeth := by
  unfold teeth BasedAddMap.cut
  erw [ga_send, Mor.ker_seq, IsoA.push_eq_pull, m.exactG.sub_ker]
  rfl

variable {A A'}

lemma Epic.thick (h : A.Epic) : A.Thick := by
  intro r hr
  exact ⟨_,aid _,hr,by rw [AF.map_aid, Mor.seq_aid]; exact h⟩

lemma Epic.send (h : A.Epic) : (A.send m).Epic :=
  (m.ciso X).inv_epic.seq (m.exactC.map_epic h)

lemma Epic.pad (h : A.Epic) (Z) : (A.pad Z).Epic :=
  (R.obj.iso (F.mul _ _)).inv_epic.seq ((R.exact_right ((F.bundle Z).obj)).map_epic h)

lemma Like.teeth (h : A.Like A') : A.teeth = A'.teeth := by
  obtain ⟨i,e⟩ := h
  unfold Lip.teeth ga
  rw [← e,AF.map_seq,Mor.ker_seq]
  have hk : (R.gen.map i.hom).ker = ⊥ := (R.gen.iso i).hom_monic.ker
  rw [hk,Mor.pull_bot]

lemma Has.send (h : A.Has A') : (A.send m).Has (A'.send m) := by
  obtain ⟨f,e⟩ := h
  refine ⟨m.bundleAF.map f,?_⟩
  change (_ ≫ₐ m.bundleAF.map A.arrow) ≫ₐ _ = _ ≫ₐ m.bundleAF.map A'.arrow
  erw [Mor.seq_assoc,← AF.map_seq,e]

lemma Has.pad (h : A.Has A') (Z) : (A.pad Z).Has (A'.pad Z) := by
  obtain ⟨f,e⟩ := h
  refine ⟨f ▷ₐ F Z,?_⟩
  change (_ ≫ₐ A.arrow ▷ₐ _) ≫ₐ _ = _ ≫ₐ A'.arrow ▷ₐ _
  erw [Mor.seq_assoc, ←wr_seq,e]


lemma Thick.pad (h : A.Thick) {Z} (hz : Bundle.rank (F Z) = 1) : (A.pad Z).Thick := by
  have rank (Y : R.B) : Bundle.rank (R := R) (Y ⊗ₒ F Z) = Bundle.rank Y :=
    (R.rank_tensor _ _).trans (by change Bundle.rank Y * Bundle.rank (F Z) = _; rw [hz, mul_one])
  intro r hr
  obtain ⟨Y,f,hY,hf⟩ := h r (lt_of_lt_of_eq hr (rank _))
  refine ⟨Y ⊗ₒ F Z, f ▷ₐ _, lt_of_lt_of_eq hY (rank _).symm, ?_⟩
  change (((R.obj.iso (F.mul X Z)).inv ≫ₐ A.oa ▷ₐ R.obj (F Z)) ≫ₐ
    R.obj.map f ▷ₐ _).Epic
  erw [Mor.seq_assoc,← wr_seq]
  exact IsoA.inv_epic _ |>.seq ((R.exact_right (F.bundle Z).obj).map_epic hf)


variable (A)

lemma pad_send (Z : C) : ((A.send m).pad Z).Like ((A.pad Z).send m) := by
  let i := m.iso.app
  let t := m.bundleT
  refine ⟨((IsoA.refl _).tensor (i Z).symm).trans (t.mul _ _), ?_⟩
  let s := F.seq t
  have b : (s.mul X Z).hom ≫ₐ (i _).hom =
      (i X).hom ⊗ₐ (i Z).hom ≫ₐ (G.mul _ _).hom :=
    m.iso_mul ..
  apply (i (X ⊗ₒ Z)).hom_isIso.cancel_left.mp
  apply (s.mul X Z).hom_isIso.cancel_left.mp
  change _ ≫ₐ _ ≫ₐ
    ((G.mul _ _).inv ≫ₐ ((i X).inv ≫ₐ t.map A.arrow) ▷ₐ _) ≫ₐ
      _ ◁ₐ (i Z).inv ≫ₐ (t.mul _ _).hom =
    _ ≫ₐ _ ≫ₐ (i _).inv ≫ₐ t.map ((F.mul _ _).inv ≫ₐ A.arrow ▷ₐ _)
  erw [IsoA.hom_inv_seq, ← Mor.seq_assoc, b]
  change _ = ((t.mul _ _).hom ≫ₐ t.map (F.mul _ _).hom) ≫ₐ _
  erw [Mor.seq_assoc, Mor.seq_assoc (G.mul X Z).inv, IsoA.hom_inv_seq,
    ←Mor.seq_assoc, tMap_seq_tMap,IsoA.hom_inv_seq,Mor.seq_aid,
    ←Mor.seq_assoc, tMap_seq_tMap, Mor.seq_aid,IsoA.hom_inv,
    Mor.seq_assoc, ← AF.map_seq,IsoA.hom_inv_seq,
    ← t.map_aid, t.mul_nat]



end Lip
end

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
