module

public import OAI.NumberTheory.Langlands.ActionA.ModuleRestrict
public import OAI.NumberTheory.Langlands.ActionA.CoherentOn
import OAI.NumberTheory.Langlands.AcBasic

/-!
# Coherence after restriction
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ActionA

open scoped Ac

variable {A B C : Ac} [Tensor A] [Tensor B]
variable (S : ActionA C B) (i : TFun A B)

theorem restrict_right_map (a : A) {X Y} (f : Mor X Y) :
    ((S.restrict i).right a).map f = (S.right (i a)).map f := by
  change S.map f (i.map _) = _
  rw [i.map_aid]
  rfl

def restrictRightAI (a : A) : AI ((S.restrict i).right a) (S.right (i a)) where
  app X := IsoA.refl (S X (i a))
  natural {X Y} f := by
    rw [restrict_right_map]
    change (S.right (i a)).map f ≫ₐ aid _ = aid _ ≫ₐ (S.right (i a)).map f
    rw [Mor.seq_aid, Mor.aid_seq]

variable (X : C)

private theorem whisker_seq {Y Z} (f : Mor X Y) (g : Mor Y Z) (b : B) :
    S.map (f ≫ₐ g) (aid b) = S.map f (aid b) ≫ₐ S.map g (aid b) := by
  rw [← S.map_seq, Mor.aid_seq]

private theorem push_left {a a'} (f : Mor a a') (b) {c} (g : Mor (a' ⊗ₒ b) c) :
    S.map (S.map (aid X) f) (aid b) ≫ₐ
      (S.assoc _ _ _).hom ≫ₐ S.map (aid _) g =
    (S.assoc _ _ _).hom ≫ₐ S.map (aid _) (f ▷ₐ b ≫ₐ g) := by
  rw [← Mor.seq_assoc, S.assoc_nat, Mor.seq_assoc, ← S.map_seq, Mor.aid_seq]

private theorem push_right (a : B) {b b'} (f : Mor b b') {c} (g : Mor (a ⊗ₒ b') c) :
    S.map (aid (S X a)) f ≫ₐ
      (S.assoc _ _ _).hom ≫ₐ S.map (aid _) g =
    (S.assoc _ _ _).hom ≫ₐ S.map (aid _) (a ◁ₐ f ≫ₐ g) := by
  rw [← S.map_aid, ← Mor.seq_assoc, S.assoc_nat, Mor.seq_assoc, ← S.map_seq, Mor.aid_seq]

private theorem pentagon_post (h : S.CoherentOn X) (a b c : B) {d} (g : Mor (a ⊗ₒ (b ⊗ₒ c)) d) :
    S.map (S.assoc X a b).hom (aid c) ≫ₐ (S.assoc _ _ _).hom ≫ₐ
      S.map (aid _) ((tAssoc a b c).hom ≫ₐ g) =
    (S.assoc (S X a) b c).hom ≫ₐ (S.assoc _ _ _).hom ≫ₐ S.map (aid _) g := by
  rw [← Mor.seq_assoc (S.assoc (S X a) b c).hom, ← h.pentagon,
      Mor.seq_assoc, Mor.seq_assoc, ← S.map_seq, Mor.aid_seq]

private theorem triangle_pre (h : S.CoherentOn X) {a} (f : Mor a (tUnit B)) (b) :
    S.map (S.map (aid X) f ≫ₐ (S.unit _).hom) (aid b) =
    (S.assoc _ _ _).hom ≫ₐ S.map (aid _) (f ▷ₐ b ≫ₐ (tLUnit b).hom) := by
  rw [whisker_seq, ← h.triangle, push_left]

variable {S X}

theorem CoherentOn.restrict (h : S.CoherentOn X) (i : TFun A B) :
    (S.restrict i).CoherentOn X := by
  constructor
  · intro a b c
    dsimp only [ActionA.restrict, BiAF.pre, AF.id, IsoA.trans, BiAF.iso, IsoA.refl]
    rw [i.map_aid, whisker_seq, Mor.seq_assoc, Mor.seq_assoc,
        ← S.map_seq, Mor.aid_seq, push_left, i.assoc, pentagon_post S _ h]
    rw [Mor.seq_assoc, push_right]
  · intro b
    dsimp only [ActionA.restrict, BiAF.pre, AF.id, IsoA.trans, BiAF.iso, IsoA.symm, IsoA.refl]
    rw [Mor.seq_assoc, ← S.map_seq, Mor.aid_seq,
        i.map_aid, triangle_pre S _ h, ← i.lunit, ← Mor.seq_assoc (i.unit.inv ▷ₐ _),
        ← wr_seq, i.unit.inv_hom, tMap_aid, Mor.aid_seq]

theorem Coherent.restrict (h : S.Coherent) (i : TFun A B) :
    (S.restrict i).Coherent :=
  ⟨fun X => ((h.on X).restrict i).pentagon, fun X => ((h.on X).restrict i).triangle⟩

end OAI.NumberTheory.Langlands.ActionA

