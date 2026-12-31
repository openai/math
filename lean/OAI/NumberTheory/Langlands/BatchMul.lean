module

public import OAI.CategoryTheory.Langlands.TensorInterchange
public import OAI.NumberTheory.Langlands.Ctx.Coherence
import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Multiply batches and interchange them
-/

namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands

open scoped Ac

variable {C : Ac} [Tensor C]

namespace Shape

public lemma one_mul_batch (X Y : one.pos → C) :
    one.mul X Y = tLUnit _ := rfl

public lemma leaf_mul_batch (X Y : leaf.pos → C) :
    leaf.mul X Y = .refl _ := rfl

public lemma pair_mul_batch (s t : Shape) (X Y : (s.pair t).pos → C) :
    (s.pair t).mul X Y = (tInterchange ..).trans
      ((s.mul (fun i => X (.inl i)) (fun i => Y (.inl i))).tensor
        (t.mul (fun i => X (.inr i)) (fun i => Y (.inr i)))) := rfl

public lemma mul_nat (s : Shape) {X Y X' Y' : s.pos → C}
    (f : ∀ i, Mor (X i) (X' i)) (g : ∀ i, Mor (Y i) (Y' i)) :
    s.map f ⊗ₐ s.map g ≫ₐ (s.mul ..).hom =
      (s.mul ..).hom ≫ₐ s.map (fun i => f i ⊗ₐ g i) := by
  induction s with
  | one => rw [map_one, map_one, map_one, tMap_aid, Mor.aid_seq, Mor.seq_aid]; rfl
  | leaf =>
    rw [map_leaf, map_leaf, map_leaf, leaf_mul_batch, IsoA.refl_hom, Mor.seq_aid,
      leaf_mul_batch, IsoA.refl_hom, Mor.aid_seq]
  | pair _ _ p q =>
    simp only [map_pair, pair_mul_batch, IsoA.trans_hom, IsoA.tensor_hom, Mor.seq_assoc]
    rw [raₐ% tInterchange_nat, ← tMap_seq, p, q, tMap_seq]

-- Cube coherence.
-- Flip axes 2,1,2 vs 1,2,1.
lemma cube (W w X x Y y Z z : C) :
    (tInterchange W w X x).hom ⊗ₐ (tInterchange Y y Z z).hom ≫ₐ
      (tInterchange ..).hom ≫ₐ (tInterchange ..).hom ⊗ₐ (tInterchange ..).hom =
    (tInterchange ..).hom ≫ₐ (tInterchange ..).hom ⊗ₐ (tInterchange ..).hom ≫ₐ
      (tInterchange ..).hom := by
  unfold tInterchange
  strings

public lemma mul_interchange (s : Shape) (W X Y Z : s.pos → C) :
    (s.mul W X).hom ⊗ₐ (s.mul Y Z).hom ≫ₐ
      (s.mul ..).hom ≫ₐ s.map (fun i => (tInterchange (W i) (X i) (Y i) (Z i)).hom) =
    (tInterchange ..).hom ≫ₐ (s.mul W Y).hom ⊗ₐ (s.mul X Z).hom ≫ₐ
      (s.mul ..).hom := by
  induction s with
  | one =>
    simp only [map_one, one_mul_batch]
    unfold tInterchange
    strings
  | leaf =>
    simp only [leaf_mul_batch, map_leaf, IsoA.refl_hom,
      tMap_aid, Mor.seq_aid, Mor.aid_seq]
  | pair s t p q =>
    simp only [map_pair, pair_mul_batch, IsoA.trans_hom, IsoA.tensor_hom, Mor.seq_assoc]
    simp only [tMap_seq, Mor.seq_assoc]
    rw [raₐ% tInterchange_nat, raₐ% tInterchange_nat, ← tMap_seq, ← tMap_seq,
      p, q, tMap_seq, raₐ% cube, tMap_seq]

end Shape

namespace Ctx
open Iso

variable {α : Type*} {U V : Ctx α} (X Y : α → C)

@[expose] public noncomputable def batchMul (U : Ctx α) (X Y : α → C) :
    IsoA (U.eval X ⊗ₒ U.eval Y) (U.eval fun a => X a ⊗ₒ Y a) :=
  U.shape.mul (X ∘ U.lab) (Y ∘ U.lab)

lemma one_batchMul : one.batchMul X Y = tLUnit _ := rfl

lemma pair_batchMul (U V : Ctx α) :
    (U.pair V).batchMul X Y =
      (tInterchange ..).trans ((U.batchMul X Y).tensor (V.batchMul X Y)) := rfl

public lemma Iso.coh_batchMul (e : Iso U V) :
    (U.batchMul X Y).hom ≫ₐ (e.coh (fun a => X a ⊗ₒ Y a)).hom =
      (e.coh X).hom ⊗ₐ (e.coh Y).hom ≫ₐ (V.batchMul X Y).hom := by
  induction e using Iso.induction with
  | refl => rw [coh_refl, coh_refl, coh_refl]; simp
  | trans _ _ p q =>
    rw [coh_trans, coh_trans, coh_trans, IsoA.trans_hom, IsoA.trans_hom, IsoA.trans_hom,
      raₐ% p, q, tMap_seq, Mor.seq_assoc]
  | symm e p =>
    rw [coh_symm, coh_symm, coh_symm]
    exact (IsoA.inv_natural (e := (e.coh X).tensor (e.coh Y)) p)
  | pair e f p q =>
    simp only [coh_pair, pair_batchMul, IsoA.trans_hom, IsoA.tensor_hom, Mor.seq_assoc]
    rw [← tMap_seq, p, q, tMap_seq, raₐ% tInterchange_nat]
  | assoc =>
    simp only [coh_assoc, pair_batchMul, eval_pair]
    unfold tInterchange
    strings
  | braid =>
    simp only [coh_braid, pair_batchMul]
    unfold tInterchange
    strings
  | lunit =>
    simp only [coh_lunit, pair_batchMul, one_batchMul]
    unfold tInterchange
    strings
  | runit =>
    simp only [coh_runit, pair_batchMul, one_batchMul]
    unfold tInterchange
    strings

end Ctx
end OAI.NumberTheory.Langlands
