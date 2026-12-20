module

public import OAI.NumberTheory.EllipticRank.ANG.Projection
public import OAI.NumberTheory.EllipticRank.ANG.Raw.Product
public import OAI.NumberTheory.EllipticRank.ANG.Raw.Copy

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open Wind
variable {ι : Type} [Fintype ι] {E : Studio ι}
variable {A B D : Type}

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof

section Fresh
variable {S : Scene} {K : Type} [Field K] [NumberField K]
    (C : Config.Costs S K) (a : Chart S ι) (k : Sector ι)
    (A : Type) [Finite A] [Nonempty A]

lemma fresh_hue :
    Hue a (sectorStation C a k A) k id :=
  Hue.of_faces fun _ m =>
    (Aperture.stock A (frame a) C _ k.zero_notMem_normals).promote_ray
      (Aperture.free _ _ _ _ k.zero_notMem_normals (Finset.mem_image_of_mem (dual ι) m))

lemma fresh_e :
    (sectorStation C a k A).reel.e = k.mass * Real.log (Nat.card A) := by
  rw [← weight_eq_mass a]
  exact (Aperture.stock A (frame a) C _ k.zero_notMem_normals).promote_e.trans
    (Aperture.entropy _ _ _ _ k.zero_notMem_normals)

lemma fresh_ht :
    (sectorStation C a k A).ready.ht = 0 :=
  Aperture.height A (frame a) C _ k.zero_notMem_normals

end Fresh

section Pads

variable (E : Studio ι) (j : Studio.Kind ι)
local notation "left" => sectorStation E.C E.a j.l (ZMod j.m)
local notation "right" => sectorStation E.C E.a j.r (ZMod j.m)

lemma pad_l : Hue E.a (E.lex.pad j) j.l Prod.fst :=
  (hue_fst E.a left right id).mpr (fresh_hue _ _ _ _)

lemma pad_r : Hue E.a (E.lex.pad j) j.r Prod.snd :=
  (hue_snd E.a left right id).mpr (fresh_hue _ _ _ _)

lemma pad_ht : (E.lex.pad j).ready.ht = 0 := by
  apply le_antisymm _ (E.lex.pad j).ready.ht_nonneg
  apply ((left).ready.ht_prod (right).ready).trans
  rw [fresh_ht,fresh_ht,add_zero]

lemma pad_e :
    (E.lex.pad j).reel.e = (j.l.mass + j.r.mass) * Real.log j.m := by
  apply ((left).ready.roll.e_prod (right).ready.roll).trans
  rw [fresh_e,fresh_e,add_mul,Nat.card_eq_fintype_card,ZMod.card]

end Pads

namespace Split

open MeasureTheory

variable {k : Sector ι} {f : Face ι} (s : Split k f)

lemma mass_le : k.mass ≤ s.l.mass + s.r.mass := by
  have sub : k.carrier ⊆ s.l.carrier ∪ s.r.carrier := by
    intro x mx
    rcases le_total (f (dir x)) 0 with h|h
    · exact Or.inl (s.left.symm.subset ⟨mx,h⟩)
    · exact Or.inr (s.right.symm.subset ⟨mx, (mem_side_neg _).mpr h⟩)
  exact (measureReal_mono sub).trans (measureReal_union_le _ _)

lemma budget (E : Studio ι) (m : ℕ) [NeZero m] :
    k.mass * Real.log m ≤ (E.lex.pad (s.kind m)).reel.e := by
  rw [pad_e]
  exact mul_le_mul_of_nonneg_right s.mass_le (Real.log_nonneg (by exact_mod_cast Nat.pos_of_neZero m))

end Split

end OAI.NumberTheory.EllipticRank.ANG
