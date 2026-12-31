module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowCylinder
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalSubrank

/-! # Left bundle on a window reduction -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith} (v : R.Place)
variable (a b : ℝ) (A : R.Bundle) {X Y Z : R.C}
local notation "D" => v.reduce a b

/-- Reassociation to expose the reduced factor. -/
abbrev linkIso (X : R.C) : IsoA (D (A.obj ⊗ₒ X)) (A.obj ⊗ₒ D X) :=
  tAssoc ..

def link (f : Mor (D X) (D Y)) : Mor (D (A.obj ⊗ₒ X)) (D (A.obj ⊗ₒ Y)) :=
  (v.linkIso a b A X).hom ≫ₐ A.obj ◁ₐ f ≫ₐ (v.linkIso a b A Y).inv

lemma link_seq (f : Mor (D X) (D Y)) (g : Mor (D Y) (D Z)) :
    v.link a b A (f ≫ₐ g) = v.link a b A f ≫ₐ v.link a b A g := by
  unfold link
  rw [Mor.seq_assoc _ _ (_ ≫ₐ _), Mor.seq_assoc _ _ (_ ≫ₐ _), IsoA.inv_hom_seq, wl_seq, Mor.seq_assoc]

lemma link_map (f : Mor X Y) :
    v.link a b A ((D).map f) = (D).map (A.obj ◁ₐ f) := by
  unfold link linkIso
  rw [v.reduce_map, v.reduce_map, ← Mor.seq_assoc, ← tAssoc_nat, Mor.seq_assoc,
    IsoA.hom_inv, Mor.seq_aid]

def cuff (U : Sb (D X)) : Sb (D (A.obj ⊗ₒ X)) :=
  (v.linkIso a b A X).inv.push ((tLeft A.obj).sub U)

lemma cuff_push (f : Mor (D X) (D Y)) (U : Sb (D X)) :
    v.cuff a b A (f.push U) = (v.link a b A f).push (v.cuff a b A U) := by
  unfold cuff link
  rw [(R.exact_left A.obj).sub_push, ← Mor.seq_push, ← Mor.seq_push, IsoA.inv_hom_seq]
  rfl

lemma cuff_pull (f : Mor (D X) (D Y)) (U : Sb (D Y)) :
    v.cuff a b A (f.pull U) = (v.link a b A f).pull (v.cuff a b A U) := by
  unfold cuff link
  rw [(R.exact_left A.obj).sub_pull, Mor.seq_pull, Mor.seq_pull,
    (v.linkIso ..).inv_monic.pull_push]
  exact (v.linkIso ..).symm.push_eq_pull _

lemma cuff_inf (U V : Sb (D X)) :
    v.cuff a b A (U ⊓ V) = v.cuff a b A U ⊓ v.cuff a b A V := by
  unfold cuff
  rw [(R.exact_left A.obj).sub_inf, (v.linkIso ..).inv_monic.push_inf]

lemma cuff_sup (U V : Sb (D X)) :
    v.cuff a b A (U ⊔ V) = v.cuff a b A U ⊔ v.cuff a b A V := by
  unfold cuff
  rw [(R.exact_left A.obj).sub_sup, Mor.push_sup]

lemma cuff_bot (X) : v.cuff a b A (⊥ : Sb (D X)) = ⊥ := by
  rw [cuff, AF.sub_bot, Mor.push_bot]

lemma cuff_top (X) : v.cuff a b A (⊤ : Sb (D X)) = ⊤ := by
  rw [cuff, AF.sub_top, Mor.push_top, (v.linkIso ..).inv_epic.range]

def cuffIso (U : Sb (D X)) : IsoA (v.cuff a b A U).obj (A.obj ⊗ₒ U.obj) :=
  Sb.incl_monic _ |>.iso
    (((R.exact_left A.obj).map_monic U.incl_monic).seq (v.linkIso ..).inv_monic)
    (by rw [Sb.range_incl, Mor.range_seq]; rfl)

variable {v}

lemma Eval.len_cuff (e : v.Eval) (U : Sb (D X)) :
    e.len (v.cuff a b A U).obj = A.rank * e.len U.obj := by
  rw [← e.eLength_toReal, e.eLength.iso (v.cuffIso ..), e.eLength_toReal]
  exact e.len_tensor A ((v.isLocal_reduce ..).of_monic U.incl_monic)

lemma Eval.gap_cuff (e : v.Eval) (U V : Sb (D X)) :
    e.gap (v.cuff a b A U) (v.cuff a b A V) = A.rank * e.gap U V := by
  unfold Eval.gap
  rw [← cuff_inf, e.len_cuff, e.len_cuff, mul_sub]

lemma sp_cuff (s : Specialization v) [s.Good] (B : R.Bundle) (U : B.Cut) :
    s.sp a b (A.tensor B) ((tLeft A.gen).sub U) = v.cuff a b A (s.sp a b B U) := by
  rw [← Sb.top_tensor, s.sp_top_tensor]
  rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
