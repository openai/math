module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pair
import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.CategoryTheory.Langlands.TensorUnitCoherence
import OAI.CategoryTheory.Langlands.TensorBiadditivity
import OAI.NumberTheory.Langlands.Ctx.Coherence
import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.BiproDefs
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Row-column amplification: test algebra

Two operations on a test.

* Pad at the far left/right by spectators P,Q.
* Fork labels, modifying the input and output sockets for each fork.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open MeasureTheory Filter
open scoped Ac NNReal Topology

variable {C : Ac.{0}} [Tensor C]

namespace PairTest

open CategoryTheory.Langlands

variable {A B : C}

section
variable {X Y U V X' Y' U' V' : C}

private def link (a : Mor X (U ⊗ₒ A)) (b : Mor (A ⊗ₒ Y) V) :
    Mor (X ⊗ₒ Y) (U ⊗ₒ V) :=
  a ▷ₐ Y ≫ₐ (tAssoc ..).hom ≫ₐ U ◁ₐ b

private theorem link_left (a : Mor X (U ⊗ₒ A)) (b : Mor (A ⊗ₒ Y) V) (P : C) :
    P ◁ₐ link a b ≫ₐ (tAssoc ..).inv =
      (tAssoc ..).inv ≫ₐ link (P ◁ₐ a ≫ₐ (tAssoc ..).inv) b := by
  apply IsoA.inv_natural
  symm
  simp only [link, wl_seq, wr_seq, Mor.seq_assoc]
  rw [← raₐ% tAssoc_nat]

  rw [← tMap_aid P U, tAssoc_nat, ← raₐ% tPentagon, raₐ% tMap_seq_tMap
    (tAssoc P U A).inv, IsoA.inv_hom, Mor.aid_seq, tMap_aid, Mor.aid_seq]

private theorem link_right (a : Mor X (U ⊗ₒ A)) (b : Mor (A ⊗ₒ Y) V) (Q : C) :
    link a b ▷ₐ Q ≫ₐ (tAssoc ..).hom =
      (tAssoc ..).hom ≫ₐ link a ((tAssoc ..).inv ≫ₐ b ▷ₐ Q) := by
  simp only [link, wl_seq, wr_seq, Mor.seq_assoc]
  rw [tAssoc_nat, ← tMap_aid Y Q, ← raₐ% tAssoc_nat,
    ← raₐ% tPentagon, raₐ% tMap_seq_tMap (aid U) (tAssoc ..).hom,
    IsoA.hom_inv, tMap_aid, Mor.aid_seq]

private theorem link_nat (a : Mor X (U ⊗ₒ A)) (b : Mor (A ⊗ₒ Y) V)
    (i : Mor X' X) (j : Mor Y' Y) (k : Mor U U') (l : Mor V V') :
    link (i ≫ₐ a ≫ₐ k ▷ₐ A) (A ◁ₐ j ≫ₐ b ≫ₐ l) =
      i ⊗ₐ j ≫ₐ link a b ≫ₐ k ⊗ₐ l := by
  unfold link
  rw [Mor.seq_assoc, Mor.seq_assoc, raₐ% tMap_seq_tMap i j,
    Mor.seq_aid]

  rw [← Mor.seq_assoc i, wr_seq, Mor.seq_assoc, raₐ% tAssoc_nat,
    ← wr_seq_wl (i ≫ₐ a) j, ← tMap_aid U A, Mor.seq_assoc, raₐ% tAssoc_nat]
  simp [tMap_seq_tMap]

end

private theorem term_link (T : PairTest A B) (f : Mor A B) (l : T.L) :
    T.term f l = link (T.enter l) (f ▷ₐ T.Y ≫ₐ T.exit l) := by
  rw [link, wl_seq]
  rfl

/-- Pad at both ends. -/
abbrev pad (T : PairTest A B) (P Q : C) : PairTest A B where
  X := P ⊗ₒ T.X
  Y := T.Y ⊗ₒ Q
  U := P ⊗ₒ T.U
  V := T.V ⊗ₒ Q
  L := T.L
  enter l := P ◁ₐ T.enter l ≫ₐ (tAssoc ..).inv
  exit l := (tAssoc ..).inv ≫ₐ T.exit l ▷ₐ Q

/-- Shuffle moving the left spectator around to the left. -/
def slide (X Y P Q : C) : IsoA ((X ⊗ₒ Y) ⊗ₒ P ⊗ₒ Q) ((P ⊗ₒ X) ⊗ₒ Y ⊗ₒ Q) :=
  (tAssoc ..).symm.trans
    (((tBraid _ _).tensor (.refl Q)).trans
    (((tAssoc ..).symm.tensor (.refl Q)).trans
    (tAssoc ..)))

private theorem pad_link {X Y U V : C} (P Q : C)
    (a : Mor X (U ⊗ₒ A)) (b : Mor (A ⊗ₒ Y) V) :
    link a b ▷ₐ (P ⊗ₒ Q) ≫ₐ (slide U V P Q).hom =
      (slide X Y P Q).hom ≫ₐ link (P ◁ₐ a ≫ₐ (tAssoc ..).inv)
        ((tAssoc ..).inv ≫ₐ b ▷ₐ Q) := by
  simp only [slide, IsoA.trans_hom, IsoA.tensor_hom, IsoA.refl_hom, IsoA.symm_hom, Mor.seq_assoc]
  rw [← tMap_aid P Q, raₐ% tAssoc_inv_nat, ← link_right]
  rw [← raₐ% wr_seq, tBraid_nat, raₐ% wr_seq,
    ← raₐ% wr_seq (P ◁ₐ link a b), link_left, raₐ% wr_seq]

theorem pad_eval (T : PairTest A B) (P Q : C) (f : Mor A B) :
    T.eval f ▷ₐ (P ⊗ₒ Q) ≫ₐ (slide T.U T.V P Q).hom =
      (slide T.X T.Y P Q).hom ≫ₐ (T.pad P Q).eval f := by
  rw [eval, eval, sum_tMap, Mor.sum_seq, Mor.seq_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [term_link, pad_link, term_link]
  change _ = _ ≫ₐ link _ (f ▷ₐ (T.Y ⊗ₒ Q) ≫ₐ (tAssoc ..).inv ≫ₐ T.exit l ▷ₐ Q)
  rw [← tMap_aid T.Y Q, raₐ% tAssoc_inv_nat, wr_seq]

private def slideCtx (X Y P Q : Ctx C) :
    Ctx.Iso ((X.pair Y).pair (P.pair Q)) ((P.pair X).pair (Y.pair Q)) :=
  (Ctx.Iso.assoc ..).symm.trans
    (((Ctx.Iso.braid ..).pair (.refl Q)).trans
    (((Ctx.Iso.assoc ..).symm.pair (.refl Q)).trans
    (Ctx.Iso.assoc ..)))

theorem slide_braid (X Y : C) :
    (tBraid _ _).hom ≫ₐ (slide X Y X Y).hom =
      (slide X Y X Y).hom ≫ₐ (tBraid X X).hom ⊗ₐ (tBraid Y Y).hom := by
  let S := slideCtx (.leaf X) (.leaf Y) (.leaf X) (.leaf Y)
  have e : (Ctx.Iso.braid ..).trans S = S.trans ((Ctx.Iso.braid ..).pair (.braid ..)) :=
    Ctx.Iso.ext (by rintro ((_ | _) | (_ | _)) <;> rfl)
  have r := congrArg (fun p => Ctx.Iso.coh p id) e
  simp only [S, slideCtx, Ctx.Iso.coh_trans, Ctx.Iso.coh_symm, Ctx.Iso.coh_pair,
    Ctx.Iso.coh_refl, Ctx.Iso.coh_braid, Ctx.Iso.coh_assoc] at r
  exact congrArg IsoA.hom r

section Fork

variable (T : PairTest A B)
variable {W X Y Z : C}
variable (i : Bool → Mor W T.X) (j : Bool → Mor X T.Y)
variable (m : Bool → Mor T.U Y) (n : Bool → Mor T.V Z)

/-- Fork with modified sockets. -/
abbrev fork : PairTest A B where
  X := W
  Y := X
  U := Y
  V := Z
  L := Bool × T.L
  enter l := i l.1 ≫ₐ T.enter l.2 ≫ₐ m l.1 ▷ₐ A
  exit l := B ◁ₐ j l.1 ≫ₐ T.exit l.2 ≫ₐ n l.1

theorem fork_eval (f : Mor A B) :
    (T.fork i j m n).eval f =
      ∑ b, i b ⊗ₐ j b ≫ₐ T.eval f ≫ₐ m b ⊗ₐ n b := by
  rw [eval, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [eval, Mor.sum_seq, Mor.seq_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [term_link, term_link, ← link_nat]
  change link _ (f ▷ₐ X ≫ₐ B ◁ₐ j b ≫ₐ T.exit l ≫ₐ n b) = _
  rw [raₐ% wr_seq_wl, Mor.seq_assoc, raₐ% wl_seq_wr]

end Fork

def swap (X : C) : Bool → Mor (X ⊗ₒ X) (X ⊗ₒ X)
  | false => aid _
  | true => (tBraid _ _).hom

abbrev tagIn {X : C} : Bool → Mor X (bip X X) :=
  fun b => bif b then bip.inr else bip.inl

abbrev tagOut {X : C} : Bool → Mor (bip X X) X :=
  fun b => bif b then bip.snd else bip.fst

/-- Column doubling: fork the left and right input to the two slots;
put the tag at the right output. -/
abbrev col (T : PairTest A B) : PairTest A B :=
  (T.pad T.X T.Y).fork (swap T.X) (swap T.Y) (fun _ => aid _) tagIn

/-- Row doubling: fork the left and right output to the two slots;
put the tag at the left input. -/
abbrev row (T : PairTest A B) : PairTest A B :=
  (T.pad T.U T.V).fork tagOut (fun _ => aid _) (swap T.U) (swap T.V)

private theorem slide_swap (X Y : C) (b : Bool) :
    swap _ b ≫ₐ (slide X Y X Y).hom =
      (slide X Y X Y).hom ≫ₐ swap X b ⊗ₐ swap Y b := by
  cases b
  · simp [swap]
  · exact slide_braid ..

omit [Tensor C] in
private theorem tag_sequence (X : C) (b b' : Bool) :
    tagIn b ≫ₐ tagOut b' = if b = b' then aid X else 0 := by
  cases b <;> cases b' <;> simp [tagIn, tagOut]

/-- Cylinder identities for column doubling. -/
theorem col_cylinder (T : PairTest A B) (f : Mor A B) (b : Bool) :
    (slide T.X T.Y T.X T.Y).hom ≫ₐ T.col.eval f ≫ₐ
      _ ◁ₐ tagOut b ≫ₐ (slide T.U T.V T.X T.Y).inv =
      swap _ b ≫ₐ T.eval f ▷ₐ _ := by
  rw [fork_eval, Mor.sum_seq, Finset.sum_eq_single b]
  · rw [Mor.seq_assoc, Mor.seq_assoc, raₐ% tMap_seq_tMap, tag_sequence, ite_eq_left rfl,
      Mor.aid_seq, tMap_aid, Mor.aid_seq, ← raₐ% slide_swap, ← raₐ% pad_eval,
      IsoA.hom_inv, Mor.seq_aid]
  · intro b' _ h
    simp only [Mor.seq_assoc]
    rw [raₐ% tMap_seq_tMap, tag_sequence, ite_eq_right h]
    simp
  · simp

/-- Cylinder identities for row doubling. -/
theorem row_cylinder (T : PairTest A B) (f : Mor A B) (b : Bool) :
    (slide T.X T.Y T.U T.V).hom ≫ₐ tagIn b ▷ₐ _ ≫ₐ T.row.eval f ≫ₐ
      (slide T.U T.V T.U T.V).inv =
      T.eval f ▷ₐ _ ≫ₐ swap _ b := by
  rw [fork_eval, Mor.sum_seq, Mor.seq_sum, Finset.sum_eq_single b]
  · rw [Mor.seq_assoc, Mor.seq_assoc, raₐ% tMap_seq_tMap, tag_sequence, ite_eq_left rfl,
      Mor.aid_seq, tMap_aid, Mor.aid_seq, ← raₐ% pad_eval, ← raₐ% slide_swap,
      IsoA.hom_inv, Mor.seq_aid]
  · intro b' _ h
    simp only [Mor.seq_assoc]
    rw [raₐ% tMap_seq_tMap, tag_sequence, ite_eq_right (Ne.symm h)]
    simp
  · simp

/-- Single-copy test. -/
abbrev single (A B : C) : PairTest A B where
  X := A
  Y := tUnit C
  U := tUnit C
  V := B
  L := Unit
  enter _ := (tLUnit _).inv
  exit _ := (tRUnit _).hom

theorem single_eval (f : Mor A B) :
    (single A B).eval f = (tRUnit _).hom ≫ₐ f ≫ₐ (tLUnit _).inv := by
  rw [eval, Fintype.sum_unique, term]
  dsimp only [single]
  rw [← wl_seq, tRUnit_nat, wl_seq, raₐ% tAssoc_tRUnit, raₐ% tRUnit_nat,
    tLUnit_inv_nat]

end PairTest

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
