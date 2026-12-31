module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Eventual.Data
import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.AcReassociation
import OAI.NumberTheory.Langlands.Ctx.Coherence

/-!
# The entire eventual system from one stage

A component at a fixed stage `i` links to a component at arbitrary stage `j`
by commuting with the off-diagonal swap. This determines a candidate after
padding by `i`. If we start with a component intertwining the diagonal swap,
the candidate slides, by the braid; so prolongation follows from cancellation
of sliding maps. Thus effectivity of just the diagonal swap suffices for
effectivity of the whole system.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Eventual

open CategoryTheory.Langlands

open scoped Ac

variable {C : Ac} [Tensor C] {W : C} {n : ℕ}
local notation "u" => power W

/-!
## Recovering the swap on two large blocks of an eventual system

All identities here compare paths after joining the blocks, where they become
the action of an ordinary bijection. We will use the diagonal swap for effectivity
and the off-diagonal swaps to extend over the whole given range.
-/

lemma iso_right {X Y : C} {f : Mor X Y} (h : f.IsIso) (U : C) : (f ▷ₐ U).IsIso :=
  (tRight U).map_isIso h

namespace System

variable (P : System W n)

def swap (i j : Stage n) : Mor (P.obj i ⊗ₒ u j) (P.obj j ⊗ₒ u i) :=
  (P.pad i j).hom ≫ₐ
    P.perm (i.append j) (j.append i) (.braid i.val j.val) ≫ₐ (P.pad j i).inv

lemma swap_eq (i j : Stage n) :
    P.swap i j ≫ₐ (P.pad j i).hom =
      (P.pad i j).hom ≫ₐ P.perm (i.append j) (j.append i) (.braid i.val j.val) := by
  rw [swap, Mor.seq_assoc, Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid]

lemma swap_swap (i j : Stage n) : P.swap i j ≫ₐ P.swap j i = aid _ := by
  apply (P.pad i j).hom_isIso.cancel_right.mp
  rw [Mor.seq_assoc, swap_eq, raₐ% P.swap_eq, P.trans, Mor.aid_seq]
  rw [show (Ctx.Iso.braid i.val j.val).trans (.braid ..) = .refl _ by
        apply Ctx.Iso.ext; rintro (_ | _) <;> rfl, P.refl, Mor.seq_aid]

lemma swap_iso (i j : Stage n) : (P.swap i j).IsIso :=
  ⟨_, swap_swap P i j, swap_swap P j i⟩

lemma natural_l (i i' : Stage n) (j : Block) (e : Ctx.Iso i.val i'.val) :
    P.perm i i' e ▷ₐ u j ≫ₐ (P.pad i' j).hom =
      (P.pad i j).hom ≫ₐ P.perm (i.append j) (i'.append j) (e.pair (.refl _)) := by
  have h := P.natural i i' j j e (.refl j)
  rw [Ctx.Iso.coh_refl] at h
  exact h

lemma natural_r (i : Stage n) (j j' : Block) (d : Ctx.Iso j j') :
    P.obj i ◁ₐ (d.coh (fun _ => W)).hom ≫ₐ (P.pad i j').hom =
      (P.pad i j).hom ≫ₐ P.perm (i.append j) (i.append j') ((Ctx.Iso.refl _).pair d) := by
  have h := P.natural i i j j' (.refl _) d
  rwa [P.refl] at h

lemma swap_perm (i j k : Stage n) (e : Ctx.Iso j.val k.val) :
    P.swap i j ≫ₐ P.perm j k e ▷ₐ u i =
      P.obj i ◁ₐ (e.coh (fun _ => W)).hom ≫ₐ P.swap i k := by
  apply (P.pad k i).hom_isIso.cancel_right.mp
  rw [Mor.seq_assoc, natural_l, raₐ% P.swap_eq, Mor.seq_assoc, swap_eq,
    raₐ% P.natural_r, P.trans, P.trans]
  congr 2
  apply Ctx.Iso.ext; rintro (_ | _) <;> rfl

lemma perm_iso (i j : Stage n) (e : Ctx.Iso i.val j.val) : (P.perm i j e).IsIso :=
  ⟨P.perm j i e.symm, by rw [P.trans, e.trans_symm, P.refl],
    by rw [P.trans, e.symm_trans, P.refl]⟩

/-- Expanding a padded block through the swap. -/
lemma swap_pad (i j : Stage n) (k : Block) :
    P.swap i j ▷ₐ u k ≫ₐ (tSwapRight (P.obj j) (u i) (u k)).hom ≫ₐ (P.pad j k).hom ▷ₐ u i =
      (tAssoc (P.obj i) (u j) (u k)).hom ≫ₐ P.swap i (j.append k) := by
  -- Compare after transporting to the value on j+(k+i).
  apply (P.pad (j.append k) i).hom_isIso.cancel_right.mp
  apply (P.perm_iso _ (j.append (k.pair i)) (.assoc j.val k i.val)).cancel_right.mp
  simp only [Mor.seq_assoc]
  have b := P.natural_r j (.pair i k) (.pair k i) (.braid ..)
  rw [Ctx.Iso.coh_braid] at b
  rw [P.assoc, raₐ% tSwapRight_assoc, b,
    ← raₐ% P.assoc, ← raₐ% wr_seq, P.swap_eq, wr_seq, Mor.seq_assoc, raₐ% P.natural_l,
    raₐ% P.swap_eq, ← raₐ% P.assoc]
  simp only [P.trans]
  congr 3
  apply Ctx.Iso.ext; rintro ((_ | _) | _) <;> rfl

lemma braid (i j k : Stage n) :
    P.swap i j ▷ₐ u k ≫ₐ (tSwapRight (P.obj j) (u i) (u k)).hom ≫ₐ P.swap j k ▷ₐ u i =
      (tSwapRight (P.obj i) (u j) (u k)).hom ≫ₐ P.swap i k ▷ₐ u j ≫ₐ
        (tSwapRight (P.obj k) (u i) (u j)).hom := by
  -- Expand through j+k on the left, k+j on the right.
  apply (iso_right (P.pad k j).hom_isIso (u i)).cancel_right.mp
  simp only [Mor.seq_assoc]
  rw [← wr_seq, P.swap_eq, wr_seq, raₐ% P.swap_pad, P.swap_perm, Ctx.Iso.coh_braid,
    P.swap_pad, raₐ% tSwapRight_assoc]

lemma compatible_swap {Q : System W n} {f : Components P Q} (hf : Compatible P Q f)
    (i j : Stage n) :
    f i ▷ₐ u j ≫ₐ Q.swap i j =
      P.swap i j ≫ₐ f j ▷ₐ u i := by
  apply (Q.pad j i).hom_isIso.cancel_right.mp
  rw [Mor.seq_assoc, swap_eq, raₐ% hf.pad, hf.perm,
      Mor.seq_assoc, hf.pad, raₐ% P.swap_eq]

end System

lemma underline_swap (D : C) (i j : Stage n) :
    (underline W n D).swap i j = (tSwapRight D (u i) (u j)).hom := by
  apply ((underline W n D).pad j i).hom_isIso.cancel_right.mp
  rw [System.swap_eq]
  dsimp only [underline]
  rw [Ctx.Iso.coh_braid, tSwapRight_assoc]

/-! ## Descent and prolongation -/


public lemma exists_block (n : ℕ) : ∃ b : Block, Fintype.card b.pos = n := by
  induction n with
  | zero => exact ⟨.one, Fintype.card_empty⟩
  | succ n ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨b.pair (.leaf ()), ?_⟩
    change Fintype.card (b.pos ⊕ Unit) = _
    rw [Fintype.card_sum, Fintype.card_unit, hb]

public lemma exists_stage (n : ℕ) : Nonempty (Stage n) :=
  (exists_block n).elim fun b hb => ⟨⟨b, hb.ge⟩⟩

public lemma maps_of_slides (h : ∀ b, Slides (u b)) : MapsDescend W := by
  intro n D D' f hf
  obtain ⟨i⟩ := exists_stage n
  have hi := System.compatible_swap _ hf i i
  rw [underline_swap, underline_swap] at hi
  obtain ⟨g, hg⟩ := (h i).descend (A := D) (B := D') (f i) hi
  change inflate W n g i = _ at hg
  refine ⟨g, ?_, fun g' h' => (h i).cancel ((congrFun h' i).trans hg.symm)⟩
  funext j
  apply (h i).cancel
  apply ((underline W n D).swap_iso i j).cancel_left.mp
  rw [← System.compatible_swap _ (inflate_compatible W n g),
    ← System.compatible_swap _ hf, hg]

lemma slide_iso {U A B : C} (h : Slides U)
    (f : Mor (A ⊗ₒ U) (B ⊗ₒ U)) (hi : f.IsIso)
    (hs : f ▷ₐ U ≫ₐ (tSwapRight B U U).hom = (tSwapRight A U U).hom ≫ₐ f ▷ₐ U) :
    ∃ e : IsoA A B, e.hom ▷ₐ U = f := by
  obtain ⟨g, hg⟩ := h.descend f hs
  let r := hi.iso.inv
  have hr : f ≫ₐ r = aid _ := hi.iso.hom_inv
  obtain ⟨d, hd⟩ := h.descend r (by
    apply (iso_right hi U).cancel_left.mp
    rw [← raₐ% wr_seq, hr, raₐ% hs, ← wr_seq, hr, tMap_aid,
      Mor.aid_seq, Mor.seq_aid])
  refine ⟨⟨g, d, h.cancel ?_, h.cancel ?_⟩, hg⟩
  · rw [wr_seq, hg, hd, hr, tMap_aid]
  · rw [wr_seq, hg, hd, tMap_aid]; exact hi.iso.inv_hom

open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Eventual.System

lemma assoc_nat {X Y : C} (f : Mor X Y) (A B : C) :
    f ▷ₐ A ▷ₐ B ≫ₐ (tAssoc Y A B).hom =
      (tAssoc X A B).hom ≫ₐ f ▷ₐ (A ⊗ₒ B) := by
  rw [tAssoc_nat, tMap_aid]

-- The path from P_i u_i u_j to P_j u_i u_i.
def doubled (P : System W n) (i j : Stage n) :=
  (tSwapRight (P.obj i) (u i) (u j)).hom ≫ₐ P.swap i j ▷ₐ u i

lemma doubled_swap (P : System W n) (i j : Stage n) :
    doubled P i j ≫ₐ (tSwapRight (P.obj j) (u i) (u i)).hom =
      P.swap i i ▷ₐ u j ≫ₐ doubled P i j := by
  rw [doubled, Mor.seq_assoc, ← P.braid]

lemma build_iso (P Q : System W n) (i : Stage n) (h : Slides (u i))
    (e : IsoA (P.obj i) (Q.obj i))
    (he : P.swap i i ≫ₐ e.hom ▷ₐ u i = e.hom ▷ₐ u i ≫ₐ Q.swap i i)
    (j : Stage n) :
    ∃ g : IsoA (P.obj j) (Q.obj j),
      P.swap i j ≫ₐ g.hom ▷ₐ u i = e.hom ▷ₐ u j ≫ₐ Q.swap i j := by
  let x := P.swap j i ≫ₐ e.hom ▷ₐ u j ≫ₐ Q.swap i j
  have hx : P.swap i j ≫ₐ x = _ := (raₐ% P.swap_swap i j) _
  have xi : x.IsIso := (P.swap_iso ..).seq ((iso_right e.hom_isIso _).seq (Q.swap_iso ..))
  have hxd : doubled P i j ≫ₐ x ▷ₐ u i = e.hom ▷ₐ u i ▷ₐ u j ≫ₐ doubled Q i j := by
    unfold doubled
    rw [Mor.seq_assoc, ← wr_seq, hx, wr_seq, raₐ% tSwapRight_nat]
  obtain ⟨g, hg⟩ := slide_iso h x xi (by
    -- Compare after the path from i.
    have dd : (doubled P i j).IsIso :=
      (tSwapRight ..).hom_isIso.seq (iso_right (P.swap_iso ..) _)
    apply dd.cancel_left.mp
    rw [raₐ% hxd, doubled_swap, raₐ% doubled_swap, hxd,
      ← raₐ% wr_seq, ← he, raₐ% wr_seq])
  exact ⟨g, hg ▸ hx⟩

-- The path from P_i u_j u_k to P_j u_k u_i.
def roll (P : System W n) (i j : Stage n) (k : Block) :=
  P.swap i j ▷ₐ u k ≫ₐ (tSwapRight (P.obj j) (u i) (u k)).hom

lemma roll_pad (P : System W n) (i j : Stage n) (k : Block) :
    roll P i j k ≫ₐ (P.pad j k).hom ▷ₐ u i =
      (tAssoc (P.obj i) (u j) (u k)).hom ≫ₐ P.swap i (j.append k) := by
  rw [roll, Mor.seq_assoc, P.swap_pad]

lemma build_compat (P Q : System W n) (i : Stage n) (h : Slides (u i))
    (f : Mor (P.obj i) (Q.obj i))
    (g : Components P Q)
    (hg : ∀ j, P.swap i j ≫ₐ g j ▷ₐ u i = f ▷ₐ u j ≫ₐ Q.swap i j) :
    Compatible P Q g where
  perm j k d := by
    apply h.cancel
    apply (P.swap_iso i j).cancel_left.mp
    rw [wr_seq, wr_seq, raₐ% hg, Q.swap_perm, raₐ% P.swap_perm, hg,
      raₐ% wr_seq_wl, raₐ% wl_seq_wr]
  pad j k := by
    apply h.cancel
    have hg' : roll P i j k ≫ₐ g j ▷ₐ u k ▷ₐ u i = f ▷ₐ u j ▷ₐ u k ≫ₐ roll Q i j k := by
      unfold roll
      rw [Mor.seq_assoc, ← tSwapRight_nat, ← raₐ% wr_seq, hg, raₐ% wr_seq]
    have rr : (roll P i j k).IsIso :=
      (iso_right (P.swap_iso ..) _).seq (tSwapRight ..).hom_isIso
    apply rr.cancel_left.mp
    rw [wr_seq, wr_seq, raₐ% hg', roll_pad, raₐ% roll_pad, hg, raₐ% assoc_nat]

public lemma objects_of_involution (h : ∀ b, Slides (u b))
    (eff : ∀ b, InvolutionEffective (u b)) (P : System W n) :
    ∃ D, Isomorphic (underline W n D) P := by
  obtain ⟨i⟩ := exists_stage n
  obtain ⟨D, e, he⟩ := eff i (P.obj i) (P.swap i i) (P.swap_swap i i) (P.braid i i i)
  choose g hg using build_iso (underline W n D) P i (h i) e (by rw [underline_swap]; exact he.symm)
  exact ⟨D, g, build_compat _ _ i (h i) e.hom _ hg⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Eventual
