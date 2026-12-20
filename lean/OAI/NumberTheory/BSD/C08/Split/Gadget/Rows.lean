module

public import OAI.NumberTheory.BSD.C08.Split.GadgetGap
public import OAI.NumberTheory.BSD.C08.Slot.Action
public import OAI.NumberTheory.BSD.C08.Slot.Pair

import OAI.NumberTheory.BSD.Cat.Grid.CutBasic

/-!
# Restricting row operators

Turn a row operator on XS and state U inside X into the arrows q, r and σ for
the Gadget. The lemmas here push the needed estimates to ordinary slot and
cut operations on ambient objects.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C08.Split.GadgetProof

open Finset
open scoped BigOperators
open HeckeWeil.AR ShaFiniteness Stage Stage.Obj

namespace Rows

-- Use the standing category assumptions throughout.
set_option linter.unusedSectionVars false

variable {C : Stage} [C.Full] [C.Tensor] [C.TensorFlat] [C.TensorVol] [Slot.Core C]

variable {X Y Z S D : C.Obj}

def image (P : (X ⊗ₒ S).End) (U : X.Cut) : (X ⊗ₒ S).Cut :=
  P.map ((Slot.left X S).cut U)

/-- Slot picking X and S (second token factor) on (X D) S. -/
def later (X D S : C.Obj) : Slot (X ⊗ₒ S) ((X ⊗ₒ D) ⊗ₒ S) :=
  (Slot.left X D).tens (Slot.id S)

/-- Slot picking X and S (first token factor) on X (S D). -/
def front (X S D : C.Obj) : Slot (X ⊗ₒ S) (X ⊗ₒ S ⊗ₒ D) :=
  (Slot.id X).tens (Slot.left S D)

/-- Slope test in the raw ambient object. -/
def Slope (P : (X ⊗ₒ S).End) (U : X.Cut) (θ ζ : ℝ) : Prop :=
  ∀ (D : C.Obj) (V : (X ⊗ₒ D).Cut), V ≤ (Slot.left X D).cut U →
    θ * len V - ζ * D.vol ≤ len (image ((later X D S).end P) V)

/-- Commutator damage on two rows. -/
def clash (P : (X ⊗ₒ S).End) (U : X.Cut) : ℝ :=
  let P₁ := (Slot.left (X ⊗ₒ S) S).end P
  let P₂ := (later X S S).end P
  len (image (P₂ * P₁ - P₁ * P₂) ((Slot.left X S).cut U))

lemma len_image_le (P : (X ⊗ₒ S).End) (U) (hs : S.vol = 1) :
    len (image P U) ≤ len U := by
  refine (Hom.len_map_le ..).trans ?_
  rw [(Slot.backed_left X S).len_cut, hs, mul_one]

private lemma iso_sq {e : X ≅ₒ Y} {f : X.End} {g : Y.End}
    (h : (Slot.iso e).end f = g) : Sq e.hom e.hom f g := by
  rw [← h, Slot.iso_end]
  exact Sq.of_apply fun x => by
    rw [Hom.comp_apply, Hom.comp_apply,
      show e.symm.hom (e.hom x) = x from e.symm_apply_apply _]

private lemma range_right (f : X ⟶ₒ Y) (S : C.Obj) :
    (f ⊗ₕ S.id).range = (Slot.left Y S).cut f.range := by
  rw [Hom.range_tens, Slot.left_cut]
  simp

private lemma exists_row (P : (X ⊗ₒ S).End) (U : X.Cut) (V : (X ⊗ₒ S).Cut)
    (h : image P U ≤ V) :
    ∃ q : U.sub ⊗ₒ S ⟶ₒ V.sub, Sq (U.incl ⊗ₕ S.id) V.incl q P := by
  have hv : (P ∘ₒ U.incl ⊗ₕ S.id).range ≤ V := by
    rw [← Hom.map_top, Hom.comp_map, Hom.map_top, range_right, Cut.range_incl]
    exact h
  exact ⟨Hom.restrict _ V hv, ⟨rfl⟩⟩

private def slide (X D S : C.Obj) : (X ⊗ₒ D) ⊗ₒ S ≅ₒ (X ⊗ₒ S) ⊗ₒ D :=
  (X.assoc D S).trans (((Iso.refl X).tens (D.braid S)).trans (X.assoc S D).symm)

private lemma slide_sq (f : X ⟶ₒ Y) (D S : C.Obj) :
    Sq ((f ⊗ₕ D.id) ⊗ₕ S.id) ((f ⊗ₕ S.id) ⊗ₕ D.id)
      (slide X D S).hom (slide Y D S).hom :=
  (assoc_sq f D.id S.id).flip.horiz
    (((Sq.hid f).tens (braid_sq D.id S.id).flip).horiz (assoc_sq f S.id D.id).vinv.flip)

private lemma slide_later (P : (X ⊗ₒ S).End) (D : C.Obj) :
    Sq (slide X D S).hom (slide X D S).hom
      ((later X D S).end P) ((Slot.left _ D).end P) := by
  apply iso_sq
  rw [← Slot.comp_end,
    show (Slot.iso (slide X D S)).comp (later X D S) = Slot.left _ D by
      apply Slot.ext_lr <;> simp [slide, later]]

section one
variable {P : (X ⊗ₒ S).End} {U : X.Cut} {V : (X ⊗ₒ S).Cut} {θ ζ : ℝ}
  {q : U.sub ⊗ₒ S ⟶ₒ V.sub}
  (hq : Sq (U.incl ⊗ₕ S.id) V.incl q P)
include hq

private lemma channel (h : Slope P U θ ζ) : Channel q θ ζ := by
  intro D Z f
  let fw := U.incl ⊗ₕ D.id ∘ₒ f
  have hfw : len fw.range = f.rk :=
    Hom.rk_comp_of_injective (Hom.tens_injective U.incl_injective Function.injective_id) _
  have le : fw.range ≤ (Slot.left X D).cut U := by
    unfold fw
    rw [← Hom.map_top, Hom.comp_map]
    refine (Hom.map_le_range ..).trans ?_
    rw [range_right, Cut.range_incl]
  rw [← hfw]
  refine (h D _ le).trans (le_of_eq ?_)

  have wf : Sq Z.id (U.incl ⊗ₕ D.id) f fw := ⟨rfl⟩
  have hsq := ((wf.tens (Sq.hid S.id)).horiz
    ((slide_sq U.incl D S).horiz (hq.tens (Sq.hid D.id))))
  rw [id_tens_id] at hsq
  change _ = ((q ⊗ₕ D.id ∘ₒ (slide U.sub D S).hom) ∘ₒ f ⊗ₕ S.id).rk
  rw [← Hom.rk_comp_of_injective
    (Hom.tens_injective V.incl_injective (g := D.id) Function.injective_id),
    hsq.w, Hom.comp_id]
  have sw := (slide_later P D).w
  rw [Slot.left_end] at sw
  rw [← sw, Hom.assoc, Iso.rk_post, Hom.rk_comp, range_right]
  rfl

private lemma tail_sq (D : C.Obj) :
    Sq (U.incl ⊗ₕ (S ⊗ₒ D).id) (V.incl ⊗ₕ D.id)
      (withTail q D) (withTail P D) := by
  rw [← id_tens_id]
  exact (assoc_sq U.incl S.id D.id).vinv.flip.horiz (hq.tens (Sq.hid D.id))

private lemma feed_len (a : (S ⊗ₒ D).End) (J : (U.sub ⊗ₒ S ⊗ₒ D).Cut) :
    len ((feed q a).map J) =
    len ((((front X S D).end P) * (Slot.right X _).end a).map
      ((U.incl ⊗ₕ (S ⊗ₒ D).id).map J)) := by
  have sq : Sq (U.incl ⊗ₕ (S ⊗ₒ D).id) (V.incl ⊗ₕ D.id)
      (feed q a) (feed P a) :=
    ((Sq.hid U.incl).tens (Sq.vid a)).horiz (tail_sq hq D)
  have sw : Sq (X.assoc S D).symm.hom (X.assoc S D).symm.hom
      ((front X S D).end P) (P ⊗ₕ D.id) := by
    apply iso_sq
    rw [← Slot.comp_end,
      show (Slot.iso (X.assoc S D).symm).comp (front X S D) = Slot.left _ D by
        apply Slot.ext_lr <;> simp [front], Slot.left_end]
  rw [← Hom.len_map_of_injective
    (Hom.tens_injective V.incl_injective (g := D.id) Function.injective_id),
    sq.w_map, feed, withTail, ← sw.w, Hom.assoc, Hom.comp_map,
    Hom.len_map_of_injective (X.assoc S D).symm.injective, Slot.right_end]
  rfl

end one

section exchange

private lemma assoc_swap (X S : C.Obj) :
    (X.assoc S S).symm.hom ∘ₒ X.id ⊗ₕ (S.braid S).hom =
      (slide X S S).hom ∘ₒ (X.assoc S S).symm.hom := by
  rw [slide, Iso.trans_hom, Iso.trans_hom, Iso.tens_hom, Iso.refl_hom,
    Hom.assoc, show (X.assoc S S).hom ∘ₒ (X.assoc S S).symm.hom = _ from
      Hom.ext (g := (X ⊗ₒ S ⊗ₒ S).id) (X.assoc S S).apply_symm_apply, Hom.comp_id]

private lemma slide_slide (X S : C.Obj) :
    (slide X S S).hom ∘ₒ (slide X S S).hom = ((X ⊗ₒ S) ⊗ₒ S).id := by
  have after :
      ((slide X S S).hom ∘ₒ (slide X S S).hom) ∘ₒ (X.assoc S S).symm.hom =
        (X.assoc S S).symm.hom := by
    rw [Hom.assoc, ← assoc_swap, ← Hom.assoc, ← assoc_swap, Hom.assoc,
      Hom.tens_comp_tens, braid_braid, Hom.id_comp, id_tens_id, Hom.comp_id]
  refine Hom.ext fun x => ?_
  obtain ⟨y,rfl⟩ := (X.assoc S S).symm.surjective x
  exact DFunLike.congr_fun after y

private lemma ambient_error (P : (X ⊗ₒ S).End) :
    let P₁ := (Slot.left (X ⊗ₒ S) S).end P
    let P₂ := (later X S S).end P
    exchangeError P P₂ (slide X S S).hom =
      (P₂ * P₁ - P₁ * P₂) ∘ₒ (X.assoc S S).symm.hom := by
  intro P₁ P₂
  let s := (slide X S S).hom
  let b := X.id ⊗ₕ (S.braid S).hom
  let a := (X.assoc S S).symm.hom
  have eq : withTail P S = P₁ ∘ₒ a := by
    unfold P₁
    rw [Slot.left_end]
    rfl
  have move : s ∘ₒ P₂ = P₁ ∘ₒ s := (slide_later P S).w
  have undo : s ∘ₒ P₁ ∘ₒ s = P₂ := by
    rw [← move, ← Hom.assoc, slide_slide, Hom.id_comp]
  rw [exchangeError, eq, Hom.sub_comp]
  change _ - s ∘ₒ (P₂ ∘ₒ P₁ ∘ₒ a) ∘ₒ b = _
  rw [Hom.assoc P₂, Hom.assoc P₁, assoc_swap, ← Hom.assoc s P₂, move,
    Hom.assoc P₁, ← Hom.assoc P₁ s a, ← Hom.assoc s, undo]
  rfl

private lemma range_assoc (U : X.Cut) (S : C.Obj) :
    ((X.assoc S S).symm.hom ∘ₒ U.incl ⊗ₕ (S ⊗ₒ S).id).range =
      (Slot.left _ S).cut ((Slot.left X S).cut U) := by
  rw [← Hom.map_top, Hom.comp_map, Hom.map_top, range_right, Cut.range_incl,
    ← Slot.iso_cut, ← Slot.comp_cut, Slot.iso_assoc_symm_comp_l, Slot.comp_cut]

private lemma sq_sub {l : X ⟶ₒ Y} {r : Z ⟶ₒ D} {t u : X ⟶ₒ Z} {b v : Y ⟶ₒ D}
    (h : Sq l r t b) (g : Sq l r u v) : Sq l r (t-u) (b-v) :=
  ⟨by rw [Hom.comp_sub, h.w, g.w, Hom.sub_comp]⟩

private lemma exchange
    {P : (X ⊗ₒ S).End} {U : X.Cut} {V : (X ⊗ₒ S).Cut} {W : ((X ⊗ₒ S) ⊗ₒ S).Cut}
    {q : U.sub ⊗ₒ S ⟶ₒ V.sub} {r : V.sub ⊗ₒ S ⟶ₒ W.sub} {σ : W.sub.End}
    (hq : Sq (U.incl ⊗ₕ S.id) V.incl q P)
    (hr : Sq (V.incl ⊗ₕ S.id) W.incl r ((later X S S).end P))
    (hs : Sq W.incl W.incl σ (slide X S S).hom) :
    (exchangeError q r σ).rk = clash P U := by
  have sq := (tail_sq hq S).horiz hr
  have braid := (Sq.hid U.incl).tens (Sq.vid (S.braid S).hom)
  have sqerr : Sq (U.incl ⊗ₕ (S ⊗ₒ S).id) W.incl
      (exchangeError q r σ) (exchangeError P ((later X S S).end P) (slide X S S).hom) :=
    sq_sub sq ((braid.horiz sq).horiz hs)
  rw [← Hom.rk_comp_of_injective W.incl_injective, sqerr.w, ambient_error,
    Hom.assoc, Hom.rk_comp, range_assoc]
  rfl

private lemma close_swap (J : ((X ⊗ₒ S) ⊗ₒ S).Cut) :
    ∃ W, J ≤ W ∧ len W ≤ len J + len J ∧
      ∃ σ : W.sub.End, Sq W.incl W.incl σ (slide X S S).hom := by
  let s := (slide X S S).hom
  let W := J ⊔ s.map J
  have sw : s.map W ≤ W := by
    unfold W
    rw [Hom.map_sup, ← Hom.comp_map, slide_slide, Hom.id_map, sup_comm]
  refine ⟨W, le_sup_left, ?_, s.subMap W W sw, ⟨rfl⟩⟩
  calc
    _ ≤ len J + len (s.map J) := by
      rw [← len_val]
      exact le_add_of_nonneg_left (len_nonneg _)
    _ ≤ _ := add_le_add le_rfl (Hom.len_map_le ..)

end exchange

section compression
variable {A B T W W' : C.Obj}

/-- Raw predictor error operator in the larger space. -/
def error (P : (X ⊗ₒ S).End) (a : (S ⊗ₒ D).End) (k : ℕ) : (X ⊗ₒ S ⊗ₒ D).End :=
  (front X S D).end P * (Slot.right X _).end (a - (k : (S ⊗ₒ D).End))

/-- Test domain mapped to the larger space. -/
def domain (U : X.Cut) (S : C.Obj) (j : W ⟶ₒ W') (F : (U.sub ⊗ₒ T).Cut) :
    (X ⊗ₒ S ⊗ₒ T ⊗ₒ W').Cut :=
  (U.incl ⊗ₕ S.id ⊗ₕ T.id ⊗ₕ j).map ((predSlot U.sub S T W).cut F)

private def compress (j : W ⟶ₒ W') (r : W' ⟶ₒ W) (a : (S ⊗ₒ T ⊗ₒ W').End) :
    (S ⊗ₒ T ⊗ₒ W).End :=
  S.id ⊗ₕ T.id ⊗ₕ r ∘ₒ a ∘ₒ S.id ⊗ₕ T.id ⊗ₕ j

private lemma compress_sub (j : W ⟶ₒ W') (r : W' ⟶ₒ W) (hr : r ∘ₒ j = W.id)
    (a : (S ⊗ₒ T ⊗ₒ W').End) (k : ℕ) :
    compress j r a - (k : (S ⊗ₒ T ⊗ₒ W).End) =
      compress j r (a - (k : (S ⊗ₒ T ⊗ₒ W').End)) := by
  unfold compress
  rw [Hom.sub_comp, Hom.comp_sub]
  congr 1
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, Nat.cast_succ, Hom.add_comp, Hom.comp_add, ← ih]
    change _ = _ + (_ ∘ₒ (S ⊗ₒ T ⊗ₒ W').id ∘ₒ _)
    rw [Hom.id_comp, Hom.tens_comp_tens, Hom.tens_comp_tens, hr,
      Hom.id_comp, Hom.id_comp, id_tens_id, id_tens_id]
    rfl

private lemma feed_wrap (q : A ⊗ₒ S ⟶ₒ B)
    (j : Y ⟶ₒ S ⊗ₒ Z) (r : Z ⟶ₒ D) (a : (S ⊗ₒ Z).End) :
    feed q (S.id ⊗ₕ r ∘ₒ a ∘ₒ j) =
      B.id ⊗ₕ r ∘ₒ feed q a ∘ₒ A.id ⊗ₕ j := by
  have wt : Sq (A.id ⊗ₕ S.id ⊗ₕ r) (B.id ⊗ₕ r)
      (withTail q Z) (withTail q D) := by
    have sq := (assoc_sq A.id S.id r).vinv.flip
    rw [id_tens_id] at sq
    exact sq.horiz ((Sq.vid q).tens (Sq.hid r))
  unfold feed
  rw [Hom.assoc (withTail q Z), wt.w_assoc,
    Hom.tens_comp_tens, Hom.tens_comp_tens, Hom.id_comp, Hom.id_comp]

private lemma predicts
    {P : (X ⊗ₒ S).End} {U : X.Cut} {V : (X ⊗ₒ S).Cut} {ξ : ℝ} {N : ℕ}
    {q : U.sub ⊗ₒ S ⟶ₒ V.sub} (hq : Sq (U.incl ⊗ₕ S.id) V.incl q P)
    (j : W ⟶ₒ W') (r : W' ⟶ₒ W) (hr : r ∘ₒ j = W.id)
    (F : Fin N → (U.sub ⊗ₒ T).Cut) (a : (S ⊗ₒ T ⊗ₒ W').End)
    (pred : ∀ k : Fin N, len ((error P a k.val).map (domain U S j (F k))) ≤ ξ * len V) :
    Predicts q (compress j r a) F ξ := by
  intro k
  rw [compress_sub j r hr, compress, feed_wrap, Hom.comp_map]
  refine (Hom.len_map_le ..).trans ?_
  rw [Hom.comp_map, feed_len hq, ← Hom.comp_map (U.incl ⊗ₕ _),
    Hom.tens_comp_tens, Hom.comp_id, Hom.id_comp, Cut.vol_sub]
  exact pred k

end compression

variable {T W W' : C.Obj} {L N : ℕ}
variable {K : Type} [Group K] [MetricSpace K]

/-- Raw-row criteria implying existence of a Gadget. -/
theorem gadget {t : Target T L K} {d : Fin N → K} {ε ξ ζ θ : ℝ}
    (P : (X ⊗ₒ S).End) (U : X.Cut)
    (hm : len U = 1) (hs : S.vol = 1)
    (hv : len (image P U) = θ) (ht : 1 / (L : ℝ) ≤ θ)
    (slope : Slope P U θ ζ)
    (slope' : Slope ((later X S S).end P) (image P U) θ ζ)
    (err : clash P U ≤ ζ)
    (j : W ⟶ₒ W') (r : W' ⟶ₒ W) (hr : r ∘ₒ j = W.id) (hw : W.vol = 1)
    (F : Fin N → (U.sub ⊗ₒ T).Cut) (a : (S ⊗ₒ T ⊗ₒ W').End)
    (pred : ∀ k : Fin N, len ((error P a k.val).map (domain U S j (F k))) ≤ ξ * θ)
    (recv : Recovers t d F ε) :
    Nonempty (Gadget t d ε ξ ζ) := by
  subst θ
  let V := image P U
  let P₂ := (later X S S).end P
  have vb : len V ≤ 1 := (len_image_le P U hs).trans hm.le
  obtain ⟨R,hR,bR,σ,sσ⟩ := close_swap (image P₂ V)
  obtain ⟨q,hq⟩ := exists_row P U V le_rfl
  obtain ⟨q',hq'⟩ := exists_row P₂ V R hR
  have rb : len R ≤ 2 := by
    rw [show (2:ℝ) = 1+1 by norm_num]
    have v := (len_image_le P₂ V hs).trans vb
    exact bR.trans (add_le_add v v)
  exact ⟨{
    A := U.sub, S := S, W := W, B := V.sub, R := R.sub
    vol_A := U.vol_sub.trans hm
    vol_S := hs
    vol_W := hw
    vol_B := by rw [Cut.vol_sub]; exact ⟨ht,vb⟩
    vol_R := R.vol_sub.le.trans rb
    q := q, r := q', σ := σ
    exchange := (exchange hq hq' sσ).trans_le err
    F := F
    p := compress j r a
    predicts := predicts hq j r hr F a pred
    recovers := recv
    channel_q := by rw [Cut.vol_sub]; exact channel hq slope
    channel_r := by rw [Cut.vol_sub]; exact channel hq' slope'
  }⟩

end Rows
end OAI.NumberTheory.BSD.C08.Split.GadgetProof
