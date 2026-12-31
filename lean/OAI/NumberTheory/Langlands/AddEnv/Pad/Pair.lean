module

public import OAI.NumberTheory.Langlands.AddEnv.Fee
public import OAI.NumberTheory.Langlands.AF.AFPair
import OAI.NumberTheory.Langlands.AR.Determinant
import OAI.NumberTheory.Langlands.AFBasic

/-! # Direct sum of pads and degree additivity -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AddEnv

open scoped Ac

set_option autoImplicit false

namespace Pad

section
variable {C D : Ac} [Abel D] {X Y : C} {F G : AF C D}

private lemma push_prod (a : AT F G) (x : Sb (F X)) (y : Sb (F Y)) :
    (a.app _).push (F.prodSb x y) = G.prodSb ((a.app _).push x) ((a.app _).push y) := by
  rw [F.prodSb_eq_sup, Mor.push_sup, ← Mor.seq_push, ← Mor.seq_push,
    a.natural, a.natural, Mor.seq_push, Mor.seq_push, ← G.prodSb_eq_sup]

private lemma pull_prod (a : AT F G) (x : Sb (G X)) (y : Sb (G Y)) :
    (a.app _).pull (G.prodSb x y) = F.prodSb ((a.app _).pull x) ((a.app _).pull y) := by
  rw [AF.prodSb, AF.prodSb, Mor.pull_inf]
  simp only [← Mor.seq_pull, a.natural]

end

open Win Win.Stage

variable {I : Type} {n : I → ℝ} {R : AR n}
variable {S : R.Stationary} {v : I} {X Y : R.C}
variable {a b d e : ℝ}

private def chAT (h : a ≤ d) (k : b ≤ e) : AT (R.winAt v a b) (R.winAt v d e) where
  app X := (R.win v X).ch a b d e
  natural f := (((R.win v).map f).seg_nat h k).symm


def plus : Pad S v X → Pad S v Y → Pad S v (bip X Y) :=
  DirectLimit.map₂ (stage S v X).widen (stage S v Y).widen (stage S v _).widen
    (fun i => (R.winAt v i.a i.b).prodSb) (fun i j h x y => by
      let A := chAT (v := v) (R := R) (le_refl i.a) h.2.1
      let B := chAT (v := v) (R := R) h.1 (le_refl j.b)
      exact (congrArg (B.app (bip X Y)).pull (push_prod A x y)).trans (pull_prod B _ _))

theorem plus_send (x : Sb (R.win v X a b)) (y : Sb (R.win v Y a b)) :
    plus ((stage S v X).send x) ((stage S v Y).send y) =
      (stage S v _).send ((R.winAt v a b).prodSb x y) := by
  rw [plus, send, send, DirectLimit.map₂_def]
  rfl

lemma ind₂ {P : Pad S v X → Pad S v Y → Prop}
    (p : Pad S v X) (q : Pad S v Y)
    (common : ∀ {a b} x y,
      P ((stage S v X).send (a := a) (b := b) x)
        ((stage S v Y).send (a := a) (b := b) y)) :
    P p q := by
  induction p using (stage S v X).ind with | @h a b x =>
  induction q using (stage S v Y).ind with | @h d e y =>
  obtain ⟨i,h,k⟩ := exists_ge_ge (Box.mk a b) (Box.mk d e)
  rw [← send_widen _ _ _ h x, ← send_widen _ _ _ k y]
  exact common _ _

@[simp] lemma plus_zero : plus (0 : Pad S v X) (0 : Pad S v Y) = 0 := by
  change plus ((stage S v X).send (a := 0) (b := 0) ⊥)
    ((stage S v Y).send (a := 0) (b := 0) ⊥) = _
  rw [plus_send, AF.prodSb_bot]
  rfl

lemma fee_plus (U : Sb (R.gen X)) (V : Sb (R.gen Y))
    (p : Pad S v X) (q : Pad S v Y) :
    fee (R.gen.prodSb U V) (plus p q) = fee U p + fee V q := by
  induction p, q using ind₂ with | common x y =>
  rw [plus_send, fee_send, fee_send, fee_send, R.sp_prodSb,
    ← AF.prodSb_inf]
  simp only [Sb.rk_eq, AF.len_prodSb]
  ring

private def mov (c : ℝ) :
    AT ((R.winAt v a b).seq (S.shift v c)) (R.winAt v (a + c) (b + c)) where
  app X := ((S.iso v c).app X).hom.seg a b
  natural f := by
    have e := congrArg (fun g => Mor.seg g a b) ((S.iso v c).natural f)
    simpa only [Mor.seg_seq] using! e

lemma shift_plus (p : Pad S v X) (q : Pad S v Y) (c : ℝ) :
    BT.shift (plus p q) c = plus (BT.shift p c) (BT.shift q c) := by
  induction p, q using ind₂ with | @common a b x y =>
  rw [plus_send, shift_send, shift_send, shift_send, plus_send]
  congr 1
  simp only [stage, S.move_eq]
  refine Eq.trans ?_ (push_prod (mov (S := S) (a := a) (b := b) c) _ _)
  simp only [AF.prodSb, (S.shift_exact v c).sub_inf, (S.shift_exact v c).sub_pull]
  rfl

private lemma fee_iso (i : IsoA X Y) (x : Sb (R.win v X a b)) (y : Sb (R.win v Y a b))
    (U : Sb (R.gen X))
    (h : ((R.winAt v a b).map i.hom).pull y = x) :
    fee ((R.gen.map i.hom).push U) ((stage S v Y).send y) =
      fee U ((stage S v X).send x) := by
  rw [fee_send, fee_send, R.sp_iso, inf_comm, ← Mor.push_inf_pull, h, inf_comm x]
  simp only [Sb.rk_eq]
  rw [Length.sb_push_monic, Length.sb_push_monic]
  · exact ((R.winAt v a b).iso i).hom_monic
  · exact (R.gen.iso i).hom_monic

lemma fee_swap (U : Sb (R.gen (bip X Y))) (p : Pad S v X) (q : Pad S v Y) :
    fee ((R.gen.map (bip.swap X Y).hom).push U) (plus q p) = fee U (plus p q) := by
  induction p, q using ind₂ with | common x y =>
  rw [plus_send, plus_send]
  apply fee_iso
  ext z
  simp [bip.swap, AF.map_lift_apply, and_comm]

lemma fee_assoc {Z : R.C} (U : Sb (R.gen (bip (bip X Y) Z)))
    (p : Pad S v X) (q : Pad S v Y) (r : Pad S v Z) :
    fee ((R.gen.map (bip.assoc X Y Z).hom).push U) (plus p (plus q r)) =
      fee U (plus (plus p q) r) := by
  induction p, q using ind₂ with | @common a b x y =>
  induction r using (stage S v Z).ind with | @h d e z =>
  obtain ⟨i,h,k⟩ := exists_ge_ge (Box.mk a b) (Box.mk d e)
  rw [← send_widen _ _ _ h x, ← send_widen _ _ _ h y, ← send_widen _ _ _ k z]
  simp only [plus_send]
  apply fee_iso
  ext w
  simp [bip.assoc, AF.map_lift_apply, and_assoc]

/-! ## Two rules of local modification -/

/-- Zero graph loss at a place. -/
def Allows (p : Pad S v X) (q : Pad S v Y) (f : Mor X Y) : Prop :=
  fee (R.gen.graphSb (R.gen.map f)) (plus p q) = fee ⊤ p

lemma graph_rule (x : Sb (R.win v X a b)) (y : Sb (R.win v Y a b)) (f : Mor X Y) :
    fee (R.gen.graphSb (R.gen.map f))
      (plus ((stage S v X).send x) ((stage S v Y).send y)) -
      fee ⊤ ((stage S v X).send x) =
    rk (x ⊓ ((R.winAt v a b).map f).pull y) - rk x := by
  let F := R.winAt v a b
  have hit : F.prodSb x y ⊓ F.graphSb (F.map f) =
      F.graphOver (F.map f) (x ⊓ (F.map f).pull y) := by
    rw [← AF.graphOver_inf_prodSb, AF.prodSb, AF.prodSb, AF.graphOver, Mor.pull_top, top_inf_eq]
    exact inf_right_comm ..
  rw [plus_send, fee_send, fee_send, R.sp_graphSb, hit, R.sp_top, inf_top_eq,
    ← AF.graphOver_top]
  simp only [Sb.rk_eq, AF.len_graphOver, add_sub_add_left_eq_sub]
  rfl

lemma graph_fee_le (p : Pad S v X) (q : Pad S v Y) (f : Mor X Y) :
    fee (R.gen.graphSb (R.gen.map f)) (plus p q) ≤ fee ⊤ p := by
  induction p, q using Pad.ind₂ with | common x y =>
  rw [← sub_nonpos, graph_rule, sub_nonpos]
  exact rk_strictMono.monotone inf_le_left

lemma allows_send (x : Sb (R.win v X a b)) (y : Sb (R.win v Y a b)) (f : Mor X Y) :
    Allows ((stage S v X).send x) ((stage S v Y).send y) f ↔
      ((R.winAt v a b).map f).push x ≤ y := by
  rw [Allows, ← sub_eq_zero, graph_rule, sub_eq_zero,
    Mor.push_le_iff, ← inf_eq_left]
  exact ⟨fun h => by_contra fun k => (rk_strictMono (lt_of_le_of_ne inf_le_left k)).ne h,
    congrArg rk⟩

lemma allows_aid (p q : Pad S v X) : Allows p q (aid X) ↔ p ≤ q := by
  induction p, q using Pad.ind₂ with | common x y =>
  rw [allows_send, Stage.send_le, AF.map_aid, Mor.aid_push]

lemma allows_zero (f : Mor X Y) : Allows (0 : Pad S v X) 0 f := by
  simp [Allows]

/-- Dependence on one local patch in a direct sum is through
intersection with a fixed subobject. -/
lemma fee_vary (q : Pad S v Y) (U : Sb (R.gen (bip X Y))) :
    ∃ T, ∀ z : Sb (R.win v X a b),
      fee U (plus ((stage S v X).send z) q) =
        fee U (plus ((stage S v X).scalar a) q) + rk (z ⊓ T) := by
  induction q using (stage S v Y).ind with | @h d e y =>
  obtain ⟨i, h, k⟩ := exists_ge_ge (Box.mk a b) (Box.mk d e)
  let y' := (stage S v Y).widen _ _ k y
  rw [← send_widen _ _ _ k y]
  let F := R.winAt v i.a i.b
  let f := F.map (bip.fst (Y := Y)) ≫ₐ (R.win v X).ch i.a i.b a i.b
  let g := (R.win v X).ch a b a i.b
  let W := (F.map bip.snd).pull y' ⊓ R.sp v U i.a i.b
  have calcFee (z : Sb (R.win v X a b)) :
      fee U (plus ((stage S v X).send z) ((stage S v Y).send y')) =
      i.a * rk U + (rk (z ⊓ g.pull (f.push W)) + rk W - rk (f.push W)) := by
    rw [← send_widen _ _ _ h z, plus_send, fee_send, AF.prodSb, inf_assoc]
    rw [← (show f.pull (g.push z) = (F.map bip.fst).pull ((stage S v X).widen _ _ h z) from
      Mor.seq_pull _ _ _)]
    rw [slice, ← Mor.push_inf_pull]
    simp only [Sb.rk_eq]
    rw [Length.sb_push_monic _ ((R.win_law v X).monic a h.2.1)]
  use g.pull (f.push W)
  intro z
  rw [← (stage S v X).send_bot (a := a) (b := b), calcFee z, calcFee, bot_inf_eq]
  simp
  ring

end Pad
end OAI.NumberTheory.Langlands.AddEnv
