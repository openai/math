module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Till.Radiate
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExcessCompact

/-! On the final d units, a marked leakage comparison. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith Audit
open scoped Ac

variable {B : Base} [Venue B] {A D : B.R.Bundle}

omit [Venue B] in
lemma Span.weight (s : Span B) (f : Mor (s.red A.obj) (s.red D.obj)) (x) :
    rk (f.push x) + rk (x ⊓ f.ker) = rk x :=
  eq_sub_iff_add_eq.mp (B.R.deg_push ..)

omit [Venue B] in
lemma Span.kept (s : Span B) {f : Mor (s.red A.obj) (s.red D.obj)} (m : f.Monic) (x) :
    rk (f.push x) = rk x := B.R.deg_push_of_monic m _

lemma Span.push (s : Span B) (a : A.Neutral) (d : D.Neutral) {x} (h : A.Clear x)
    (f : Mor A.obj D.obj) :
    (s.red.map f).push (s.sp A x) = s.sp D ((A.map D f).push x) := by
  apply eq_of_le_of_rk_ge (s.move le_rfl)
  let g := s.red.map f
  let z := s.sp A x ⊓ g.ker
  have y := miss a d ((clear_iff a _).mp h) (bill_bot D) f s z
  rw [gap_eq_zero.mpr (show z ≤ _ from inf_le_left), gap_eq_zero.mpr
    (show g.push z ≤ s.sp D ⊥ from Mor.push_le_iff.mpr (inf_le_right.trans (g.pull_mono bot_le))),
    Mor.pull_bot,add_zero,add_zero] at y
  have l := rk_mono (gap_eq_zero.mp (le_antisymm y (gap_nonneg ..)))
  have w := s.weight (A:=A) (D:=D) g (s.sp A x)
  rw [s.size] at l w ⊢
  linarith only [l,w,congrArg (s.time * ·) (Cable.weight (A.map D f) x)]


namespace Cable
variable {L : ℝ} {t : Cable B L} {a d w z : ℝ}

omit [Venue B] in
lemma rank_late (s : Span B) (p : 0 ≤ a) (q : 0 ≤ d) (e : a+d=w)
    (x : s.cuts (t.T w)) :
    rk ((s.red.map (t.back d w)).pull x) ≤ rk x - rk ((s.red.map (t.edge a w)).push x) := by
  let f := s.red.map (t.back d w)
  let g := s.red.map (t.edge a w)
  have split : f ≫ₐ s.red.map (t.ender d w) = aid _ := by
    rw [←s.red.map_aid]
    exact s.paste ((t.lt' q (by linarith)).trans (Bundle.map_aid _).symm)
  have m : f.Monic := Mor.Monic.of_seq (Eq.mpr (congrArg _ split) (IsoA.refl _).hom_monic)
  have l : f.range ≤ g.ker := by
    rw [Mor.range_le_ker_iff,←s.red.map_zero]
    exact s.paste ((t.lh q p (by linarith)).trans (Bundle.map_zero ..).symm)
  rw [←s.kept (A:=t.T d) (D:=t.T w) m, Mor.push_pull]
  have h := s.weight (A:=t.T w) (D:=t.T a) g x
  linarith only [h,rk_mono (inf_le_inf (le_refl x) l)]


namespace Accent.Rules
variable {F : t.Tune} {X : t.Accent} (k : X.Rules F) (h : Melodic F z)

include k
lemma volume (hw : 0 ≤ w) {U} (i : X.Splits w U) :
    rk (U ⊔ X.tape w) = rk U + X.fraction*(t.c*w-rk U) := by
  linarith only [i.size,k.width hw,rk_sup_add_rk_inf U (X.tape w)]

lemma head_tape (s : Span B) (p : 0 ≤ a) (l : a ≤ w) :
    (s.red.map (t.edge a w)).push (s.sp (t.T w) (X.tape w)) = s.sp (t.T a) (X.tape a) := by
  apply le_antisymm (s.move (k.head p l))
  refine le_trans ?_ (Mor.push_mono _ (s.move (f:=t.front a w) (k.early p l)))
  have e : s.red.map (t.front a w) ≫ₐ s.red.map (t.edge a w) = aid _ := by
    rw [←s.red.map_aid]
    exact s.paste ((t.eh p l).trans (Bundle.map_aid _).symm)
  rw [←Mor.seq_push,e,Mor.aid_push]

include h
lemma curtain (s : Span B) (hp : s.r=t.p) (p : 0 ≤ a) (q : 0 ≤ d) (e : a+d=w) :
    (s.red.map (t.back d w)).pull (s.sp (t.T w) (Cable.play F w ⊔ X.tape w)) =
      s.sp (t.T d) (Cable.tip (Cable.play F) w d ⊔ X.tape d) := by

  have l : a ≤ w := by linarith
  have ld : d ≤ w := by linarith
  have hw := p.trans l
  have pre : (s.red.map (t.edge a w)).push (s.sp (t.T w) (Cable.play F w ⊔ X.tape w)) =
      s.sp (t.T a) (Cable.play F a ⊔ X.tape a) := by
    rw [(k.play hw).exact_union s hp,Mor.push_sup,
      s.push (t.neutral hw) (t.neutral p) (clear_play F hw),
      k.head_tape s p l,h.law.pre p l,(k.play p).exact_union s hp]
  symm
  apply eq_of_le_of_rk_ge
  · rw [←Mor.push_le_iff]
    apply s.move
    rw [Mor.push_sup]
    exact sup_le_sup (Mor.push_le_iff.mpr le_rfl) (k.late q ld)
  apply (rank_late s p q e _).trans
  rw [pre,s.size,s.size,s.size,
    k.volume p (k.play p),k.volume hw (k.play hw),k.volume q (k.tip q ld),
    h.law.tip_size p q e]
  subst w
  exact le_of_eq (by ring)

lemma leak (s : Span B) (hp : s.r=t.p) (p : 0 ≤ a) (q : 0 ≤ d) (e : a+d=w)
    {m} (r : 0 ≤ m) (U : (t.T w).Cut)
    (i : (t.late d w).pull U ≤ tapeNote F d (a-m)) :
    gap (s.sp (t.T d) ((t.late d w).pull U)) (s.sp (t.T d) (X.target F m d a)) ≤
    gap (s.sp (t.T w) U) (s.sp (t.T w) (Cable.play F w ⊔ X.tape w)) := by

  refine le_trans ?_ (gap_mono_left (s.move (f:=t.back d w)
    (Mor.push_le_iff.mpr (le_refl ((t.late d w).pull U)))) _)
  rw [B.R.gap_gc,k.curtain h s hp p q e,gap,gap]
  apply sub_le_sub_left (rk_mono (le_inf inf_le_left ?_)) _
  have l : Cable.tip (Cable.play F) w d ≤ tapeNote F d a := h.law.tip_upper p q e.le
  have j : tapeNote F d a ≤ tapeNote F d (a-m) := tape_anti F q (by linarith)
  apply (inf_le_inf (s.mono _ i) (s.mono _ (sup_le_sup l le_rfl))).trans
  rw [(k.level q a).exact_union s hp,sup_comm,
      ←inf_sup_assoc_of_le _ (s.mono _ j),←(k.level q (a-m)).exact_meet s hp]
  exact sup_le (s.mono _ le_sup_right) (s.mono _ le_sup_left)

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Accent.Rules
