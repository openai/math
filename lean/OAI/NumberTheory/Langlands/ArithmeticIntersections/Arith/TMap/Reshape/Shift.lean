module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TMap.Reshape.Line

/-! Comparison of shifts under an arithmetic map. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TMap.Reshape

open scoped Ac

variable {R S : Arith} {m : TMap R S} {r : ℝ → ℝ → Prop}
  {a b c a' b' c' : ℝ}

variable {v : Place R} {w : Place S}

/-- Comparison of shifted objects (allowing isomorphisms). -/
def shiftCmp (h : m.Reshape r v w) (ha : r a a') {X : R.C} {X' : S.C} (i : IsoA (m.c X) X') :
    IsoA (m.c (v.shift a X)) (w.shift a' X') :=
  m.tc.cmul i (h.lineIso ha)

/-- Comparison of shifts. -/
def shiftIso (h : m.Reshape r v w) (ha : r a a') (X : R.C) :
    IsoA (m.c (v.shift a X)) (w.shift a' (m.c X)) :=
  h.shiftCmp ha (.refl _)

variable (h : m.Reshape r v w) {X Y : R.C} {X' Y' : S.C}

lemma shiftIso_hom (ha : r a a') (X : R.C) :
    (h.shiftIso ha X).hom = m.shiftHomAt v w a a' X := rfl
lemma shiftIso_inv (ha : r a a') (X : R.C) :
    (h.shiftIso ha X).inv = m.shiftInvAt v w a a' X := rfl

lemma carries_shift (ha : r a a') {i : IsoA (m.c X) X'} {j : IsoA (m.c Y) Y'}
    {f : Mor X Y} {f' : Mor X' Y'} (hf : m.c.Carries i j f f') :
    m.c.Carries (h.shiftCmp ha i) (h.shiftCmp ha j)
      ((v.shift a).map f) ((w.shift a').map f') :=
  hf.tensor m.tc.toSemMonoidal (m.c.carries_aid _)

include h

lemma shiftHomAt_nat (ha : r a a') (f : Mor X Y) :
    m.c.map ((v.shift a).map f) ≫ₐ m.shiftHomAt v w a a' Y =
      m.shiftHomAt v w a a' X ≫ₐ (w.shift a').map (m.c.map f) :=
  (h.carries_shift ha (m.c.carries_map f)).comm

/-- Natural comparison of shifts. -/
def shiftAI (h : m.Reshape r v w) (ha : r a a') :
    AI ((v.shift a).seq m.c) (m.c.seq (w.shift a')) :=
  ⟨h.shiftIso ha, h.shiftHomAt_nat ha⟩

lemma shiftCmp_hom (ha : r a a') (i : IsoA (m.c X) X') :
    (h.shiftCmp ha i).hom = m.shiftHomAt v w a a' X ≫ₐ (w.shift a').map i.hom := by
  change _ = ((m.tc.mul ..).inv ≫ₐ m.c X ◁ₐ _) ≫ₐ i.hom ▷ₐ _
  rw [Mor.seq_assoc, wl_seq_wr]
  rfl

lemma carries_trans (ha : r a a') (hb : r b b') (i : IsoA (m.c X) X') :
    m.c.Carries (h.shiftCmp ha i) (h.shiftCmp hb i) (v.trans a b X) (w.trans a' b' X') :=
  (m.c.carries_aid i).tensor _ (h.carries_step ha hb)

lemma carries_shiftUnit (i : IsoA (m.c X) X') :
    m.c.Carries (h.shiftCmp h.zero i) i (v.shiftUnit X).hom (w.shiftUnit X').hom :=
  ((m.c.carries_aid i).tensor _ (h.carries_lineUnit)).seq (m.tc.carries_runit i)

lemma carries_shiftMul (ha : r a a') (hb : r b b') (hc : r c c')
    (he : a + b = c) (he' : a' + b' = c') (i : IsoA (m.c X) X') :
    m.c.Carries (h.shiftCmp hb (h.shiftCmp ha i)) (h.shiftCmp hc i)
      (v.shiftMul he X).hom (w.shiftMul he' X').hom :=
  (m.tc.carries_assoc ..).seq ((m.c.carries_aid i).tensor _ (h.carries_lineMul ha hb hc he he'))

lemma cmp_shift (ha : r a a') (A : R.Bundle) (A' : S.Bundle) (i : IsoA (m.c A.obj) A'.obj) :
    m.cmp (A.shift v a) (A'.shift w a') (h.shiftCmp ha i) = m.cmp A A' i := by
  unfold Bundle.shift shiftCmp
  apply m.cmp_reframe
  erw [m.cmp_tensor, h.cmp_line]
  exact m.tg.carries_runit _

lemma map_shiftHomAt (ha : r a a') (A : R.Bundle) :
    (m.bundle (A.shift v a)).map ((m.bundle A).shift w a') (m.shiftHomAt v w a a' A.obj) = aid _ :=
  congrArg IsoA.hom ((h.cmp_shift ha A (m.bundle A) (.refl _)).trans (m.cmp_refl A))

lemma map_shiftInvAt (ha : r a a') (A : R.Bundle) :
    ((m.bundle A).shift w a').map (m.bundle (A.shift v a)) (m.shiftInvAt v w a a' A.obj) = aid _ :=
  congrArg IsoA.inv ((h.cmp_shift ha A (m.bundle A) (.refl _)).trans (m.cmp_refl A))

lemma form_bundle_shift (ha : r a a') (A : R.Bundle) :
    (m.bundle (A.shift v a)).form = ((m.bundle A).shift w a').form := by
  rw [le_antisymm_iff, Form.le_iff, Form.le_iff, Bundle.integral_form, Bundle.integral_form]
  exact ⟨⟨_, h.map_shiftHomAt ha A⟩, ⟨_, h.map_shiftInvAt ha A⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TMap.Reshape
