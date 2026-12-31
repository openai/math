module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TMap.Reshape.Shift
import OAI.NumberTheory.Langlands.AF.Carries.CarriesDesc
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Comparison at reduction windows
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TMap.Reshape

open scoped Ac

variable {R S : Arith} {m : TMap R S} {r : ℝ → ℝ → Prop}
  {a b c a' b' c' : ℝ} {v : Place R} {w : Place S} (h : m.Reshape r v w)

private theorem exists_iso (ha : r a a') (hb : r b b') :
    ∃ i, m.c.Carries (h.lineIso hb) i (v.windowProj a b) (w.windowProj a' b') ∧
      i.hom = m.windowHomAt v w a b a' b' ∧ i.inv = m.windowInvAt v w a b a' b' := by
  have hrel : m.c.subVia (h.lineIso hb) (v.relation a b) = w.relation a' b' := by
    unfold Place.relation
    by_cases hab : a ≤ b
    <;> simp only [← h.le ha hb, hab, ite_true, ite_false]
    · exact (h.carries_step ha hb).subVia_range m.exactC
    · exact AF.subVia_top ..
  obtain ⟨i, hi⟩ : ∃ i, m.c.Carries (h.lineIso hb) i (v.windowProj a b) (w.windowProj a' b') :=
    m.exactC.carries_proj hrel
  have hv : (v.windowProj a b).Epic := (v.relation a b).proj_epic
  have hw : (w.windowProj a' b').Epic := (w.relation a' b').proj_epic
  refine ⟨i, hi, ?_, ?_⟩
  · apply (m.exactC.map_epic hv).cancel.mp
    rw [hi.comm, windowHomAt]
    split
    · rename_i h'
      exact h'.choose_spec.symm
    · rename_i h'
      exact (h' ⟨_, hi.comm⟩).elim
  · apply hw.cancel.mp
    rw [hi.inv_comm, windowInvAt]
    split
    · rename_i h'
      exact h'.choose_spec.symm
    · rename_i h'
      exact (h' ⟨_, hi.inv_comm⟩).elim

/-- Comparison at the window. -/
def windowIso (h : m.Reshape r v w) (ha : r a a') (hb : r b b') :
    IsoA (m.c (v.window a b)) (w.window a' b') where
  hom := m.windowHomAt v w a b a' b'
  inv := m.windowInvAt v w a b a' b'
  hom_inv := by
    obtain ⟨i, -, hi, hi'⟩ := h.exists_iso ha hb
    rw [← hi, ← hi', i.hom_inv]
  inv_hom := by
    obtain ⟨i, -, hi, hi'⟩ := h.exists_iso ha hb
    rw [← hi, ← hi', i.inv_hom]

lemma carries_windowProj (ha : r a a') (hb : r b b') :
    m.c.Carries (h.lineIso hb) (h.windowIso ha hb) (v.windowProj a b) (w.windowProj a' b') := by
  obtain ⟨i, hi, hj, -⟩ := h.exists_iso ha hb
  rw [← show i = h.windowIso ha hb from IsoA.ext hj]
  exact hi

/-- Comparison of reduced objects (allowing isomorphisms). -/
def reduceCmp (h : m.Reshape r v w) (ha : r a a') (hb : r b b') {X : R.C} {X' : S.C} (i : IsoA (m.c X) X') :
    IsoA (m.c (v.reduce a b X)) (w.reduce a' b' X') :=
  m.tc.cmul i (h.windowIso ha hb)

/-- Comparison of reductions. -/
def reduceIso (h : m.Reshape r v w) (ha : r a a') (hb : r b b') (X : R.C) :
    IsoA (m.c (v.reduce a b X)) (w.reduce a' b' (m.c X)) :=
  h.reduceCmp ha hb (.refl _)

variable {X Y : R.C} {X' Y' : S.C}

lemma reduceIso_hom (ha : r a a') (hb : r b b') (X : R.C) :
    (h.reduceIso ha hb X).hom = m.reduceHomAt v w a b a' b' X := rfl
lemma reduceIso_inv (ha : r a a') (hb : r b b') (X : R.C) :
    (h.reduceIso ha hb X).inv = m.reduceInvAt v w a b a' b' X := rfl

lemma carries_reduce (ha : r a a') (hb : r b b') {i : IsoA (m.c X) X'} {j : IsoA (m.c Y) Y'}
    {f : Mor X Y} {f' : Mor X' Y'} (hf : m.c.Carries i j f f') :
    m.c.Carries (h.reduceCmp ha hb i) (h.reduceCmp ha hb j)
      ((v.reduce a b).map f) ((w.reduce a' b').map f') :=
  hf.tensor m.tc.toSemMonoidal (m.c.carries_aid _)

include h

lemma reduceHomAt_nat (ha : r a a') (hb : r b b') (f : Mor X Y) :
    m.c.map ((v.reduce a b).map f) ≫ₐ m.reduceHomAt v w a b a' b' Y =
      m.reduceHomAt v w a b a' b' X ≫ₐ (w.reduce a' b').map (m.c.map f) :=
  (h.carries_reduce ha hb (m.c.carries_map f)).comm

/-- Natural comparison of reductions. -/
def reduceAI (h : m.Reshape r v w) (ha : r a a') (hb : r b b') :
    AI ((v.reduce a b).seq m.c) (m.c.seq (w.reduce a' b')) :=
  ⟨h.reduceIso ha hb, h.reduceHomAt_nat ha hb⟩

lemma reduceCmp_hom (ha : r a a') (hb : r b b') (i : IsoA (m.c X) X') :
    (h.reduceCmp ha hb i).hom = m.reduceHomAt v w a b a' b' X ≫ₐ (w.reduce a' b').map i.hom := by
  change _ = ((m.tc.mul ..).inv ≫ₐ m.c X ◁ₐ _) ≫ₐ i.hom ▷ₐ _
  rw [Mor.seq_assoc, wl_seq_wr]
  rfl

lemma carries_proj (ha : r a a') (hb : r b b') (i : IsoA (m.c X) X') :
    m.c.Carries (h.shiftCmp hb i) (h.reduceCmp ha hb i) (v.proj a b X) (w.proj a' b' X') :=
  (m.c.carries_aid i).tensor _ (h.carries_windowProj ha hb)

lemma carries_windowSlide {d d' : ℝ} (hf : m.c.Faithful)
    (ha : r a a') (hb : r b b') (hc : r c c') (hd : r d d') :
    m.c.Carries (h.windowIso ha hb) (h.windowIso hc hd)
      (v.windowSlide a b c d) (w.windowSlide a' b' c' d') := by
  have hp := h.carries_windowProj ha hb
  have hq := (h.carries_step hb hd).seq (h.carries_windowProj hc hd)
  have ep : (v.windowProj a b).Epic := (v.relation a b).proj_epic
  have iff := hp.desc_exists_iff hq m.exactC hf ep (w.relation a' b').proj_epic
  unfold Place.windowSlide
  by_cases hv : a ≤ c ∧ b ≤ d
  · rw [ite_eq_left hv, ite_eq_left (show a' ≤ c' ∧ b' ≤ d' from
      ⟨(h.le ha hc).mp hv.1, (h.le hb hd).mp hv.2⟩)]
    split
    · rename_i p
      rw [dite_eq_left (iff.mp p)]
      exact hp.desc hq (m.exactC.map_epic ep) p.choose_spec (iff.mp p).choose_spec
    · rename_i p
      rw [dite_eq_right (mt iff.mpr p)]
      exact m.c.carries_zero ..
  · rw [ite_eq_right hv, ite_eq_right (mt (and_congr (h.le ha hc) (h.le hb hd)).mpr hv)]
    exact m.c.carries_zero ..

lemma carries_slide {d d' : ℝ} (hf : m.c.Faithful)
    (ha : r a a') (hb : r b b') (hc : r c c') (hd : r d d') (i : IsoA (m.c X) X') :
    m.c.Carries (h.reduceCmp ha hb i) (h.reduceCmp hc hd i)
      (v.slide a b c d X) (w.slide a' b' c' d' X') :=
  (m.c.carries_aid i).tensor _ (h.carries_windowSlide hf ha hb hc hd)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TMap.Reshape
