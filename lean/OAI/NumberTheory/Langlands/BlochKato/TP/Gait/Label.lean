module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Badge

/-!
# Drive labels

A drive label records one real seam, its location and height bound,
and a choice of dyadic lag cost for using that seam.
Sign convention as in REC: on a labelled edge x-y, x root, motion y→x,
predicting an earlier root sheet may need reading a later leaf sheet
if lag is large. There are also boosters with next k = k−1.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait

open Studio TopologicalSpace

variable {K : Type} [Group K] [TopologicalSpace K]

variable (K) in
structure Label where
  e : Seam K
  lag : ℕ
  c : ℝ
  h : ℝ

namespace Label

def next (l : Label K) (k : ℕ) := k + l.lag - 1

structure Valid (l : Label K) : Prop where
  sash : l.e.Sash (l.c-0.06) (l.c+0.06) l.h
  speed : 10^8 * Real.exp (l.c+0.1) ≤ ((dy l.lag : ℝ)/2)^10

structure Cheap (l : Label K) (U : OpenNormalSubgroup K) (C : ℕ → ℝ) (p : ℕ) :
    Prop where
  range : Real.exp |l.c| ≤ p
  height : l.h ≤ p
  day : dy l.lag ≤ p
  level : l.e.Level U
  weight (j) : l.e.weight j ≤ C j * Real.sqrt p
  nn (j) : 0 ≤ C j

theorem next_mono (l : Label K) : Monotone l.next :=
  fun _ _ h => Nat.sub_le_sub_right (Nat.add_le_add_right h _) _

def Allowed (l : Label K) (η : ℝ) : Prop :=
  l.Valid ∧ ∃ r ≤ η, ∃ c h, l.e.Sash (c-r) (c+r) h

lemma Valid.allowed {l : Label K} (h : l.Valid) : l.Allowed 0.06 :=
  ⟨h, _, le_rfl, _, _, h.sash⟩

open Filter

lemma eventually_cheap (l : Label K) :
    ∃ U C, ∀ᶠ p in atTop, l.Cheap U C p := by
  obtain ⟨U,h⟩ := l.e.exists_level
  refine ⟨U,l.e.weight,?_⟩
  have g (r : ℝ) : ∀ᶠ p : ℕ in atTop, r ≤ p := tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop _)
  filter_upwards [g (Real.exp |l.c|), g l.h, eventually_ge_atTop (dy l.lag), g 1]
    with p a b c d
  exact ⟨a,b,c,h,fun j => le_mul_of_one_le_right (l.e.weight_nonneg j)
    (Real.one_le_sqrt.mpr d), l.e.weight_nonneg⟩

lemma Cheap.mono {l : Label K} {U C p p'} (h : l.Cheap U C p) (a : p ≤ p') :
    l.Cheap U C p' where
  range := h.range.trans (Nat.cast_le.mpr a)
  height := h.height.trans (Nat.cast_le.mpr a)
  day := h.day.trans a
  level := h.level
  weight j := (h.weight j).trans <| mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (Nat.cast_le.mpr a)) (h.nn j)
  nn := h.nn

end Label

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait
