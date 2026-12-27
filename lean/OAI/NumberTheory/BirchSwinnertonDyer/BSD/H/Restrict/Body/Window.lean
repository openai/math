module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Body.Bonus

/-!
# Local bonus through a score window
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Body
open H2 CAT SharedCat P2

variable {X : Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable {V : Type} {wt : V → ℝ}
variable (A : Body X wt)

variable [CompleteSpace X] (v : V)
variable {a l r : ℝ}

private def cap (l r : ℝ) (f : Score X) : Score X :=
  (f ⊔ Score.const l) ⊓ Score.const r

private def win (a l r : ℝ) (f : Score X) : Score X :=
  ((cap l r f).scale a).shift (-(a*l))

private lemma le_cap (hl : l ≤ r) (f : Score X) : Score.const l ≤ cap l r f :=
  le_inf le_sup_right (Score.const_mono hl)

private lemma cap_le (l r : ℝ) (f : Score X) : cap l r f ≤ Score.const r := inf_le_right

private lemma cap_l2 (hl : l ≤ r) (f : Score X) : (cap l r f).L2 :=
  Score.Bounded.l2 ⟨_,_,le_cap hl f,cap_le l r f⟩

private lemma win_nonneg (ha : 0 ≤ a) (hl : l ≤ r) (f : Score X) :
    Score.const 0 ≤ win a l r f := by
  have h := Score.shift_mono (Score.scale_mono a (le_cap hl f)) (le_refl (-(a*l)))
  rwa [Score.scale_const ha, Score.shift_const,add_neg_cancel] at h

private lemma win_le (ha : 0 ≤ a) (f : Score X) :
    win a l r f ≤ Score.const (a * (r-l)) := by
  have h := Score.shift_mono (Score.scale_mono a (cap_le l r f)) (le_refl (-(a*l)))
  rwa [Score.scale_const ha,Score.shift_const, ← sub_eq_add_neg, ← mul_sub] at h

private lemma win_supp (ha : 0 < a) (f : Score X) :
    (win a l r f).strict 0 ≤ f.level l := by
  rw [win, Score.strict_shift, Score.strict_scale _ ha,
    show (0 - -(a*l)) / a = l by field_simp; ring,
    cap,Score.strict_inf,Score.strict_sup,Score.strict_const,
    _root_.ite_eq_right (lt_irrefl _),sup_bot_eq]
  exact inf_le_left.trans (f.strict_le_level _)

private lemma deg_win (ha : 0 ≤ a) (hl : l ≤ r) (f : Score X) (x) :
    (win a l r f).deg x = a * ∫ t in l..r, size (f.level t ⊓ x) := by
  rw [win,Score.deg_shift ((cap_l2 hl f).scale _).l1,Score.deg_scale _ ha,
    Score.deg_interval hl (le_cap hl f) (cap_le l r f)]
  have h : ∫ t in l..r, size ((cap l r f).level t ⊓ x) =
      ∫ t in l..r, size (f.level t ⊓ x) := by
    apply intervalIntegral.integral_congr_ae
    refine Filter.Eventually.of_forall fun t ht => ?_
    rw [Set.uIoc_of_le hl] at ht
    simp [cap, ht.1.not_ge, ht.2]
  rw [h]; ring

variable {f g : Score X}

private lemma spec_win (ha : 0 ≤ a) (hl : l ≤ r) (hf : f.L2) :
    A.spec v (win a l r f) =
      shift (-(a*l)) ((A.spec v (f.scale a) ⊔ shift (a*l) 0) ⊓ shift (a*r) 0) := by
  rw [win,A.spec_shift v ((cap_l2 hl f).scale _), cap,
    Score.scale_inf,Score.scale_sup,Score.scale_const ha,Score.scale_const ha,
    A.spec_inf_const v ((hf.scale _).sup (by simp)),A.spec_sup_const v (hf.scale _)]

private lemma gap_win (ha : 0 < a) (hl : l ≤ r) (hf : f.L2) (hg : g.L2) (x) :
    gap (A.spec v (win a l r g)) (A.red v (a * (r-l)) x) ≤
      gap (A.spec v (g.scale a)) (A.spec v (f.scale a)) +
      a * (r-l) * dirDist (f.level l) x := by
  have hd := mul_nonneg ha.le (sub_nonneg.mpr hl)
  refine (gap_triangle _ (A.spec v (win a l r f)) _).trans (add_le_add ?_ ?_)
  · rw [spec_win A v ha.le hl hg,spec_win A v ha.le hl hf,gap_shift_shift]
    exact (gap_inf_le ..).trans (gap_sup_le ..)
  · apply le_trans _ (A.gap_red v hd (f.level l) x)
    exact gap_mono (A.spec_le_red v hd
      (((cap_l2 hl f).scale _).shift _) (win_le ha.le f) (win_supp ha f)) le_rfl

/-- Read a bonus through a pair of compared scores, paying a gap at the
left endpoint and a comparison error. -/
theorem bonus_window (ha : 0 < a) (hl : l ≤ r) (hf : f.L2) (hg : g.L2) (x y) :
    a * ((∫ t in l..r, size (g.level t ⊓ y)) -
      (r-l) * (size (x ⊓ y) + dirDist (f.level l) x)) -
      gap (A.spec v (g.scale a)) (A.spec v (f.scale a)) ≤
      A.bonus v (a * (r-l)) x y := by
  have hb := A.bonus_lower v (mul_nonneg ha.le (sub_nonneg.mpr hl))
    (win_nonneg ha.le hl g) (win_le ha.le g) x y
  rw [deg_win ha.le hl] at hb
  linarith only [hb, gap_win A v ha hl hf hg x]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Body
