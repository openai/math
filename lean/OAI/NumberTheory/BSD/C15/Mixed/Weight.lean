module

public import OAI.NumberTheory.BSD.C15.Mixed.Packet
public import OAI.NumberTheory.BSD.C13.Change.Weight
public import OAI.NumberTheory.BSD.C06.Lex.Length
import OAI.NumberTheory.BSD.Cat.Neutral.Semistable
import OAI.NumberTheory.BSD.C03.Slope.Law
import OAI.NumberTheory.BSD.AG.FMat.Det
import OAI.NumberTheory.BSD.AG.FMat.Spectral
import OAI.NumberTheory.BSD.C13.Frame.Good
import OAI.NumberTheory.BSD.C13.Light.Blind
import OAI.NumberTheory.BSD.C15.Mixed.ShapeAPI

public section

set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Mixed.Bank

open AC ShaFiniteness Stage

variable {X : Case} {S : ArithSys} (F : Bank X S)
variable {z u : Scope} {s : Shape} {a : Axis → ℚ} {p : Axis → MarkRow} {m n R : Width}
variable {b : Pair} {i : Axis} {w : ℚ}

private lemma det_diag_re {J : Scope} (D : Split J) (a : Axis → ℚ) :
    ((D.diag a).det D.m).re = D.vol a := by
  have : (D.diag a).det D.m = ↑(D.vol a) := by
    rw [D.diag_eq, FMat.det_diag, Split.vol]
    push_cast
    rfl
  rw [this, Complex.ofReal_re]

private lemma neutral_zero_rank {A : AC} (B : A.Bundle) (h : B.rank = 0) : B.Neutral := by
  have z : (⊥ : B.Cut) = ⊤ := by
    apply HeckeWeil.AR.eq_of_len_eq bot_le
    rw [Obj.Cut.len_bot, Obj.len_top]
    exact h.symm
  apply B.neutral_iff.mpr
  constructor
  · exact WithBot.coe_eq_coe.mp (B.deg_top.symm.trans (by rw [← z, B.deg_bot]; rfl))
  · intro U
    have bot : U = ⊥ := bot_unique (z.symm ▸ le_top)
    rw [bot, B.deg_bot]

section weights
open scoped ComplexOrder

variable [PureAPI]

lemma good_of_split (h : Frame z u) {W : Width} (hw : h.split.pos W) :
    (F.moduleOn z u).Good W :=
  F.good ((Frame.split_pos (s := ⟨z, u, W⟩) h).mp hw)

lemma rank_pure (h : s.Pure m n) :
    (F.obj s).rank = (Horiz.obj S.coord X.E s.z m).rank := by
  rw [(F.pureIso h).rank_eq, Bundle.rank_tens, F.aux_rank h.unif_u h.nu, mul_one]

lemma rank_eq_plain [LexLength] (h : s.Valid) :
    (F.obj s).rank = (Horiz.obj S.coord X.E s.z s.marker).rank := by
  let t : Shape := ⟨s.z, s.u, s.marker⟩
  have hp : t.Pure s.marker 0 := ⟨h.toFrame, h.mark, .zero, (add_zero _).symm⟩
  refine Eq.trans ?_ (F.rank_pure (s := t) hp)
  refine (F.moduleOn _ _).gen.blind_of_good h.split
    (fun _ e => (F.good_of_split h.toFrame e).gen) h.valid hp.valid.valid ?_
  rw [h.split_mm]
  exact (h.split.mm_of_m h.mark.2).symm

variable [Horiz.PlainAPI]

lemma semi_pure (h : s.Pure m n) : (F.obj s).Semistable (energy X n) := by
  apply (F.pureIso h).semistable_iff.mpr
  rw [← zero_add (energy X n)]
  exact Bundle.Semistable.tens_add
    ((Horiz.plainLaws ..).neutral ⟨⟨_, h.unif_z⟩, h.mz⟩)
    (F.aux_stable h.unif_u h.nu)

variable [LexLength]

lemma rank_eq_det (h : s.Good) : (F.obj s).rank = (s.marker.det s.z).re :=
  (F.rank_eq_plain h.toValid).trans ((Horiz.plainLaws ..).rank ⟨⟨⟨_, h.unif_z⟩, h.mark⟩, h.pd⟩)

lemma rank_zero_of_not_good (h : s.Valid) (hn : ¬ s.Good) : (F.obj s).rank = 0 :=
  (F.rank_eq_plain h).trans ((Horiz.plainLaws ..).rank_zero
    ⟨⟨_, h.unif_z⟩, h.mark⟩ fun hp => hn ⟨h, hp⟩)

lemma rank_pos (h : s.Good) : 0 < (F.obj s).rank :=
  (F.rank_eq_det h).symm ▸ h.pd.det_pos.1

lemma rank_unary_le_zero (h : s.Unary i w) (hw : w ≤ 0) : (F.obj s).rank = 0 :=
  F.rank_zero_of_not_good h.toValid (fun g => hw.not_gt (h.good_iff.mp g))

lemma rank_unary (h : s.Unary i w) (hw : 0 ≤ w) : (F.obj s).rank = w := by
  rcases hw.eq_or_lt with rfl | hp
  · rw [F.rank_unary_le_zero h le_rfl, Rat.cast_zero]
  rw [F.rank_eq_det (h.good hp), h.axis, FMat.det_singleton, h.diag]
  simp

lemma rank_unary_eq_max (h : s.Unary i w) : (F.obj s).rank = max (w : ℝ) 0 := by
  rcases le_total 0 w with hw | hw
  · rw [F.rank_unary h hw, max_eq_left (by exact_mod_cast hw)]
  · rw [F.rank_unary_le_zero h hw, max_eq_right (by exact_mod_cast hw)]

lemma rank_line (h : b.Valid) (c : ℚ) (hw : 0 ≤ w) :
    (F.obj (b.line c w)).rank = w :=
  F.rank_unary (h.unary c w) hw

lemma rank_center (h : s.Center a p R) : (F.obj s).rank = h.split.vol a := by
  rw [F.rank_eq_det h.good, ← h.split_mm, h.split_center, map_add, h.centers.mm,
    h.split.mm_of_u h.aux'.2, add_zero]
  exact det_diag_re ..

lemma rank_center' (h : s.Center a p R) : (F.obj s).rank = ∏ i ∈ s.z, (a i : ℝ) :=
  F.rank_center h

section

variable (h : Frame z u)

lemma rank_diag_add (ha : h.split.Positive a) (hR : GoodWidthIn h.split.u R) :
    ((F.moduleOn z u).eval (h.split.diag a + R)).rank = h.split.vol a :=
  F.rank_center (Frame.center (s := ⟨z, u, h.split.diag a + R⟩)
    h ha h.split.centers_zero (by simpa using hR) (by rw [h.split.center_zero]))

lemma rank_diag (ha : h.split.Positive a) :
    ((F.moduleOn z u).eval (h.split.diag a)).rank = h.split.vol a := by
  simpa using F.rank_diag_add h ha .zero

omit [LexLength] in
lemma semi_diag_add (a : Axis → ℚ) (hR : GoodWidthIn h.split.u R) :
    ((F.moduleOn z u).eval (h.split.diag a + R)).Semistable (energy X R) :=
  F.semi_pure (s := ⟨z, u, h.split.diag a + R⟩)
    ⟨h, h.split.good_diag_m a, by simpa using hR, rfl⟩

omit [LexLength] in
lemma neutral_diag (a : Axis → ℚ) :
    ((F.moduleOn z u).eval (h.split.diag a)).Neutral := by
  unfold Bundle.Neutral
  simpa using F.semi_diag_add h a .zero

lemma weighed : C13.Weighed h.split (F.moduleOn z u) (energy X) where
  good := F.good_of_split h
  rank_diag ha := by
    rw [F.rank_diag h ha, F.rank_diag h h.split.positive_one, h.split.vol_one, one_mul]
  mass_diag ha hR := by
    rw [(F.semi_diag_add h _ hR).mass_eq, F.rank_diag_add h ha hR,
      (F.neutral_diag h 1).mass_zero, F.rank_diag h h.split.positive_one,
      h.split.vol_one, one_mul, zero_add]

end

variable [C13.CenterLaw]

lemma semi_center (h : s.Center a p R) : (F.obj s).Semistable (energy X R) := by
  change ((F.moduleOn s.z s.u).eval s.w).Semistable _
  rw [h.split_center]
  exact (F.weighed h.toFrame).semi_center h.positive h.centers h.aux'
    (F.semi_diag_add _ _ h.aux')

lemma neutral_center (h : s.Center a p 0) : (F.obj s).Neutral := by
  unfold Bundle.Neutral
  simpa using F.semi_center h

lemma neutral_line (h : b.Valid) (c w : ℚ) : (F.obj (b.line c w)).Neutral := by
  rcases lt_or_ge 0 w with hw | hw
  · exact F.neutral_center (h.center c hw)
  · exact neutral_zero_rank _ (F.rank_unary_le_zero (h.unary c w) hw)

end weights

/-!
## Packet continuity

For `J_rat`, at positive rational depth h compare n times the length gap
to depth h - h / n. The latter uses n times a rank increment under a
square step and so is bounded
by the rank increment all the way back to zero depth (convexity).
No determinant analysis at the positivity boundary is needed.
-/

open HeckeWeil.AR FMat
open scoped HeckeWeil.AR.DualLen

variable [LexLength]
variable {v : MarkRow} {h : ℚ}

/-- Archimedean estimate on sequences of secant increments. -/
private lemma secant (hs : s.Valid) (hv : GoodRowIn s.z .E v) (hh : 0 < h)
    (n : ℕ) (hn : 0 < n) :
    n * ((F.obj (s.dec ((h - h / n) • outer v))).rank - (F.obj (s.dec (h • outer v))).rank) ≤
    (F.obj s).rank - (F.obj (s.dec (h • outer v))).rank := by
  have hx := (hs.dec_z (hs.outer_z hv h)).valid
  have hstep := EStep.smul_outer (hv.mono s.sub_z) (q := h / n) (by positivity)
  have ineq := (F.moduleOn s.z s.u).gen.wideConvex_vol.nsmul hx hstep n
  rw [Shape.dec_w, sub_add_eq_add_sub, ← sub_sub_eq_add_sub, ← sub_smul,
    ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_div_cancel₀ _ (by positivity),
    sub_add_cancel] at ineq
  exact ineq

variable [ShortAPI]

lemma J_rat [MulAPI] [Horiz.TorsAPI] (hs : s.Valid) (hv : Horiz.WallRow s.z .E v)
    (P : Dyad) (h : ℚ) :
    F.J s v P h = F.j s v P h := by
  apply eq_of_len
  · exact F.J_le_j hs hv le_rfl
  rcases le_or_gt h 0 with hh | hh
  · rcases hh.eq_or_lt with rfl | hh
    · rw [F.j_zero hs]
      exact len_mono bot_le
    · rw [F.j_neg hh]
      exact len_mono bot_le
  refine C13.secular_le
    (c := (F.obj s).rank - (F.obj (s.dec (h • outer v))).rank) fun n hn => ?_
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    (secant F hs (hv.good hs.unif_z.2) hh n hn)
  have h₀ : 0 ≤ h - h / (n : ℚ) :=
    sub_nonneg.mpr (div_le_self hh.le (by exact_mod_cast hn))
  have hlt : h - h / (n : ℚ) < h := sub_lt_self _ (by positivity)
  have hle : F.j s v P (h - h / n) ≤ F.J s v P h :=
    F.j_le_J (by exact_mod_cast hlt)
  refine le_trans (sub_le_sub_left (len_mono hle) _) ?_
  rw [F.len_j hs hv P hh.le, F.len_j hs hv P h₀, sub_sub_sub_cancel_left]

variable [Horiz.PlainAPI] [PureAPI]

lemma len_j_unary (hs : s.Unary i w) (P : Dyad) (hw : 0 ≤ w) (hh : 0 ≤ h) :
    len (F.j s i.row P h) = min (w : ℝ) (h : ℝ) := by
  rw [F.len_j hs.toValid (.axis' hs.mem hs.color) P hh, F.rank_unary hs hw,
    F.rank_unary_eq_max (hs.dec h), Rat.cast_sub, sub_sup, sub_sub_cancel, sub_zero, min_comm]

lemma len_J_unary [MulAPI] [Horiz.TorsAPI] (hs : s.Unary i w) (P : Dyad)
    (hw : 0 ≤ w) {r : ℝ} (hr : 0 ≤ r) :
    len (F.J s i.row P r) = min (w : ℝ) r := by
  have eq (k : ℚ) (hk : 0 ≤ k) : len (F.J s i.row P k) = min (w : ℝ) k := by
    rw [F.J_rat hs.toValid (.axis' hs.mem hs.color), F.len_j_unary hs P hw hk]
  apply le_antisymm
  · refine le_min ?_ ?_
    · exact (F.J s i.row P r).len_le_vol.trans_eq (F.rank_unary hs hw)
    by_contra! lt
    obtain ⟨k, hk, hlt⟩ := exists_rat_btwn lt
    apply hlt.not_ge
    exact (len_mono (F.J_mono hk.le)).trans ((eq k (by exact_mod_cast hr.trans hk.le)).le.trans
      (min_le_right ..))
  by_contra! lt
  obtain ⟨k, hlt, hk⟩ := exists_rat_btwn lt
  apply hlt.not_ge
  exact le_trans (le_min (le_of_lt (hk.trans_le (min_le_left ..))) le_rfl)
    ((eq k (by exact_mod_cast (len_nonneg _).trans hlt.le)).symm.le.trans
      (len_mono (F.J_mono (hk.trans_le (min_le_right ..)).le)))

end OAI.NumberTheory.BSD.Mixed.Bank
