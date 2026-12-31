module

public import OAI.NumberTheory.Langlands.BlochKato.S7.Radial
public import OAI.NumberTheory.Langlands.BlochKato.S7.OneSided
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.AxisAPI
import OAI.NumberTheory.Langlands.BlochKato.Section.Sections

/-!
# Shielding prefix section lengths by suffix energy

From raw-ray RR on suffix, even if its residual tends to -∞.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.S7

open Joint Section Fam
open scoped NNReal ENNReal

section

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
  (W : Sheet L)

/-- Once past a side with saturated axis profit, residual can't increase
during motion in the transverse direction. -/
private lemma side (i) {x y z} (paid : W.seats ⊥ i x y ≠ ∞)
    (high : ∀ t, W.S.good t → (W.lot i).ask x t ≤ (W.lot i).ask x ⊤)
    (h : y ≤ z) :
    W.seats ⊥ i x z ≠ ∞ ∧ W.R i x z ≤ W.R i x y := by
  have n := sub_nonneg.mpr h
  have e := W.step ⊥ i x z le_rfl n (c := (z-y)*(W.lot i).ask x ⊤) (by
    intro t ht _
    rw [zero_mul, add_zero]
    exact mul_le_mul_of_nonneg_left (high t ht.good) n)
  rw [sub_zero, sub_sub_cancel] at e
  have f := ENNReal.add_ne_top.mpr (And.intro paid
    (@ENNReal.ofReal_ne_top ((z-y)*(W.lot i).ask x ⊤)))
  refine ⟨ne_top_of_le_ne_top f e, ?_⟩
  have nn := ((W.lot i).ask_bot x).ge.trans (high ⊥ W.S.bot)
  have le := ENNReal.toReal_mono f e
  rw [ENNReal.toReal_add paid ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (mul_nonneg n nn), Lot.ask, ← Lot.total] at le
  unfold Sheet.R Sheet.H
  linarith only [le]

private lemma quarter {l} (hl : 0 < l) (f : (W.D l hl).call.Finite)
    {t} (nt : 0 ≤ t) {x y} (hx : t ≤ x) (hy : l*t ≤ y)
    (high : ∀ t', W.S.good t' → (W.lot false).ask t t' ≤ (W.lot false).ask t ⊤)
    (high' : ∀ t', W.S.good t' → (W.lot true).ask y t' ≤ (W.lot true).ask y ⊤) :
    W.seats ⊥ false x y ≠ ∞ ∧ W.R false x y ≤ (W.D l hl).call.E / (4*l) := by
  have p := (W.crosses hl 0).finite f t
  have e := (W.crosses hl 0).upper f nt
  rw [Sheet.line,add_zero,sub_zero] at p
  rw [W.residual] at e
  simp only [add_zero,sub_zero,zero_mul,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,mul_zero] at e
  obtain ⟨p',e'⟩ := side W false p high hy
  rw [W.symm] at p'
  obtain ⟨p'',e''⟩ := side W true p' high' hx
  rw [W.symm, W.R_flip]
  refine ⟨p'', e''.trans ?_⟩
  rw [W.R_flip]
  exact e'.trans e

end

variable {D : DivSys} {F : Fam D}

lemma resid_subadd (M : F.Model) {x y z} (h : x ≤ y) (k : y ≤ z) (w) :
    M.resid x z w ≤ M.resid x y w + M.resid y z w := by
  have e : -M.poly x z w = -M.poly x y w + -M.poly y z w := by
    unfold Model.poly polar Model.chargesOn; ring
  simp only [Model.resid, sub_eq_add_neg, ← EReal.coe_neg, e, EReal.coe_add]
  rw [add_add_add_comm (M.hilb x y w : EReal), ← EReal.coe_ennreal_add]
  gcongr
  exact_mod_cast M.hilb_subadd h k w

variable [F.Sound] [AxisAPI] {x : F.Generic}
variable {P : Page x ⊤} {W : Sheet (RankIcc P.le)} {d : D}

private lemma high (s : P.Stages W) (h : F.line d ≤ P.M)
    (i) {t} (ht : -D.deg d i ≤ t) (z) (g : W.S.good z) :
    (W.lot i).ask t z ≤ (W.lot i).ask t ⊤ := by
  have ok : F.Good z.val := ((s.axis i).good z).mp g
  rw [(s.axis i).ask, (s.axis i).ask]
  change (P.M.charge i z.val).toReal - _ + _ ≤
    (P.M.charge i ⊤).toReal - _ + t * (rk (⊤:F.Generic) - _)
  rw [← F.ax.charge_top, EReal.toReal_coe, F.rk_top]
  have le := EReal.coe_le_coe_iff.mp ((F.ax.good_charge P.M i ok).le.trans
    ((F.ax.charge_le_axis P.M i ok.1).trans (F.ax.axis_upper' h _ _)))
  have n := sub_nonneg.mpr ((rk_mono (le_top (a := z.val))).trans F.rk_top.le)
  linarith only [le, mul_le_mul_of_nonneg_right ht n]

variable {a b : ℝ≥0}

private lemma tail (s : P.Stages W) (h : F.line d ≤ P.M)
    (ha : 0 < a) (hb : 0 < b) {U : ℝ≥0}
    (u : suffixEnergy P.M a b x ≤ U)
    {t} (nt : 0 ≤ t) (i : -D.deg d false ≤ t)
    {w} (m : -D.deg d ≤ w) (p : t ≤ w false) (q : (a/b : ℝ≥0) * t ≤ w true) :
    P.resid w ≤ ↑((U:ℝ)/(4*a*b)) := by
  have l := NNReal.coe_pos.mpr (div_pos ha hb)
  have f := (radial s ha hb).1.ge.trans u
  obtain ⟨g,e⟩ := normalized s ha hb (f.trans_lt ENNReal.coe_lt_top).ne
  obtain ⟨k,r⟩ := quarter W l (by unfold Call.Finite; rw [s.square (div_pos ha hb)]; exact g)
    nt p q (high s h _ i) (high s h _ (m true))
  have j : wp false (w false) (w true) = w := by funext i; cases i <;> rfl
  rw [s.seats, j] at k
  rw [s.residue_of w (lt_top_iff_ne_top.mpr k), EReal.coe_le_coe_iff]
  rw [Call.E, s.square (div_pos ha hb), e] at r
  refine r.trans (div_le_div_of_nonneg_right ?_ (by positivity))
  simpa using ENNReal.toReal_mono ENNReal.coe_ne_top f

/-- One-sided recovery using raw RR. -/
theorem recovery_of_stage
    (stage : ∀ {x y : F.Generic} (P : Page x y), ∃ W, P.Stages W)
    {M : F.Model} (hm : M.FiniteChi) (ha : 0 < a) (hb : 0 < b) :
    Recovery M a b := by
  apply Shield.recovery
  obtain ⟨d,h⟩ : ∃ d : D, F.line d ≤ M := by
    obtain ⟨_,_,h,_⟩ := M.bounds; exact ⟨_,h⟩
  intro U
  let t := max (-D.deg d false) 0
  let v := wp false t ((a/b : ℝ≥0) * t)
  refine ⟨-D.deg d ⊔ v, M.chi.toReal - U/(4*a*b), fun x g u w hw => ?_⟩
  obtain ⟨m,p⟩ := sup_le_iff.mp hw
  obtain ⟨W,s⟩ := stage ⟨M,le_top,g,F.ax.good_top⟩
  have k : M.resid x ⊤ w ≤ ↑((U:ℝ)/(4*a*b)) :=
    tail s h ha hb u (t := t) (le_max_right ..) (le_max_left ..) m (p false) (p true)
  have r := (F.ax.chi_le h m).trans ((resid_subadd M bot_le le_top w).trans (add_le_add le_rfl k))
  rw [← EReal.coe_toReal (F.ax.chi_ne_top M) hm, Model.resid,
      ← EReal.coe_ennreal_toReal (pref_fin M x w), ← EReal.coe_sub,
      ← EReal.coe_add, EReal.coe_le_coe_iff] at r
  linarith only [r]

end OAI.NumberTheory.Langlands.BlochKato.S7
