module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.UnaryModel
import OAI.NumberTheory.Langlands.BlochKato.Joint.Page.Low

/-!
# No two-width deficit on balanced cuts of a unary model
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section.Fam

open Filter Topology
open scoped ENNReal
open ENNReal (ofReal)

variable {D : DivSys} {F : Fam D} {i : Bool} {M : F.Model}
variable {x y : F.Generic}
variable [F.Sound] [BasicAPI] [AxisAPI]

namespace Model.OneDim

open Joint

variable (h : M.OneDim i)
include h

private lemma low (hx : M.Balanced i x) (hy : M.Balanced i y) (xy : x ≤ y) :
    (⟨M, xy, hx.good, hy.good⟩ : Page x y).Low (!i) := by
  intro z g
  change F.Good z.val at g
  change (M.charge (!i) z.val).toReal - (M.charge (!i) x).toReal ≤ 0
  rw [hx.off, EReal.toReal_zero, sub_zero]
  exact EReal.toReal_nonpos ((F.ax.charge_le_axis _ _ g.1).trans (h.axis_nonpos _))

lemma upper (hx : M.Balanced i x) (hy : M.Balanced i y) (xy : x ≤ y) (a b c : ℝ)
    (he : ∀ z, x ≤ z → z ≤ y → F.Good z →
      (M.charge i z).toReal - (M.charge i x).toReal + a * (rk z - rk x) ≤ c) :
    M.hilb x y (wp i a b) ≤ ofReal (max b 0 * c) := by
  have k := (h.low hx hy xy).bound b a
  rw [wp_flip, Bool.not_not] at k
  refine k.trans (ENNReal.ofReal_le_ofReal <|
    mul_le_mul_of_nonneg_left (Lot.call_le _ ?_) (le_max_right b 0))
  intro z g
  rw [Lot.ask, RankIcc.rk_eq]
  exact he _ z.lower z.upper g

lemma prefix_exact (hx : M.Balanced i x) (a) :
    ∃ c ≥ (M.charge i x).toReal + a * rk x, ∀ b,
      (F.ell (wp i a b) (M.val ⊓ F.rep x) ⊥).toReal = max b 0 * c := by
  let P : Page ⊥ x := ⟨M, bot_le, F.ax.good_bot, hx.good⟩
  let Q : Page x ⊤ := ⟨M, le_top, hx.good, F.ax.good_top⟩
  have p : P.Low (!i) := h.low (M.balanced_bot i) hx _
  have q : Q.Low (!i) := h.low hx h.top _
  let C := (P.lot i).call.A
  let D' := (Q.lot i).call.A
  have e : (P.lot i).call.total = (M.charge i x).toReal := by
    change (M.charge i x).toReal - (M.charge i ⊥).toReal = _
    rw [F.ax.charge_bot, EReal.toReal_zero, sub_zero]
  have f : (Q.lot i).call.total = M.charges i - (M.charge i x).toReal := rfl
  have r : rk (⊤ : RankIcc P.le) = rk x := by rw [RankIcc.rk_eq, rk_bot, sub_zero]; rfl
  have s : rk (⊤ : RankIcc Q.le) = 1 - rk x := by
    rw [RankIcc.rk_eq, RankIcc.val_top, F.basic.rk_top]
  refine ⟨C a, ?_, fun b => ?_⟩
  · rw [← e, ← r]
    exact (P.lot i).test _ P.house.top
  rw [← F.ax.sect_bot, ← F.basic.rep_bot]
  let deficit t := max b 0 * C t - (M.hilb ⊥ x (wp i t b)).toReal
  suffices deficit a = 0 from (sub_eq_zero.mp this).symm
  apply le_antisymm
  swap
  · have k := p.ratio b a
    rw [wp_flip, Bool.not_not] at k
    exact sub_nonneg.mpr k
  obtain ⟨δ, tδ, lower⟩ := h.error
  have c : Tendsto (fun t => max b 0 * (C t + D' t - (M.charges i + t - δ t)))
      atTop (𝓝 0) := by
    have t := (((P.lot i).call.put_lim.add (Q.lot i).call.put_lim).add tδ).const_mul (max b 0)
    simp only [e, f, r, s, add_zero, mul_zero] at t
    refine t.congr (fun t => ?_)
    dsimp [C, D']
    ring
  apply ge_of_tendsto c
  filter_upwards [eventually_ge_atTop a] with t at'
  have m : Monotone deficit := by
    have k := p.monotone b
    simp only [wp_flip, Bool.not_not] at k
    exact k
  refine (m at').trans ?_
  have kt := q.ratio b t
  rw [wp_flip, Bool.not_not] at kt
  let w := wp i t b
  change (M.hilb x ⊤ w).toReal ≤ max b 0 * D' t at kt
  have fx : M.hilb ⊥ x w ≠ ⊤ := (p.finite w).ne
  have fy : M.hilb x ⊤ w ≠ ⊤ := (q.finite w).ne
  have k := (lower t b).trans (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨fx, fy⟩)
    (M.hilb_subadd bot_le le_top w))
  rw [ENNReal.toReal_add fx fy] at k
  unfold deficit
  linarith only [k, kt]

lemma affine (hx : M.Balanced i x) (a b) :
    max b 0 * ((M.charge i x).toReal + a * rk x) ≤
    (F.ell (wp i a b) (M.val ⊓ F.rep x) ⊥).toReal := by
  obtain ⟨_, c, e⟩ := h.prefix_exact hx a
  rw [e]
  exact mul_le_mul_of_nonneg_left c (le_max_right ..)

lemma straight_prefix (hx : M.Balanced i x) :
    F.Straight i (M.val ⊓ F.rep x) := by
  have n := h.narrow.mono (inf_le_left (b := F.rep x))
  refine ⟨n, fun a b => ?_⟩
  obtain ⟨_, -, e⟩ := h.prefix_exact hx a
  rw [← ENNReal.toReal_eq_toReal_iff' (n.small.finite ..).ne
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (n.small.finite ..).ne),
    e, ENNReal.toReal_mul, e, ENNReal.toReal_ofReal', max_eq_left zero_le_one, one_mul]

lemma straight : F.Straight i M.val := by simpa using h.straight_prefix h.top

private lemma polynomial (a b) :
    M.resid ⊥ ⊤ (wp i a b) =
    ↑((F.ell (wp i a b) M.val ⊥).toReal - b * (M.charges i + a)) := by
  rw [F.ax.resid_all]
  congr 2
  unfold quad polar
  have k := h.charges_off
  cases i <;> simp only [Bool.not_false, Bool.not_true] at k <;> simp [k, wp] <;> ring

lemma chi : M.chi = 0 := by
  apply le_antisymm
  · obtain ⟨p, hp, l, -⟩ := h.bounds
    refine (F.ax.chi_le l (w := wp i (D.deg p i) 0)
      (width_le i (by simp) (by simp [hp.off]))).trans ?_
    rw [h.polynomial, h.straight.scale]
    simp
  · apply ge_of_tendsto (F.ax.chi_limit M)
    filter_upwards [eventually_ge_atTop 0] with w hw
    rw [← wp_eta i w, h.polynomial, EReal.coe_nonneg, sub_nonneg]
    have t := h.affine h.top (w i) (w (!i))
    rwa [F.basic.rk_top, mul_one, rep_top, inf_top_eq,
      max_eq_left (show 0 ≤ w (!i) from hw _)] at t

end Model.OneDim

lemma Straight.bd_broad {u} (h : F.Straight i u) (k : F.Broad i u) :
    F.Straight i (F.bd u) :=
  (h.oneDim k).straight

end OAI.NumberTheory.Langlands.BlochKato.Section.Fam
