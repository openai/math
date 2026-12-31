module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Saturate
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.AxisAPI
import OAI.NumberTheory.Langlands.Degree.DegreeProfit

/-!
# Models arising from unary families
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section.Fam

open Filter Topology
open scoped ENNReal
open ENNReal (ofReal)

variable {D : DivSys} {F : Fam D} {i : Bool} {M : F.Model}
variable {x y : F.Generic}

/-- Unary models, viewed within binary models. Boundary saturation is by
the binary operation here. We show this is literally unary saturation. -/
def Model.OneDim (M : F.Model) (i : Bool) :=
  ∃ u, F.Straight i u ∧ F.Broad i u ∧ F.bd u = M.val

/-- Good binary cut with zero raw degree on the other axis. -/
structure Model.Balanced (M : F.Model) (i : Bool) (x : F.Generic) : Prop where
  good : F.Good x
  off : M.charge (!i) x = 0

lemma Straight.oneDim {u} (h : F.Straight i u) (k : F.Broad i u) :
    (Model.of u h.narrow.small k.large).OneDim i :=
  ⟨_, h, k, rfl⟩

lemma Straight.oneDim_val (h : F.Straight i M.val) (k : F.Broad i M.val) : M.OneDim i :=
  ⟨_, h, k, M.closed⟩

lemma free_oneDim (F : Fam D) (i) : F.free.OneDim i :=
  (F.straight_free i).oneDim_val (F.broad_free i)

lemma Pole.oneDim {p : D.pr} (h : Pole i p) : (F.line p.val).OneDim i :=
  h.straight.oneDim_val ((F.broad_free i).mono h.free_le_line)

namespace Model.OneDim

variable (h : M.OneDim i)
include h

lemma narrow : F.Narrow i M.val := by
  obtain ⟨u,t,-,e⟩ := h
  exact e ▸ t.narrow.bd

lemma broad : F.Broad i M.val := by
  obtain ⟨u,-,t,e⟩ := h
  exact e ▸ t.mono (F.le_bd u)

lemma bounds :
    ∃ p : D.pr, Pole i p ∧ F.line (-p : D) ≤ M ∧ M ≤ F.line p.val := by
  obtain ⟨p,hp,a⟩ := h.narrow
  obtain ⟨q,hq,b⟩ := h.broad
  obtain ⟨r, hr, f, g⟩ := hp.directed hq
  refine ⟨r, hr, (le_def ..).mpr ?_, a.trans (F.line_mono f)⟩
  rw [val_line, neg_neg]
  exact (F.scalar_anti g).trans b

variable [F.Sound] [BasicAPI] [AxisAPI]

lemma axis_off : M.axis (!i) = F.free.axis (!i) := by
  obtain ⟨p,g,l,u⟩ := h.bounds
  ext x
  have a (d : D) (e : D.deg d (!i) = 0) :
      (F.line d).axis (!i) x = F.free.axis (!i) x := by
    have t := F.ax.axis_twist d (F.line 0) (!i) x
    rw [F.basic.twist_line, e, zero_mul, add_zero, EReal.coe_zero, add_zero] at t
    exact t
  exact le_antisymm ((F.ax.axis_mono u _ x).trans_eq (a _ g.off))
    ((a (-p : D) (by simp [g.off])).symm.trans_le (F.ax.axis_mono l _ x))

lemma axis_nonpos (x) : M.axis (!i) x ≤ 0 := by
  rw [h.axis_off]
  simpa using F.ax.axis_upper (show F.free ≤ F.line 0 from le_rfl) (!i) x

lemma charges_off : M.charges (!i) = 0 := by
  rw [← F.ax.axis_total, h.axis_off, F.ax.axis_total, F.ax.charges_free]; rfl

lemma top : M.Balanced i ⊤ :=
  ⟨F.ax.good_top, by rw [← F.ax.charge_top, h.charges_off, EReal.coe_zero]⟩

lemma error :
    ∃ δ : ℝ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ a b,
      max b 0 * (M.charges i + a - δ a) ≤ (M.hilb ⊥ ⊤ (wp i a b)).toReal := by
  obtain ⟨u,t,k,e⟩ := h
  have le : u ≤ M.val := e ▸ F.le_bd _
  have l : F.beta i M.val u = 0 := (F.basic.le_bd_iff.mp e.symm.le).2 i
  refine ⟨fun a => (F.band i a M.val u).toReal, ?_, ?_⟩
  · simpa [l] using F.basic.tendsto_beta i M.small k.large
  intro a b
  have plus :
      (F.band i a M.val u).toReal + (F.band i a u ⊥).toReal =
      (F.band i a M.val ⊥).toReal := by
    rw [← ENNReal.toReal_add (F.basic.band_finite i a M.small _).ne
      (F.basic.band_finite i a t.narrow.small _).ne, (F.band _ _).add le bot_le]
  rw [F.ax.hilb_all]
  have price := (M.axis i).total_sub_le_profit (-a)
  rw [F.ax.axis_total, F.basic.rk_top, mul_one, sub_neg_eq_add,
    ← F.ax.band_profit, ← plus] at price
  refine le_trans ?_ (ENNReal.toReal_mono (M.small.finite ..).ne
    ((F.ell (wp i a b)).mono_left le (z := ⊥)))
  rw [t.exact, ENNReal.toReal_mul, ENNReal.toReal_ofReal']
  exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr price) (le_max_right ..)

end Model.OneDim

lemma Model.balanced_bot [F.Sound] [AxisAPI] (M : F.Model) (i) : M.Balanced i ⊥ :=
  ⟨F.ax.good_bot, F.ax.charge_bot ..⟩

namespace Model

variable [F.Sound] [BasicAPI] [AxisAPI]

lemma axis_finite_iff_free (M : F.Model) (i x) :
    M.axis i x ≠ ⊥ ↔ F.free.axis i x ≠ ⊥ := by
  obtain ⟨p,-,l,u⟩ := M.bounds
  have k (d : D) : (F.line d).axis i x ≠ ⊥ ↔ F.free.axis i x ≠ ⊥ := by
    have a := F.ax.axis_twist d (F.line 0) i x
    rw [F.basic.twist_line, add_zero] at a
    simp [a, -EReal.coe_mul]
  constructor
  · exact fun h => (k _).mp (ne_bot_of_le_ne_bot h (F.ax.axis_mono u i x))
  · exact fun h => ne_bot_of_le_ne_bot ((k _).mpr h) (F.ax.axis_mono l i x)

private lemma charge_eq_axis_of_le {M N : F.Model} (le : M ≤ N) (i) (h : F.Actual x) :
    M.charge i x = M.axis i x ↔ N.charge i x = N.axis i x := by
  have f := F.basic.beta_finite i (N.small.mono (inf_le_left (b := F.rep x))) M.large
  rw [F.ax.axis_change le i h, F.ax.charge_change le i h]
  generalize (F.beta i (N.val ⊓ F.rep x) M.val) = d at *
  have e : (d : EReal) ≠ ⊤ := by simpa using f.ne
  rw [← EReal.coe_toReal e (by simp)]
  generalize (d : EReal).toReal = b
  exact ⟨fun g => by rw [g], fun g => by
    simpa only [EReal.add_sub_cancel_right] using congrArg (· - (b : EReal)) g⟩

lemma charge_eq_axis_iff_free (M : F.Model) (i) (h : F.Actual x) :
    M.charge i x = M.axis i x ↔ F.free.charge i x = F.free.axis i x :=
  (charge_eq_axis_of_le le_sup_left i h).trans (charge_eq_axis_of_le le_sup_right i h).symm

end Model

end OAI.NumberTheory.Langlands.BlochKato.Section.Fam
