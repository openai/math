module

public import OAI.NumberTheory.Langlands.Degree.EnergyAPI

/-!
# Raw tests and rank relaxation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Raw

open MeasureTheory
open scoped ENNReal

/-- Charges finite on a prescribed domain (values elsewhere ignored). -/
structure Tablet (L : Type) where
  good : L → Prop
  bill : L → ℝ

namespace Tablet

variable {L : Type} [CompleteLattice L] [Ranked L] (T : Tablet L)

/-- Tests use only the good domain. Convention of §S6: argument t is
the **negative** strike. -/
def ask (x : L) (t : ℝ) (z : L) := T.bill z - T.bill x + t * (rk z - rk x)

def call (x y : L) (t : ℝ) :=
  sSup ((T.ask x t) '' {z | T.good z ∧ x ≤ z ∧ z ≤ y})

/-- Raw energy as in §S6, both tails written on the positive axis. -/
def energy (x y : L) : ℝ≥0∞ :=
  2 * ∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal (T.call x y (-t) + (T.call x y t - T.ask x t y))

def Grid {n} (A : FlagChain L n) :=
  (∀ k, T.good (A.cut k)) ∧ ∀ i, T.energy (A.lo i) (A.hi i) < ∞

structure Seal (D : Degree L) (x : L) : Prop where
  good : T.good x
  eq : D x = T.bill x

/-- A relaxed cell recovers the raw maximizers, bills and energy. At any
price the HN upper level set is the rank-limit of good tests approaching
the raw maximum. It is largest in the strong sense of §S6:
for *all* near-maximizers the rank outside it vanishes. This pins down
the cut uniquely, hence suffices to identify joint score laws too. -/
structure FaithfulCell [CutOK L] (D : Degree L) {x y : L} (h : x ≤ y) : Prop where
  left : T.Seal D x
  right : T.Seal D y
  call (t) : IsLUB ((T.ask x t) '' {z | T.good z ∧ x ≤ z ∧ z ≤ y}) ((D.slice' h).profit (-t))
  reaches (t) {ε : ℝ} (hε : 0 < ε) :
    ∃ z, T.good z ∧ x ≤ z ∧ z ≤ y ∧
      rdist z ((D.slice' h).hn.ge (-t)).val < ε ∧ T.call x y t - ε < T.ask x t z
  largest (t) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ z, T.good z → x ≤ z → z ≤ y → T.call x y t - δ < T.ask x t z →
      gap z ((D.slice' h).hn.ge (-t)).val < ε
  energy : T.energy x y = D.sliceEnergy h

structure Fits (D : Degree L) : Prop where
  sup {x y} : T.good x → T.good y → T.good (x ⊔ y)
  inf {x y} : T.good x → T.good y → T.good (x ⊓ y)
  super {x y} : T.good x → T.good y → T.bill x + T.bill y ≤ T.bill (x ⊔ y) + T.bill (x ⊓ y)
  le {x} : T.good x → ↑(T.bill x) ≤ D x
  approx {x} : D x ≠ ⊥ → ∀ {ε : ℝ}, 0 < ε →
    ∃ y, T.good y ∧ rdist y x < ε ∧ (D x).toReal - ε < T.bill y

variable {T} {D : Degree L} {x y : L}

lemma Seal.finite (hx : T.Seal D x) : D x ≠ ⊥ := by simp [hx.eq]

lemma Seal.real (hx : T.Seal D x) : (D x).toReal = T.bill x := by simp [hx.eq]

lemma Fits.finite (h : T.Fits D) (hx : T.good x) : D x ≠ ⊥ :=
  ((EReal.bot_lt_coe _).trans_le (h.le hx)).ne'

lemma Fits.near (h : T.Fits D) (hx : T.Seal D x) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ y, T.good y → rdist y x < δ → T.bill y < T.bill x + ε := by
  let := Ranked.metricSpace L
  obtain ⟨δ,hd,w⟩ := Metric.eventually_nhds_iff.mp
    (D.upperSemicontinuous x _ (show D x < ↑(T.bill x + ε) by rw [hx.eq, EReal.coe_lt_coe_iff]; linarith))
  exact ⟨δ, hd, fun _ hy e => EReal.coe_lt_coe_iff.mp ((h.le hy).trans_lt (w e))⟩

lemma Fits.clip (h : T.Fits D) (hx : T.Seal D x) (hy : T.Seal D y)
    {w} (wf : D w ≠ ⊥) (xw : x ≤ w) (wy : w ≤ y) {ε : ℝ} (hε : 0 < ε) :
    ∃ z, T.good z ∧ x ≤ z ∧ z ≤ y ∧ rdist z w < ε ∧ (D w).toReal - ε < T.bill z := by
  obtain ⟨a,ha,wa⟩ := h.near hx (show 0 < ε/3 by positivity)
  obtain ⟨b,hb,wb⟩ := h.near hy (show 0 < ε/3 by positivity)
  obtain ⟨z,hz,d,e⟩ := h.approx wf (show 0 < min (min a b) (ε/3) by positivity)
  simp only [lt_min_iff] at d
  have m := rdist_sup_add_rdist_inf x z x w
  rw [sup_eq_right.mpr xw, inf_eq_left.mpr xw, rdist_self] at m
  have n := rdist_sup_add_rdist_inf (x ⊔ z) y w y
  rw [sup_eq_right.mpr wy, inf_eq_left.mpr wy, rdist_self] at n
  have := rdist_nonneg (x ⊓ z) x
  have := rdist_nonneg ((x ⊔ z) ⊔ y) y
  have := rdist_nonneg ((x ⊔ z) ⊓ y) w
  have u := h.sup hx.good hz
  refine ⟨_, h.inf u hy.good, le_inf le_sup_left (xw.trans wy), inf_le_right, by linarith, ?_⟩
  linarith [wa _ (h.inf hx.good hz) (by linarith),
    wb _ (h.sup u hy.good) (by linarith), h.super hx.good hz, h.super u hy.good,
    min_le_right (min a b) (ε/3)]

end Tablet

end OAI.NumberTheory.Langlands.BlochKato.Raw
