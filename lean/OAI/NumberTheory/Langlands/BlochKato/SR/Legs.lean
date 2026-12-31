module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Parcel
import OAI.Probability.Langlands.Cov.Dual
import OAI.NumberTheory.Langlands.CAT0Basic

/-! # Chart moves -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Probability.Langlands

variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev FullCov (ι : Type) := Cov.Point (FullIx ι)

variable {G : Ground}

namespace Ports

variable (p : Ports ι G)

/-- At covariance Q. -/
def atCov (x : G.X) (Q : FullCov ι) := p.ins x Q⁻¹

lemma at_sq (x : G.X) (Q V) :
    dist (p.atCov x Q) (p.atCov x V) ^ 2 = dist Q V ^ 2 / Fintype.card ι := by
  rw [atCov, atCov, p.chart, Cov.dist_inv, dist_self, pow_two, zero_mul, zero_add]

lemma at_line (x : G.X) (Q V) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    p.atCov x (Cov.line Q V t) = interp (p.atCov x Q) (p.atCov x V) t := by
  apply eq_interp ht ht'
  all_goals
    apply le_of_sq_le_sq _ (by positivity)
    apply le_of_eq
    rw [mul_pow, p.at_sq, p.at_sq]
  · have := Cov.dist_line Q V t 0
    rw [Cov.line_zero, sub_zero, abs_of_nonneg ht] at this
    rw [this]
    ring
  · have := Cov.dist_line Q V t 1
    rw [Cov.line_one, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht')] at this
    rw [this]
    ring


variable [Nonempty ι]

lemma at_dist_le (x : G.X) (Q V) :
    dist (p.atCov x Q) (p.atCov x V) ≤ dist Q V := by
  apply le_of_sq_le_sq _ (Cov.Point.dist_nonneg ..)
  rw [p.at_sq]
  exact div_le_self (sq_nonneg _) (by exact_mod_cast Fintype.card_pos)

end Ports

lemma Spectrum.row_rank (R : Spectrum ι) (z : R.Time) : (R.row z).rank = Fintype.card ι := by
  have e : R.row z * secondCol ι = 1 := by
    simp [row, secondCol, Matrix.fromCols_mul_fromRows]
  apply le_antisymm (Matrix.rank_le_card_height _)
  rw [← Matrix.rank_one (R := ℂ), ← e]
  exact Matrix.rank_mul_le_left _ _

/-- Comparison settings for chart moves.
`K` is the bare pulse loss estimate, B the parcel size.
-/
structure Flight (R : Spectrum ι) (K B : ℝ) where
  G : Ground
  p : Ports ι G
  x : G.X
  w : p.D.X → R.M.Space
  L : Layer R p.D
  s : Slot L
  T : Trip s w
  big : 1 ≤ T.r
  k : 0 ≤ K
  lit : p.Radiant s.pane K
  E : ℝ
  pack : Parcel R s.f B E

namespace Flight

variable {R : Spectrum ι} {K B : ℝ} {F : Flight R K B}

/-- Certification to a covariance field. -/
def Leg (F : Flight R K B) (Q : R.Time → FullCov ι) (C : ℝ) :=
  F.T.Route (fun z => F.p.atCov F.x (Q z)) C

namespace Leg

open Analysis.Langlands

variable {Q Q₁ Q₂ : R.Time → FullCov ι} {C C₁ C₂ : ℝ}

lemma congr (h : F.Leg Q₁ C) (e : ∀ z, F.s.f z ≠ 0 → Q₁ z = Q z) :
    F.Leg Q C := Trip.Route.congr h fun z hz => congrArg _ (e z hz)

variable [Nonempty ι]

lemma mid (h₁ : F.Leg Q₁ C₁) (h₂ : F.Leg Q₂ C₂) (hc : 0 ≤ C)
    (b : ∀ z, F.s.f z ≠ 0 → dist (Q₁ z) (Q₂ z) ≤ C * F.T.r) :
    F.Leg (fun z => Cov.mid (Q₁ z) (Q₂ z)) ((C₁+C₂)/2 + 2*C) := by

  apply Trip.Route.splice h₁ h₂ hc
  intro z hz
  refine ⟨F.p.at_line _ _ _ (by norm_num) (by norm_num), ?_,
    fun c hc => F.lit.solar c hc _ _ _⟩
  have := (F.p.at_dist_le F.x _ _).trans (b z hz)
  exact (mul_le_mul F.T.le this dist_nonneg F.T.nr).trans_eq (by ring)

lemma heat (h : F.Leg Q C) {t : ℝ} (ht : 0 ≤ t) (hr : t ≤ F.T.r) :
    F.Leg (fun z => Cov.hot (Q z) (R.row z) t) (2*C + 2*(K*B^2 + 1)) := by
  have hk := F.k
  let test (z : R.Time) (x y : F.p.D.X) (a : ℝ) :=
    ∃ o V, x = F.p.atCov o (Cov.hot V (R.row z) (-t)) ∧
      y = F.p.atCov o (Cov.hot V (R.row z) t) ∧
      a = 2 * t ^ 2
  apply Trip.Route.pulse (N := fun _ => t^2) (test := test) h (by positivity) continuous_const
  · intro c hc
    have sig (z : R.Time) : (t • c • F.s.f).sig z ≤ t * (c * B) := by
      simp only [Age.sig_smul, Pi.smul_apply, smul_eq_mul]
      gcongr; exact F.pack.sig z
    refine ⟨_, F.lit.heat _ _ _ hc ht sig, ?_⟩
    rw [Trip.bill_const ((F.s.tile.smul hc.le).test), cost_scale _ t, sub_sub_cancel]

    rw [show K * (t * (c * B)) ^ 2 = c ^ 2 * (K * B ^ 2) * t ^ 2 by ring]
    gcongr
    linarith
  · intro z hz
    let X a := F.p.atCov F.x (Cov.hot (Q z) (R.row z) a)
    have d (a : ℝ) : dist (X a) (F.p.atCov F.x (Q z))^2 = a^2 := by
      have := Cov.dist_hot_sq (Q z) (R.row z) a 0
      rw [Cov.hot_zero, R.row_rank, sub_zero] at this
      rw [show X a = F.p.atCov _ _ from rfl, F.p.at_sq, this, mul_div_cancel_right₀]
      exact_mod_cast Fintype.card_pos.ne'
    refine ⟨?_, d _, X (-t), by rw [d, neg_sq], _, _, rfl, rfl, rfl⟩
    have hd := (sq_eq_sq₀ dist_nonneg ht).mp (d t)
    change F.T.ℓ * dist (X t) _ ≤ _
    rw [hd, sq F.T.r]
    exact (mul_le_mul F.T.le hr ht F.T.nr).trans
      (le_mul_of_one_le_left (mul_self_nonneg _) (le_add_of_nonneg_left (by positivity)))

variable {β : Type} [Fintype β] {A : Matrix (FullIx ι) β ℂ} {m : ℝ}

private lemma cool (hot : F.p.HotCool F.s.pane A m)
    (rank : (A.rank : ℝ) = m * Fintype.card ι)
    {t : R.Time → ℝ} (ct : Continuous t) (ht : 0 ≤ t)
    {g : Age R.G} (hg : ∀ z, g z = t z * F.s.f z)
    {U : ℝ} (hu : 0 ≤ U)
    (len : ∀ z, F.s.f z ≠ 0 → F.T.ℓ * Real.sqrt (m * t z ^ 2) ≤ U * F.T.r ^ 2)
    (loss : Trip.bill R F.s.f (fun z => m * t z ^ 2) - m * R.cost g ≤ U * F.T.r ^ 2)
    (h : F.Leg Q C) :
    F.Leg (fun z => Cov.cold (Q z) A (t z)) (2*C + 2*U) := by
  let test (z : R.Time) (x y : F.p.D.X) (a : ℝ) :=
    ∃ o V, x = F.p.atCov o (Cov.cold V A (-t z)) ∧
      y = F.p.atCov o (Cov.cold V A (t z)) ∧ a = 2 * m * t z ^ 2
  apply Trip.Route.pulse (N := fun z => m * t z ^ 2) (test := test) h hu
    ((ct.pow _).const_mul _)

  · intro c hc
    have jg (z) : (c • g) z = t z * (c * F.s.f z) := by
      change c * g z = _
      rw [hg]
      ring
    refine ⟨_, hot c hc t ht ct _ jg, ?_⟩
    rw [cost_scale, Trip.bill_scale F.s.tile.test]
    linear_combination c^2 * loss
  · intro z hz
    let X a := F.p.atCov F.x (Cov.cold (Q z) A a)
    have d (a : ℝ) : dist (X a) (F.p.atCov F.x (Q z))^2 = m * a^2 := by
      have := Cov.dist_cold_sq (Q z) A a 0
      rw [Cov.cold_zero, rank, sub_zero] at this
      unfold X
      rw [F.p.at_sq, this, ← mul_assoc, mul_div_cancel_right₀, mul_comm]
      exact_mod_cast Fintype.card_pos.ne'
    refine ⟨?_, d _, X (-t z), by rw [d, neg_sq], _, _, rfl, rfl, (mul_assoc ..).symm⟩
    have := len z hz
    rwa [← d, Real.sqrt_sq dist_nonneg] at this

lemma cool_const (h : F.Leg Q C) (hot : F.p.HotCool F.s.pane A m)
    (rank : (A.rank : ℝ) = m * Fintype.card ι)
    (hm : m ≤ 2) {t : ℝ} (ht : 0 ≤ t)
    {U : ℝ} (hu : 0 ≤ U) (len : F.T.ℓ * t ≤ U * F.T.r ^ 2) :
    F.Leg (fun z => Cov.cold (Q z) A t) (2*C + 2*(2*U)) := by
  apply cool hot rank (t := fun _ => t) continuous_const (fun _ => ht)
    (g := t • F.s.f) (fun _ => rfl) (by positivity) _ _ h
  · intro _ _
    have sq : Real.sqrt (m*t^2) ≤ 2*t := by
      apply Real.sqrt_le_iff.mpr
      constructor
      · positivity
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    have := F.T.nh
    linear_combination F.T.ℓ * sq + 2 * len
  · rw [Trip.bill_const F.s.tile.test, cost_scale, mul_assoc m, sub_self]
    positivity

def ice (B U : ℝ) := U + B^2 * (U^2/2) + U^2/2

lemma cool_unit (h : F.Leg Q C) (hot : F.p.HotCool F.s.pane A 1)
    (rank : A.rank = Fintype.card ι)
    {U : ℝ} (hu : 0 ≤ U) {t : R.Time → ℝ} (ct : Continuous t) (ht : 0 ≤ t)
    (bd : ∀ z, F.s.f z ≠ 0 → t z ≤ U)
    {g : Age R.G} (hg : ∀ z, g z = t z * F.s.f z) (hv : ‖R.M.vec g‖ ≤ U) :

    F.Leg (fun z => Cov.cold (Q z) A (t z)) (2*C + 2*ice B U) := by
  have hi : 0 ≤ ice B U := by unfold ice; positivity
  refine cool hot (by rw [rank, one_mul]) ct ht hg hi ?_ ?_ h
  · intro z hz
    rw [one_mul, Real.sqrt_sq (ht z), mul_comm]
    apply mul_le_mul _ (F.T.le.trans (le_self_pow₀ F.big (by norm_num))) F.T.nh hi
    exact (bd z hz).trans ((le_add_of_nonneg_right (by positivity)).trans
      (le_add_of_nonneg_right (by positivity)))
  · apply le_trans _ (le_mul_of_one_le_right hi (one_le_pow₀ F.big))
    simp only [one_mul]
    have b := F.pack.bill_le (ct.pow 2) (fun _ => sq_nonneg _)
      (sq_nonneg U) (fun z hz => pow_le_pow_left₀ (ht z) (bd z hz) _)
    have hg0 : 0 ≤ g := by
      intro z
      change 0 ≤ g z
      rw [hg]
      exact mul_nonneg (ht z) (F.s.tile.nonneg z)
    unfold ice
    linear_combination b + cost_low hg0 +
      pow_le_pow_left₀ (norm_nonneg _) hv 2 / 2 + hu

end Leg
end Flight
end OAI.NumberTheory.Langlands.BlochKato.SR
