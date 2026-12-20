module

public import OAI.NumberTheory.BSD.C05.Var.Call.Potential

/-!
# Sweeping exposed strikes with tilts

* On a strike step, use a shear to improve the potential increment
  bound by a quadratic expression, at a cost involving a finite
  difference of the start-table moment residual.
* The residuals tend to zero by pinning; use box selection in many
  shear directions, controlling that cost summed over steps.
* Obtain the mixed square bonus inequalities.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR
open Filter hiding map_inf map_sup map_bot
open scoped Matrix Topology

namespace OAI.NumberTheory.BSD.C05.Variation

open Paints

variable {P : Paint}

open Tick Canvas

namespace Game

variable {C : Canvas P} (G : Game C) {i : P.I}

/-- A strike, cut, and matrix witnessing exposure. -/
structure Knot where
  t : ℝ
  w : C.L
  m : P.Swatch
  exposed : G.Exposes t w m

/-- Step between exposures (low to high *strike*). Supply volume and
mean for convenience; we allow zero volume and require zero matrix
difference in that case. -/
structure Hop where
  lo : G.Knot
  hi : G.Knot
  le : lo.t ≤ hi.t
  vol : ℝ
  nonneg : 0 ≤ vol
  mean : P.Swatch
  sub_len : len lo.w - len hi.w = vol
  sub_deg : lo.m - hi.m = vol • mean

/-- A concatenation. -/
structure Sweep where
  I : Type
  [fin : Fintype I]
  hop : I → G.Hop
  left : ℝ
  right : ℝ
  tele (f : ℝ → ℝ) :
    ∑ i, (f (hop i).lo.t - f (hop i).hi.t) = f left - f right

attribute [instance] Sweep.fin

def noSweep : G.Sweep where
  I := Empty
  hop := Empty.elim
  left := 0
  right := 0
  tele _ := by simp

variable {G}

def Sweep.strikes (F : G.Sweep) : Set ℝ :=
  {F.left, F.right} ∪ Set.range (fun j => (F.hop j).lo.t) ∪ Set.range (fun j => (F.hop j).hi.t)

lemma Sweep.finite_strikes (F : G.Sweep) : F.strikes.Finite :=
  (((Set.finite_singleton _).insert _).union (Set.finite_range _)).union (Set.finite_range _)

lemma Sweep.tele' (F : G.Sweep) (f : ℝ → ℝ) :
    ∑ j, (f (F.hop j).hi.t - f (F.hop j).lo.t) = f F.right - f F.left := by
  simpa only [neg_sub_neg] using F.tele (fun t => -f t)

def Knot.impulse (K : G.Knot) (y b : P.axis i → ℝ) :=
  2 * (P.mix i (G.drive b) y ⬝ₘ K.m) - G.cost b * len K.w

def Hop.square (H : G.Hop) (X : P.Swatch) := H.vol * (X ⬝ₘ H.mean)^2

def Sweep.square (F : G.Sweep) (X : P.Swatch) := ∑ j, (F.hop j).square X

set_option backward.isDefEq.respectTransparency false in
lemma noSweep_square (G : Game C) (X) : G.noSweep.square X = 0 :=
  by simp [Sweep.square, noSweep]

lemma Sweep.square_smul (F : G.Sweep) (c : ℝ) (X) :
    F.square (c • X) = c^2 * F.square X := by
  simp only [square, Hop.square, Paint.dot_smul_left, mul_pow, Finset.mul_sum, mul_left_comm _ (c^2)]

lemma drive_smul (G : Game C) (c : ℝ) (b : P.axis i → ℝ) :
    G.drive (c • b) = c • G.drive b := Matrix.mulVec_smul ..

lemma cost_smul (G : Game C) (c : ℝ) (b : P.axis i → ℝ) :
    G.cost (c • b) = c^2 * G.cost b := by
  rw [cost, drive_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, ← sq]
  rfl

/-- Choose a shear paying at least the mixed square on one step. -/
lemma Hop.exists_shear (H : G.Hop) {x : P.axis i → ℝ} (hx : P.probe i x ≤ G.D) (y) :
    ∃ b, H.square (P.mix i x y) ≤ H.lo.impulse y b - H.hi.impulse y b := by
  obtain ⟨z,hz,hc⟩ := solve_bound G.pd hx
  change G.drive z = x at hz
  change G.cost z ≤ 1 at hc
  let a := P.mix i x y ⬝ₘ H.mean
  refine ⟨a • z, ?_⟩
  rw [Knot.impulse, Knot.impulse, drive_smul, hz, Paint.mix_smul_left,
    sub_sub_sub_comm, ← mul_sub, ← mul_sub, ← Paint.dot_sub_right,
    H.sub_deg, H.sub_len, Paint.dot_smul_left, Paint.dot_smul_right, cost_smul]
  change H.vol * a^2 ≤ 2 * (a * (H.vol * a)) - a^2 * G.cost z * H.vol
  linarith only [mul_le_mul_of_nonneg_left hc (mul_nonneg (sq_nonneg a) H.nonneg)]

/-! ### Tilt at an exposed strike -/

namespace Table

variable {R : Rail} {K : Tick → Set (Param P i)} {σ : G.Strategy R}
  (T : Table σ K)

/-- Residual in the moment pinning asymptotic. -/
def residual (N : G.Knot) (τ : Tick) (p : Param P i) :=
  T.Δ₀ τ p (σ.u τ (R.ix N.t τ)) - (P.probe i p.1 ⬝ₘ N.m)

/-- Residual increment between knots. -/
def error (H : G.Hop) (τ : Tick) (p : Param P i) :=
  T.residual H.lo τ p - T.residual H.hi τ p

/-- Correct the change by adding back a derivative of residual. -/
def changeAt (N : G.Knot) (b : P.axis i → ℝ) (τ : Tick) (p : Param P i) :=
  T.Ψ τ p b N.t - T.Ψ τ p 0 N.t +
    (T.residual N τ (G.advance b τ p) - T.residual N τ p) / τ.s

lemma change_eq (N : G.Knot) (b τ p) :
    T.changeAt N b τ p =
      2 * (P.mix i (G.drive b) p.1 ⬝ₘ N.m) -
      τ.s * (P.probe i (G.drive b) ⬝ₘ N.m) -
      G.cost b * len (C.cut (σ.u τ (R.ix N.t τ))) := by
  rw [changeAt, Ψ, Ψ, T.pot_change, residual, residual, advance_fst,
    Paint.probe_sub, Paint.mix_smul_right, Paint.probe_smul, P.mix_comm _ p.1]
  simp only [Paint.dot_sub_left, Paint.dot_add_left, Paint.dot_smul_left]
  field_simp [τ.pos.ne']
  ring

variable {p : Tick → Param P i} {p₀ : Param P i} (hp : G.Track K p p₀)
include hp

lemma residual_lim (hk : P.k i = 1) (N : G.Knot) (h : N.t ∈ R.span) :
    (fun τ => T.residual N τ (p τ)) ⇝ 0 := by
  have h₁ := T.pin hp hk h N.exposed
  have h₂ := dot_lim ((continuous_probe.tendsto _).comp hp.lim.fst_nhds) (tconst N.m)
  simpa only [sub_self, Function.comp_def, residual] using h₁.sub h₂

lemma error_lim (hk : P.k i = 1) (H : G.Hop) (h₁ : H.lo.t ∈ R.span) (h₂ : H.hi.t ∈ R.span) :
    (fun τ => T.error H τ (p τ)) ⇝ 0 := by
  simpa only [sub_zero, error] using
    (T.residual_lim hp hk _ h₁).sub (T.residual_lim hp hk _ h₂)

lemma change_lim (N : G.Knot) (h : N.t ∈ R.span) (b) :
    (fun τ => T.changeAt N b τ (p τ)) ⇝ N.impulse p₀.1 b := by
  have hw := (σ.exposure N.exposed (R.ix_lim h)).1.len
  have hc : Continuous (P.mix i (G.drive b)) :=
    (P.mixB i (G.drive b)).continuous_of_finiteDimensional
  have hx := (dot_lim ((hc.tendsto _).comp hp.lim.fst_nhds) (tconst N.m)).const_mul 2
  have hy := s_lim.mul_const (P.probe i (G.drive b) ⬝ₘ N.m)
  simpa only [change_eq, Function.comp_def, zero_mul, sub_zero, Knot.impulse] using
    (hx.sub hy).sub (hw.const_mul (G.cost b))

/-- Improvement in the potential increment bound, up to the derivative of error. -/
lemma hop_ub (H : G.Hop) (h₁ : H.lo.t ∈ R.span) (h₂ : H.hi.t ∈ R.span)
    {b} (hq : ∀ᶠ τ in ν, G.advance b τ (p τ) ∈ K τ) {v}
    (hv : v ≤ H.lo.impulse p₀.1 b - H.hi.impulse p₀.1 b) :
    UB (fun τ => T.Ψ τ (p τ) 0 H.lo.t - T.Ψ τ (p τ) 0 H.hi.t -
          (T.error H τ (G.advance b τ (p τ)) - T.error H τ (p τ)) / τ.s)
      (G.allow R p₀ H.hi.t - G.allow R p₀ H.lo.t - v) := by
  have h := T.march hp h₁ h₂ H.le hq
  have h' := h.sub ((T.change_lim hp _ h₁ b).sub (T.change_lim hp _ h₂ b))
  refine (h'.relax (sub_le_sub_left hv _)).mono (Eventually.of_forall fun τ => ?_)
  dsimp only [error, changeAt]
  exact (by ring : _ = _).le

lemma mid_ends {x y} (hx : x ∈ R.span) (hy : y ∈ R.span) {v} (hk : P.k i = 1)
    (h : UB (fun τ => T.Ψ τ (p τ) 0 x - T.Ψ τ (p τ) 0 y)
      (G.allow R p₀ y - G.allow R p₀ x - v)) :
    G.need R (P.probe i p₀.1) + v ≤ G.allow R p₀ R.B := by
  rw [← le_sub_iff_add_le]
  apply T.ends hp hk
  have h₁ := T.from_first hp hx
  have h₂ := T.march hp hy R.right_mem hy.2 (b := 0) (by simpa [advance_zero] using hp.mem)
  have hub := (h₁.add h).add h₂
  simp only [sub_add_sub_cancel] at hub
  exact hub.relax (by linarith only)

end Table

/-! ### Sweep estimate -/

variable {R : Rail}

/-- Obtain the square bonus on every step of the sweep. -/
lemma Sweep.need_le (F : G.Sweep) (hr : G.swing ≤ R.B) (hf : F.strikes ⊆ R.span)
    {x : P.axis i → ℝ} (hk : P.k i = 1) (hx : P.probe i x ≤ G.D)
    {p₀ : Param P i} (hg : {p | G.Good p} ∈ 𝓝 p₀) :
    G.need R (P.probe i p₀.1) + F.square (P.mix i x p₀.1) ≤ G.allow R p₀ R.B := by
  have hL : F.left ∈ R.span := hf (.inl (.inl (.inl rfl)))
  have hR : F.right ∈ R.span := hf (.inl (.inl (.inr rfl)))
  have h₁ (j) : (F.hop j).lo.t ∈ R.span := hf (.inl (.inr ⟨j,rfl⟩))
  have h₂ (j) : (F.hop j).hi.t ∈ R.span := hf (.inr ⟨j,rfl⟩)

  choose b hb using fun j => (F.hop j).exists_shear hx p₀.1
  let d j := G.step (b j)
  obtain ⟨S,⟨hs,hc⟩,hsg⟩ := (compact_basis_nhds p₀).mem_iff.mp hg
  let K := Box.points p₀ d S
  have play : G.Playable K :=
    playable hc hsg (Box.points_finite _ _ _) (Box.points_subset _ _ _)
  obtain ⟨σ⟩ := G.strategy_exists R hr
  obtain ⟨T⟩ := play.table σ

  have he (j) (p : Tick → Param P i) (hp : ∀ᶠ τ in ν, p τ ∈ K τ) :
      (fun τ => T.error (F.hop j) τ (p τ)) ⇝ 0 := by
    obtain ⟨_,hp'⟩ := play.track hp
    exact T.error_lim hp' hk _ (h₁ j) (h₂ j)
  obtain ⟨p,hpk,hq,hpl,herr⟩ :=
    Box.select (F := fun j => T.error (F.hop j)) hs (fun j => G.step_lim (b j)) he
  have hp := play.of_lim hpk hpl
  have hub := UB.sum Finset.univ (fun j _ =>
    T.hop_ub hp (F.hop j) (h₁ j) (h₂ j) (hq j) (hb j))
  rw [Finset.sum_sub_distrib, F.tele' (G.allow R p₀)] at hub
  have hsum := hub.add herr
  rw [add_zero] at hsum
  apply T.mid_ends hp hL hR hk
  refine hsum.mono (Eventually.of_forall fun τ => ?_)
  dsimp only
  rw [Finset.sum_sub_distrib, F.tele (T.Ψ τ (p τ) 0)]
  exact (sub_add_cancel _ _).ge

end Game
end OAI.NumberTheory.BSD.C05.Variation
