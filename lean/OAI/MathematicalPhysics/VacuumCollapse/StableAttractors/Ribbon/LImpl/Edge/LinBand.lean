module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LImpl.LinApprox
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.ThirdLensTurn
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHSum
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SobFourierGauge
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SobIntegralDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LImpl.LinElementary
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcRounding
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierParamFT
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Bands for the parabolic division

The hierarchy separates coarse cutoffs, working cap `R`, and the core inverse
scale. We use dyadic bands in *parabolic* units, beginning below the working
cap, for a left parametrix localization at high transverse frequency.

* Symbol bounds, ellipticity in the selected cone, kernel estimates.
* Gates and source localization.
* `Site.critical`: logarithmic majorant for the singularity of the grade
  weights seen by one band on its kernel scale. If the weight is substantially
  larger at the translated point than the value we quote (capped at the
  band), then the cap is at least the band, and the translated point lies
  near the transverse axis in a thinner parabolic box. A peak with just
  those transverse widths absorbs even the square of the weight gain.
* `Site.trials_sym`: quantization estimate allowing two derivatives using
  the reserved cheaper derivatives of the coefficients. Change variables to
  freeze coordinates of the source point where differentiating the kernel
  instead is cheap (`crossing`). Charge the weight loss to
  the explicit majorant. Far displacements just use rapid decrease of
  the kernel: it pays even polynomial inflation of all derivative costs
  (we never inflate by the reciprocal of a deep parabolic scale).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LImpl.Edge

set_option autoImplicit false

open scoped Accelerate FastAdditive

@[expose] public noncomputable section

open scoped Dominance Price

open Box Filter
open scoped Topology

variable {ι : Type} {T : Test ι} {x : ℋ (X 4)} {M : ℋ ℝ}

abbrev Band (T : Test ι) (M : ℋ ℝ) : Prop := Ev (0 < M) ∧ T.K.g.Dom T.s.R0 M

/-- Bandwidths with fixed padding. -/
def α (s : Span) (x : X 4) (M : ℝ) : X 4 := fun i ↦ 8 * M / s.par x i

structure Site (T : Test ι) (x : ℋ (X 4)) (M : ℋ ℝ) : Prop where
  v : T.Valid
  loc : T.In x
  band : Band T M

namespace Site
variable (S : Site T x M)
include S

theorem α_price (i : Fin 4) :
    Ev (0 < α T.s x M i) ∧ T.K.g.Dom M (α T.s x M i) ∧
    T.K.g.Dom (α T.s x M i * T.s.par x i) M ∧
    T.K.g.Dom M (α T.s x M i * T.s.par x i) := by
  unfold α
  have hp := (S.v.par S.loc.time i).1
  have hm := S.band.1
  refine ⟨?_, ?_⟩
  · evt [hp, hm]
    positivity
  · refine ⟨?_, ?_, ?_⟩ <;> dominance only [S.band, S.v.par S.loc.time i]

theorem α_pos : Ev (∀ i, 0 < α T.s x M i) :=
  Ev.forall_finite.mpr fun i ↦ (S.α_price i).1

private theorem ξ_price {ξ : ℋ (X 4)} (h : T.K.g.Dom (ζ T.s M x ξ) 1) (i : Fin 4) :
    T.K.g.Dom (ξ i) (α T.s x M i) := by
  have k := h.coord i
  unfold ζ at k
  dominance only [k, S.band, S.α_price i]

end Site

variable {ξ : ℋ (X 4)}
variable {P E : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P ι] [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : ℋ P} {L : ℋ (P → Lin E)}

/-- Test symbol: perturb tube position by a probe (through two derivatives)
and vary frequency freely. -/
abbrev desk (T : Test ι) (p : ℋ P) (x : ℋ (X 4)) (M : ℋ ℝ) (ξ : ℋ (X 4)) :=
  (knob T p x).more ξ (α T.s x M)⁻¹

/-- Shifted sample of the point. -/
abbrev turn {Y : Type} (z : ((P × X 4) × X 4) × Y) := z.1.1.2 + z.1.2

/-- One-band multiplier, controlled at the `desk`. -/
structure Tile (T : Test ι) (p : ℋ P) (x : ℋ (X 4)) (M : ℋ ℝ)
    (b : ℋ (P → Symbol)) (size : ℋ ℝ) : Prop where
  supp : (knob T p x).Near (fun z ↦ ∀ η, b z.1.1 (z.1.2 + z.2) η ≠ 0 →
    ∀ i, |η i| ≤ α T.s x M i)
  sym (ξ : ℋ (X 4)) : (desk T p x M ξ).S (fun z ↦ b z.1.1.1 (turn z) z.2) size

lemma Tile.kernel (S : Site T x M) {b : ℋ (P → Symbol)} {s : ℋ ℝ}
    (bnd : Tile T p x M b s) (t : ℋ (X 4)) (n : ℕ) :
    ((knob T p x).more t (α T.s x M)).S
      (fun z ↦ Torus.ift (b z.1.1.1 (turn z)) z.2)
      (s * (∏ i, α T.s x M i) * (Torus.br (t / (α T.s x M)⁻¹) ^ n)⁻¹) :=
  Torus.sym_param_ift
    (f := fun z : ((P × X 4) × X 4) × X 4 ↦ b z.1.1.1 (turn z) z.2) _ _ S.α_pos
    (S.α_pos.mono fun h i ↦ inv_pos.mpr (h i))
    (fun i ↦ by dominance only [S.α_price i]) bnd.supp bnd.sym t n

-- Ellipticity argument.

omit [Fintype ι] in
private lemma tang_sign : Ev (0 ≤ tang T.s M x ξ) := by
  evt []
  unfold tang
  positivity

private def vt (s : Span) (x ξ : X 4) : X 2 := fun i ↦ s.ti (x 3) i * ξ (tx i)

private lemma vt_form (s : Span) (x ξ : X 4) (a : Mat 4) :
    Test.ellipticForm s x a (vt s x ξ) = a.bil (offset ξ) (offset ξ) := by
  have : (fun i ↦ vt s x ξ i / s.ti (x 3) i) = xx ξ :=
    funext fun i ↦ mul_div_cancel_left₀ _ (s.ti_pos (x 3) i).ne'
  unfold Test.ellipticForm
  rw [this]
  rfl

omit [Fintype ι] in
private theorem split_price : T.K.g.Dom (ζ T.s M x ξ)
    (√(tang T.s M x ξ) + ‖vt T.s x ξ‖ / |M|) := by
  refine .pi fun i ↦ ?_
  cases i using tx_cases
  · unfold tang
    dominance +defeq only
  · rename_i i
    have k := (Gauge.Dom.self_norm (G := T.K.g) (x := vt T.s x ξ)).coord i
    simp only [ζ, Span.par, ixt_tx]
    unfold vt at *
    dominance +defeq only [k]
  · unfold tang
    dominance +defeq only

namespace Site
omit [Fintype ι]
variable (S : Site T x M) (hz : T.K.g.Dom (ζ T.s M x ξ) 1)
include S hz

private theorem off_price (i : Fin 4) : T.K.g.Dom (offset ξ i) (α T.s x M i) := by
  cases i using tx_cases
  · simp only [offset, ixt_zero]; dominance only
  · rename_i i
    simpa only [offset, ixt_tx, xx] using S.ξ_price hz (tx i)
  · simp only [offset, ixt_last]; dominance only

omit hz in
private theorem off_loss (i : Fin 4) : T.K.g.Dom (offset ξ i - ξ i)
    (α T.s x M i * √(tang T.s M x ξ)) := by
  cases i using tx_cases
  · simp only [offset, ixt_zero, tang, ζ]
    dominance +defeq only [S.band, S.α_price 0]
  · simp only [offset, ixt_tx, xx, sub_self]; dominance only
  · simp only [offset, ixt_last, tang, ζ]
    dominance +defeq only [S.band, S.α_price 3]

variable (w : T.Wave p L)
include w

private theorem proj_loss : T.K.g.Dom
    (Test.ellipticForm T.s x ((L p).a x) (vt T.s x ξ) + prin (L p).a x ξ)
    (M^2 * √(tang T.s M x ξ)) := by
  simp only [vt_form, prin, Mat.bil, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  refine .sum _ fun i _ ↦ .sum _ fun j _ ↦ ?_
  have id (a b c d e : ℝ) : a*b*c - a*d*e = a*((b-d)*c + d*(c-e)) := by ring
  simp only [id]
  dominance only [w.principal.val i j x S.loc, S.α_price i, S.α_price j,
    S.off_loss (ξ := ξ) i, S.off_loss (ξ := ξ) j, S.ξ_price hz i, S.off_price hz j]

private theorem elliptic
    (h : T.K.g.Dom (1 : ℋ ℝ) ‖ζ T.s M x ξ‖) :
    T.K.g.Dom (1 : ℋ ℝ)
      (tang T.s M x ξ + (prin (L p).a x ξ / M^2)^2) := by
  dominance only [S.band, S.proj_loss hz w, w.principal.elliptic x S.loc (vt T.s x ξ),
    h, split_price (T := T) (x := x) (M := M) (ξ := ξ),
    tang_sign (T := T) (x := x) (M := M) (ξ := ξ)]

end Site

private lemma ti_exp (s : Span) (t : ℝ) (i) : s.ti t i = Real.exp (((0.5 - s.α i) * s.κ) * t) := by
  rw [Span.ti, Span.d, ← Real.exp_mul]; congr 1; ring

private lemma ζ_half (s : Span) (m : ℝ) (y η : X 4) : ζ s (m*2) y η = (2:ℝ)⁻¹ • ζ s m y η := by
  ext
  simp only [ζ, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_inv_rev]
  ring

private lemma outside {s : Span} {m : ℝ} {y η : X 4} (h : 4 ≤ ‖ζ s m y η‖) :
    disc s m y η = 0 ∧ ann s m y η = 0 := by
  unfold ann disc
  rw [lowBall_zero (by linarith : 2 ≤ ‖ζ s m y η‖), ζ_half, lowBall_zero, sub_self]
  · exact ⟨rfl, rfl⟩
  · rw [norm_smul]; price only [h]

namespace Site
variable (S : Site T x M)
include S

private lemma knob_par (i : Fin 4) :
    (knob T p x).S (fun z ↦ T.s.par (z.1.2 + z.2) i) (T.s.par x i) := by
  cases i using tx_cases
  · simp only [Span.par, ixt_zero]
    exact .fixed _
  · rename_i i
    simp only [Span.par, ixt_tx, ti_exp]
    have hi : Ev (0 ≤ T.s.α i) ∧ Ev (T.s.α i ≤ 0.1) :=
      Ev.and_iff.mp (S.v.good.α_mem.mono fun h ↦ h i)
    exact (drift_smul ((knob_d S.v S.loc).apply 3)
      (a := (0.5 - T.s.α i) * T.s.κ)
      (by dominance only [hi, S.v.good.κ_bound])).exp (by
        change T.K.g.Dom (Real.exp (_ * (x + 0) 3)) _
        simp only [add_zero]
        exact .refl)
  · simp only [Span.par, ixt_last]
    exact .fixed _

-- Support as a joint germ at all frequencies.

private theorem support :
    (knob T p x).Near (fun z ↦ ∀ η,
      (disc T.s M (z.1.2 + z.2) η ≠ 0 ∨ ann T.s M (z.1.2 + z.2) η ≠ 0) →
      ∀ i, |η i| ≤ α T.s x M i) := by
  have h : Ev (∀ i, 0 < T.s.par x i ∧
      ContinuousAt (fun z : (P × X 4) × X 4 ↦ T.s.par (z.1.2 + z.2) i) ((p, x), 0)) :=
    Ev.forall_finite.mpr fun i ↦
      (S.v.par S.loc.time i).1.and (S.knob_par i).uc.continuous
  evt [h, S.band.1] with h hm
  have n : ∀ᶠ z : (P × X 4) × X 4 in 𝓝 ((p, x), 0), ∀ i,
      T.s.par x i / 2 < T.s.par (z.1.2 + z.2) i :=
    eventually_all.mpr fun i ↦ (h i).2.eventually
      (lt_mem_nhds (by simpa using half_lt_self (h i).1))
  filter_upwards [n] with z hz η hη i
  have hs : ‖ζ T.s M (z.1.2 + z.2) η‖ < 4 := by
    by_contra! g
    exact hη.elim (· (outside g).1) (· (outside g).2)
  have hk := lt_of_le_of_lt (norm_le_pi_norm _ i) hs
  have hv := lt_trans (half_pos (h i).1) (hz i)
  rw [ζ, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hm, abs_of_pos hv, div_lt_iff₀ hm]
    at hk
  unfold α
  rw [le_div_iff₀ (h i).1]
  linarith only [hk, mul_le_mul_of_nonneg_right (hz i).le (abs_nonneg (η i))]

omit S in
private lemma ζ_cont : Ev (ContinuousAt (fun z ↦ ζ T.s M (turn z) z.2)
    (desk T p x M ξ).x) := by
  evt []
  refine continuousAt_pi.mpr fun i ↦ ?_
  unfold ζ turn
  cases i using tx_cases <;>
    simp only [Span.par, ixt_zero, ixt_tx, ixt_last, ti_exp] <;> fun_prop

omit S in
private theorem big (h : ¬ T.K.g.Dom (ζ T.s M x ξ) 1) :
    (desk T p x M ξ).Near (fun z ↦
      disc T.s M (turn z) z.2 = 0 ∧ ann T.s M (turn z) z.2 = 0) := by
  have k : Ev (4 < ‖ζ T.s M x ξ‖) := by dominance only [h]
  evt [k, ζ_cont (T := T) (p := p) (x := x) (M := M) (ξ := ξ)] with k c
  have b : 4 < ‖ζ T.s M (x + 0) ξ‖ := by simpa using k
  exact (c.norm.eventually (lt_mem_nhds b)).mono fun z hz ↦ outside hz.le

omit S in
private theorem small (h : ¬ T.K.g.Dom (1 : ℋ ℝ) ‖ζ T.s M x ξ‖) :
    (desk T p x M ξ).Near (fun z ↦
      disc T.s M (turn z) z.2 = 1 ∧ ann T.s M (turn z) z.2 = 0) := by
  obtain ⟨r, hr, w⟩ := lowBall_eq_one 4
  have k : Ev (‖ζ T.s M x ξ‖ < r) := by dominance only [h, hr]
  evt [k, ζ_cont (T := T) (p := p) (x := x) (M := M) (ξ := ξ)] with k c
  have b : ‖ζ T.s M (x + 0) ξ‖ < r := by simpa using k
  filter_upwards [c.norm.eventually (gt_mem_nhds b)] with z hz
  change ‖ζ T.s M (turn z) z.2‖ < r at hz
  unfold ann disc
  rw [w _ hz.le, ζ_half, w, sub_self]
  · exact ⟨rfl, rfl⟩
  · rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans hz.le

variable (hz : T.K.g.Dom (ζ T.s M x ξ) 1)
include hz

private theorem freq_sym (i : Fin 4) : (desk T p x M ξ).S (fun z ↦ z.2 i) (α T.s x M i) :=
  ((knob T p x).fresh_coord i (by
    simp only [Pi.inv_apply]
    dominance only [S.α_price i])).sym (S.ξ_price hz i)

private theorem ζ_sym : (desk T p x M ξ).S (fun z ↦ ζ T.s M (turn z) z.2) 1 := by
  refine .pi fun i ↦ ?_
  unfold ζ
  simp only [div_eq_mul_inv]
  have h : (desk T p x M ξ).S (fun z ↦ T.s.par (turn z) i) (T.s.par x i) :=
    ((knob T p x).drop _ _).pull (S.knob_par i)
  steady (desk T p x M ξ) [h, S.freq_sym (p := p) hz i]
  dominance only [S.band, S.α_price i]

private theorem disc_ok : (desk T p x M ξ).S (fun z ↦ disc T.s M (turn z) z.2) 1 :=
  lowBall_sym (S.ζ_sym hz).drift

private theorem ann_ok : (desk T p x M ξ).S (fun z ↦ ann T.s M (turn z) z.2) 1 := by
  unfold ann
  refine .sub ?_ (S.disc_ok hz)
  simp only [disc, ζ_half]
  exact lowBall_sym (drift_smul (S.ζ_sym hz).drift (by dominance only))

private theorem tang_ok : (desk T p x M ξ).S (fun z ↦ tang T.s M (turn z) z.2) 1 := by
  unfold tang
  have h := S.ζ_sym (p := p) hz
  exact ((h.apply 0).pow 2).add ((h.apply 3).pow 2) |>.mono (by dominance only)

variable (w : T.Wave p L)
include w

private theorem prin_ok : (desk T p x M ξ).S (fun z ↦ prin (L z.1.1.1).a (turn z) z.2) (M^2) := by
  unfold prin Mat.bil
  refine .neg (.sum _ fun i _ ↦ .sum _ fun j _ ↦ ?_)
  exact ((((knob T p x).drop _ _).pull (knob_shift w S.v S.loc i j)).mul
    (S.freq_sym hz i) |>.mul (S.freq_sym hz j)).mono
    (by dominance only [S.α_price i, S.α_price j])

end Site

-- Cone division on an annulus where tangential size and principal symbol
-- are not both small.

section
variable {K : Scale} {D : Box K ι} {m : ℋ ℝ} {a t u : ℋ (D.E → ℝ)}

private def ratio (m t u : ℝ) := 4 * t / (t + (u/m)^2)
private def atom (m a t u : ℝ) : ℂ := Complex.ofReal (a * low (ratio m t u) / u)

variable (hm : Ev (m ≠ 0)) (ht : D.S t 1) (hu : D.S u m)
  (pos : Ev (0 ≤ t D.x)) (he : K.g.Dom (1 : ℋ ℝ) (t D.x + (u D.x / m)^2))

omit [Fintype ι]
include ht hu he

private lemma ratio_ok : D.S (fun z ↦ ratio m (t z) (u z)) 1 := by
  have h : D.S (fun z ↦ t z + (u z / m)^2) 1 := by
    simp only [div_eq_mul_inv, sq]
    steady D [ht, hu]
    dominance only
  refine (((Gauge.Sym.fixed 4).mul ht).div h ?_ ?_).mono ?_
  all_goals dominance only [he]

include pos hm

private lemma atom_ok (ha : D.S a 1) : D.S (fun z ↦ atom m (a z) (t z) (u z)) m⁻¹ := by
  have r := ratio_ok ht hu he
  by_cases g : K.g.Dom m ‖u D.x‖
  · exact (((ha.mul (low_sym r.drift)).div hu g (by dominance only [hm, g])).clm
      Complex.ofRealCLM).mono (by dominance only)
  · have l : Ev ((u D.x / m)^2 < t D.x) := by dominance only [g, hm, pos, he]
    apply Gauge.Sym.zero.congr
    evt [l, r.uc.continuous] with l c
    have d : 0 < t D.x + (u D.x / m)^2 := by price only [l]
    have h : 2 < ratio m (t D.x) (u D.x) := by
      unfold ratio; rw [lt_div_iff₀ d]; linarith only [l]
    filter_upwards [c.eventually (lt_mem_nhds h)] with z hz
    unfold atom
    rw [low_zero hz.le, mul_zero, zero_div, Complex.ofReal_zero]

omit hm pos in
private lemma atom_one (h : ¬ K.g.Dom (1 : ℋ ℝ) (t D.x)) :
    D.Near (fun z ↦ u z * atom m (a z) (t z) (u z) = (a z : ℂ)) := by
  have k : Ev (ratio m (t D.x) (u D.x) < 1) := by
    unfold ratio
    dominance only [he, h]
  have n : Ev (u D.x ≠ 0) := by dominance only [he, h]
  evt [k, n, (ratio_ok ht hu he).uc.continuous, hu.uc.continuous] with k n c d
  filter_upwards [c.eventually (gt_mem_nhds k), d.eventually_ne n] with z hz hn
  unfold atom
  rw [low_one hz.le, mul_one, ← Complex.ofReal_mul, mul_div_cancel₀ _ hn]

end

private lemma vacant {s : Span} {m : ℝ} {y η : X 4} {a : X 4 → Mat 4}
    (h : ann s m y η = 0) :
    param s a m y η = 0 ∧ mainTerm s a m y η = 0 := by
  simp [mainTerm, param, h]

namespace Site
variable (S : Site T x M) (w : T.Wave p L)
include S

theorem disc_tile : Tile T p x M (fun _ y η ↦ disc T.s M y η) 1 where
  supp := S.support.mono fun k ↦ k.mono fun _ h η n ↦ h η (.inl (Complex.ofReal_ne_zero.mp n))
  sym ξ := by
    by_cases h : T.K.g.Dom (ζ T.s M x ξ) 1
    · exact (S.disc_ok h).clm Complex.ofRealCLM
    · apply Gauge.Sym.zero.congr
      evt [big (p := p) h] with k
      exact k.mono fun _ hz ↦ Complex.ofReal_eq_zero.mpr hz.1

include w

private theorem symbol_pair :
    (desk T p x M ξ).S (fun z ↦ param T.s (L z.1.1.1).a M (turn z) z.2) (M^2)⁻¹ ∧
    (desk T p x M ξ).S (fun z ↦ mainTerm T.s (L z.1.1.1).a M (turn z) z.2) 1 ∧
    (¬ T.K.g.Dom (1 : ℋ ℝ) (tang T.s M x ξ) → (desk T p x M ξ).Near (fun z ↦
      mainTerm T.s (L z.1.1.1).a M (turn z) z.2 = ann T.s M (turn z) z.2)) := by
  by_cases n : (desk T p x M ξ).Near (fun z ↦ ann T.s M (turn z) z.2 = 0)
  · refine ⟨Gauge.Sym.zero.congr ?_, Gauge.Sym.zero.congr ?_, fun _ ↦ ?_⟩
    · exact n.mono fun k ↦ k.mono fun _ hz ↦ (vacant hz).1
    · exact n.mono fun k ↦ k.mono fun _ hz ↦ (vacant hz).2
    · apply n.imp
      evt []
      intro z hz
      rw [(vacant hz).2, hz, Complex.ofReal_zero]
  have hz : T.K.g.Dom (ζ T.s M x ξ) 1 := by
    by_contra h
    exact n ((big h).imp (Ev.all fun _ ↦ And.right))
  have lo : T.K.g.Dom (1 : ℋ ℝ) ‖ζ T.s M x ξ‖ := by
    by_contra h
    exact n ((small h).imp (Ev.all fun _ ↦ And.right))
  have ht := S.tang_ok (p := p) hz
  have hu := S.prin_ok hz w
  have pos := tang_sign (T := T) (x := x+0) (M := M) (ξ := ξ)
  have he : T.K.g.Dom (1 : ℋ ℝ) (tang T.s M (x+0) ξ + (prin (L p).a (x+0) ξ / M^2)^2) := by
    simpa using S.elliptic hz w lo
  have param := atom_ok (by dominance only [S.band]) ht hu pos he (S.ann_ok hz)
  refine ⟨param, ((hu.clm Complex.ofRealCLM).mul param).mono (by dominance only), fun h ↦ ?_⟩
  exact atom_one ht hu he (by
    change ¬ T.K.g.Dom _ (tang T.s M (x+0) ξ)
    simpa using h)

theorem param_tile :
    Tile T p x M (fun q ↦ param T.s (L q).a M) (M^2)⁻¹ where
  supp := S.support.mono fun k ↦ k.mono fun _ h η n ↦ h η (.inr fun hn ↦ n (vacant hn).1)
  sym _ := (S.symbol_pair w).1

theorem main_tile :
    Tile T p x M (fun q ↦ mainTerm T.s (L q).a M) 1 where
  supp := S.support.mono fun k ↦ k.mono fun _ h η n ↦ h η (.inr fun hn ↦ n (vacant hn).2)
  sym _ := (S.symbol_pair w).2.1

omit S w in
private lemma seat_fix : (soft T p x).Map (desk T p x M ξ) (fun z ↦ ((z, 0), ξ)) :=
  (seat_insert T p x _ _ _).thenMap ((knob T p x).insert _ _)

theorem main_exact (h : ¬ T.K.g.Dom (1 : ℋ ℝ) (tang T.s M x ξ)) :
    (soft T p x).Near
      (fun z ↦ mainTerm T.s (L z.1).a M z.2 ξ = ann T.s M z.2 ξ) := by
  simpa only [turn, add_zero] using seat_fix.pullNear ((S.symbol_pair w).2.2 h)

omit S w in
theorem disc_exact (h : ¬ T.K.g.Dom (1 : ℋ ℝ) ‖ζ T.s M x ξ‖) :
    (soft T p x).Near (fun z ↦ disc T.s M z.2 ξ = 1) := by
  have n := seat_fix.pullNear (small (p := p) h)
  simp only [turn, add_zero] at n
  exact n.imp (Ev.all fun _ ↦ And.left)

end Site

section

/-! ## Dyadic bands and reconstruction boxes -/

omit [Fintype ι]

private def index (r : ℝ) := ⌈Real.log r / Real.log 2⌉₊

private lemma level {r : ℝ} (h : 1 ≤ r) : r ≤ (2:ℝ) ^ index r ∧ (2:ℝ) ^ index r ≤ r * 2 := by
  unfold index
  price +logs only [h]

lemma choose_band (r : ℋ ℝ) (hr : Ev (1 ≤ r)) (hs : Ev (r ≤ T.s.ℓ⁻¹^2)) :
    ∃ j : ℋ ℕ, Ev (j ≤ nb T.s) ∧ T.K.g.Dom r ((2:ℝ)^j) ∧ T.K.g.Dom ((2:ℝ)^j) r := by
  have hp := hr.mono fun h ↦ lt_of_lt_of_le zero_lt_one h
  have l := Ev.and_iff.mp (hr.mono fun h ↦ level h)
  have k : Ev (0 < (2:ℝ)^index r) := by evt []; positivity
  refine ⟨index r, ?_, by dominance only [l, hp, k], by dominance only [l, hp, k]⟩
  evt [hp, hs]
  exact Nat.ceil_mono (div_le_div_of_nonneg_right (Real.log_le_log hp hs)
    (Real.log_nonneg (by norm_num)))

lemma freq_band (v : T.Valid) (j : ℋ ℕ) : Band T (freq T.s j) := by
  have h : Ev (1 ≤ (2:ℝ)^j) := by evt []; exact one_le_pow₀ (by norm_num)
  unfold Band freq
  refine ⟨?_, by dominance +defeq only [h]⟩
  evt [v.R0_pos] with k
  positivity

lemma freq_next (s : Span) (j) : freq s (j+1) = freq s j * 2 := by
  rw [freq, freq, pow_succ, mul_assoc]

lemma nb_price (v : T.Valid) : T.K.g.Dom (fun [Cur] ↦ (nb T.s : ℝ)) 1 := by
  have h : T.K.Bd 0 (Real.log (T.s.ℓ⁻¹ ^ 2)) :=
    Scale.Modt.log (by dominance only [v.sep]) (by dominance only [v.sep])
  unfold nb
  refine Scale.Bd.zero_iff.mp (Scale.Bd.ceil ?_ le_rfl)
  dominance only [h]

def high (s : Span) := freq s (nb s)

private lemma high_lo (v : T.Valid) : T.K.g.Dom (T.s.ℓ⁻¹ ^ 2) (high T.s) := by
  have hi : Ev (1 ≤ T.s.ℓ⁻¹ ^ 2) := by dominance only [v.sep]
  have h : Ev (T.s.ℓ⁻¹ ^ 2 ≤ (2:ℝ) ^ nb T.s) := hi.mono fun h ↦ (level h).1
  unfold high freq
  dominance +defeq only [h, v.sep]

end

section
variable {N : ℋ ℝ} (hξ : Ev (∀ i, |ξ i| ≤ N * T.s.core T.R i))
include hξ

/-- Highest scale covers a power-enlarged core frequency box. -/
lemma high_exact (v : T.Valid) (hx : T.In x) (hn : T.K.g.Dom N (√T.s.ℓ)⁻¹) :
    (soft T p x).Near (fun z ↦ disc T.s (high T.s) z.2 ξ = 1) := by
  apply Site.disc_exact
  have h : T.K.g.Dom (ζ T.s (high T.s) x ξ) (√T.s.ℓ) := by
    refine .pi fun i ↦ ?_
    unfold ζ
    dominance only [v.sep, v.par hx.time i, hξ.mono fun h ↦ h i, hn, v.core i, high_lo v]
  dominance only [v.sep, h]

/-- Well above the tangential cap (R), no division error on an enlarged core box. -/
lemma core_exact (w : T.Wave p L) (S : Site T x M) (hm : ¬ T.K.g.Dom M T.R)
    (hn : T.K.g.Dom N (√(M / T.R))) :
    (soft T p x).Near
      (fun z ↦ mainTerm T.s (L z.1).a M z.2 ξ = ann T.s M z.2 ξ) := by
  apply S.main_exact w
  have c := hξ.mono fun h ↦ h 0
  have d := hξ.mono fun h ↦ h 3
  simp only [Span.core, ixt_zero, ixt_last] at c d
  unfold tang ζ
  dominance +defeq only [S.v.par S.loc.time 0, S.v.par S.loc.time 3, c, d, hn, hm, S.v.sep, S.band]

end

/-! ## Geometry near the support -/

variable {y : ℋ (X 4)} {A : ℋ (X 4 → ℝ)}

@[price_unfold] def radius (s : Span) := s.R0 ^ (-0.5 : ℝ)

abbrev Close (T : Test ι) (x y : ℋ (X 4)) := Ev (‖y - x‖ ≤ radius T.s)

@[price_unfold] def baseSize (T : Test ι) (A : ℋ (X 4 → ℝ)) (x : ℋ (X 4)) (n : ℕ) : ℋ ℝ :=
  A x * T.s.rc x ^ n

namespace Close
omit [Fintype ι]
variable (h : Close T x y)
include h

lemma coord (i : Fin 4) : T.K.g.Dom (y i - x i) (radius T.s) :=
  (show T.K.g.Dom (y-x) (radius T.s) by dominance only [h]).coord i

lemma rev : Close T y x :=
  h.mono fun k ↦ (norm_sub_rev ..).trans_le k

variable (v : T.Valid)
include v

lemma rc : T.K.g.Dom (T.s.rc y) (T.s.rc x) := by
  refine v.rc_near_coords (by dominance only [h.coord 0, v.sep]) (.pi fun i ↦ ?_)
  simp only [Pi.sub_apply, xx]
  dominance only [h.coord (tx i), v.sep]

lemma baseSize_near (hx : T.In x) (hy : T.In y) (ha : T.EdgeSize A) (n : ℕ) :
    T.K.g.Dom (baseSize T A y n) (baseSize T A x n) := by
  dominance only [ha.near hy hx h, h.rc v]

lemma time : ordinary.Dom (y 3 - x 3) 1 := by dominance only [h.coord 3, v.sep]

lemma ti (i : Fin 2) :
    T.K.g.Dom (T.s.ti (y 3) i) (T.s.ti (x 3) i) ∧ T.K.g.Dom (T.s.ti (x 3) i) (T.s.ti (y 3) i) :=
  ⟨v.ti_near (h.time v) i, v.ti_near (h.rev.time v) i⟩

lemma buffer (hx : T.At (x 3)) (hy : Ev (T.s.lo ≤ y 3)) : T.At (y 3) :=
  v.buffer hx hy (by unfold Span.width; dominance only [h.coord 3, v.sep])

end Close

lemma Close.root_map (h : Close T x y) (v : T.Valid) :
    (root T p (x 3)).Map (root T p (y 3)) (fun z ↦ z) :=
  (root T p (y 3)).pay _ fun i ↦ (v.env i).near (by dominance only [h.coord 3, v.sep])

section
omit [Fintype ι]
variable (v : T.Valid)
include v

lemma radius_pos : Ev (0 < radius T.s) := by dominance only [v.sep]

lemma spatial_supp : Ev (∀ y : X 4, radius T.s / 2 ≤ ‖y‖ → spatial T.s y = 0) := by
  evt [v.R0_pos] with h
  have id : radius T.s = (√T.s.R0)⁻¹ := by
    unfold radius
    rw [Real.rpow_neg h.le, Real.sqrt_eq_rpow]; norm_num
  rw [id]
  intro y hy
  apply lowBall_zero
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  calc
    2 = (4 * √T.s.R0) * ((√T.s.R0)⁻¹ / 2) := by field_simp; norm_num
    _ ≤ _ := by gcongr

lemma spatial_sym {D : Box T.K ι} {g : ℋ (D.E → X 4)} (h : D.D g (radius T.s)) :
    D.S (fun z ↦ spatial T.s (g z)) 1 :=
  lowBall_sym (drift_smul h (by dominance only [v.sep]))

end

/-! ## The source gate -/

private lemma possible {s : Span} (hr : 0 < s.r) {y : X 4} (h : ¬ ∀ᶠ z in 𝓝 y, gate s z = 0) :
    |y 0| ≤ 8 * s.r ∧ ‖(s.R0 ^ (0.2 : ℝ)) • xx y‖ ≤ 2 ∧ s.lo ≤ y 3 := by
  refine ⟨?_, ?_, ?_⟩
  · by_contra! k
    apply h
    filter_upwards [(continuous_apply 0).abs.continuousAt.eventually (lt_mem_nhds k)] with z hz
    have g : 4 ≤ |z 0 / (2*s.r)| := by
      rw [abs_div, le_div_iff₀ (by positivity)]
      price only [hz, hr]
    unfold gate
    rw [low_zero, zero_mul, zero_mul]
    rw [← sq_abs]
    exact le_trans (by norm_num : (2:ℝ) ≤ 4^2) (pow_le_pow_left₀ (by norm_num) g 2)
  · by_contra! k
    have c : Continuous (fun z ↦ ‖(s.R0 ^ (0.2 : ℝ)) • xx z‖) := by unfold xx; fun_prop
    apply h
    filter_upwards [c.continuousAt.eventually (lt_mem_nhds k)] with z hz
    unfold gate
    rw [lowBall_zero hz.le, mul_zero, zero_mul]
  · by_contra! k
    apply h
    filter_upwards [(continuous_apply 3).continuousAt.eventually (gt_mem_nhds k)] with z hz
    unfold gate
    rw [low_zero (by linarith only [hz] : 2 ≤ s.lo + 3 - z 3), mul_zero]

omit [Fintype ι] in
lemma gate_zero (v : T.Valid) (hx : T.In x) (h : Close T x y) (hy : ¬ T.In y) :
    Ev (∀ᶠ z in 𝓝 y, gate T.s z = 0) := by
  by_contra g
  apply hy
  have k := (Ev.and_iff.mp ((v.r_pos.and (Ev.not_iff.mpr g)).mono fun t ↦ possible t.1 t.2))
  obtain ⟨k', k''⟩ := Ev.and_iff.mp k.2
  refine ⟨k.1.and ?_, h.buffer v hx.time k''⟩
  unfold Span.width
  dominance only [v.sep, k']

private lemma unity {s : Span} (hr : 0 < s.r) (a : ℝ)
    (ha : ∀ z : X 2, ‖z‖ ≤ a → lowBall z = 1) {x : X 4}
    (h : |x 0| < 2 * s.r) (k : ‖(s.R0 ^ (0.2 : ℝ)) • xx x‖ < a)
    (l : s.lo + 2 < x 3) :
    ∀ᶠ y in 𝓝 x, gate s y = 1 := by
  have c : Continuous (fun z ↦ ‖(s.R0 ^ (0.2 : ℝ)) • xx z‖) := by unfold xx; fun_prop
  filter_upwards [(continuous_apply 0).abs.continuousAt.eventually (gt_mem_nhds h),
    c.continuousAt.eventually (gt_mem_nhds k),
    (continuous_apply 3).continuousAt.eventually (lt_mem_nhds l)] with y h k l
  have u : |y 0 / (2*s.r)| ≤ 1 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2*s.r), div_le_one (by positivity)]
    exact h.le
  unfold gate
  rw [ha _ k.le, low_one, low_one (by linarith only [l]), mul_one, mul_one]
  rw [← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) u

omit [Fintype ι] in
lemma gate_one (v : T.Valid) (hd : ¬ T.K.Negl (T.s.d (x 3)))
    (h : T.K.g.Dom (1 : ℋ ℝ) (T.s.rc x)) :
    Ev (∀ᶠ y in 𝓝 x, gate T.s y = 1) := by
  obtain ⟨a, ha, w⟩ := lowBall_eq_one 2
  unfold Span.rc at h
  have k : Ev (‖(T.s.R0 ^ (0.2 : ℝ)) • xx x‖ < a) := by
    dominance only [v.sep, h, ha]
  have u : Ev (max (|x 0|-T.s.r) 0 < T.s.r) := by dominance +defeq only [v.sep, h]
  have l : Ev (T.s.lo + 2 < x 3) := by
    by_contra g
    have le := v.good.d_mono ((Ev.not_iff.mpr g).mono fun h ↦ le_of_not_gt h)
    have near : ordinary.Dom (T.s.lo + 2 - T.s.lo) 1 := by
      simp only [add_sub_cancel_left]
      dominance only
    dominance only [le, Span.ev_d_pos T.s (x 3), v.d_near near, v.good.lo_deep, hd]
  evt [k, u, l, v.r_pos] with k u l hr
  exact unity hr a w (by price only [u]) k l

abbrev rim (T : Test ι) (p : ℋ P) (x : ℋ (X 4)) := chart T p x (T.s.edge T.R x)

lemma gate_sym (v : T.Valid) (hx : T.In x) : (rim T p x).S (fun z ↦ gate T.s z.2) 1 := by
  let D := rim T p x
  have d (i) : D.D (fun z ↦ z.2 i) T.R⁻¹ :=
    (root T p (x 3)).fresh_coord i (by dominance only [v.sep, v.caps hx.time i])
  have h : D.S (fun z ↦ low ((z.2 0 / (2*T.s.r)) ^ 2)) 1 := by
    apply low_sym
    have l : D.S (fun z ↦ z.2 0) T.s.r :=
      ((d 0).mono (by dominance only [v.sep])).sym (by
        change T.K.g.Dom (x 0) _
        dominance only [hx.label])
    apply Gauge.Sym.drift
    simp only [sq, div_eq_mul_inv]
    steady D [l]
    dominance only
  have k : D.S (fun z ↦ lowBall ((T.s.R0 ^ (0.2 : ℝ)) • xx z.2)) 1 := by
    have g : D.D (fun z ↦ xx z.2) T.R⁻¹ := .pi fun i ↦ d (tx i)
    exact lowBall_sym (drift_smul g (by dominance only [v.sep]))
  have m : D.S (fun z ↦ low (T.s.lo + 3 - z.2 3)) 1 := by
    apply low_sym
    exact (Gauge.Drift.const _).sub ((d 3).mono (by dominance only [v.sep]))
  exact ((h.mul k).mul m).mono (by dominance only)

/-- Grade input size after removing the base and coarse factors. -/
@[price_unfold] def harsh (s : Span) (R : ℝ) (x : X 4) (i : Fin 3) :=
  R ^ i.val * s.V R x ^ (2 - i.val)

/-- Scalar grade component after gating. -/
structure Input (T : Test ι) (p : ℋ P) (A : ℋ (X 4 → ℝ)) (i : Fin 3)
    (f : ℋ (P → X 4 → ℂ)) : Prop where
  size : T.EdgeSize A
  zero {x y : ℋ (X 4)} : T.In x → Close T x y → ¬ T.In y →
    (rim T p y).Near (fun z ↦ f z.1 z.2 = 0)
  sym {x : ℋ (X 4)} (hx : T.In x) (n : ℕ) :
    (rim T p x).S (fun z ↦ f z.1 z.2) (baseSize T A x n * harsh T.s T.R x i)

lemma sum_cut (g : Grades E) (x : E) : (∑ i, g.cut i x) = x := by
  rw [← sum_apply, g.sum_eq]
  rfl

omit [Fintype ι] in
lemma harsh_bound (v : T.Valid) (x : ℋ (X 4)) (i : Fin 3) :
    T.K.g.Dom (harsh T.s T.R x i) (T.s.ℓ⁻¹ ^ 2) := by
  fin_cases i <;> norm_num [harsh] <;> dominance +defeq only [v.V x, v.sep]

section
variable (v : T.Valid) {g : Grades E} {f : ℋ (P → X 4 → E)} (h : T.Rhs p g f A)
include v h

lemma coord_input [FiniteDimensional ℝ E] (ha : T.EdgeSize A) (i : Fin 3) (j : Idx E) :
    Input T p A i (fun q x ↦ coord g i j (gated T.s (f q) x)) where
  size := ha
  zero hx k hy := by
    evt [gate_zero v hx k hy] with n
    filter_upwards [continuousAt_snd.eventually n] with z hz
    simp [gated, hz]
  sym hx n := by
    simp only [gated, map_smul, coord, ContinuousLinearMap.comp_apply]
    exact ((gate_sym v hx).smul
      (((h i _ hx n).clm (Auer.proj E j)).clm Complex.ofRealCLM)).mono (by dominance only)

variable (hx : T.In x)
include hx

lemma total_sym (n : ℕ) : (rim T p x).S (fun z ↦ f z.1 z.2) (baseSize T A x n * T.s.ℓ⁻¹ ^ 2) := by
  apply Gauge.Sym.congr (f := fun z ↦ ∑ i, g.cut i (f z.1 z.2))
  · exact .sum _ fun i _ ↦ (h i x hx n).mono (by dominance only [harsh_bound v x i])
  · exact Ev.all (.of_forall fun _ ↦ (sum_cut g _).symm)

lemma gate_error (n : ℕ) :
    (rim T p x).Tiny (fun z ↦ gated T.s (f z.1) z.2 - f z.1 z.2)
      (baseSize T A x n / T.s.d (x 3)) := by
  intro ε he
  have k (m : ℕ) : (rim T p x).S (fun z ↦ gated T.s (f z.1) z.2 - f z.1 z.2)
      (baseSize T A x m * T.s.ℓ⁻¹ ^ 2) :=
    .sub (((gate_sym v hx).smul (total_sym v h hx m)).mono (by dominance only))
      (total_sym v h hx m)
  have hd := v.d_size hx.time
  by_cases s : T.K.Negl (T.s.d (x 3))
  · exact (k n).mono (by dominance only [v.sep, s, he, hd])
  by_cases b : T.K.g.Dom (1 : ℋ ℝ) (T.s.rc x)
  · apply Gauge.Sym.zero.congr
    evt [gate_one v s b] with hk
    filter_upwards [continuousAt_snd.eventually hk] with z hz
    simp [gated, hz]
  obtain ⟨m, hm⟩ := rapid (K := T.K) (T.s.rc x)⁻¹ (by dominance only [b, v.rc hx])
    (ε*T.s.ℓ^2) (by dominance only [he, v.sep])
  exact (k (n+m)).mono (by
    simp only [baseSize, pow_add]
    dominance only [hm, hd, v.sep, v.rc hx])

end

/-! ## A majorant at the critical power -/

open MeasureTheory
variable {t : ℋ (X 4)} {cap : ℋ (X 4)}
section
omit [Fintype ι]

private lemma mass_mul {G : Gauge} {f : ℋ (X 4 → ℝ)} {r : ℋ ℝ}
    (h : G.MassDom volume f r) (c : ℋ ℝ) :
    G.MassDom volume (fun t ↦ c * f t) (r*c) :=
  h.scale c (h.int.mono fun k ↦ (k.const_mul _).aestronglyMeasurable)
    (fun _ ↦ by dominance only)

private lemma mass_sum {G : Gauge} {f : ℋ (ℕ → X 4 → ℝ)} {r : ℋ ℝ}
    (J : ℋ (Finset ℕ)) (h : ∀ j : ℋ ℕ, G.MassDom volume (f j) r) :
    G.MassDom volume (fun t ↦ ∑ j ∈ J, f j t) (J.card * r) := by
  have hf : Ev (∀ j, Integrable (f j)) := Ev.forall_iff.mpr fun j ↦ (h j).int
  have hg : Ev (Integrable (fun t ↦ ∑ j ∈ J, f j t)) :=
    hf.mono fun k ↦ integrable_finsetSum _ (fun j _ ↦ k j)
  have b : G.Dom (∑ j ∈ J, ∫ t, ‖f j t‖) (J.card * r) :=
    .hsum_card fun j _ ↦ (h j).bound
  refine ⟨hg, Gauge.Dom.trans (Gauge.Dom.of_le ?_) b⟩
  evt [hf, hg]
  rw [Real.norm_of_nonneg (by positivity), ← integral_finsetSum J (fun j _ ↦ (hf j).norm)]
  exact (integral_mono hg.norm (integrable_finsetSum _ (fun j _ ↦ (hf j).norm))
    (fun _ ↦ norm_sum_le ..)).trans (le_abs_self _)

private lemma mass_shift {G : Gauge} {f : ℋ (X 4 → ℝ)} {r : ℋ ℝ}
    (h : G.MassDom volume f r) (b : ℋ (X 4)) :
    G.MassDom volume (fun t ↦ f (t - b)) r := by
  refine ⟨h.int.mono fun hi ↦ (measurePreserving_sub_right ..).integrable_comp_of_integrable hi,
    h.bound.congr ?_⟩
  evt []
  exact ((measurePreserving_sub_right volume b).integral_comp
    (Homeomorph.subRight b).measurableEmbedding (fun t ↦ ‖f t‖)).symm

@[price_unfold] def peak (a t : X 4) :=
  (∏ i, a i) * (Torus.br (t/a⁻¹) ^ 5)⁻¹

def boost (a : X 4) (r : ℝ) : X 4 :=
  ixt (a 0) (fun i ↦ a (tx i) * r) (a 3)

private lemma peak_mass {G : Gauge} {a : ℋ (X 4)} (ha : Ev (∀ i, 0 < a i)) :
    G.MassDom volume (peak a) 1 := by
  apply (mass_mul (G.massDom_tail a⁻¹ (ha.mono fun h i ↦ inv_pos.mpr (h i))) _).trans
  simp only [Pi.inv_apply, Finset.prod_inv_distrib]
  dominance +defeq only

private lemma peak_nonneg {a : X 4} (ha : ∀ i, 0 < a i) (t : X 4) : 0 ≤ peak a t := by
  apply mul_nonneg (Finset.prod_nonneg fun i _ ↦ (ha i).le)
  positivity

private lemma boost_pos {a : X 4} (ha : ∀ i, 0 < a i) (j : ℕ) (i : Fin 4) :
    0 < boost a (2^j) i := by
  cases i using tx_cases <;> simp [boost, ixt_zero, ixt_tx, ixt_last, ha]

private lemma boost_prod (a : X 4) (r : ℝ) : (∏ i, boost a r i) = (∏ i, a i) * r^2 := by
  simp only [Fin.prod_univ_four]
  change a 0 * (a 1 * r) * (a 2 * r) * a 3 = _
  ring

/-- Critical majorant (see intro). -/
def density (s : Span) (x : X 4) (M : ℝ) (t : X 4) :=
  peak (α s x M) t + ∑ j ∈ Finset.range (nb s + 1),
    peak (boost (α s x M) (2^j)) (t - offset x)

namespace Site
variable (S : Site T x M)
include S

lemma density_mass (r : ℋ ℝ) : T.K.g.MassDom volume (fun t ↦ r * density T.s x M t) r := by
  have h : T.K.g.MassDom volume (density T.s x M) 1 := by
    unfold density
    refine (peak_mass S.α_pos).add ?_
    apply (mass_sum (r := 1) _ _).trans
    · simp only [Finset.card_range, Nat.cast_add, Nat.cast_one]
      dominance +defeq only [nb_price S.v]
    · exact fun j ↦ mass_shift (peak_mass (S.α_pos.mono fun k ↦ boost_pos k j)) _
  exact (mass_mul h r).trans (by dominance only)

lemma density_peak (t : ℋ (X 4)) : T.K.g.Dom (peak (α T.s x M) t) (density T.s x M t) := by
  apply Gauge.Dom.of_le
  evt [S.α_pos] with h
  rw [Real.norm_of_nonneg (peak_nonneg h _)]
  refine (le_add_of_nonneg_right ?_).trans (le_abs_self (density ..))
  exact Finset.sum_nonneg fun j _ ↦ peak_nonneg (boost_pos h j) _

private lemma density_boost (t : ℋ (X 4)) {j : ℋ ℕ} (hj : Ev (j ≤ nb T.s)) :
    T.K.g.Dom (peak (boost (α T.s x M) (2^j)) (t - offset x)) (density T.s x M t) := by
  apply Gauge.Dom.of_le
  evt [S.α_pos, hj] with h hj
  rw [Real.norm_of_nonneg (peak_nonneg (boost_pos h j) _)]
  refine le_trans ?_ (le_abs_self _)
  refine le_add_of_nonneg_of_le (peak_nonneg h _) ?_
  exact Finset.single_le_sum (fun k _ ↦ peak_nonneg (boost_pos h k) _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

end Site

/-- Singularity `V` at the target, capped at the band (but never below R). -/
def cropped (s : Span) (R : ℝ) (x : X 4) (M : ℝ) :=
  min (s.V R x) (max R M)

@[price_unfold] def fee (s : Span) (R : ℝ) (x : X 4) (M : ℝ) (i : Fin 3) :=
  R ^ i.val * cropped s R x M ^ (2 - i.val)

@[price_unfold] def paraCoord (s : Span) (x : X 4) : X 2 := fun i ↦ x (tx i) / s.ti (x 3) i

private lemma V_para (s : Span) (R : ℝ) (x : X 4) :
    s.V R x = max R (1 / (s.ℓ + ‖paraCoord s x‖)) := rfl

namespace Site
variable (S : Site T x M)
include S

lemma crop_price :
    Ev (0 < cropped T.s T.R x M) ∧
    T.K.g.Dom T.R (cropped T.s T.R x M) ∧
    T.K.g.Dom (cropped T.s T.R x M) (T.s.V T.R x) ∧
    T.K.g.Dom (cropped T.s T.R x M) (T.R + M) := by
  unfold cropped
  refine ⟨?_, ?_, ?_, ?_⟩ <;> dominance only [S.v.sep, S.v.V x, S.band]

variable (e : T.K.g.Dom (t / (α T.s x M)⁻¹) 1)
include e

lemma t_price (i : Fin 4) : T.K.g.Dom (t i) (α T.s x M i)⁻¹ := by
  have k := e.coord i
  simp only [Pi.div_apply, Pi.inv_apply] at k
  dominance only [k, S.α_price i]

private lemma t_para (i : Fin 2) : T.K.g.Dom (t (tx i) / T.s.ti (x 3) i) M⁻¹ := by
  have k := S.α_price (tx i)
  simp only [Span.par, ixt_tx] at k
  dominance +defeq only [S.t_price e (tx i), k, S.band]

variable (c : Close T x (x-t))
include c

private lemma geo : T.K.g.Dom (min M (T.s.V T.R (x-t))) (cropped T.s T.R x M) := by
  have h : T.K.g.Dom (paraCoord T.s x) (‖paraCoord T.s (x-t)‖ + M⁻¹) := by
    refine .pi fun i ↦ ?_
    have k := (Gauge.Dom.self_norm (G := T.K.g) (x := paraCoord T.s (x-t))).coord i
    have u : Ev ((x-t) (tx i) = x (tx i) - t (tx i)) := Ev.all rfl
    dominance +defeq only [k, c.ti S.v i, S.v.ti_size S.loc.time i, S.t_para e i, u, S.band]
  simp only [cropped, V_para]
  dominance +defeq (fuel := 2048) only [h, S.v.ℓ_pos, S.v.R_pos, S.band.1]

variable (bad : ¬ T.K.g.Dom (T.s.V T.R (x-t)) (cropped T.s T.R x M))
include bad

private lemma severe : T.K.g.Dom M (cropped T.s T.R x M) := by
  dominance only [S.geo e c, bad, S.band, S.v.V (x-t)]

omit e in
private lemma severe_t (i : Fin 2) :
    T.K.g.Dom ((x-t) (tx i) * T.s.V T.R (x-t)) (T.s.ti (x 3) i) := by
  have h : T.K.g.Dom (‖paraCoord T.s (x-t)‖ * T.s.V T.R (x-t)) 1 := by
    simp only [V_para] at bad ⊢
    dominance only [bad, S.crop_price, S.v.sep]
  have k := (Gauge.Dom.self_norm (G := T.K.g) (x := paraCoord T.s (x-t))).coord i
  dominance +defeq only [h, k, c.ti S.v i, S.v.ti_size S.loc.time i]

private lemma compression {j : ℋ ℕ}
    (hi : T.K.g.Dom ((2:ℝ)^j) (T.s.V T.R (x-t) / M)) :
    T.K.g.Dom ((t - offset x) / (boost (α T.s x M) (2^j))⁻¹) 1 := by
  refine .pi fun i ↦ ?_
  cases i using tx_cases <;>
    simp only [Pi.div_apply, Pi.sub_apply, Pi.inv_apply, div_inv_eq_mul,
      offset, boost, ixt_zero, ixt_tx, ixt_last, xx]
  · dominance +defeq only [S.t_price e 0]
  · rename_i i
    have h : Ev ((x-t) (tx i) = -(t (tx i) - x (tx i))) := by evt []; simp
    have p := S.α_price (tx i)
    simp only [Span.par, ixt_tx] at p
    dominance +defeq only [S.severe_t c bad i, h, hi, p, S.band]
  · dominance +defeq only [S.t_price e 3]

private lemma severe_bound : T.K.g.Dom
    ((∏ i, α T.s x M i) * (T.s.V T.R (x-t) / cropped T.s T.R x M)^2)
    (density T.s x M t) := by
  have h := S.severe e c bad
  obtain ⟨j, hj, hl, hi⟩ := choose_band (T := T) (T.s.V T.R (x-t) / M)
    (by dominance only [bad, h, S.band, S.v.V (x-t)])
    (by dominance only [S.v.V (x-t), S.band, S.v.sep])
  refine Gauge.Dom.trans ?_ (S.density_boost t hj)
  simp only [peak, boost_prod]
  have r := br T.K ((t-offset x) / (boost (α T.s x M) (2^j))⁻¹)
  dominance +defeq only [r, h, S.band, hl, S.compression e c bad hi]

omit bad in
lemma critical (i : Fin 3) :
    T.K.g.Dom ((∏ j, α T.s x M j) * harsh T.s T.R (x-t) i)
      (fee T.s T.R x M i * density T.s x M t) := by
  by_cases h : T.K.g.Dom (T.s.V T.R (x-t)) (cropped T.s T.R x M)
  · have r := br T.K (t / (α T.s x M)⁻¹)
    dominance only [h, e, r, S.density_peak t]
  · fin_cases i <;> norm_num [harsh, fee] <;>
      dominance +defeq only [h, S.severe_bound e c h, S.crop_price]

end Site

/-! ## Crossing the band -/

/-- Output cap: either general edge or slow (when the band is low). -/
inductive Path (T : Test ι) (x : ℋ (X 4)) (M : ℋ ℝ) : (ℋ (X 4)) → Prop where
  | rim : Path T x M (T.s.edge T.R x)
  | soft (h : T.K.g.Dom M T.R) : Path T x M (T.s.slow T.R x)

namespace Site
variable (S : Site T x M)
include S

lemma path_price (H : Path T x M @cap) (i : Fin 4) :
    T.K.g.Dom (T.s.slow T.R x i) (cap i) ∧ T.K.g.Dom T.R (cap i) := by
  cases H <;> constructor <;> dominance only [S.v.caps S.loc.time i]

/-- At frequencies below the reciprocal distance, freeze the source point to
pay the displacement derivative by the kernel. Otherwise we must let the
source point track the output. Then the edge cost there is payable. -/
private lemma W_stable (e : T.K.g.Dom (t / (α T.s x M)⁻¹) 1)
    (hm : ¬ T.K.g.Dom M (T.s.W T.R x)) :
    T.K.g.Dom (T.s.W T.R (x-t)) (T.s.W T.R x) := by
  have h : T.K.g.Dom (xx x - xx (x-t)) M⁻¹ := by
    refine .pi fun i ↦ ?_
    simp only [Pi.sub_apply, xx, sub_sub_cancel]
    dominance only [S.t_price e (tx i), S.α_price (tx i), S.band]
  unfold Span.W at hm ⊢
  dominance only [hm, h, S.v.sep, S.band]

lemma crossing (H : Path T x M @cap) (e : T.K.g.Dom (t / (α T.s x M)⁻¹) 1)
    (c : Close T x (x-t)) (i : Fin 4) (q : ¬ T.K.g.Dom (α T.s x M i) (cap i)) :
    T.K.g.Dom (T.s.edge T.R (x-t) i) (cap i) := by
  have l := (S.path_price H i).2
  cases i using tx_cases
  · exact l
  · rename_i i
    have hx := S.v.ti_size S.loc.time i
    have hy : Ev (0 < T.s.ti ((x-t) 3) i) := Ev.all (Span.ti_pos ..)
    have r := S.α_price (tx i)
    simp only [Span.par, ixt_tx] at r
    cases H with
    | soft h =>
      simp only [Span.edge, Span.slow, Span.cap, ixt_tx] at q ⊢
      dominance +defeq only [S.v.sep, S.v.W (x-t), q, r, h, hx, hy]
    | rim =>
      simp only [Span.edge, Span.cap, ixt_tx] at q ⊢
      by_cases h : T.K.g.Dom M (T.s.W T.R x)
      · dominance +defeq only [S.v.sep, S.v.W (x-t), S.v.W x, q, r, h, hx, hy]
      · dominance +defeq only [S.v.sep, S.v.W (x-t), S.v.W x, c.ti S.v i, hx, hy, S.W_stable e h]
  · exact l

end Site
end

variable {f : ℋ (P → X 4 → ℂ)} {i : Fin 3}

lemma Input.sample (hf : Input T p A i f) (v : T.Valid)
    {D : Box T.K ι} {q : ℋ (D.E → P)} {g : ℋ (D.E → X 4)}
    (hx : T.In x) (c : Close T x y) (pt : Ev (g D.x = y))
    (map : D.Map (root T p (x 3)) q) (ct : Ev (ContinuousAt g D.x))
    (dg : T.In y → ∀ j, D.D (fun z ↦ g z j) (T.s.edge T.R y j)⁻¹)
    (n : ℕ) :
    D.S (fun z ↦ f (q z) (g z)) (baseSize T A x n * harsh T.s T.R y i) := by
  by_cases hy : T.In y
  · have k : D.Map (rim T p y) (fun z ↦ (q z, g z)) :=
      (map.thenMap (c.root_map v)).pair pt (.of_inv (dg hy))
    exact (k.pull (hf.sym hy n)).mono (by dominance only [c.baseSize_near v hx hy hf.size n])
  · apply Gauge.Sym.zero.congr
    evt [hf.zero hx c hy, map.fits.uc.continuous, ct, map.pt, pt] with h a b r s
    have m := a.prodMk_nhds b
    rw [r, s] at m
    exact m.eventually h

/-! ## Convolution estimates -/

abbrev Pair := X 4 × X 4

/-- Two trial displacements. On the diagonal this is the quantization at
the displaced point; second derivatives in the second trial can be computed
exactly by the Fourier multiplier. -/
def trials (s : Span) (b : Symbol) (f : X 4 → ℂ) (x : X 4) (u : Pair) : ℂ :=
  ∫ y, Torus.ift (b (x+u.1)) (x+u.2-y) * (spatial s (x+u.1-y) * f y)

lemma trials_diag (s : Span) (b : Symbol) (f : X 4 → ℂ) (x u : X 4) :
    trials s b f x (u, u) = op (spatial s) b f (x+u) := rfl

lemma trials_origin (s : Span) (b : Symbol) (f : X 4 → ℂ) (x : X 4) :
    trials s b f x 0 = op (spatial s) b f x :=
  (trials_diag s b f x 0).trans (by rw [add_zero])

abbrev rates (s : Span) (x : X 4) (m : ℝ) : Fin 4 ⊕ Fin 4 → ℝ :=
  Sum.elim (fun _ ↦ √s.R0) (α s x m)

abbrev booth (T : Test ι) (p : ℋ P) (x : ℋ (X 4)) (M : ℋ ℝ) (cap : ℋ (X 4)) :=
  seat T p x cap Pair (rates T.s x M)

private lemma flip (g : X 4 → ℂ) (b : X 4) : (∫ y, g y) = ∫ t, g (b-t) :=
  ((Measure.measurePreserving_sub_left volume b).integral_comp
    (Homeomorph.subLeft b).measurableEmbedding g).symm

open scoped Classical

private def frozen (T : Test ι) (x : ℋ (X 4)) (M : ℋ ℝ) (cap : ℋ (X 4)) : Set (Fin 4) :=
  {i | T.K.g.Dom (α T.s x M i) (cap i)}

-- Change of variables at fixed output basepoint x: source point is
-- pin J x y - t, where y is the varying output point. Hence x-t at y=x.

private def pin (J : Set (Fin 4)) (x y : X 4) : X 4 :=
  fun i ↦ if i ∈ J then x i else y i

private lemma pin_self (J : Set (Fin 4)) (x : X 4) : pin J x x = x := by
  ext; simp [pin]

private lemma pin_cont (J : Set (Fin 4)) (x : X 4) : Continuous (pin J x) := by
  refine continuous_pi fun i ↦ ?_
  by_cases h : i ∈ J <;> simp [pin, h, continuous_apply, continuous_const]

private abbrev Args (P : Type) := ((P × X 4) × Pair) × X 4

private def visit (J : Set (Fin 4)) (x : X 4) (z : Args P) :=
  pin J x z.1.1.2 - z.2

private def slide (J : Set (Fin 4)) (x : X 4) (z : Args P) :=
  (z.1.1.2 - pin J x z.1.1.2) + z.2

private def paint (s : Span) (J : Set (Fin 4)) (x : X 4) (b : P → Symbol)
    (f : P → X 4 → ℂ) (z : Args P) : ℂ :=
  Torus.ift (b z.1.1.1 (z.1.1.2 + z.1.2.1)) (slide J x z + z.1.2.2) *
    (spatial s (slide J x z + z.1.2.1) * f z.1.1.1 (visit J x z))

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P ι] [Fintype ι] in
private lemma trials_integral (s : Span) (J : Set (Fin 4)) (x : X 4)
    (b : P → Symbol) (f : P → X 4 → ℂ) (z : (P × X 4) × Pair) :
    trials s (b z.1.1) (f z.1.1) z.1.2 z.2 = ∫ t, paint s J x b f (z, t) := by
  unfold trials paint slide visit
  rw [flip _ (pin J x z.1.2)]
  have e (a b c d : X 4) : a + b - (c - d) = a - c + d + b := by abel
  simp only [e]

private def toll (s : Span) (x : X 4) (m : ℝ) : X 4 :=
  fun j ↦ α s x m j + s.ℓ⁻¹

namespace Site

variable (S : Site T x M) (H : Path T x M @cap)
local notation "J" => frozen T x M cap
local notation "D" => Box.more (booth T p x M cap) t (toll T.s x M)

private lemma entry : (D).Map (chart T p x cap) (fun z ↦ z.1.1) :=
  ((booth T p x M cap).drop _ _).thenMap (seat_drop ..)

private lemma parameter : (D).Map (root T p (x 3)) (fun z ↦ z.1.1.1) :=
  entry.thenMap ((root T p (x 3)).drop _ _)

include S H

private lemma knob_view : (D).Map (knob T p x) (fun z ↦ (z.1.1, z.1.2.1)) :=
  (((booth T p x M cap).drop _ _).thenMap
    (seat_fst T p x cap (X 4) (fun _ ↦ √T.s.R0) (X 4) (α T.s x M))).thenMap
      (seat_pay T p x (T.s.slow T.R x) _ _ (fun j ↦ (S.path_price H j).1))

private lemma point_d (j : Fin 4) : (D).D (fun z ↦ z.1.1.2 j) (cap j)⁻¹ :=
  entry.pullD ((root T p (x 3)).fresh_coord j (by dominance only [S.path_price H j, S.v.sep]))

omit H in
private lemma fresh_d (j : Fin 4) : (D).D (fun z ↦ z.2 j) (α T.s x M j + T.s.ℓ⁻¹)⁻¹ :=
  (booth T p x M cap).fresh_coord j (by unfold toll; dominance only [S.α_price j, S.v.sep])

private lemma slide_d (j : Fin 4) : (D).D (fun z ↦ slide J x z j) (α T.s x M j)⁻¹ := by
  simp only [slide, pin, Pi.add_apply, Pi.sub_apply]
  refine .add ?_ ((S.fresh_d j).mono (by dominance only [S.α_price j, S.v.sep]))
  by_cases h : j ∈ J
  · simp only [ite_eq_left h]
    change T.K.g.Dom _ _ at h
    exact ((S.point_d H j).mono (by dominance only [h, S.α_price j])).sub (.const _)
  · simp only [ite_eq_right h, sub_self]
    exact .const _

private lemma visit_d (j : Fin 4) : (D).D (fun z ↦ visit J x z j) 1 := by
  refine (((S.point_d H j).mono (by dominance only [S.path_price H j, S.v.sep])).sub
    ((S.slide_d H j).mono (by dominance only [S.α_price j, S.v.sep, S.band]))).congr ?_
  exact Ev.all <| Eventually.of_forall fun z ↦ by simp [slide, visit, ← sub_sub]

private lemma visit_cont : Ev (ContinuousAt (visit J x) (D).x) := by
  have h : (D).D (visit J x) 1 := .pi (S.visit_d H)
  exact h.uc.continuous

omit S H in
private lemma visit_pt : Ev (visit J x (D).x = x - t) := by
  evt []
  change pin _ x x - t = _
  rw [pin_self]

private lemma visit_cheap (e : T.K.g.Dom (t / (α T.s x M)⁻¹) 1)
    (c : Close T x (x-t)) (hy : T.In (x-t)) (j : Fin 4) :
    (D).D (fun z ↦ visit J x z j) (T.s.edge T.R (x-t) j)⁻¹ := by
  simp only [visit, pin, Pi.sub_apply]
  have k := S.v.caps hy.time j
  refine .sub ?_ ((S.fresh_d j).mono (by dominance only [S.α_price j, S.v.sep, k, S.v.core j]))
  by_cases h : j ∈ J
  · simp only [ite_eq_left h]
    exact .const _
  · simp only [ite_eq_right h]
    exact (S.point_d H j).mono (by dominance only [k, S.crossing H e c j h])

private lemma brush_d (j : Fin 4) : (D).D (fun z ↦ (slide J x z + z.1.2.1) j) (radius T.s) :=
  .add ((S.slide_d H j).mono (by dominance only [S.v.sep, S.band, S.α_price j]))
    ((S.knob_view H).pullD (seat_coord _ _ _ _ _ _ j (by dominance only [S.v.sep])))

private lemma spatial_ok : (D).S (fun z ↦ spatial T.s (slide J x z + z.1.2.1)) 1 :=
  spatial_sym S.v (.pi (S.brush_d H))

private lemma kernel_view :
    (D).Map ((knob T p x).more t (α T.s x M))
      (fun z ↦ ((z.1.1, z.1.2.1), slide J x z + z.1.2.2)) := by
  refine (S.knob_view H).pair ?_ (.of_inv fun j ↦ ?_)
  · evt []
    change (x - pin _ x x) + t + 0 = _
    rw [pin_self, sub_self, zero_add, add_zero]
  · have h : (booth T p x M cap).D (fun z ↦ z.2.2 j) (α T.s x M j)⁻¹ :=
      seat_coord T p x cap Pair (rates T.s x M) (.inr j)
        (by simp only [rates, Sum.elim_inr]; dominance only [S.α_price j])
    exact (S.slide_d H j).add (((booth T p x M cap).drop _ _).pullD h)

variable {b : ℋ (P → Symbol)} {s : ℋ ℝ} (hb : Tile T p x M b s)
  (hf : Input T p A i f) (n : ℕ) (c : Close T x (x-t))
include hb hf c

private lemma inside
    (e : T.K.g.Dom (t / (α T.s x M)⁻¹) 1) :
    (D).S (paint T.s J x b f)
      (baseSize T A x n * fee T.s T.R x M i * s * density T.s x M t) := by
  have k : (D).S (fun z ↦ f z.1.1.1 (visit J x z))
      (baseSize T A x n * harsh T.s T.R (x-t) i) :=
    hf.sample S.v S.loc c visit_pt parameter (S.visit_cont H) (S.visit_cheap H e c) n
  exact (((S.kernel_view H).pull (hb.kernel S t 0)).mul
    (((S.spatial_ok H).clm Complex.ofRealCLM).mul k)).mono
    (by dominance only [S.critical e c i])

omit hb hf c H [Fintype ι] in
private lemma crude :
    T.K.g.Dom (harsh T.s T.R (x-t) i)
      (fee T.s T.R x M i * T.s.ℓ⁻¹ ^ 2) := by
  dominance only [S.crop_price, S.v.sep, harsh_bound S.v (x-t) i]

private lemma tail
    (e : ¬ T.K.g.Dom (t / (α T.s x M)⁻¹) 1) :
    (D).S (paint T.s J x b f)
      (baseSize T A x n * fee T.s T.R x M i * s * density T.s x M t) := by
  apply Box.absorb T.s.ℓ⁻¹
  have lo : T.K.g.Dom (1 : ℋ ℝ) T.s.ℓ⁻¹ := by dominance only [S.v.sep]
  have pay := (D).pay_up lo
  have k : ((D).up T.s.ℓ⁻¹).S (fun z ↦ f z.1.1.1 (visit J x z))
      (baseSize T A x n * harsh T.s T.R (x-t) i) :=
    hf.sample («D» := (D).up T.s.ℓ⁻¹) S.v S.loc c (visit_pt (p := p)) (pay.thenMap parameter)
      (S.visit_cont H) (fun hy j ↦ drift_up (S.visit_d H j) lo
        (by dominance only [S.v.caps hy.time j, S.v.core j, S.v.sep])) n
  intro m
  let r : ℋ ℝ := Torus.br (t / (α T.s x M)⁻¹)
  have hr : ¬ T.K.g.Dom r 1 := by
    unfold r
    dominance only [e, br T.K (t / (α T.s x M)⁻¹)]
  obtain ⟨j, hj⟩ := rapid r hr (T.s.ℓ^2/T.s.ℓ⁻¹^m) (by dominance only [S.v.sep])
  refine ((pay.pull ((S.kernel_view H).pull (hb.kernel S t (j+5)))).mul
    ((pay.pull ((S.spatial_ok H).clm Complex.ofRealCLM)).mul k)).mono ?_
  unfold r at hj
  simp only [pow_add]
  dominance only [S.density_peak t, S.crude (t := t) (i := i), hj, S.v.sep]

omit H hb hf c in
private lemma paint_supp :
    (booth T p x M cap).Near
      (fun z ↦ Function.support (fun t ↦ paint T.s J x b f (z, t)) ⊆
        Metric.closedBall 0 (radius T.s)) := by
  evt [radius_pos S.v, spatial_supp S.v] with hp hs
  let g := fun z : (P × X 4) × Pair ↦ ‖(z.1.2 - pin J x z.1.2) + z.2.1‖
  have w : Continuous (pin J x) := pin_cont ..
  have cont : Continuous g := by unfold g; fun_prop
  have h : g ((p, x), 0) < radius T.s / 2 := by
    simpa only [g, pin_self, Prod.fst_zero, sub_self, add_zero, norm_zero] using half_pos hp
  filter_upwards [cont.continuousAt.eventually (gt_mem_nhds h)] with z hz t hn
  have k : ‖slide J x (z, t) + z.2.1‖ < radius T.s / 2 := by
    by_contra! u
    apply hn
    dsimp only [paint]
    rw [hs _ u, Complex.ofReal_zero, zero_mul, mul_zero]
  rw [Metric.mem_closedBall, dist_zero_right]
  calc ‖t‖
    _ = ‖(slide J x (z, t) + z.2.1) - ((z.1.2 - pin J x z.1.2) + z.2.1)‖ := by simp [slide]
    _ ≤ radius T.s := (norm_sub_le ..).trans ((add_le_add k.le hz.le).trans (add_halves _).le)

omit c

/-- Differentiated band convolution, through the two trial derivatives. -/
theorem trials_sym :
    (booth T p x M cap).S
      (fun z ↦ trials T.s (b z.1.1) (f z.1.1) z.1.2 z.2)
      (baseSize T A x n * fee T.s T.R x M i * s) := by
  refine ((booth T p x M cap).weighted (toll T.s x M)
    (f := fun z t ↦ paint T.s J x b f (z, t)) (by evt []; exact isCompact_closedBall ..)
    S.paint_supp (S.density_mass _) (fun t ht ↦ ?_)).congr
      (Ev.all (.of_forall fun z ↦ trials_integral ..))
  have ct : Close T x (x-t) := ht.mono fun h ↦ by simpa using h
  by_cases e : T.K.g.Dom (t / (α T.s x M)⁻¹) 1
  · exact S.inside H hb hf n ct e
  · exact S.tail H hb hf n ct e

theorem op_sym :
    (chart T p x cap).S
      (fun z ↦ op (spatial T.s) (b z.1) (f z.1) z.2)
      (baseSize T A x n * fee T.s T.R x M i * s) := by
  simpa only [trials_origin] using (seat_insert ..).pull (S.trials_sym H hb hf n)

end Site

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LImpl.Edge
