module

public import OAI.NumberTheory.EffectiveVojta.Jacobian.AugmentedDiscrepancy
public import OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
import OAI.NumberTheory.EffectiveVojta.Jacobian.BasePowers
import OAI.NumberTheory.EffectiveVojta.Jacobian.TargetSplitting
import OAI.NumberTheory.ABC.Witt.Expand
import OAI.NumberTheory.ABC.Witt.JetBasic
import OAI.NumberTheory.Transcendence.Arith.Scl

/-!
# Correction of jet discrepancies

After digit substitution, split the discrepancy multipliers by the exponent
of the base slot. Adjust the coefficient at the threshold so that the
low-degree part vanishes at the target. Subtract that part times the
corresponding discrepancy factor. On jets the remainder has the full
prescribed factor by the splitting and the two-scale discrepancy identities.

The energy bounds are independent of the digit parameter `K`.
-/

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing

open OAI.NumberTheory.ABC.Witt MvPolynomial Filter

variable {B K H : ℝ}

namespace Augmented

variable (a : Augmented B K H) {p : ℕ} [Fact p.Prime]

local notation "R" => WP (Option a.ι) a.s (ZMod p)
local notation "S" => WP a.Axis a.s (ZMod p)
local notation "Q" => lastWeight p a.s
local notation "θ" => basePower p a.s (ι := a.Axis) none
local notation "smallFac" => basePower p a.s (some a.d)
local notation "largeFac" => basePower p a.s none ^ a.L * smallFac

/-! ## Digit substitution -/

variable (p) in
private def input (i : Option a.ι) : MvPolynomial a.Axis (W p a.s (ZMod p)) :=
  MvPolynomial.map (Int.castRingHom _) (a.code i)

private def pull : R →ₐ[ZMod p] S :=
  waeval (fun i => expandW (a.input p i))

private lemma eval_input (x : a.Axis → ℤ) (i) :
    eval (center p a.s x) (a.input p i) = center p a.s (a.decode x) i := by
  unfold center input decode
  simpa only [Function.comp_def, Int.coe_castRingHom] using
    (map_eval (Int.castRingHom (W p a.s (ZMod p))) x (a.code i)).symm

private lemma eval_pull (x : a.Axis → ℤ) (f : R) :
    waeval (center p a.s x) (a.pull f) = waeval (center p a.s (a.decode x)) f := by
  simp only [pull, algHom_waeval, map_waeval_expandW_self, eval_input]

private lemma jet_pull (x : a.Axis → ℤ) {f g : R} {d : ℝ}
    (h : Jet (center p a.s (a.decode x)) d f g) :
    Jet (center p a.s x) d (a.pull f) (a.pull g) := by
  apply Jet.expandW
  simpa only [eval_input] using h

private lemma pull_base (i) :
    a.pull (basePower p a.s i) = (aeval (fun j => X (j, 0)) (a.code i)) ^ Q := by
  rw [basePower, map_pow, pull, waeval_X, ← W.base_apply, base_expandW, input, MvPolynomial.map_map,
    rename_eq_aeval, Subsingleton.elim (W.base.comp _) (algebraMap ℤ (ZMod p)),
    aeval_map_algebraMap]
  rfl

private lemma pull_large :
    a.pull largeFac = θ ^ a.L * a.pull smallFac := by
  rw [map_mul, map_pow, pull_base, code, Option.elim_none, aeval_X]
  rfl

private lemma pull_mult :
    (aeval (fun j => X (j, 0)) a.mult) ^ Q = a.pull largeFac := by
  rw [pull_large, pull_base, mult, map_mul, map_pow, aeval_X, mul_pow, pow_right_comm]
  rfl

/-! ## Degree and energy bounds -/

variable (g : Scale B K H)
include g

local notation "goalLow" => (a.T - 1 / B ^ 3) * K
local notation "goalHigh" => B ^ 3 * K

section
variable {f : WP (Option a.ι) a.s (ZMod p)} (hf : Deg (wt p) (B * lastWeight p a.s) f)
include hf

-- Each block has length at most K times its logarithmic size plus one.
private lemma cost {r : ℝ} (h : Deg (scaledWt p a.size) (r * Q) f) :
    DegreeEnergyBounds (K * r + B) (B ^ 3 / 2) (a.pull f) := by
  constructor
  · let w := fun i => K * a.size i + 1
    have eq : scaledWt p (s := a.s) w = K • scaledWt p a.size + wt p := by
      funext
      simp [w, scaledWt, add_mul, mul_assoc]
    have hs : Deg (scaledWt p w) ((K * r + B) * Q) f := by
      rw [eq, add_mul, mul_assoc]
      exact (h.scaled g.Kpos.le).add_weight hf
    exact hs.waeval_scaled fun i =>
      (((Deg.total _).mono (a.degree_code g i)).map _).expandW
  · refine (hf.to_energy.mono ?_).waeval_energy fun _ => WEnergy.expandW _
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    scl only [a.hs', g.hB]

private lemma rough : DegreeEnergyBounds (goalHigh / 2) (B ^ 3 / 2) (a.pull f) := by
  have h : Deg (scaledWt p a.size) (B ^ 2 * Q) f := by
    rw [sq, mul_assoc]
    exact (hf.scaled g.Bpos.le).mono_weight fun i =>
      mul_le_mul_of_nonneg_right (a.size_le g _) (wt_nonneg p i)
  exact (a.cost g hf h).mono (by scl only [g.hB, g.oneK]) le_rfl

-- The degree away from the base has a smaller bound.
private lemma cost_away : Deg (scaledWt p away) (B ^ 3 / 2 * Q) (a.pull f) := by
  refine (hf.mono ?_).waeval_wt fun i => ((a.away_code i).map _).expandW_scaled
  exact mul_le_mul_of_nonneg_right (by scl only [g.hB]) (Nat.cast_nonneg _)

end

private lemma room :
    B ^ 3 + (K * (a.T - 1 / B) + B) ≤ goalLow := by
  have gap : B ^ 3 + B + K / B ^ 3 ≤ K / B := by scl only [g.hB, g.expB]
  linear_combination gap

/-! ## Single correction -/

/-- Split a discrepancy summand after pulling it to the digit space. The
correction has bounded degree and vanishes at the target. On jets where `Y`
admits the smaller factor, the remainder admits the larger factor. -/
private lemma term {x₀ : a.Axis → ℤ} (hx₀ : (x₀ none : ZMod p) ≠ 0)
    {M Y Z : R} (hM : Deg (wt p) (B * Q) M) (hY : Deg (wt p) (B * Q) Y)
    (hZ : Deg (wt p) (B * Q) Z)
    (hy : Deg (scaledWt p a.size) ((a.size (some a.d) - 1 / B) * Q) Y) :
    ∃ c d : S, DegreeEnergyBounds goalLow (B ^ 3) c ∧ DegreeEnergyBounds goalHigh (B ^ 3) d ∧
      waeval (center p a.s x₀) c = 0 ∧
      ∀ x : a.Axis → ℤ,
        Jet (center p a.s (a.decode x)) (Q / 2) Y (smallFac * Z) →
        Jet (center p a.s x) (Q / 2) (a.pull (M * Y) - c) (a.pull largeFac * d) := by
  have hb := g.Bpos
  have hk := g.Kpos
  obtain ⟨r, q, hr, hq, zero, mq⟩ := (a.rough g hM).split
    (a.cost_away g hM) (by positivity) (by positivity) a.L hx₀
  refine ⟨r * a.pull Y, q * a.pull Z, ?_, ?_, by rw [map_mul, zero, zero_mul], ?_⟩
  · refine (hr.mul (a.cost g hY hy)).mono ?_ (add_halves _).le
    rw [add_halves]
    -- The difference in logarithmic sizes bounds the additional degree `L`.
    linear_combination a.size_L g + a.room g
  · exact (hq.mul (a.rough g hZ)).mono (add_halves _).le (add_halves _).le
  · intro x h
    rw [map_mul, mq, add_mul, add_sub_cancel_left, pull_large,
      mul_mul_mul_comm _ (a.pull smallFac), ← map_mul (a.pull) smallFac]
    exact (a.jet_pull x h).mul_left _

/-! ## Correcting -/

private lemma correct {x₀ : a.Axis → ℤ} (hx : a.decode x₀ = a.z₀)
    (ne : (x₀ none : ZMod p) ≠ 0) (F : Finset (a.Axis → ℤ))
    (discrepancy : HasDiscrepancy p a.s B a.T H a.d a.L a.z₀ (F.image a.decode)) :
    ∃ f u : S, Obstruction.HasAgreement (B ^ 3) a.T K a.mult x₀ F f u := by
  obtain ⟨I, fin, V, W', M, Y, Z, hV, hW, hM, hY, hZ, v, y, nv, jet⟩ := discrepancy
  choose c d hc hd zero terms using fun i =>
    a.term g ne (hM i) (hY i) (hZ i) (y i)
  let f := a.pull V - ∑ i, c i
  let u := a.pull W' + ∑ i, d i
  -- Degree and energy bounds
  have hb := g.Bpos
  have hk := g.Kpos
  have he : B ^ 3 / 2 ≤ B ^ 3 := half_le_self (by positivity)
  have hf : DegreeEnergyBounds goalLow (B ^ 3) f := by
    refine ((a.cost g hV v).mono ?_ he).sub (DegreeEnergyBounds.sum hc)
    exact (le_add_of_nonneg_left (by positivity)).trans (a.room g)
  have hu : DegreeEnergyBounds goalHigh (B ^ 3) u :=
    ((a.rough g hW).mono (half_le_self (by positivity)) he).add (DegreeEnergyBounds.sum hd)
  refine ⟨f, u, hf.deg, hf.en, hu.deg, hu.en, ?_, ?_⟩
  · -- Target
    change waeval (center p a.s x₀) f ≠ 0
    simpa only [f, map_sub, map_sum, zero, Finset.sum_const_zero, sub_zero,
      eval_pull, hx] using nv
  · -- Agreement
    intro x hxF
    obtain ⟨hv, hy⟩ := jet _ (Finset.mem_image_of_mem _ hxF)
    refine ((a.jet_pull x hv).sub (Jet.refl _)).trans ?_
    unfold u
    rw [show p ^ (a.s - 1) = Q from rfl, pull_mult, map_add, map_mul, map_sum,
      add_sub_assoc, ← Finset.sum_sub_distrib, mul_add, Finset.mul_sum]
    exact (Jet.refl _).add (Jet.sum fun i _ => terms i x (hy i))

end Augmented

/-- Digit encoding and correction yield jet agreement. -/
public theorem nonempty_jetAgreement (g : Scale B K H) (a : Augmented B K H) : Nonempty Obstruction.JetAgreement := by
  obtain ⟨x, hx, small⟩ := a.target g
  have val := a.value_mult hx
  have one := g.oneB.trans g.cube
  refine ⟨{
    C := B ^ 3
    d := a.T
    K := K
    H := H
    hC := g.hB.trans g.cube
    hd := (div_le_one_of_le₀ one (zero_le_one.trans one)).trans a.hT
    hd' := a.hT'.trans g.cube
    hK := g.hK
    hH := g.hH
    s := a.s
    hs := a.hs
    hs' := a.hs'.trans g.cube
    σ := a.Axis
    card := a.card_axis g
    label := a.label ∘ a.decode
    z₀ := x
    good := show a.label (a.decode x) from hx.symm ▸ a.good
    small := small
    e := a.e
    e_ne := a.e_ne
    e_le := a.e_le.trans (Real.exp_monotone (mul_le_mul_of_nonneg_right g.cube g.Hpos.le))
    lift := a.lift_digits g hx
    m₀ := a.mult
    degree := a.degree_mult g
    norm := a.norm_mult g
    value := by rw [val, Real.log_exp]
    nonvanishing := ?_
    agree := ?_
  }⟩
  · exact_mod_cast (abs_pos.mp (val.symm ▸ Real.exp_pos _))
  · intro F hF
    have good : ∀ z ∈ F.image a.decode, a.label z := by
      intro z hz
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
      exact hF w hw
    have ne : x none ≠ 0 := by
      rw [← a.decode_none x, hx]
      exact_mod_cast a.base_pos.ne'
    refine ((a.jets _ good).and_eventually (eventually_cast_ne ne)).mono ?_
    rintro p ⟨⟨inst, discrepancy⟩, hp⟩
    exact ⟨inst, a.correct g hx hp F discrepancy⟩

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
