module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Low.Frob
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Low.Reach
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Transfer.Profile
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.Gain
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Holds
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Low.Dilation

/-!
# Invoking the tag test

Here we verify the hypothesis of transfer at an eligible horizontal coordinate
μ, i.e. when pμ is near some ℓ in the trimmed band. Given a spectral algebra
respecting certified tags at the gap μ · 3/4, we obtain a tag test by:

* dilating momenta, taking that coordinate to 1 and gap to 3/4;
* twisting reduction by inverse Frobenius.

The second step is crucial: we now get exactly the needed first tags for
the lows from their sensor installations using the Frobenius congruence.
-/

public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open Momentum Filter Topology in
/-- Evaluate a horizontal profile at a momentum with finite
horizontal coordinate. -/
lemma PL.eval_horizontal (f : PL) {g : ℝ → ℝ} (cg : Continuous g)
    (h : ∀ x, f x = g (x 0)) {P : Momentum} {s : ℝ} (hs : P.s = s) :
    f.eval P = g s := by
  have ht : Tendsto (fun Q : Momentum => Q.s.toReal) (𝓝 P) (𝓝 s) := by
    simpa [Function.comp_def, hs] using
      (EReal.tendsto_toReal (a := P.s) (by simp [hs]) (by simp [hs])).comp
        (continuous_s.tendsto P)
  refine tendsto_nhds_unique_of_frequently_eq (f.continuous_eval.tendsto P)
    (((continuous_coe_real_ereal.comp cg).tendsto s).comp ht)
    ((mem_closure_iff_frequently.mp (denseRange_of P)).mono ?_)
  rintro _ ⟨x, rfl⟩
  simp [h]

namespace Activation.LowSensors

open Momentum Primes Real NumberField IsLocalRing
open OAI.NumberTheory.Transcendence.Arith (FinPlace)
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {K : Type} [Field K] [NumberField K]
variable {Q : DigitPrime K} {sa : ScaleParams} {s : Scale Q.q sa}
variable {E : Type} {S : Sensors (𝓞 K) E} {v : FinPlace K} {h : Gal(K/ℚ)}
variable {μ ℓ ρ : ℝ}

private lemma dilate_gap (hμ : 0 < μ) {u : Plane} {P : Momentum}
    (hp : ((3 / 4 : ℝ) : EReal) < P.coord u) :
    (↑(μ * (3 / 4)) : EReal) < (dilation hμ P).coord u := by
  rw [coord_dilation, ← scaleE_coe hμ, OrderIso.lt_iff_lt]
  exact hp

private lemma coord_dest {P : Momentum} {t : ℝ} (hs : P.s = t) (a : Low Q E) :
    P.coord a.dest = ↑(a.v * t) := by
  have haxis : axis = EuclideanSpace.single 0 1 := by
    ext i; fin_cases i <;> simp
  rw [Low.dest, coord_smul, haxis, ← Momentum.s, hs, EReal.coe_mul]

private lemma q_ne (hv : s.m < v.resPrime.val) :
    (Q.q : ResidueField v.whole) ≠ 0 := by
  rw [← map_natCast (residue v.whole), ← map_natCast v.toWhole]
  rw [Ne, v.residue_toWhole_eq_zero, v.natCast_mem]
  have hq : Q.q ≤ s.m := by
    rw [s.m_pow]
    simpa using Nat.pow_le_pow_right Q.prime_q.pos (show 1 ≤ s.u from s.u_pos)
  exact Nat.not_dvd_of_pos_of_lt Q.prime_q.pos (hq.trans_lt hv)

/-- First-tag certificate reaching the depth required by the low
condition of the tag test, after undoing momentum normalization. -/
private lemma first (hf : IsFrob v h⁻¹) (V : View Plane E)
    {a : Low Q E} (hr : Reaches S a ρ)
    (hμ : 0 < μ) (hℓ : 0 < ℓ)
    (hd : |log (v.resPrime.val * μ) - log ℓ| ≤ ρ)
    {P : Momentum} {x : ℝ} (hs : P.s = x) (hx : ℓ * x ∈ a.S.carrier) :
    ∃ f, ((S.map v.toWhole).bose V).Tag v.resPrime.val 1
        (Signal.C (v.toWhole ∘ (h • a.x))) f ∧
      (dilation hμ P).coord a.dest ≤ f.eval (dilation hμ P) := by
  -- The sensor will be evaluated at p μ x, close to ℓ x.
  let p : ℝ := v.resPrime.val
  have hp : 0 < p := Nat.cast_pos.mpr v.resPrime.property.pos
  have hx' := pos_of_mul_pos_right (a.S.pos_of_mem hx) hℓ.le
  have hd' : |log (p * (μ * x)) - log (ℓ * x)| ≤ ρ := by
    rw [← mul_assoc, log_mul (mul_pos hp hμ).ne' hx'.ne',
      log_mul hℓ.ne' hx'.ne', add_sub_add_right_eq_sub]
    exact hd
  obtain ⟨t, ht, hw⟩ := hr _ hx _ (mul_pos hp (mul_pos hμ hx')) hd'
  refine ⟨_, Sensors.Has.frobTag (t := t) V hf (by simpa using ht), ?_⟩
  -- Its profile rescaled by p reaches the destination.
  have hs' : (dilation hμ P).s = ↑(μ * x) := by
    rw [Momentum.s, coord_dilation, ← Momentum.s, hs, scaleE_coe]
  rw [coord_dest hs' a, PL.eval_horizontal _ (g := fun s => t.W (p * s) / p)
    (by fun_prop) (by simp [p]) hs', EReal.coe_le_coe_iff, le_div_iff₀' hp, mul_left_comm]
  exact hw

/-- The inverse Frobenius twist of each output passes the top tag
at an eligible momentum in any spectral algebra as in transfer. -/
lemma pass [Finite E] {ι : Type} [Fintype ι] {n C : ℕ}
    {V : View Plane E} {lows : ι → Low Q E} {y : Fin n → E → 𝓞 K}
    (ha : Admissible Q s C V lows y) (hr : ∀ i, Reaches S (lows i) ρ)
    (j : Fin n) (hf : IsFrob v h⁻¹) (hv : s.m < v.resPrime.val)
    {P : Momentum} (hs : P.s = μ) (hμ : 0 < μ)
    (hℓ : ℓ ∈ s.core.carrier) (hd : |log (v.resPrime.val * μ) - log ℓ| ≤ ρ)
    (A : SpectralAlgebra (ResidueField v.whole) s.m)
    (φ : (E → ResidueField v.whole) →ₐ[ResidueField v.whole] A)
    (hφ : ∀ (z : E → v.whole) (i : ℕ) (f : PL),
      ((S.map v.toWhole).bose V).Tag v.resPrime.val i (Signal.C z) f →
      ∀ P', ↑(μ * (3 / 4)) < f.eval P' → A.Pass i (φ (residue _ ∘ z)) P') :
    A.Pass s.m (φ (residue _ ∘ v.toWhole ∘ (h • y j))) P := by
  let red := residue v.whole
  let test : TagTest Q s (A.normalize hμ) E :=
    { red := red.comp (v.toWhole.comp (MulSemiringAction.toRingHom _ _ h))
      φ := φ
      q_ne := q_ne hv
      l := ℓ
      mem := hℓ }
  suffices test.Good V lows by
    obtain ⟨P₀, rfl⟩ := (dilation hμ).surjective P
    have h₀ : P₀.s = 1 := by
      apply (scaleE hμ).injective
      rw [Momentum.s, ← coord_dilation, ← Momentum.s, hs, ← EReal.coe_one,
        scaleE_coe, mul_one]
    exact ha.tag test this j P₀ h₀
  constructor
  · -- Lift residue functions into the local valuation ring, preserving holdings.
    intro u x hx P' hgap
    obtain ⟨r, hr'⟩ := (show Function.Surjective red from residue_surjective).hasRightInverse
    rw [show x = red ∘ (r ∘ x) from funext fun e => (hr' _).symm]
    apply hφ (r ∘ x) _ (Pair.pl ⟨u, 0⟩)
    · exact .read (.tap (.holds (hx.map r)))
    · simpa using dilate_gap hμ hgap
  · intro i P' x hs' hx hgap
    obtain ⟨f, ht, hw⟩ := first hf V (hr i) hμ (s.core.pos_of_mem hℓ) hd hs' hx
    exact hφ _ _ f ht _ ((dilate_gap hμ hgap).trans_le hw)

end Activation.LowSensors
end OAI.NumberTheory.ExtendedRiemannHypothesis
