module

public import OAI.NumberTheory.Vojta.Geometry.WittTransition.JacobianPolynomial
import OAI.NumberTheory.EffectiveVojta.Jacobian.WittHomogenization
import OAI.NumberTheory.EffectiveVojta.Jacobian.WittJets
import all OAI.NumberTheory.Vojta.Geometry.Jacobian.AmbientBound
import OAI.NumberTheory.ABC.Witt.JetBasic
import all OAI.NumberTheory.ABC.Witt.TranslateBounds

/-!
# Ambient jet representatives on each chart

Write `P = p ^ m` for Witt length `m + 1`. Homogenization handles
nonintegral chart coordinates. Taylor truncation retracts the ambient
Witt space onto the chart through weight `P`.

On the jet through weight `3P/4`, the Jacobian factors behave as
scalars because they occur to the power `P`. This gives scaled
representatives with controlled degree for invariant derivatives
of low weight through weight `P/2`.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts

open OAI.NumberTheory.ABC.Witt MvPolynomial OAI.NumberTheory.Vojta.Geometry.Jacobian

variable {p m T : ℕ} [Fact p.Prime]
local notation "k" => ZMod p
local notation "P" => (p ^ m : ℕ)
local notation "D" => (T * P : ℕ)
local notation "s" => (m + 1 : ℕ)

private lemma sum_weight {σ ι R : Type} [CommSemiring R] {f : MvPolynomial σ R}
    {v : ι → σ → ℝ} {b : ι → ℝ} (h : ∀ i, Deg (v i) (b i) f) (t : Finset ι) :
    Deg (∑ i ∈ t, v i) (∑ i ∈ t, b i) f := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    intro μ _
    exact (weight_zero μ).le
  | @insert i _ hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i).add_weight ih

variable {I : Type} [Fintype I]

-- The row degrees bound the weighted degree.
private lemma charge [DecidableEq I] {f : WP (I ⊕ I) s k} {δ : ℝ}
    (hx : Deg (scaledWt p (Sum.elim (fun _ => 1) (fun _ => 0))) (δ * D) f)
    (hy : ∀ i, Deg (scaledWt p (fun j => if j = Sum.inr i then 1 else 0)) ((1 + δ) * D) f)
    (v : I ⊕ I → ℝ) (h0 : 0 ≤ v) (h1 : v ≤ 1) :
    Deg (scaledWt p v) ((δ + (1 + δ) * ∑ i, v (.inr i)) * D) f := by
  have h := hx.add_weight (sum_weight (fun i => (hy i).scaled (h0 (.inr i))) Finset.univ)
  rw [← Finset.sum_mul] at h
  refine (h.mono (le_of_eq (by ring))).mono_weight ?_
  rintro ⟨i | i, j⟩ <;> simp [scaledWt, ite_mul, mul_ite]
  exact mul_le_of_le_one_left (wt_nonneg p _) (h1 _)

section
variable (I)

/-- Exponent on w contributed by homogenization. -/
@[expose] public def homogenizingExponent (m T : ℕ) : ℕ := (m + 1) * ((1 + 2 * Fintype.card I) * T)

/-- Degree budget: original chart degree, extra cost in the w row, and
retraction cost. -/
@[expose] public def weightedDegreeCost (n δ : ℝ) (m T : ℕ) (Y W : ℝ) : ℝ :=
  (δ + (1 + δ) * Y) * T + homogenizingExponent I m T * W + ((m : ℝ) + 1) * (n + 1)

/-- Exponent clearing Jacobian denominator at scale T. -/
@[expose] public def denominatorExponent (T : ℕ) : ℕ := 2 * Fintype.card I * T

end

variable {Z : MvPolynomial I ℤ} {N : I → MvPolynomial I ℤ} {F : WP I (m + 1) (ZMod p)}
variable {n δ : ℝ}
local notation "τ" => I ⊕ Option I
local notation "ix" => (Sum.inl : I → τ)
local notation "iy" => (fun i : I => Sum.inr (some i) : I → τ)
local notation "iw" => (Sum.inr none : τ)

variable (Z N) in
private def err : τ → MvPolynomial τ ℤ
  | .inr (some i) => rename ix (N i) * X iw - rename ix Z * X (iy i)
  | .inr none => 0
  | .inl _ => 0

omit [Fintype I] in
private lemma err_deg (hz : Deg 1 n Z) (hn : ∀ i, Deg 1 n (N i)) :
    ∀ j, Deg 1 (n + 1) (err Z N j)
  | .inl _ => Deg.zero
  | .inr none => Deg.zero
  | .inr (some i) => by
      rw [err]
      exact Deg.sub (Deg.mul ((hn i).rename fun _ => le_rfl) (Deg.X le_rfl))
        (Deg.mul (hz.rename fun _ => le_rfl) (Deg.X le_rfl))

-- The correction E/Z puts us on the chart.
omit [Fintype I] in
private lemma correct {R : Type} [CommRing R] (a c : τ → R)
    (hu : IsUnit (aeval (a ∘ ix) Z))
    (hc : ∀ j, aeval (a ∘ ix) Z * c j = aeval a (err Z N j)) :
    (a + c) ∘ ix = a ∘ ix ∧ (a + c) iw = a iw ∧
    ∃ b : I → R, (∀ i, (a + c) (iy i) = a iw * b i) ∧
      ∀ i, aeval (a ∘ ix) (N i) = aeval (a ∘ ix) Z * b i := by
  have fixed j (hj : err Z N j = 0) : (a + c) j = a j := by
    apply hu.mul_left_cancel
    rw [Pi.add_apply, mul_add, hc, hj, map_zero, add_zero]
  choose b hb using show ∀ i, ∃ b, aeval (a ∘ ix) (N i) = aeval (a ∘ ix) Z * b from fun _ =>
    hu.dvd
  refine ⟨_root_.funext fun _ => fixed _ rfl, fixed _ rfl, b, fun i => ?_, hb⟩
  apply hu.mul_left_cancel
  rw [Pi.add_apply, mul_add, hc, err, map_sub, map_mul, map_mul, aeval_rename, aeval_rename,
    aeval_X, aeval_X, add_sub_cancel, hb, mul_assoc, mul_comm (b i)]

open Ambient (basePoly waeval_basePoly)
variable [DecidableEq I]
local notation "J" => clearedJacobian Z N
local notation "Zd" => rename ix Z
local notation "Zb" => basePoly p s Zd
local notation "Zfactor" => (Zb ^ denominatorExponent I T)
local notation "factor" =>
  ((X (iw, 0) : WP τ s k) ^ homogenizingExponent I m T * basePoly p s (rename ix J) ^ T)

-- The homogenized representative becomes exact after rational correction.
private lemma prepare (δ1 : δ ≤ 1) (hf : ChartRep Z N δ D F) :
    ∃ g : WP τ s k,
      (∀ h : τ → ℝ, 0 ≤ h → h ≤ 1 →
        Deg (scaledWt p h)
          (((δ + (1 + δ) * ∑ i, h (iy i)) * T + homogenizingExponent I m T * h iw) * P) g) ∧
      ∀ (R : Type) [CommRing R] [CharP R p] [Algebra k R] (a c : τ → W p s R),
        IsUnit (W.base (aeval a Zd)) →
        (∀ j, aeval a Zd * c j = aeval a (err Z N j)) →
        waeval a (Zfactor ^ P) * waeval (a + c) g =
          waeval a (factor ^ P * rename (Prod.map ix id) F) := by
  let L := ((1 + 2 * Fintype.card I) * T) * P
  obtain ⟨f, -, hx, hy, hf⟩ := hf
  have d : Deg (wt p) L f := by
    rw [← scaledWt_one]
    refine (charge hx hy 1 zero_le_one le_rfl).mono ?_
    simp only [Pi.one_apply, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_one]
    unfold L
    rw [mul_assoc]
    push_cast
    gcongr
    linarith only [δ1]
  obtain ⟨g, hg, he⟩ := homogenize d ix iy iw
  refine ⟨g, fun h h0 h1 => ?_, ?_⟩
  · refine (hg h _ (h0 _) (charge hx hy _ (fun _ => h0 _) (fun _ => h1 _))).mono ?_
    simp only [Function.comp_apply, Sum.elim_inr, L, homogenizingExponent, Nat.cast_mul]
    exact le_of_eq (by ring)
  · intro R _ _ _ a c hu hc
    rw [aeval_rename] at hu hc
    obtain ⟨hx', hw, b, hb, hn⟩ := correct a c ((W.isUnit_iff _).mpr hu) hc
    rw [← hw] at hb
    rw [he R _ b hb, hx', hw]
    simp only [map_pow, map_mul, waeval_basePoly, aeval_rename, waeval_reindex, waeval_X, mul_pow,
      ← pow_mul]
    rw [denominatorExponent, mul_assoc (2 * _), mul_left_comm, hf R _ _ hu hn, ← mul_assoc,
      show s * L = homogenizingExponent I m T * P by rw [homogenizingExponent, mul_assoc]]
    rfl

/-- Extra twist coming from retraction and homogenization. -/
@[expose] public def clearingFactor (I : Type) [Fintype I] (m T : ℕ) (z w : ℤ) : ℤ :=
  z ^ (m + 1) * w ^ homogenizingExponent I m T

-- Retraction gives a representative for the jets instead of exact values.
private lemma on_chart (δ1 : δ ≤ 1) (hz : Deg 1 n Z) (hn : ∀ i, Deg 1 n (N i))
    (hf : ChartRep Z N δ D F) :
    ∃ g : WP τ s k,
      (∀ h : τ → ℝ, 0 ≤ h → h ≤ 1 →
        Deg (scaledWt p h) (weightedDegreeCost I n δ m T (∑ i, h (iy i)) (h iw) * P) g) ∧
      ∀ a : τ → ℤ,
        let e := eval (a ∘ ix)
        (e Z : k) ≠ 0 →
        (∀ i, e (N i) * a iw = e Z * a (iy i)) →
        Jet (fun j => (a j : W p s k)) (3 * (P : ℝ) / 4)
          (↑(e Z ^ denominatorExponent I T : ℤ) * g)
          (↑(clearingFactor I m T (e Z) (a iw) * e J ^ T : ℤ) * rename (Prod.map ix id) F) := by
  obtain ⟨g₀, hg₀, heq⟩ := prepare δ1 hf
  have dz : Deg 1 (n + 1) Zd :=
    (hz.mono (le_add_of_nonneg_right zero_le_one)).rename (fun _ => le_rfl)
  obtain ⟨g, hg, hj⟩ := Ambient.retract dz (err_deg hz hn) heq P
  rw [Nat.floor_natCast] at hg hj
  refine ⟨g, fun h h0 h1 => (hg h h0 h1 _ (hg₀ h h0 h1)).mono ?_, ?_⟩
  · rw [Nat.cast_add, Nat.cast_one, weightedDegreeCost, mul_comm (P : ℝ), ← add_mul]
  intro a e hu ha
  let z := fun j => (a j : W p s k)
  have haz : IsUnit (W.base (aeval z Zd)) := by
    rw [Ambient.zEval, eval_rename, map_intCast]
    exact isUnit_iff_ne_zero.mpr hu
  have hae j : aeval z (err Z N j) = 0 := by
    rw [Ambient.zEval]
    rcases j with _ | (_ | i)
    · rw [err, map_zero, Int.cast_zero]
    · rw [err, map_zero, Int.cast_zero]
    · rw [err, map_sub, map_mul, map_mul, eval_X, eval_X, eval_rename, eval_rename, ha,
        sub_self, Int.cast_zero]
  have hb : 3 * (P : ℝ) / 4 < P := by
    have hp : 0 < p := (Fact.out : p.Prime).pos
    have : 0 < (P : ℝ) := by positivity
    linarith only [this]
  have wz : waeval z Zfactor = ↑(e Z ^ denominatorExponent I T : ℤ) := by
    rw [map_pow, waeval_basePoly, Ambient.zEval, eval_rename, map_intCast, Int.cast_pow]
  have wr : waeval z (Zb ^ s * factor) = ↑(clearingFactor I m T (e Z) (a iw) * e J ^ T : ℤ) := by
    have wx : waeval (R := k) z (X (iw, 0)) = ↑(a iw) := by
      rw [waeval_X]
      exact map_intCast (W.base (p := p) («s» := s)) _
    unfold z at wx ⊢
    simp only [map_mul, map_pow, waeval_basePoly, wx, Ambient.zEval, eval_rename, map_intCast,
      clearingFactor, Int.cast_mul, Int.cast_pow, mul_assoc, e]
  have main := (hj z haz hae).mono hb.le
  rw [pow_mul, ← mul_assoc, ← mul_pow] at main
  exact (((jet_value wz hb).mul_right _).symm.trans main).trans ((jet_value wr hb).mul_right _)

/-- Given the representative on one chart, for any low-weight invariant
derivative of F we can still represent its Jacobian twist jets (up to
predictable scalar factors on both sides) at low degree. -/
public theorem ambient {σ : Type} (δ1 : δ ≤ 1) (hz : Deg 1 n Z)
    (hn : ∀ i, Deg 1 n (N i)) (hf : ChartRep Z N δ D F)
    {α : I × Fin s →₀ ℕ} (hα : Finsupp.weight (wt p) α ≤ (P : ℝ) / 4)
    (x y : I → σ) (w : σ) :
    ∃ g : WP σ s k,
      (∀ h : σ → ℝ, 0 ≤ h → (∀ i, h (x i) ≤ 1) → (∀ i, h (y i) ≤ 1) → h w ≤ 1 →
        Deg (scaledWt p h) (weightedDegreeCost I n δ m T (∑ i, h (y i)) (h w) * P) g) ∧
      ∀ a : σ → ℤ,
        let e := eval (a ∘ x)
        (e Z : k) ≠ 0 →
        (∀ i, e (N i) * a w = e Z * a (y i)) →
        Jet (fun j => (a j : W p s k)) ((P : ℝ) / 2)
          (↑(e Z ^ denominatorExponent I T : ℤ) * g)
          (↑(clearingFactor I m T (e Z) (a w) * e J ^ T : ℤ) *
            rename (Prod.map x id) (invDeriv p α F)) := by
  obtain ⟨g, hg, hj⟩ := on_chart δ1 hz hn hf
  let r : τ → σ := Sum.elim x (fun i => i.elim w y)
  let β := α.mapDomain (Prod.map ix id)
  refine ⟨rename (Prod.map r id) (invDeriv p β g), ?_, ?_⟩
  · intro h h0 hx hy hw
    have h0' : 0 ≤ h ∘ r := fun _ => h0 _
    have h1 : h ∘ r ≤ 1 := by
      rintro (i | (_ | i))
      · exact hx i
      · exact hw
      · exact hy i
    exact (((hg _ h0' h1).invDeriv_scaled β).mono
      (sub_le_self _ (weight_nonneg (scaledWt_nonneg p h0') β))).rename fun _ => le_rfl
  · intro a e hu ha
    have hβ : Finsupp.weight (wt p) β ≤ (P : ℝ) / 4 := by
      rw [weight_mapDomain]
      exact hα
    have hb : (P : ℝ) / 2 ≤ 3 * P / 4 - Finsupp.weight (wt p) β := by linarith only [hβ]
    have lin (n : ℤ) (f : WP τ s k) : invDeriv p β ((n : WP τ s k) * f) = ↑n * invDeriv p β f := by
      rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]
    have hi := ((hj (a ∘ r) hu ha).invDeriv β).mono hb
    rw [lin, lin, invDeriv_rename p Sum.inl_injective] at hi
    have h := jet_rename r (z := fun j => (a j : W p s k)) hi
    rw [map_mul, map_mul, map_intCast, map_intCast, rename_rename] at h
    exact h

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
