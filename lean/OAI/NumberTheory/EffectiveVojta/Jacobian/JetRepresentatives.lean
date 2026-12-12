module

public import OAI.NumberTheory.EffectiveVojta.Jacobian.GluingSeed
public import OAI.NumberTheory.EffectiveVojta.Jacobian.IntegralLabels
import OAI.NumberTheory.EffectiveVojta.Jacobian.WittJets
import all OAI.NumberTheory.Vojta.Geometry.Jacobian.AmbientBound
import all OAI.NumberTheory.ABC.Witt.TranslateBounds
import OAI.NumberTheory.ABC.Witt.JetBasic

/-!
# Jet property of the seed

For a low-weight invariant derivative ∂F of the seed polynomial F,
we have ambient representatives on every chart:

  twist g_a ≡ retractionFactor j_a ∂F

Here j_a is a power of the cleared Jacobian. The twist is
the corresponding denominator and the retraction factor comes from
homogenization/retraction. Let B = ∑ t_a j_a be `linear` in the label,
to be made a gcd at the target. With the labels from `IntegralLabels` we
get

  b ∂F ≡ r g_star ≡ d ∑ t_a g_a.

Here we can interchangeably use scalar values for b, r, d and t_a
or the corresponding p^m-th powers of the base components.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame

open OAI.NumberTheory.Vojta.Geometry.Jacobian MvPolynomial OAI.NumberTheory.ABC.Witt Filter

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] {C : Frame I A}

local notation "σ" => Index I A
local notation "s" => (C.m + 1 : ℕ)

variable {n δ K : ℝ}

section
variable {p : ℕ} [Fact p.Prime]
local notation "P" => (p ^ C.m : ℕ)
local notation "k" => ZMod p
local notation "R" => WP σ s k
local notation "through" => ((P : ℝ) / 2)

private lemma represent (u : LabelData I A)
    {z : σ → W p s k} (hz : z = fun i => ↑(C.label u i)) {f : R} {g : A → R}
    (h : ∀ a, Jet z through
      (↑(C.twist u.x) * g a) (↑(C.retractionFactor u * C.j u.x a : ℤ) * f)) :
    Jet z through (X (Index.b, 0) ^ P * f) (X (Index.r, 0) ^ P * g C.star) ∧
    Jet z through (X (Index.r, 0) ^ P * g C.star)
      (X (Index.d, 0) ^ P * ∑ a, X (Index.t a, 0) ^ P * g a) := by
  have var (i : σ) : Jet z through (X (i, 0) ^ P) (C.label u i) := by
    apply jet_value
    · rw [waeval_X, hz]
      exact map_intCast (W.base (p := p) («s» := s)) _
    · apply half_lt_self
      have : 0 < p := (Fact.out : p.Prime).pos
      positivity
  have left : Jet z through (X (Index.r, 0) ^ P * g C.star) (↑(C.label u .b) * f) := by
    refine ((var _).mul_right _).trans ?_
    rw [label, label, mul_assoc, Int.cast_mul, Int.cast_mul, mul_assoc, mul_assoc]
    exact (h C.star).mul_left _
  refine ⟨((var _).mul_right _).trans left.symm, left.trans (Jet.symm ?_)⟩
  refine ((var _).mul (Jet.sum (fun _ _ => (var _).mul_right _))).trans ?_
  simp only [label, linear, Finset.sum_mul, Int.cast_sum, Finset.mul_sum]
  refine Jet.sum fun a _ => ?_
  have ha := (h a).mul_left (↑(C.j u.x C.star) * ↑(u.t a))
  simp only [Int.cast_mul] at ha ⊢
  exact (Jet.of_eq (by ring)).trans (ha.trans (Jet.of_eq (by ring)))

private lemma poly (δ1 : δ ≤ 1)
    (hz : Deg 1 n C.Z) (hn : ∀ a i, Deg 1 n (C.N a i))
    {h : σ → ℝ} (ha : C.DegreeBounds n δ K h)
    (hpoly : HasChartPoly C.Z C.N δ C.m (C.T * P) p)
    (S : Finset (σ → ℤ)) (hs : ∀ z ∈ S, ∃ u, C.Valid u ∧ z = C.label u ∧ (C.z u.x : k) ≠ 0) :
    ∃ F : WP I s k, SeedPolynomial K Index.x h .b .d S F := by
  obtain ⟨h0, hx, hy, hw, bf, bt, ba⟩ := ha
  obtain ⟨F, hne, hf, charts⟩ := hpoly
  refine ⟨F, hne, hf.mono ?_, fun α hα => ?_⟩
  · rw [Nat.cast_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right bf (Nat.cast_nonneg _)
  choose g deg jet using fun a =>
    ambient δ1 hz (hn a) (charts a) hα (Index.x (A := A)) (Index.y a) Index.w
  have budget (v : σ → ℝ) (hv : 0 ≤ v) (vx : ∀ i, v (.x i) ≤ 1) (vw : v .w ≤ 1)
      (a : A) (vy : ∀ i, v (.y a i) ≤ 1) (j : σ) (e : ℝ)
      (he : v j + weightedDegreeCost I n δ C.m C.T (∑ i, v (.y a i)) (v .w) ≤ e) :
      Deg (scaledWt p v) (e * P) (X (j, 0) ^ P * g a) := by
    have hx' : Deg (scaledWt p v) (v j) (X (j, 0) : R) := Deg.X (by simp [scaledWt, wt])
    refine ((hx'.pow P).mul (deg _ v hv vx vy vw)).mono ?_
    rw [mul_comm (P : ℝ), ← add_mul]
    exact mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)
  have total j a : Deg (wt p) (K * P) (X (j, 0) ^ P * g a) := by
    rw [← scaledWt_one]
    refine budget 1 zero_le_one (fun _ => le_rfl) le_rfl _ (fun _ => le_rfl) _ _ ?_
    simpa using bt
  refine ⟨_, ∑ a, X (Index.t a, 0) ^ P * g a, total .r C.star, Deg.sum (fun _ _ => total _ _),
    budget h h0 hx hw _ hy _ _ ba, fun z hzs => ?_⟩
  obtain ⟨u, valid, rfl, hu⟩ := hs z hzs
  exact represent u rfl (fun a => jet a (C.label u) hu (valid.2 a))

end

/-- Jet condition for `SeedData`: on any finite collection of labels,
a suitable polynomial exists for arbitrarily large primes. -/
public theorem seed_jets (δ1 : δ ≤ 1)
    (hz : C.Z.totalDegree ≤ n) (hn : ∀ a i, (C.N a i).totalDegree ≤ n)
    {h : σ → ℝ} (ha : C.DegreeBounds n δ K h)
    (cert : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      HasChartPoly C.Z C.N δ C.m (C.T * p ^ C.m) p)
    (S : Finset (σ → ℤ)) (hs : ∀ z ∈ S, C.Labeled z) :
    ∃ᶠ p : ℕ in atTop, ∃ (_ : Fact p.Prime) (F : WP I s (ZMod p)),
      SeedPolynomial K Index.x h .b .d S F := by
  have good : ∀ᶠ p : ℕ in atTop, ∀ z ∈ S,
      ∃ u, C.Valid u ∧ z = C.label u ∧ (C.z u.x : ZMod p) ≠ 0 := by
    refine (eventually_all_finset S).mpr fun z hz' => ?_
    obtain ⟨u, hu, hzu⟩ := hs z hz'
    exact (Ambient.red_ne hu.1).mono fun _ hp => ⟨u, hu, hzu, hp⟩
  have primes : ∃ᶠ p : ℕ in atTop, p.Prime := frequently_atTop.mpr Nat.exists_infinite_primes
  apply (primes.and_eventually (cert.and good)).mono
  rintro p ⟨hp, hc, hv⟩
  have inst : Fact p.Prime := ⟨hp⟩
  exact ⟨inst, poly δ1 ((Deg.total _).mono hz) (fun a i => (Deg.total _).mono (hn a i)) ha
    hc S hv⟩

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame
