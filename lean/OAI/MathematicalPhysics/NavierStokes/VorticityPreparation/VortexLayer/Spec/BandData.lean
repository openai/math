module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Spec.tralBoundsOnCylinder
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Scenario
import Mathlib.Analysis.Complex.ExponentialBounds
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic

/-!
# Weights matching a displaced carrier tree

On the lattice, center a band at a sum of carriers (or zero only, in
the silent case). Charge one per letter, a linear cost for horizontal
displacement, and log(A) times the absolute probe. Below cap every
low-cost witness uses few letters and lands in a narrow band. We get
subadditivity simply by working on a frequency-probe product. Probe
additivity identifies the probe charge below cap. Thus nonlinear
operations producing displacements outside these bands are penalized as
unresolved errors.

This replaces the explicit band arithmetic in Paper I, Part IV.
We use the weights to propagate spectral estimates through the
preparation. Here we also define the interface for extracting the
band comparisons at the endpoint.
-/

open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace VorticityPreparation.VortexLayer.Spec

public structure Matches (p : Param) (Λ : Carriers) (silent : Bool) (w : Weight) : Prop where
  cap : w.cap = p.cap
  allows : Allows w (p.κ ^ (0.985 : ℝ))
  carrier {a : ℝ} (ha : a ∈ Λ.base) (hz : silent = true → a = 0)
      {k : Fin 2 → ℤ} (hk : ‖perFreq 16 k - a • unitVec 0‖ ≤ 2) :
      Real.exp (w.cost (perFreq 16 k)) ≤ 100 * p.A ^ (Λ.probe a).natAbs
  lattice {k : R2} : k ∈ w.low → ∃ i, k = perFreq 16 i
  size : w.size ≤ p.P ^ 100
  center {k : R2} : k ∈ w.low → ∃ a ∈ Λ.sums p.length, (silent = true → a = 0) ∧
      ‖k - a • unitVec 0‖ ≤ p.κ ^ (0.99 : ℝ) ∧
      p.A ^ (Λ.probe a).natAbs ≤ Real.exp (w.cost k)

/-! ### Building matching weights -/

structure Setup where
  p : Param
  Λ : Carriers
  sep : 2 ^ 200 * p.G ^ 40 ≤ p.κ ^ (0.001 : ℝ)
  ok : CarrierOK Λ p.κ p.P p.length
  silent : Bool

namespace Setup

variable (s : Setup)

def width : ℝ := s.p.κ ^ (0.985 : ℝ)

abbrev Letter := {a // a ∈ s.Λ.base ∧ (s.silent = true → a = 0)}

def mark (a : ℝ) : ℝ := s.Λ.probe a * Real.log s.p.A

def code (a : ℝ) : R2 × ℝ := (a • unitVec 0, s.mark a)

def base (x : R2 × ℝ) := s.width⁻¹ * ‖x.1‖ + |x.2|

def cost (k : R2) := wordCost s.base (fun a : s.Letter => s.code a) (k, 0)

attribute [local trop_rule] Param.cap.eq_1 width.eq_1

theorem cap_len : s.p.cap ≤ s.p.length :=
  le_trans (by pay [s.p.two_G]) (Nat.le_ceil _)

theorem tariff_base : Tariff s.base :=
  have h : Tariff (fun k : R2 => ‖k‖) := ⟨norm_zero, norm_neg, norm_add_le⟩
  ((h.comp Prod.fst (fun _ _ => rfl)).scale (by pay [s.p.two_κ])).plus
    (Tariff.absVal.comp Prod.snd (fun _ _ => rfl))

theorem tariff : Tariff s.cost := by
  have one : 1 ≤ s.p.length := by
    exact_mod_cast show (1 : ℝ) ≤ s.p.length from le_trans (by pay [s.p.two_G]) s.cap_len
  let flip (a : s.Letter) : s.Letter :=
    ⟨-a, s.ok.neg_mem a.property.1, fun hz => by rw [a.property.2 hz, neg_zero]⟩
  refine (s.tariff_base.words _ flip ?_).comp _ ?_
  · intro a
    simp [code, mark, flip, s.ok.probe_neg (s.ok.base_sub one a.property.1)]
  · simp

theorem exp_mark (a) : Real.exp |s.mark a| = s.p.A ^ (s.Λ.probe a).natAbs := by
  rw [mark, abs_mul, abs_of_nonneg (Real.log_nonneg s.p.one_A), ← Int.cast_abs,
    ← Nat.cast_natAbs, Real.exp_nat_mul, Real.exp_log s.p.A_pos]

-- Probe-additivity suffices through the relevant length.
theorem decode (l : List s.Letter) (hl : l.length ≤ s.p.length) :
    ∃ a ∈ s.Λ.sums l.length, (s.silent = true → a = 0) ∧
      (l.map (fun b : s.Letter => s.code b)).sum = s.code a := by
  induction l with
  | nil =>
    exact ⟨0, s.ok.zero_sums _, fun _ => rfl, by simp [code, mark, s.ok.probe_zero]; rfl⟩
  | cons a l ih =>
    rw [List.length_cons, add_comm] at hl ⊢
    obtain ⟨b, hb, hz, e⟩ := ih ((Nat.le_add_left ..).trans hl)
    have ha : a.val ∈ s.Λ.sums 1 := by rw [s.Λ.sums_one]; exact a.property.1
    refine ⟨_, s.Λ.add_mem ha hb, fun hs => by rw [a.property.2 hs, hz hs, zero_add], ?_⟩
    rw [List.map_cons, List.sum_cons, e]
    simp [code, mark, s.ok.probe_add hl ha hb, add_smul, add_mul]

theorem locate (k) (hk : s.cost k < s.p.cap) :
    ‖k‖ ≤ s.p.P ^ 3 ∧
    ∃ a ∈ s.Λ.sums s.p.length, (s.silent = true → a = 0) ∧
      ‖k - a • unitVec 0‖ ≤ s.p.κ ^ (0.99 : ℝ) ∧
      s.p.A ^ (s.Λ.probe a).natAbs ≤ Real.exp (s.cost k) := by
  -- A nearly optimal word suffices, since a nonempty word pays at
  -- least one plus the probe charge.
  obtain ⟨l, hl⟩ := exists_lt_of_ciInf_lt (lt_min hk (lt_add_one _))
  obtain ⟨hcap, hcost⟩ := lt_min_iff.mp hl
  have count := (le_add_of_nonneg_right (s.tariff_base.nonneg _)).trans hcap.le
  have len : l.length ≤ s.p.length := Nat.cast_le.mp (count.trans s.cap_len)
  obtain ⟨a, ha, hz, e⟩ := s.decode l len
  rw [e] at hcap hcost
  simp only [base, code, Prod.fst_sub, Prod.snd_sub, zero_sub, abs_neg] at hcap hcost
  have band : ‖k - a • unitVec 0‖ ≤ s.p.κ ^ (0.99 : ℝ) := by
    pay [hcap, s.sep, s.p.two_G, s.p.two_κ]
  refine ⟨?_, _, s.ok.sums_mono len ha, hz, band, ?_⟩
  · apply (norm_le_norm_sub_add k (a • unitVec 0)).trans
    rw [norm_smul, Real.norm_eq_abs, norm_unitVec]
    pay [band, s.ok.abs_le ha, count, s.sep, s.p.two_G, s.p.two_κ, s.p.κ_P]
  · rw [← s.exp_mark, Real.exp_le_exp]
    rcases Nat.eq_zero_or_pos l.length with hempty | hpos
    · simp [hempty] at ha
      simpa [ha, mark, s.ok.probe_zero] using s.tariff.nonneg k
    · have hlen : 1 ≤ (l.length : ℝ) := by exact_mod_cast hpos
      have : 0 ≤ s.width⁻¹ * ‖k - a • unitVec 0‖ := by pay [s.p.two_κ]
      linarith only [hcost, this, hlen]

theorem allows (k) (hk : ‖k‖ ≤ s.width) : s.cost k ≤ 1 := by
  refine (s.tariff_base.word_le _ _ []).trans ?_
  simp [base]
  pay [hk, s.p.two_κ]

theorem carrier (a : s.Letter) (k) (hk : ‖k - a.val • unitVec 0‖ ≤ 2) :
    Real.exp (s.cost k) ≤ 100 * s.p.A ^ (s.Λ.probe a).natAbs := by
  have h : s.cost k ≤ 2 + |s.mark a| := by
    refine (s.tariff_base.word_le _ _ [a]).trans ?_
    simp [code, base, ← add_assoc]
    pay [hk, s.sep, s.p.two_G, s.p.two_κ]
  apply (Real.exp_le_exp.mpr h).trans
  rw [Real.exp_add, s.exp_mark, show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  exact mul_le_mul_of_nonneg_right (by pay [Real.exp_one_lt_three]) (by positivity)

theorem good : ∃ w, Matches s.p s.Λ s.silent w := by
  obtain ⟨w, cap, bill, grid, card⟩ :=
    s.tariff.weight s.p.cap_pos.le (by positivity) (fun k h => (s.locate k h).1)
  have upper (i) : w.cost (perFreq 16 i) ≤ s.cost (perFreq 16 i) :=
    (bill _ ⟨_, rfl⟩).trans_le (min_le_right ..)
  have cheap k (hk : k ∈ w.low) := w.paid hk cap (bill k (grid k hk))
  refine ⟨w, {
    cap := cap
    allows k hk := (upper k).trans (s.allows _ hk)
    carrier ha hz _ hk := (Real.exp_le_exp.mpr (upper _)).trans (s.carrier ⟨_, ha, hz⟩ _ hk)
    lattice hk := grid _ hk
    size := ?_
    center hk := ?_
  }⟩
  · have hs : (w.low.sup nnnorm).toReal ≤ s.p.P ^ 3 := by
      change w.low.sup nnnorm ≤ (⟨_, by positivity⟩ : NNReal)
      exact Finset.sup_le fun _ hk => (s.locate _ (cheap _ hk).2).1
    unfold Weight.size
    pay [card, hs, s.p.two_P]
  · rw [(cheap _ hk).1]
    exact (s.locate _ (cheap _ hk).2).2

end Setup

public theorem exists_matches {p : Param} {Λ : Carriers}
    (hκ : 2 ^ 200 * p.G ^ 40 ≤ p.κ ^ (0.001 : ℝ))
    (hΛ : CarrierOK Λ p.κ p.P p.length) (silent : Bool) :
    ∃ w, Matches p Λ silent w :=
  Setup.good ⟨_, _, hκ, hΛ, silent⟩

/-!
## Reading off the bands

Interface for extracting a comparison of representations on a horizontal
cylinder at the endpoint. The gauge-based approximations are allowed locally
even in height; the actual fields have higher-order smooth bounds, and we
know they are close to one another without exponential accuracy. A common
horizontal cutoff and finite projection are used.
-/

@[expose] public section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Local hypothesis on an observed field. The approximation, unlike the final
representation, can depend on height. Allow arbitrarily small slack
in its error estimate (a stable formulation for passing to local jet limits). -/
structure HH (p : Param) (w : Weight) (X : R2) (k : ℕ) (d M : ℝ) (f : R3 → E) : Prop where
  jet : DJetOn k d f (cylinder X (3 / 2)) M
  approx (z ε : ℝ) (hε : p.eps 4 < ε) : ∃ g : R3 → E, HPer 16 g ∧ ContDiff ℝ k g ∧
    (Vert w d k).Bounds g M ∧
    ∀ x ∈ cylinder X (3 / 2), x 2 = z → DJetAt k d (fun y => f y - g y) x ε

theorem HH.mono {p w X k d M N} {f : R3 → E}
    (hf : HH p w X k d M f) (hle : M ≤ N) :
    HH p w X k d N f :=
  ⟨hf.jet.weaken hle, fun z ε hε => by
    obtain ⟨g, hp, hg, hs, he⟩ := hf.approx z ε hε
    exact ⟨g, hp, hg, hs.mono hle, he⟩⟩

def BandEstimate (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (h : ℕ)
    (p : Param) (a M P : ℝ) : Prop :=
  ∀ {w : Weight} {Λ : Carriers} {silent : Bool} {X : R2} {d : ℝ} {f g : R3 → E},
    0 < d → Matches p Λ silent w →
    HH p w X (h + 1) d M f → HH p w X (h + 1) d M g →
    (∀ x ∈ cylinder X (3 / 2), ‖f x - g x‖ ≤ p.S ^ (-a)) →
    BandComparison Λ silent p.κ p.length d h p.A P (p.eps 2.01) (p.S ^ (-a * interpShare h))
      X f g

end
end VorticityPreparation.VortexLayer.Spec

end

end OAI.MathematicalPhysics.NavierStokes
