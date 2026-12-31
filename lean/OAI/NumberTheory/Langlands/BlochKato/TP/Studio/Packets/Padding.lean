module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Switch
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Quantitative one-sided padding

At any scale `X ≥ 1` any packet can be represented by an effective seam at time
`≥ 4 log X` with weight cost `X^17` and first-mass cost `1/X`, times fixed bills at a
fixed level. There are two lanes of such pads with supports separated by at least one.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Real (exp)
open scoped ContDiff

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

namespace Packets

variable (P : Packets G)

/-- Bill for a seam `q`, priced against reference seam `p`. -/
structure Cost (k : ℕ) (C : ℕ → ℝ) (X : ℝ) (p q : Seam G) : Prop where
  mass : X * q.mass ≤ C 0 * p.size (1/4) k
  weight : ∀ j, q.weight j ≤ X^17 * C j * p.size (1/4) (j+k)

structure Paid (K : OpenNormalSubgroup G) (k : ℕ) (C : ℕ → ℝ) (X : ℝ)
    (p q : Seam G) : Prop extends Cost k C X p q where
  nonneg : 0 ≤ q
  level : q.Level K
  far : ∀ z, q z ≠ 0 → 4 * Real.log X ≤ z.1.toAdd

variable {K : OpenNormalSubgroup G} {k : ℕ} {C D : ℕ → ℝ} {X : ℝ} {p q r : Seam G}

theorem Paid.add (h : Paid K k C X p q) (h' : Paid K k D X p r) :
    Paid K k (C + D) X p (q + r) where
  mass := by
    rw [map_add, mul_add, Pi.add_apply, add_mul]
    exact add_le_add h.mass h'.mass
  weight j := by
    rw [Pi.add_apply, mul_add, add_mul]
    exact (q.weight_add_le r j).trans (add_le_add (h.weight j) (h'.weight j))
  nonneg := add_nonneg h.nonneg h'.nonneg
  level := h.level.add h'.level
  far z hz := by
    by_cases hq : q z ≠ 0
    · exact h.far z hq
    · simp only [Seam.add_apply, not_not.mp hq, zero_add] at hz
      exact h'.far z hz

theorem Paid.of_neg (h : Paid K k C X (-p) q) : Paid K k C X p q where
  mass := by simpa only [p.size_neg (by norm_num : (1:ℝ)/4 ≤ 4)] using h.mass
  weight j := by simpa only [p.size_neg (by norm_num : (1:ℝ)/4 ≤ 4)] using h.weight j
  nonneg := h.nonneg
  level := h.level
  far := h.far

private theorem shifted_cost (hX : 1 ≤ X) (hC : ∀ j, 0 ≤ C j)
    (h : ∀ j, q.weight j ≤
      C j * (p.translate (-(4 * Real.log X))).size (1/4) (j+k)) :
    Cost k C X p (q.translate (4 * Real.log X)) := by
  let T := 4 * Real.log X
  have hT : 0 ≤ T := mul_nonneg (by norm_num) (Real.log_nonneg hX)
  have hlog : exp (Real.log X) = X := Real.exp_log (by linarith)
  have ht (j) : q.weight j ≤ C j * (X * p.size (1/4) (j+k)) := by
    have ht : exp (cone (1/4) (-T)) = X := by
      rw [cone, abs_neg, abs_of_nonneg hT, show (1:ℝ)/4*T = Real.log X by dsimp [T]; ring, hlog]
    refine (h j).trans (mul_le_mul_of_nonneg_left ?_ (hC j))
    simpa only [ht] using
      p.size_translate (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num) (-T) (j+k)
  constructor
  · rw [Seam.mass_translate, ← mul_assoc]
    change X * exp (-(T/2)) * q.mass ≤ _
    have hi : X * exp (-(T/2)) = X⁻¹ := by
      nth_rw 1 [← hlog]
      rw [← Real.exp_add, show Real.log X + -(T/2) = - Real.log X by dsimp [T]; ring,
        Real.exp_neg, hlog]
    rw [hi, ← div_eq_inv_mul, div_le_iff₀ (by linarith : 0 < X)]
    apply le_trans ((le_abs_self _).trans ((q.abs_mass_le 0).trans (ht 0)))
    rw [zero_add]
    exact le_of_eq (by ring)
  · intro j
    apply le_trans ((q.weight_translate T j).trans
      (mul_le_mul_of_nonneg_left (ht j) (Real.exp_pos _).le))
    have hu : exp (cone 4 T) = X^16 := by
      rw [cone, abs_of_nonneg hT,
        show 4*T = ((16:ℕ):ℝ) * Real.log X by dsimp [T]; ring, Real.exp_nat_mul, hlog]
    rw [hu]
    exact le_of_eq (by ring)

theorem pads (K : OpenNormalSubgroup G) :
    ∃ (k : ℕ) (C : ℕ → ℝ), (∀ j, 0 ≤ C j) ∧ ∀ X : ℝ, 1 ≤ X →
    ∃ E : Bool → Set ℝ, (∀ x ∈ E false, ∀ y ∈ E true, 1 ≤ |x-y|) ∧
      ∀ (i : Bool) (p : Seam G), p.Level K →
        ∃ q, Paid K k C X p q ∧ q - p ∈ P.null ∧
          (∀ z, q z ≠ 0 → z.1.toAdd ∈ E i) := by
  obtain ⟨E, k, C, he, hsep, hC, H⟩ := P.pad K
  refine ⟨k, C, hC, fun X hX => ?_⟩
  let T := 4 * Real.log X
  refine ⟨fun i => {x | x + (-T) ∈ E i}, ?_, fun i p hp => ?_⟩
  · intro x hx y hy
    simpa using hsep (x + (-T)) hx (y + (-T)) hy
  · obtain ⟨q, hq, hL, hn, hs, hw⟩ := H i _ (hp.translate (-T))
    have hs' (z) (hz : q.translate T z ≠ 0) : z.1.toAdd + (-T) ∈ E i := by
      rw [Seam.translate_apply, mul_ne_zero_iff] at hz
      exact hs (advance (-T) z) hz.2
    refine ⟨q.translate T, ?_, ?_, hs'⟩
    · refine ⟨shifted_cost hX hC hw, ?_, hL.translate _, fun z hz => ?_⟩
      · simpa using Seam.translate_mono T hq
      · have : 0 ≤ z.1.toAdd + (-T) := he i (hs' z hz)
        exact sub_nonneg.mp this
    · simpa using P.translate hn T

theorem switches (K : OpenNormalSubgroup G) :
    ∃ (k : ℕ) (C : ℕ → ℝ), (∀ j, 0 ≤ C j) ∧ ∀ X : ℝ, 1 ≤ X →
      ∀ (p : Seam G), p.Level K →
        ∃ q, P.Switch p q ∧ ∀ i s, Paid K k C X p (q i s) := by
  obtain ⟨k, C, hC, H⟩ := P.pads K
  refine ⟨k, C, hC, fun X hX p hp => ?_⟩
  obtain ⟨E, hsep, H⟩ := H X hX
  have hn (i) (s : Bool) :
      ∃ r, Paid K k C X p r ∧ (if s then r-p else r+p) ∈ P.null ∧
        ∀ z, r z ≠ 0 → z.1.toAdd ∈ E i := by
    cases s
    · obtain ⟨r, hp', hr, hs⟩ := H i _ hp.neg
      exact ⟨r, hp'.of_neg, by simpa using hr, hs⟩
    · exact H i p hp
  choose q hq hn' hs using hn
  refine ⟨q, ⟨fun i s => (hq i s).nonneg, fun i => hn' i true, fun i => hn' i false, ?_⟩, hq⟩
  have hm (i z) (hz : arm q i z ≠ 0) : z.1.toAdd ∈ E i := by
    by_contra hw
    have hv (s) : q i s z = 0 := not_not.mp (mt (hs i s z) hw)
    exact hz (by simp [arm, hv])
  exact fun z w hz hw => hsep _ (hm _ z hz) _ (hm _ w hw)

theorem quantitative (K : OpenNormalSubgroup G) :
    ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ X : ℝ, 1 ≤ X →
      ∀ (p : Seam G), p.Level K →
        P.Allows p (C * p.size (1/4) k / X) (X^17 * C * p.size (1/4) k) := by
  obtain ⟨k, C, hC, H⟩ := P.switches K
  let D := (C+C)+(C+C)
  refine ⟨k, D 0, ?_, fun X hX p hp => ?_⟩
  · exact add_nonneg (add_nonneg (hC _) (hC _)) (add_nonneg (hC _) (hC _))
  obtain ⟨q, hq, hp⟩ := H X hX p hp
  have hw : Paid K k D X p (both q) := ((hp _ _).add (hp _ _)).add ((hp _ _).add (hp _ _))
  refine ⟨q, hq, ?_, ?_⟩
  · rw [le_div_iff₀ (by linarith : 0 < X), mul_comm]
    exact hw.mass
  · apply le_trans ((le_abs_self _).trans ((both q).abs_flip_mass_le 0))
    simpa only [zero_add] using hw.weight 0

theorem allows (p : Seam G) {ε : ℝ} (hε : 0 < ε) : ∃ b, P.Allows p ε b := by
  obtain ⟨K, hp⟩ := p.exists_level
  obtain ⟨k, C, _, H⟩ := P.quantitative K
  let X := max 1 (C * p.size (1/4) k / ε)
  have hX : 1 ≤ X := le_max_left ..
  refine ⟨_, (H X hX p hp).mono ?_ le_rfl⟩
  rw [div_le_iff₀ (by linarith : 0 < X), mul_comm ε, ← div_le_iff₀ hε]
  exact le_max_right ..

theorem cheap (hp : p.Level K) {ε : ℝ} (hε : 0 < ε) (T : ℝ) :
    ∃ q : Seam G, 0 ≤ q ∧ q.Level K ∧ q - p ∈ P.null ∧ q.mass ≤ ε ∧
      ∀ z, q z ≠ 0 → T ≤ z.1.toAdd := by
  obtain ⟨k, C, _, H⟩ := P.switches K
  let X := max 1 (max (exp (T/4)) (C 0 * p.size (1/4) k / ε))
  have hX : 1 ≤ X := le_max_left ..
  have hpos : 0 < X := lt_of_lt_of_le zero_lt_one hX
  obtain ⟨q, hq, hh⟩ := H X hX p hp
  have ha := hh false true
  refine ⟨_, ha.nonneg, ha.level, hq.plus false, ?_, fun z hz => le_trans ?_ (ha.far z hz)⟩
  · apply le_of_mul_le_mul_left _ hpos
    refine ha.mass.trans ?_
    rw [← div_le_iff₀ hε]
    exact le_trans (le_max_right ..) (le_max_right ..)
  · have : T/4 ≤ Real.log X := by
      rw [Real.le_log_iff_exp_le hpos]
      exact le_trans (le_max_left ..) (le_max_right ..)
    linarith

end Packets
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
