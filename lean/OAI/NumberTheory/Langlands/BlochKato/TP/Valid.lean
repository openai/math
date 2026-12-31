module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Rates
public import OAI.NumberTheory.Langlands.BlochKato.TP.Money

/-!
# Economic interface for rates

In particular, separation fee pails. Suppose `F,G` are separated,
and a displacement `z` (with `exp |time z| ≤ A`) takes `a` in `F` to
`a*z` in `G`. Ask for

```
scale a * (F a + G (a*z)) ≤ 2*A*H,
```

and also the same bound times the minuscule factor
`exp L * (|time z| + ‖X‖)`, when the chosen Lie quotient
sees `z.2` as `exp X`. E.g., if the duals are bounded by H and
the two supports have separation along this Lie quotient ≥ `exp (-L)`
in length units (or just Lipschitz duals).
Then they can be sealed at this quotient's pail.

The pin durations in that pail are
* at finite places, proportional to H, nonzero only at finitely many;
* at infinity, proportional to H*L.

Proportionality constants and finite places involved depend only on
the quotient and A; sum of constants O(A^6).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open scoped NNReal

open TimeGroup

section

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K]

structure Separated (q : LieQuotient K) (A H L : ℝ) (F G : Profile K) : Prop where
  short (a z) : 0 < F a → 0 < G (a*z) → Real.exp |z.1.toAdd| ≤ A
  small (a z) : 0 < F a → 0 < G (a*z) → scale a * (F a + G (a*z)) ≤ 2*A*H
  tiny (a z) : 0 < F a → 0 < G (a*z) → ∀ X : LieAlg q.G, q.proj z.2 = LieAlg.exp X →
    scale a * (F a + G (a*z)) ≤ 2*A*H * (Real.exp L * (|z.1.toAdd| + ‖X‖))

def Rates.pail (R : Rates K) (q : LieQuotient K) (A H L : ℝ) : Pin :=
  H • R.pots q A + (H * L * R.potsArch q A) • Pin.H

end

namespace Rates

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

/-- General downstream properties of the analytic data.
No positivity/separation of energy off zero required. -/
class Valid (R : Rates K) : Prop where
  energy_nonneg {F} : Gentle F → 0 ≤ R.energy F
  energy_dual {F} : Gentle F → R.energy F.dual = R.energy F
  energy_smul {F} : Gentle F → ∀ s : ℝ≥0, R.energy (s • F) = (s:ℝ)^2 * R.energy F
  variation (q : LieQuotient K) (A H L : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F G : Profile K, Bound q A H L F → Bound q A H L G → F ≤ G →
      |R.energy G - R.energy F| + (G.moment - F.moment) ≤ C * (G.mass - F.mass)
  mass_le {F r} : R.Rated F r → F.mass ≤ r
  moment_le {F r} : R.Rated F r → F.moment ≤ r
  near_null {q : LieQuotient K} {F} :
    GentleAt q F → ∀ b : ℝ, ∀ ε > 0, ∃ G : Profile K, GentleAt q G ∧ F ⊓ G = 0 ∧
      (∀ z, 0 < G z → z.1.toAdd ≤ b) ∧ G.moment < ε ∧ R.energy (F + G) < ε
  pots_nonneg (q A) : 0 ≤ R.pots q A
  potsArch_nonneg (q A) : 0 ≤ R.potsArch q A
  pots_through (q A F) : (R.pots q A).Through F
  pots_off (q A) : R.pots q A ⊓ Pin.H = 0
  pots_bound (q) {A} : 1 ≤ A → Pin.width (R.pots q A) + R.potsArch q A ≤
    max 1 (R.price q) * A^6
  pail_seal {q A H L} {F G : Profile K} : 1 ≤ A → 0 ≤ H → 1 ≤ L →
    Separated q A H L F G → Seal F G (R.pail q A H L)

variable (R : Rates K) [R.Valid]

lemma energy_nonneg {F} (h : Gentle F) : 0 ≤ R.energy F := Valid.energy_nonneg h
lemma energy_dual {F} (h : Gentle F) : R.energy F.dual = R.energy F := Valid.energy_dual h
lemma energy_smul {F} (h : Gentle F) (s : ℝ≥0) :
    R.energy (s • F) = (s:ℝ)^2 * R.energy F := Valid.energy_smul h s

lemma energy_zero : R.energy 0 = 0 := by simpa using R.energy_smul Gentle.zero 0

namespace Rated

variable {R} {F : Profile K} {r : ℝ}

lemma mass_le (h : R.Rated F r) : F.mass ≤ r := Valid.mass_le h
lemma moment_le (h : R.Rated F r) : F.moment ≤ r := Valid.moment_le h

end Rated

variable (q : LieQuotient K) (A : ℝ)

lemma pail_nonneg {H L} (hh : 0 ≤ H) (hl : 0 ≤ L) : 0 ≤ R.pail q A H L :=
  add_nonneg (smul_nonneg hh (Valid.pots_nonneg _ _)) (smul_nonneg
    (mul_nonneg (mul_nonneg hh hl) (Valid.potsArch_nonneg ..)) Pin.H_nonneg)

lemma pail_through (H L F) : (R.pail q A H L).Through F :=
  ((Valid.pots_through ..).smul _).add ((Pin.through_base ..).smul _)


variable {A}

lemma pail_bound {H L} (ha : 1 ≤ A) (hh : 0 ≤ H) (hl : 1 ≤ L) :
    Pin.width (R.pail q A H L) ≤ max 1 (R.price q) * A^6 * H * L := by
  rw [pail, map_add, map_smul, map_smul, Pin.width_H, smul_eq_mul, smul_eq_mul, mul_one]
  calc
    _ ≤ H * L * Pin.width (R.pots q A) + H * L * R.potsArch q A :=
      add_le_add (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hh hl)
        (Pin.width_nonneg (Valid.pots_nonneg _ _))) le_rfl
    _ = (Pin.width (R.pots q A) + R.potsArch q A) * H * L := by ring
    _ ≤ _ := by
      have : 0 ≤ L := zero_le_one.trans hl
      gcongr
      exact Valid.pots_bound q ha

variable {q}

lemma pail_seal {H L} {F G : Profile K} (ha : 1 ≤ A) (hh : 0 ≤ H) (hl : 1 ≤ L)
    (h : Separated q A H L F G) : Seal F G (R.pail q A H L) :=
  Valid.pail_seal ha hh hl h

end Rates

section

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [MeasurableSpace K] [BorelSpace K] {q : LieQuotient K} {A H L : ℝ} {F G : Profile K}

private lemma pair {a z : TimeGroup K} (hA : 1 ≤ A) (hh : 0 ≤ H) (h : Real.exp |z.1.toAdd| ≤ A)
    (hf : F.dual a⁻¹ ≤ H) (hg : G.dual (a*z)⁻¹ ≤ H) :
    scale a * (F a + G (a*z)) ≤ 2*A*H := by
  have hg' : scale a * G (a*z) ≤ A*H := by
    have ht : 1 ≤ A * scale z := by
      rw [← div_le_iff₀ (scale_pos z), one_div, ← scale_inv]
      exact le_trans (Real.exp_le_exp.mpr (show (z⁻¹).1.toAdd ≤ _ by simp [neg_le_abs])) h
    calc
      _ ≤ (A * scale z) * (scale a * G (a*z)) :=
        le_mul_of_one_le_left (mul_nonneg (scale_pos _).le (G.nonneg _)) ht
      _ = A * G.dual (a*z)⁻¹ := by rw [Profile.dual_apply_inv, scale_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hg (zero_le_one.trans hA)
  rw [Profile.dual_apply_inv] at hf
  rw [mul_add]
  nlinarith

lemma Separated.of_shape (hA : 1 ≤ A) (hf : EdgeShape q H L F.dual)
    (hg : EdgeShape q H L G.dual) (hd : F ⊓ G = 0)
    (hs : ∀ a z, 0 < F a → 0 < G (a*z) → Real.exp |z.1.toAdd| ≤ A) :
    Separated q A H L F G where
  short := hs
  small a z h₁ h₂ := pair hA hf.height_nonneg (hs _ _ h₁ h₂) (hf.height _) (hg.height _)
  tiny a z h₁ h₂ X he := by
    have hor (x) : F.dual x⁻¹ = 0 ∨ G.dual x⁻¹ = 0 := by
      have e : min (F x) (G x) = 0 := congrArg (fun p : Profile K ↦ p x) hd
      rw [Profile.dual_apply_inv, Profile.dual_apply_inv]
      rcases le_total (F x) (G x) with hl | hl
      · left; rw [min_eq_left hl] at e; rw [e, mul_zero]
      · right; rw [min_eq_right hl] at e; rw [e, mul_zero]
    rw [mul_assoc (2 * A), ← mul_assoc H]
    apply pair hA (by have := hf.height_nonneg; positivity) (hs _ _ h₁ h₂)
    · have h := (hor (a*z)).resolve_right (by
        rw [Profile.dual_apply_inv]; exact (mul_pos (scale_pos _) h₂).ne')
      have hz : z * (a*z)⁻¹ = a⁻¹ := by simp
      simpa only [h, hz, sub_zero] using (le_of_abs_le (hf.lip' (a*z)⁻¹ z X he))
    · have h := (hor a).resolve_left (by
        rw [Profile.dual_apply_inv]; exact (mul_pos (scale_pos _) h₁).ne')
      simpa [h] using (neg_le_of_abs_le (hg.lip' (a*z)⁻¹ z X he))

lemma Separated.of_gap (hA : 1 ≤ A) (hH : 0 ≤ H) (hf : ∀ x, F.dual x ≤ H)
    (hg : ∀ x, G.dual x ≤ H)
    (hs : ∀ a z, 0 < F a → 0 < G (a*z) → Real.exp |z.1.toAdd| ≤ A)
    (ht : ∀ a z, 0 < F a → 0 < G (a*z) → ∀ X, q.proj z.2 = LieAlg.exp X →
      Real.exp (-L) ≤ |z.1.toAdd| + ‖X‖) :
    Separated q A H L F G where
  short := hs
  small a z h₁ h₂ := pair hA hH (hs _ _ h₁ h₂) (hf _) (hg _)
  tiny a z h₁ h₂ X he := by
    have ha : 0 ≤ A := zero_le_one.trans hA
    refine (pair hA hH (hs _ _ h₁ h₂) (hf _) (hg _)).trans
      (le_mul_of_one_le_right (by positivity) ?_)
    have := ht _ _ h₁ h₂ X he
    rwa [Real.exp_neg, inv_eq_one_div, div_le_iff₀' (Real.exp_pos _)] at this

end
end OAI.NumberTheory.Langlands.BlochKato.TP
