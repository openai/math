module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.SwatchIso

/-!
# The unary patch expense bound
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Scale

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

variable {E : Point} {V : Type} [AddCommGroup V] [Module E.R V]
    {P : ℝ → Set V} {r : ℝ}

lemma pigment_int {B : ℝ} (h : Expense.Ball E P) (hr : 1 ≤ r)
    {x : V} (hx : x ∈ P r) (hB : 1 ≤ B) {j : ℤ} (hj : |(j : ℝ)| ≤ B) :
    j • x ∈ P (4 * B * r) :=
  h.mono (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (by norm_num) (le_max_right ..)) hr)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (max_le hj hB)
      (by norm_num)) (zero_le_one.trans hr))
    (h.zsmul hr j hx)

lemma gauge_within (h : Expense.Ball E P) (X : Submodule E.R V) :
    Expense.Ball E (fun r => {x : X | x.val ∈ P r}) where
  mono hr hs _ hx := h.mono hr hs hx
  stable hr m x hx := by
    change X.subtype (m • x) ∈ P _
    rw [E.equivar_linearMap]
    exact h.stable hr m hx
  zero hr := h.zero hr
  zsmul hr j _ hx := h.zsmul hr j hx
  add hr hs _ _ hx hy := h.add hr hs hx hy

variable {b : ℕ → ℝ} {X : (ℕ →₀ Pole K) → Submodule E.R V} {n : ℕ} {C : ℝ}

lemma Swatch.fee {low} (h : Swatch E b X n C low) {d e} (hd : BoxHigh b d)
    (he : BoxHigh b e) (f : X d →ₗ[E.R] X e) (i : ℕ)
    {g} (hg : Grid.Apart g) (hc : Pole.width (Grid.whole g) = boxWidth b e i)
    {B H : ℝ} (hB : 1 ≤ B) (hH : 2 ≤ H)
    (read : ∀ (x : X d), ∀ p ∈ g, ∃ (a : Pole K) (j : ℤ), a ⊓ p = 0 ∧
      d ≤ e + Finsupp.single i a ∧ |(j : ℝ)| ≤ B ∧
      (f x).val - j • x.val ∈ X (e + Finsupp.single i a - Finsupp.single i p)) :
    Expense E (fun r => {x | x.val ∈ low d r}) (fun r => {x | x.val ∈ low e r})
      f (H ^ C * (4 * B)) (C * boxVol b e / H) where
  one_le := one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow (by linarith) (zero_le_one.trans h.one_le)) (by linarith)
  nonneg :=
    div_nonneg (mul_nonneg (zero_le_one.trans h.one_le) (h.radius he).nonneg) (by linarith)
  le r hr := by
    apply Point.Force.h_le
    intro x hx
    refine (h.patch he i hg hc (one_le_mul_of_one_le_of_one_le (show 1 ≤ 4*B by linarith) hr)
      _ (f x).property ?_ hH).imp ?_
    · intro p hp
      obtain ⟨a,j,ha,wider,hj,agree⟩ := read x p hp
      exact ⟨a,_,ha, pigment_int (h.ball (hd.mono wider)) hr
        (h.larger hd wider hr hx) hB hj, agree⟩
    · intro m hm
      change (X e).subtype (f (m • x)) ∈ low e _
      rwa [E.equivar_linearMap, E.equivar_linearMap, mul_assoc]

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
