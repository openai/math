module

public import OAI.NumberTheory.Langlands.BlochKato.TP.GentleOps
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pin

/-!
# Rates

Thresholds for edge laws on Gentle depths.
Both orientations in one certificate; a certificate goes along to
higher Lie levels, *without* price escalation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open scoped NNReal


/-- Analytic data for edge costs.
`price` will be a large constant depending on the Lie level.
`pots` (finite) and `potsArch` (archimedean) are coefficients for local
seal estimates, indexed also by exponential of displacement-time range. -/
structure Rates (K : Type) [Group K] [TopologicalSpace K] [MeasurableSpace K] where
  energy : Profile K → ℝ
  price : LieQuotient K → ℝ
  pots : LieQuotient K → ℝ → Pin
  potsArch : LieQuotient K → ℝ → ℝ

namespace Rates

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K]
  (R : Rates K)

instance : Nonempty (Rates K) := ⟨⟨0, 0, 0, 0⟩⟩

/-- A convenient sufficient linear toll. -/
def toll (q : LieQuotient K) (A H L : ℝ) : ℝ :=
  max 1 (R.price q) * A^32 * H * L

variable {q : LieQuotient K} {A H L : ℝ} {F : Profile K}

lemma toll_nonneg (hH : 0 ≤ H) (hL : 0 ≤ L) :
    0 ≤ R.toll q A H L := by
  unfold toll; positivity

lemma toll_nonneg_of_bound (h : Bound q A H L F) : 0 ≤ R.toll q A H L :=
  R.toll_nonneg h.height_nonneg (zero_le_one.trans h.one_le_lip)

lemma toll_mul (s : ℝ) : R.toll q A (s * H) L = s * R.toll q A H L := by
  unfold toll; ring

@[simp] lemma toll_zero : R.toll q A 0 L = 0 := by simp [toll]

lemma toll_add (H' : ℝ) : R.toll q A (H + H') L = R.toll q A H L + R.toll q A H' L := by
  unfold toll; ring

lemma toll_mono {A' H' L'} (ha : 0 ≤ A) (hh : 0 ≤ H) (hl : 0 ≤ L)
    (hA : A ≤ A') (hH : H ≤ H') (hL : L ≤ L') :
    R.toll q A H L ≤ R.toll q A' H' L' := by
  have : 0 ≤ H' := hh.trans hH
  unfold toll; gcongr

variable [IsTopologicalGroup K] [BorelSpace K]

def RatedAt (q : LieQuotient K) (F : Profile K) (r : ℝ) : Prop :=
  ∃ p ≤ q, ∃ A H L, (Bound p A H L F ∨ Bound p A H L F.dual) ∧ R.toll p A H L ≤ r

def Rated (F : Profile K) (r : ℝ) : Prop := ∃ q, R.RatedAt q F r

lemma _root_.OAI.NumberTheory.Langlands.BlochKato.TP.Bound.ratedAt (h : Bound q A H L F) :
    R.RatedAt q F (R.toll q A H L) :=
  ⟨q, le_rfl, _, _, _, Or.inl h, le_rfl⟩

lemma _root_.OAI.NumberTheory.Langlands.BlochKato.TP.Bound.rated (h : Bound q A H L F) :
    R.Rated F (R.toll q A H L) := ⟨_, h.ratedAt R⟩

lemma _root_.OAI.NumberTheory.Langlands.BlochKato.TP.GentleAt.exists_ratedAt (h : GentleAt q F) :
    ∃ r, R.RatedAt q F r := by
  obtain ⟨_, _, _, h⟩ := h
  exact ⟨_, h.ratedAt R⟩

lemma _root_.OAI.NumberTheory.Langlands.BlochKato.TP.Gentle.exists_rated (h : Gentle F) :
    ∃ r, R.Rated F r := by
  obtain ⟨_, _, _, _, h⟩ := h
  exact ⟨_, h.rated R⟩

lemma ratedAt_zero (q : LieQuotient K) : R.RatedAt q 0 0 := by
  simpa using (Bound.zero q le_rfl le_rfl le_rfl).ratedAt R

lemma rated_zero : R.Rated 0 0 := ⟨_, R.ratedAt_zero ⊥⟩

variable {R} {r r' : ℝ}

namespace RatedAt

lemma gentleAt (h : R.RatedAt q F r) : GentleAt q F := by
  obtain ⟨p, hp, _, _, _, hg, _⟩ := h
  rcases hg with hg | hg
  · exact hg.gentleAt.mono hp
  · exact (GentleAt.dual_iff.mp hg.gentleAt).mono hp

lemma rated (h : R.RatedAt q F r) : R.Rated F r := ⟨_, h⟩

lemma nonneg (h : R.RatedAt q F r) : 0 ≤ r := by
  obtain ⟨_, _, _, _, _, hg, ht⟩ := h
  rcases hg with hg | hg <;> exact (R.toll_nonneg_of_bound hg).trans ht

lemma mono (h : R.RatedAt q F r) {q'} (hq : q ≤ q') : R.RatedAt q' F r := by
  obtain ⟨p, hp, h⟩ := h
  exact ⟨p, hp.trans hq, h⟩

lemma increase (h : R.RatedAt q F r) (hr : r ≤ r') : R.RatedAt q F r' := by
  obtain ⟨_, hp, _, _, _, hg, ht⟩ := h
  exact ⟨_, hp, _, _, _, hg, ht.trans hr⟩

lemma dual (h : R.RatedAt q F r) : R.RatedAt q F.dual r := by
  obtain ⟨_, hp, _, _, _, hg, ht⟩ := h
  exact ⟨_, hp, _, _, _, by simpa using hg.symm, ht⟩

lemma dual_iff : R.RatedAt q F.dual r ↔ R.RatedAt q F r :=
  ⟨fun h ↦ by simpa using h.dual, dual⟩

lemma smul (h : R.RatedAt q F r) (s : ℝ≥0) : R.RatedAt q (s • F) (s * r) := by
  obtain ⟨_, hp, A, H, L, hg, ht⟩ := h
  refine ⟨_, hp, A, s * H, L, ?_, ?_⟩
  · rw [Profile.dual_smul]
    exact hg.imp (fun h ↦ h.smul s) (fun h ↦ h.smul s)
  rw [R.toll_mul]
  exact mul_le_mul_of_nonneg_left ht s.coe_nonneg

lemma smul_le_one (h : R.RatedAt q F r) {s : ℝ≥0} (hs : s ≤ 1) : R.RatedAt q (s • F) r :=
  (h.smul s).increase (mul_le_of_le_one_left h.nonneg hs)

end RatedAt

namespace Rated

lemma gentle (h : R.Rated F r) : Gentle F := h.choose_spec.gentleAt.gentle
lemma nonneg (h : R.Rated F r) : 0 ≤ r := h.choose_spec.nonneg
lemma dual (h : R.Rated F r) : R.Rated F.dual r := h.choose_spec.dual.rated
lemma dual_iff : R.Rated F.dual r ↔ R.Rated F r := ⟨fun h ↦ by simpa using h.dual, dual⟩

lemma increase (h : R.Rated F r) (hr : r ≤ r') : R.Rated F r' :=
  (h.choose_spec.increase hr).rated

lemma smul (h : R.Rated F r) (s : ℝ≥0) : R.Rated (s • F) (s * r) :=
  (h.choose_spec.smul s).rated

lemma smul_le_one (h : R.Rated F r) {s : ℝ≥0} (hs : s ≤ 1) : R.Rated (s • F) r :=
  (h.choose_spec.smul_le_one hs).rated

open Filter in
lemma eventually (h : R.Rated F r) : ∀ᶠ q in atTop, R.RatedAt q F r :=
  (eventually_ge_atTop _).mono fun _ hq ↦ h.choose_spec.mono hq

end Rated
end Rates

end OAI.NumberTheory.Langlands.BlochKato.TP
