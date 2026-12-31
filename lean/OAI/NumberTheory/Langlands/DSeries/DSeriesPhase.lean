module

public import OAI.NumberTheory.Langlands.DSeries.DSeriesBasic
public import OAI.NumberTheory.Langlands.DelayPhase

/-!
# Phase measure of an ultralimit

This is still at the level of raw families, not the categorical
quotient. We will use the strict-lower cut convention on the quotient:
`High p` excludes an atom at the threshold `p`.
-/

public section

namespace OAI.NumberTheory.Langlands.DSeries

open CategoryTheory Limits Filter Topology

variable {I : Type*} {U : UFrame I} {C : I → TriCat.{0}} (s : DSeries U C)
  {A X B Y : ∀ i, C i}


open MeasureTheory

noncomputable def phase (X : ∀ i, C i) : FiniteMeasure ℝ :=
  limUnder U.f fun i => (s.d i).phase (X i)

noncomputable abbrev τ (X : ∀ i, C i) : Measure ℝ := (s.phase X).toMeasure

@[expose] section

def High (p : ℝ) (X : ∀ i, C i) : Prop := ∀ᵐ x ∂s.τ X, p < x

def Low (p : ℝ) (X : ∀ i, C i) : Prop := ∀ᵐ x ∂s.τ X, x ≤ p

def Ge (p : ℝ) (X : ∀ i, C i) : Prop := ∀ᵐ x ∂s.τ X, p ≤ x

end

variable {p q : ℝ}

lemma high_mono (h : s.High q X) (le : p ≤ q) : s.High p X :=
  Eventually.mono h fun _ => le.trans_lt

lemma low_mono (h : s.Low p X) (le : p ≤ q) : s.Low q X :=
  Eventually.mono h fun _ hx => hx.trans le

lemma ge_iff : s.Ge p X ↔ ∀ q < p, s.High q X := by
  refine ⟨fun h _ l => Eventually.mono h fun _ => l.trans_le, fun h => ?_⟩
  obtain ⟨u, _, hu, ht⟩ := exists_seq_strictMono_tendsto p
  filter_upwards [ae_all_iff.mpr fun n => h _ (hu n)] with x hx
  exact le_of_tendsto' ht (fun n => (hx n).le)

namespace Bulk

variable {s}

private lemma spec (hx : s.Bulk X) :
    PhaseLaw (s.τ X) (s.mass X) (s.Z X) (fun p => s.r p X) ∧
    Tendsto (fun i => (s.d i).phase (X i)) U.f (𝓝 (s.phase X)) := by
  obtain ⟨a, b, h⟩ := hx.band
  obtain ⟨k, hk⟩ := s.bddK
  have hb : ∀ᶠ i in U.f, ∀ᵐ x ∂(s.d i).τ (X i), x ∈ Set.Icc (a-k) (b+k) := by
    filter_upwards [h, hk] with i hi ki
    filter_upwards [(s.d i).ae_Icc hi] with x hx
    exact Set.Icc_subset_Icc (by linarith) (by linarith) hx
  obtain ⟨hw, ht, _⟩ := PhaseLaw.limit (Eventually.of_forall fun i => (s.d i).phaseLaw _)
    hb hx.tendsto_mass hx.tendsto_Z hx.tendsto_r
  exact ⟨hw, ht⟩

lemma phaseLaw (hx : s.Bulk X) :
    PhaseLaw (s.τ X) (s.mass X) (s.Z X) (fun p => s.r p X) := hx.spec.1

lemma tendsto_phase (hx : s.Bulk X) :
    Tendsto (fun i => (s.d i).phase (X i)) U.f (𝓝 (s.phase X)) := hx.spec.2

lemma neg_iff_τ (hx : s.Bulk X) : s.Neg X ↔ s.τ X = 0 :=
  hx.neg_iff.trans hx.phaseLaw.zero_iff

lemma bounded (hx : s.Bulk X) : ∃ a b, s.High a X ∧ s.Low b X :=
  let ⟨a, b, h⟩ := hx.phaseLaw.bounded
  ⟨a-1, b, h.mono (fun _ hx => lt_of_lt_of_le (by linarith) hx.1), h.mono fun _ hx => hx.2⟩

lemma ge_iff_r (hx : s.Bulk X) :
    s.Ge p X ↔ ∀ q, q + 1 < p → s.r q X = 0 := hx.phaseLaw.ge_iff

lemma low_iff_r (hx : s.Bulk X) :
    s.Low p X ↔ ∀ q, p < q → s.r q X = 0 := hx.phaseLaw.le_iff

end Bulk

lemma τ_of_neg (t : ∀ᶠ i in U.f, (C i).ext (A i) (X i) (B i))
    (ha : s.Bulk A) (hx : s.Bulk X) (hn : s.Neg B) :
    s.τ X = s.τ A :=
  hx.phaseLaw.unique ha.phaseLaw (s.r_of_neg t ha hx hn)

lemma τ_susp (t : ∀ᶠ i in U.f, (C i).susp (X i) (Y i)) (hx : s.Bulk X) :
    s.τ Y = (s.τ X).map (· + 1) :=
  ((s.bulk_susp_iff t).mpr hx).phaseLaw.unique (hx.phaseLaw.shift 1)
    (fun p => by simpa using s.r_susp t hx (p-1))

lemma high_susp (t : ∀ᶠ i in U.f, (C i).susp (X i) (Y i)) (hx : s.Bulk X) :
    s.High (p + 1) Y ↔ s.High p X := by
  unfold High
  rw [s.τ_susp t hx, ae_map_iff (by fun_prop) measurableSet_Ioi]
  simp

lemma low_susp (t : ∀ᶠ i in U.f, (C i).susp (X i) (Y i)) (hx : s.Bulk X) :
    s.Low (p + 1) Y ↔ s.Low p X := by
  unfold Low
  rw [s.τ_susp t hx, ae_map_iff (by fun_prop) measurableSet_Iic]
  simp

end OAI.NumberTheory.Langlands.DSeries
