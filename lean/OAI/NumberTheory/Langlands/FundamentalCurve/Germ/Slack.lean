module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Germ.Error
import OAI.NumberTheory.Langlands.FundamentalCurve.Germ.Kernel
import OAI.NumberTheory.Langlands.FundamentalCurve.ExactWavesProof

/-!
# Small-energy comparisons via null slack

Each sum of interval waves is dominated by a null wave, with lsc
difference up to a.e.-equality. Thus we get *two-sided* comparison
with an exact wave. Note the differences need not have small mass.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Germ
open _root_.MeasureTheory TimeGroup ArithmeticIntersections Filter Topology
open scoped Analysis.Langlands.Frobenius ENNReal
variable {G : Type} [Group G] [TopologicalSpace G]
  [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {M : UDual G → Measure ℝ} {P Q : LProfile G}
  {p : TimeMode G}

structure Quiet (M : UDual G → Measure ℝ) (P : LProfile G) : Prop where
  good : Good M P
  mute (q) : 0 < q.cost M → P.coord q = 0

lemma bill_same (h : ∀ q, 0 < q.cost M → ‖P.coord q‖ = ‖Q.coord q‖) :
    bill M P = bill M Q :=
  tsum_congr fun q => le_antisymm (term_mono q fun hq => (h q hq).le)
    (term_mono q fun hq => (h q hq).ge)

lemma Quiet.bill_add (h : Quiet M Q) (P : LProfile G) :
    bill M (P + Q) = bill M P :=
  bill_same fun q hq => by rw [LProfile.coord_add, h.mute q hq, add_zero]

lemma Quiet.bill_zero (h : Quiet M P) : bill M P = 0 := by
  simpa [bill, term] using h.bill_add 0

lemma quiet (hs : WaveSpectrum M) (h : PureWave M p P) (he : P.coord p = 0) :
    Quiet M P := by
  refine ⟨Good.pure_wave hs h, fun q hq => ?_⟩
  by_cases a : q = p
  · rwa [a]
  by_cases b : q = p.dual
  · rw [b, ← norm_eq_zero, norm_dual, he, norm_zero]
  exact pure_vanish h a b hq

open Set
open scoped NNReal

private lemma cover (hs : WaveSpectrum M) (hp : p ≠ TimeMode.triv G) (w : Wave p) :
    ∃ X Y : LProfile G, PureWave M p X ∧ X.coord p = 0 ∧
      X =ᵐ[kappa G] (w.val + Y : LProfile G) := by
  classical
  have hw := hs.exactWaves hp
  obtain ⟨N, hN, eN, _, _, pn, _⟩ := hw.slack hw.zero zero_lt_one
  obtain ⟨b, hb⟩ := w.compact.bddAbove_image
    (w.continuous.div (hw.continuous hN) (fun z => (pn z).ne')).continuousOn
  let c : ℝ≥0 := ⟨max b 0, le_max_right ..⟩
  let X := c • N
  have hX : PureWave M p X := hN.smul c
  have le (z) (hz : z ∈ w.closedSlab) : w.body z ≤ X z :=
    (div_le_iff₀ (pn z)).mp ((hb ⟨z, hz, rfl⟩).trans (le_max_left ..))
  let f z := (X z - w.body z) +
    w.closedSlabᶜ.indicator (fun _ => (1 : ℝ)) z * w.body z
  have lo : LowerSemicontinuous f :=
    (hX.continuous.sub w.continuous).lowerSemicontinuous.add
      (LProfile.lower_mul (indicator_nonneg fun _ _ => zero_le_one) w.nonneg
        (w.isClosed.isOpen_compl.lowerSemicontinuous_indicator zero_le_one)
        w.continuous.lowerSemicontinuous)
  have bd (z) : 0 ≤ f z ∧ f z ≤ X z := by
    by_cases hz : z ∈ w.closedSlab
    · simpa [f, hz] using And.intro (le z hz) (w.nonneg z)
    · simpa [f, hz] using X.nonneg z
  refine ⟨X, X.ofLE f (fun z => (bd z).1) lo (fun z => (bd z).2), hX,
    by simp [X, eN], ?_⟩
  have he : w.slab =ᵐ[kappa G] w.closedSlab :=
    time_kappa.quasiMeasurePreserving.tendsto_ae Ioo_ae_eq_Icc
  filter_upwards [he] with z hz
  change (z ∈ w.slab) = (z ∈ w.closedSlab) at hz
  change X z = w.slab.indicator (fun _ => (1 : ℝ)) z * w.body z + f z
  simp only [f, indicator_apply, hz, mem_compl_iff]
  by_cases h : z ∈ w.closedSlab <;> simp [h]

private lemma train_cover (hs : WaveSpectrum M) (hp : p ≠ TimeMode.triv G) (s : Train p) :
    ∃ X Y : LProfile G, PureWave M p X ∧ X.coord p = 0 ∧
      X =ᵐ[kappa G] (s.val + Y : LProfile G) := by
  induction s using Train.induction with
  | nil => exact ⟨0, 0, PureWave.zero .., by simp⟩
  | cons w s ih =>
    obtain ⟨X, Y, hX, e, a⟩ := cover hs hp w
    obtain ⟨X', Y', hX', e', a'⟩ := ih
    refine ⟨X + X', Y + Y', hX.add hX', by simp [e, e'], ?_⟩
    rw [Train.val_cons, add_add_add_comm]
    exact a.add a'

/-- Add null profile on one side vs adding cost-controlled
profile on the other. -/
def Slack (M : UDual G → Measure ℝ) (P Q : LProfile G) (e : ℝ) : Prop :=
  ∃ X Y : LProfile G, Quiet M X ∧ Good M Y ∧ bill M Y ≤ e ∧
    (P + X : LProfile G) =ᵐ[kappa G] (Q + Y : LProfile G)

theorem train_compare (hs : WaveSpectrum M) (hp : p ≠ TimeMode.triv G)
    (s : Train p) (hQ : PureWave M p Q) {A : p.Mat} (hA : Q.coord p = A) :
    Slack M s.val Q (error M s A) ∧ Slack M Q s.val (error M s A) := by
  obtain ⟨R, hR, eR⟩ := (hs.exactWaves hp).onto (p.alg.neg_mem (Q.coord_mem p))
  rw [hA] at eR
  have n := quiet hs (hQ.add hR) (by simp [hA, eR])
  have g := s.good hs
  have le := error_bound hs s hR eR
  constructor
  · refine ⟨Q + R, s.val + R, n, g.add (Good.pure_wave hs hR), le, ?_⟩
    rw [add_left_comm]
  obtain ⟨X, Y, hX, eX, h⟩ := train_cover hs hp s
  have z := quiet hs hX eX
  refine ⟨X, Q + Y, z, (Good.pure_wave hs hQ).add (z.good.of_add g h.symm), ?_, ?_⟩
  · apply le_trans _ le
    refine le_of_eq (bill_same (fun q hq => ?_))
    have n1 := n.mute q hq
    have n2 := z.mute q hq
    rw [coord_congr h] at n2
    simp only [LProfile.coord_add] at n1 n2 ⊢
    rw [eq_neg_of_add_eq_zero_left n1, eq_neg_of_add_eq_zero_right n2,
      ← neg_add, norm_neg, add_comm]
  · rw [add_left_comm s.val]
    exact (EventuallyEq.refl _ _).add h

end OAI.NumberTheory.Langlands.FundamentalCurve.Germ
